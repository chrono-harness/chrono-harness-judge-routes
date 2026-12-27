//! The process owner reads the command descriptor and transports the original byte streams.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn resolve_runner<T, F: FnOnce() -> Option<T>>(on_path: bool, name: T, sibling: F) -> (chosen: T)
    requires sibling.requires(()),
    ensures if on_path { chosen == name } else {
        exists|candidate: Option<T>| #[trigger] sibling.ensures((), candidate)
            && chosen == match candidate { Some(path) => path, None => name }
    },
{
    if on_path { return name; }
    match sibling() { Some(path) => path, None => name }
}

/// Each stream has its own budget. The payload must contain both in full.
pub fn valid_stream_lengths(stdout: usize, stderr: usize, payload: usize, limit: usize)
    -> (valid: bool)
    ensures valid == (stdout <= limit && stderr <= limit && stdout as int + stderr as int == payload as int),
{
    stdout <= limit && stderr <= limit && stdout <= payload && stderr == payload - stdout
}

}

#[cfg(not(verus_keep_ghost))]
use crate::protocol::CommandSpec;
#[cfg(not(verus_keep_ghost))]
use crate::verified_admission::{RunnerError, runner_response};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

/// Keep the search path's order across independent tool installations. A host
/// can also launch through explicit sibling aliases that it does not export.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d60c775b86ffd4519103a1c1827e7464ccca21afe3fd42523651418f0ea27167 PATH lookup, argv and filesystem supply the candidate paths for resolve_runner.
pub fn runner_program() -> std::path::PathBuf {
    let name = "chrono-harness";
    let on_path = std::env::var_os("PATH").is_some_and(|path| {
        std::env::split_paths(&path).any(|directory| directory.join(name).is_file())
    });
    resolve_runner(on_path, name.into(), || {
        let invoked = std::env::args_os().next().map(std::path::PathBuf::from);
        invoked
            .as_deref()
            .and_then(Path::parent)
            .filter(|directory| !directory.as_os_str().is_empty())
            .and_then(|directory| std::path::absolute(directory).ok())
            .map(|directory| directory.join(name))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 34d1716c4ee57ef2fae323ffc9c102edb21464450f902ef6f600aa465cb0efca Child process pipes and writer join supply both outcomes to runner_response.
fn call(
    root: Option<&Path>,
    operation: &str,
    exchange: Option<&chrono_bulk::Exchange>,
    send: impl FnOnce(std::process::ChildStdin) -> Result<(), String> + Send,
) -> Result<Vec<u8>, String> {
    let mut cmd = Command::new(runner_program());
    cmd.env_remove(chrono_bulk::ENV);
    if let Some(exchange) = exchange {
        let mut environment = std::collections::BTreeMap::new();
        exchange.configure(&mut environment);
        cmd.envs(environment);
    }
    if let Some(root) = root {
        cmd.current_dir(root);
    }
    let mut child = cmd
        .arg(operation)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("start chrono-harness {operation}: {e}"))?;
    let stdin = child.stdin.take().unwrap();
    let (output, sent) = std::thread::scope(|scope| {
        let sender = scope.spawn(|| send(stdin));
        (child.wait_with_output(), sender.join())
    });
    let out = output.map_err(|e| e.to_string())?;
    let sent = sent
        .map_err(|_| "runner request writer panicked".to_owned())
        .and_then(|result| result);
    runner_response(out.status.success(), out.stdout, out.stderr, sent).map_err(|failure| {
        match failure {
            RunnerError::ExitStatus => format!("chrono-harness {operation} {}", out.status),
            RunnerError::Request(error) => error,
            RunnerError::Diagnostic(bytes) => match String::from_utf8(bytes) {
                Ok(mut reason) => {
                    if reason.ends_with('\n') {
                        reason.pop();
                    }
                    reason
                }
                Err(error) => error.to_string(),
            },
        }
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cdb99ff8dff23ae8a20bcd0a59e1269277394620fa37ceaad8190e1df129578d Serialize the runner request to its child stdin with serde_json.
pub(crate) fn query(operation: &str, input: &Value) -> Result<Vec<u8>, String> {
    if matches!(
        operation,
        "installed-query-v1" | "source-coverage-v1" | "compiler-output-v1"
    ) {
        let bytes = serde_json::to_vec(input).map_err(|e| e.to_string())?;
        let exchange = chrono_bulk::Exchange::new(
            operation,
            &bytes,
            67_108_864,
            67_108_864,
            chrono_bulk::MAX_BYTES,
            chrono_bulk::MAX_BYTES,
        )?;
        let wire = exchange.input(&bytes);
        let result = call(None, operation, Some(&exchange), |mut stdin| {
            stdin.write_all(wire).map_err(|e| e.to_string())
        })?;
        return exchange.finish(result);
    }
    call(None, operation, None, |stdin| {
        serde_json::to_writer(stdin, input).map_err(|e| e.to_string())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f9c58eda0e30261033ad41b01ad0d61c817005ffbb707587f9605efbbc27d9ba Frame child IO and deserialize the header before valid_stream_lengths and slice splitting.
pub(crate) fn run(
    root: &Path,
    command: &CommandSpec,
    input: &[u8],
) -> Result<(i32, Vec<u8>, Vec<u8>), String> {
    #[derive(Deserialize)]
    struct Header {
        exit_code: i32,
        stdout_length: usize,
        stderr_length: usize,
    }
    let exchange = chrono_bulk::Exchange::new(
        "impact-summary",
        input,
        67_108_864,
        command.output_limit_bytes as u64,
        chrono_bulk::MAX_BYTES,
        chrono_bulk::MAX_BYTES,
    )?;
    let mut header = command.clone();
    exchange.configure(&mut header.env);
    let input = exchange.input(input);
    let output = call(Some(root), "run-command-v1", None, |mut stdin| {
        serde_json::to_writer(&mut stdin, &header).map_err(|e| e.to_string())?;
        stdin
            .write_all(b"\n")
            .and_then(|_| stdin.write_all(input))
            .map_err(|e| e.to_string())
    })?;
    let newline = output
        .iter()
        .position(|b| *b == b'\n')
        .ok_or("E_PROCESS: missing stream lengths")?;
    let lengths: Header = serde_json::from_slice(&output[..newline]).map_err(|e| e.to_string())?;
    let data = &output[newline + 1..];
    if !valid_stream_lengths(
        lengths.stdout_length,
        lengths.stderr_length,
        data.len(),
        command.output_limit_bytes,
    ) {
        return Err("E_PROCESS: invalid stream lengths".into());
    }
    let (stdout, stderr) = data.split_at(lengths.stdout_length);
    let stdout = if lengths.exit_code == 0 {
        exchange.finish(stdout.to_vec())?
    } else {
        stdout.to_vec()
    };
    Ok((lengths.exit_code, stdout, stderr.to_vec()))
}

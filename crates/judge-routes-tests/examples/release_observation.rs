//! Release acceptance for the release binary JSON result and original invalid-input response.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn expected_text() -> (value: &'static str)
    ensures value@ == "test:example"@,
{ "test:example" }

pub fn accepts(exit: i32, error_bytes: u64, count: Option<usize>, first_matches: bool) -> (accepted: bool)
    ensures accepted == (exit == 2 && error_bytes > 0 && count == Some(1usize) && first_matches),
{
    exit == 2 && error_bytes > 0 && count == Some(1usize) && first_matches
}
}

#[cfg(not(verus_keep_ghost))]
fn main() -> Result<(), String> {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    if arguments == ["--build"] {
        return native::build().map_err(|err| err.to_string());
    }
    observe(&arguments)
}

#[cfg(not(verus_keep_ghost))]
fn observe(arguments: &[String]) -> Result<(), String> {
    let [exit, error_file, output_file] = arguments else {
        return Err("usage: release_observation EXIT ERROR_FILE OUTPUT_FILE".into());
    };
    let exit = exit.parse::<i32>().map_err(|e| e.to_string())?;
    let error_bytes = std::fs::metadata(error_file)
        .map_err(|e| e.to_string())?
        .len();
    let output = std::fs::read(output_file).map_err(|e| e.to_string())?;
    let mut results =
        serde_json::Deserializer::from_slice(&output).into_iter::<serde_json::Value>();
    let mut admitted = false;
    for result in &mut results {
        let result = result.map_err(|e| e.to_string())?;
        let selected = result.as_array();
        let count = selected.map(Vec::len);
        let first = selected
            .and_then(|items| items.first())
            .and_then(serde_json::Value::as_str);
        admitted = accepts(exit, error_bytes, count, first == Some(expected_text()));
    }
    if admitted {
        Ok(())
    } else {
        Err(format!("unexpected release observation for {arguments:?}"))
    }
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{expected_text, observe};
    use serde_json::{Value, json};
    use std::{
        env, fs,
        io::Write,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Run<'a> = dyn FnMut(&mut Command, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> + 'a;
    fn execute(cmd: &mut Command, stdin: &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>)> {
        let mut child = cmd
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let write = child.stdin.take().unwrap().write_all(stdin);
        let out = child.wait_with_output()?;
        write?;
        Ok((
            out.status.code().ok_or("child terminated by signal")?,
            out.stdout,
            out.stderr,
        ))
    }

    fn query(run: &mut Run<'_>, cmd: &mut Command, input: Value) -> Result<Vec<u8>> {
        let data = if input.is_null() {
            String::new()
        } else {
            format!("{input}\n")
        };
        let (code, out, err) = run(cmd, data.as_bytes())?;
        std::io::stderr().write_all(&err)?;
        if code != 0 {
            return Err(format!("{cmd:?} exited {code}").into());
        }
        Ok(out)
    }
    fn exercise(binary: &Path, temp: &Path, docs: Value, run: &mut Run<'_>) -> Result<()> {
        std::io::stdout().write_all(&query(
            run,
            Command::new(binary).arg("--version"),
            Value::Null,
        )?)?;
        let sample = json!({"config":".chrono-harness/config.json","base":docs,"candidate":docs,
            "tests":[expected_text(),expected_text()],"retired_tests":[]});
        let output = temp.join("selection-result");
        let error = temp.join("selection-error");
        let (success, result, err) = run(
            Command::new(binary).arg("global-selection"),
            format!("{sample}\n").as_bytes(),
        )?;
        fs::write(&output, result)?;
        std::io::stderr().write_all(&err)?;
        if success != 0 {
            return Err(format!("global-selection exited {success}").into());
        }
        let (code, out, err) = run(Command::new(binary).arg("global-selection"), b"{}\n")?;
        fs::write(&error, err)?;
        std::io::stdout().write_all(&out)?;
        observe(&[
            code.to_string(),
            error.to_str().ok_or("error path")?.into(),
            output.to_str().ok_or("selection path")?.into(),
        ])?;
        Ok(())
    }

    pub fn build() -> Result<()> {
        let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
        let binary =
            PathBuf::from(env::var("CARGO_TARGET_DIR")?).join("release/chrono-judge-routes");
        let docs = serde_json::from_slice(&fs::read(
            "crates/judge-routes-tests/tests/fixtures/selection-registries.json",
        )?)?;
        exercise(&binary, &temp, docs, &mut execute)?;
        let dist = temp.join("dist");
        fs::create_dir(&dist)?;
        fs::copy(
            binary,
            dist.join(format!("chrono-judge-routes-{}", env::var("PLATFORM")?)),
        )?;
        Ok(())
    }

    #[test]
    fn duplicate_requests_and_invalid_input_keep_both_originals() -> Result<()> {
        for (code, stderr, result, ok) in [
            (2, "bad", "[\"test:example\"]", true),
            (1, "bad", "[\"test:example\"]", false),
            (2, "", "[\"test:example\"]", false),
            (2, "bad", "[\"test:example\",\"test:example\"]", false),
        ] {
            let tmp = tempfile::tempdir()?;
            let mut calls = 0;
            let response = exercise(
                Path::new("routes"),
                tmp.path(),
                json!({"id":"example"}),
                &mut |cmd, stdin| {
                    assert_eq!(cmd.get_program(), "routes");
                    calls += 1;
                    if calls == 1 {
                        assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["--version"]);
                        assert!(stdin.is_empty());
                        return Ok((0, vec![], vec![]));
                    }
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), ["global-selection"]);
                    if calls == 2 {
                        let request: Value = serde_json::from_slice(stdin)?;
                        assert_eq!(
                            request,
                            json!({"config":".chrono-harness/config.json","candidate":{"id":"example"},"base":{"id":"example"},"tests":["test:example","test:example"],"retired_tests":[]})
                        );
                        return Ok((0, result.as_bytes().to_vec(), vec![]));
                    }
                    assert_eq!(stdin, b"{}\n");
                    Ok((code, vec![], stderr.as_bytes().to_vec()))
                },
            );
            assert_eq!(calls, 3);
            assert_eq!(response.is_ok(), ok);
            assert_eq!(
                fs::read(tmp.path().join("selection-error"))?,
                stderr.as_bytes()
            );
            assert_eq!(
                fs::read(tmp.path().join("selection-result"))?,
                result.as_bytes()
            );
        }
        Ok(())
    }
}

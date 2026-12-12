//! Produce fixture receipts using only the test product's own Rust tool double.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Integration tests receive an absolute target from Cargo. A binary double uses its sibling.
pub fn fixture_target(declared: Option<&'static str>) -> (name: &'static str)
    ensures match declared {
        Some(path) => name@ == path@,
        None => name@ == "chrono-judge-routes-test-tool"@,
    },
{
    match declared {
        Some(path) => path,
        None => "chrono-judge-routes-test-tool",
    }
}
}

#[cfg(not(verus_keep_ghost))]
use chrono_judge_routes::{ProcessResult, digest, protocol::CommandSpec, sha256};
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

#[cfg(not(verus_keep_ghost))]
pub fn resolve(root: &Path, program: &str, path: &str) -> Result<PathBuf, String> {
    if program.contains('/') {
        return Ok(root.join(program));
    }
    std::env::split_paths(path)
        .map(|dir| root.join(dir).join(program))
        .find(|p| p.is_file())
        .ok_or_else(|| "missing mock program".into())
}

#[cfg(not(verus_keep_ghost))]
pub fn run_process_observed(
    root: &Path,
    spec: &CommandSpec,
    input: &[u8],
    expected: &str,
) -> Result<ProcessResult, String> {
    let path = resolve(
        root,
        &spec.program,
        spec.env.get("PATH").map(String::as_str).unwrap_or(""),
    )?;
    let identity = sha256(&fs::read(&path).map_err(|e| e.to_string())?);
    if identity != expected {
        return Err("executable digest mismatch".into());
    }
    assert!(input.is_empty());
    // All supported fixture commands map to the known test binary. Never execute the supplied path.
    let target = fixture_target(option_env!("CARGO_BIN_EXE_chrono-judge-routes-test-tool"));
    let target = Path::new(target);
    let fixture = if target.is_absolute() {
        target.to_owned()
    } else {
        std::env::current_exe()
            .map_err(|e| e.to_string())?
            .with_file_name(target)
    };
    let out = Command::new(fixture)
        .args(&spec.args)
        .current_dir(root)
        .env_clear()
        .envs(&spec.env)
        .output()
        .map_err(|e| e.to_string())?;
    let mut argv = vec![path.to_str().unwrap().to_owned()];
    argv.extend(spec.args.clone());
    serde_json::from_value(json!({"argv":argv,"environment":spec.env,"environment_digest":digest(&spec.env)?,"cwd":root,
     "executable":path,"sha256":identity,"stdin_sha256":sha256(input),"exit_code":out.status.code().unwrap_or(-1),
     "stdout_bytes":out.stdout,"stderr_bytes":out.stderr,"failure":null,"stdout_complete":true,"stderr_complete":true,
     "stdout_sha256":sha256(&out.stdout),"stderr_sha256":sha256(&out.stderr),"stdout":String::from_utf8_lossy(&out.stdout),
     "stderr":String::from_utf8_lossy(&out.stderr),"owned_work_joined":true}))
     .map_err(|e|e.to_string())
}

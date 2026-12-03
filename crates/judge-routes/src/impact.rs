#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// An immediate consumer needs the Routes copy precisely when no identical
/// producer of this output is also declared by that consumer.
pub fn forward_output_edge(depends_on_routes: bool, receives_directly: bool) -> (forward: bool)
    ensures forward == (depends_on_routes && !receives_directly),
{
    depends_on_routes && !receives_directly
}

/// A nonzero exit with an empty diagnostic or just one LF uses the exit code.
pub fn use_exit_status(stderr: &[u8]) -> (use_status: bool)
    ensures use_status == (stderr@.len() == 0 || (stderr@.len() == 1 && stderr@[0] == 10)),
{
    stderr.is_empty() || (stderr.len() == 1 && stderr[0] == 10)
}

}

#[cfg(not(verus_keep_ghost))]
use crate::protocol::{CommandSpec, Delta};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct ImpactSummary {
    pub schema: String,
    pub delta: Vec<Delta>,
    pub reached: Vec<String>,
    pub tests: Vec<String>,
    pub retired_tests: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn decode(
    impact: &Value,
    protocol: &Value,
    environment: &BTreeMap<String, String>,
    run: impl FnOnce(&CommandSpec, &[u8]) -> Result<(i32, Vec<u8>, Vec<u8>), String>,
) -> Result<ImpactSummary, String> {
    let command = CommandSpec {
        program: "chrono-judge-filemap".into(),
        args: vec!["impact-summary".into()],
        env: environment.clone(),
        timeout_seconds: protocol["timeout_seconds"]
            .as_u64()
            .ok_or("invalid protocol timeout")?,
        output_limit_bytes: protocol["stdout_limit_bytes"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid protocol output bound")?,
    };
    let input = serde_json::to_vec(impact).map_err(|error| format!("E_IMPACT: {error}"))?;
    let (exit_code, stdout, stderr) =
        run(&command, &input).map_err(|error| format!("E_IMPACT: {error}"))?;
    if exit_code != 0 {
        if use_exit_status(&stderr) {
            return Err(format!(
                "E_IMPACT: FILEMAP impact-summary exited with {exit_code}"
            ));
        }
        let diagnostic =
            std::str::from_utf8(&stderr).map_err(|error| format!("E_IMPACT: {error}"))?;
        let diagnostic = diagnostic.strip_suffix('\n').unwrap_or(diagnostic);
        return Err(format!("E_IMPACT: {diagnostic}"));
    }
    serde_json::from_slice(&stdout).map_err(|error| format!("E_IMPACT: {error}"))
}

/// The registration view contains the fixed candidate registry used to schedule
/// this request. Keep forwarding when any edge or producer cannot be established.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn needs_forwarding(
    judge: &str,
    field: &str,
    output: &Value,
    prior: &[Value],
    bindings: &Value,
) -> bool {
    let sources: std::collections::BTreeSet<_> = prior
        .iter()
        .filter(|row| row["outputs"].get(field) == Some(output))
        .filter_map(|row| row["judge_id"].as_str())
        .collect();
    let Some(rows) = bindings.as_array() else {
        return true;
    };
    if sources.is_empty() || !rows.iter().any(|row| row["id"] == judge) {
        return true;
    }
    rows.iter().any(|row| {
        let Some(after) = row["after"].as_array() else {
            return true;
        };
        if row["id"].as_str().is_none() || after.iter().any(|id| !id.is_string()) {
            return true;
        }
        forward_output_edge(
            after.iter().any(|id| id == judge),
            after
                .iter()
                .filter_map(Value::as_str)
                .any(|id| sources.contains(id)),
        )
    })
}

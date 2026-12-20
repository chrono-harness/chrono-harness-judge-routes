#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A missing producer, missing Routes entry or malformed dependency row
/// cannot justify dropping the forwarded observations.
pub fn uncertain_sources(sources: usize, registered: bool) -> (forward: bool)
    ensures forward == (sources == 0 || !registered),
{
    sources == 0 || !registered
}

pub fn forward_row(valid_id: bool, valid_after: bool, depends: bool, direct: bool) -> (forward: bool)
    ensures forward == (!valid_id || !valid_after || (depends && !direct)),
{
    !valid_id || !valid_after || forward_output_edge(depends, direct)
}

pub enum SummaryReply { Decode, Status, Diagnostic }

pub fn summary_reply(exit: i32, stderr: &[u8]) -> (reply: SummaryReply)
    ensures match reply {
        SummaryReply::Decode => exit == 0,
        SummaryReply::Status => exit != 0 && (stderr.len() == 0 || (stderr.len() == 1 && stderr@[0] == 10)),
        SummaryReply::Diagnostic => exit != 0 && stderr.len() > 0 && (stderr.len() != 1 || stderr@[0] != 10),
    },
{
    if exit == 0 { SummaryReply::Decode }
    else if use_exit_status(stderr) { SummaryReply::Status }
    else { SummaryReply::Diagnostic }
}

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
// verus-boundary 7ae24e350c6671e36ae0b7a5c548c1ee566d5fe0ef59ffedc0f3bd04dd8c4650 Invoke FILEMAP and decode JSON or UTF-8 diagnostics selected by summary_reply.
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
    match summary_reply(exit_code, &stderr) {
        SummaryReply::Decode => {
            serde_json::from_slice(&stdout).map_err(|error| format!("E_IMPACT: {error}"))
        }
        SummaryReply::Status => Err(format!(
            "E_IMPACT: FILEMAP impact-summary exited with {exit_code}"
        )),
        SummaryReply::Diagnostic => {
            let diagnostic =
                std::str::from_utf8(&stderr).map_err(|error| format!("E_IMPACT: {error}"))?;
            let diagnostic = diagnostic.strip_suffix('\n').unwrap_or(diagnostic);
            Err(format!("E_IMPACT: {diagnostic}"))
        }
    }
}

/// The registration view contains the fixed candidate registry used to schedule
/// this request. Keep forwarding when any edge or producer cannot be established.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1f25c3e80674c1baa201316e32d0adb2d7dc899ada8d57e9992d3ff1fa4365be Read JSON registry edges and producer equality for uncertain_sources and forward_row.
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
    if uncertain_sources(sources.len(), rows.iter().any(|row| row["id"] == judge)) {
        return true;
    }
    rows.iter().any(|row| {
        let Some(after) = row["after"].as_array() else {
            return true;
        };
        forward_row(
            row["id"].is_string(),
            after.iter().all(Value::is_string),
            after.iter().any(|id| id == judge),
            after
                .iter()
                .filter_map(Value::as_str)
                .any(|id| sources.contains(id)),
        )
    })
}

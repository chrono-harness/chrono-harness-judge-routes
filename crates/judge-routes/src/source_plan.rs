//! Project route declarations onto the verifier's fixed-endpoint coverage query.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Reply<T> {
    pub previous: Option<String>,
    pub candidate: String,
    pub git_facts: T,
    pub error: Option<String>,
}

pub open spec fn lower_hex(b: u8) -> bool {
    48 <= b <= 57 || 97 <= b <= 102
}

pub fn valid_object_id(bytes: &[u8], allow_sha1: bool) -> (ok: bool)
    ensures ok == ((bytes@.len() == 64 || (allow_sha1 && bytes@.len() == 40))
        && forall|i: int| 0 <= i < bytes.len() ==> lower_hex(bytes@[i])),
{
    if bytes.len() != 64 && (!allow_sha1 || bytes.len() != 40) { return false; }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() == 64 || (allow_sha1 && bytes.len() == 40),
            forall|j: int| 0 <= j < i ==> lower_hex(bytes@[j]),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(b'0' <= b && b <= b'9' || b'a' <= b && b <= b'f') {
            assert(!lower_hex(bytes@[i as int]));
            return false;
        }
        i += 1;
    }
    true
}

pub fn adoption_inputs(previous: bool, git_object: bool) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (!previous && git_object),
        result matches Err(e) ==> e@ == "E_GIT_FACTS: adoption requires observed Git and no prior registry"@,
{
    if previous || !git_object {
        Err("E_GIT_FACTS: adoption requires observed Git and no prior registry")
    } else { Ok(()) }
}

pub open spec fn same_previous(expected: Option<&str>, reported: Option<String>) -> bool {
    match (expected, reported) {
        (None, None) => true,
        (Some(a), Some(b)) => a@ == b@,
        _ => false,
    }
}

/// Admit the complete runner reply only when both requested endpoints match.
pub fn bind_coverage_reply<T>(previous: Option<&str>, candidate: &str, reply: Reply<T>)
    -> (result: Result<Reply<T>, &'static str>)
    ensures
        result.is_ok() == (candidate@ == reply.candidate@ && same_previous(previous, reply.previous)),
        result matches Ok(value) ==> value == reply,
        result matches Err(reason) ==> reason@ == "E_GIT_FACTS: source coverage endpoint identity mismatch"@,
{
    let matches_previous = match (previous, &reply.previous) {
        (None, None) => true,
        (Some(expected), Some(reported)) => str::eq(expected, reported.as_str()),
        _ => false,
    };
    if matches_previous && str::eq(candidate, reply.candidate.as_str()) {
        Ok(reply)
    } else {
        Err("E_GIT_FACTS: source coverage endpoint identity mismatch")
    }
}

/// Keep any available process observations even when coverage itself failed.
pub fn finish_coverage<T, F: FnOnce(T) -> Result<(), String>>(
    reply: Reply<T>, observed: bool, append: F,
) -> (out: Result<(), String>)
    requires observed ==> append.requires((reply.git_facts,)),
    ensures ({
        let coverage = match reply.error {
            Some(error) => Err::<(), String>(error),
            None => Ok::<(), String>(()),
        };
        if observed {
            exists|merged: Result<(), String>| #[trigger] append.ensures((reply.git_facts,), merged)
                && out == (if merged.is_err() { merged } else { coverage })
        } else { out == coverage }
    }),
{
    if observed { append(reply.git_facts)?; }
    match reply.error {
        Some(error) => Err(error),
        None => Ok(()),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{Method, Operation};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, io::Read, path::Path};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Endpoint {
    pub commit: String,
    pub filemap: Value,
    pub projects: Value,
    pub artifacts: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GitBinding {
    config: String,
    git_facts: Value,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Adoption {
    base: String,
    profile: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    adoption: Option<Adoption>,
    previous: Option<Endpoint>,
    candidate: Endpoint,
    affected: Vec<String>,
    methods: BTreeMap<String, Vec<Method>>,
    operations: Vec<Operation>,
    git: Option<GitBinding>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d88413e43e9070f97cb0406169cb6ed92ef2ce53154987986967d62bfc1cc431 Encode endpoint and invocation observations and decode the runner reply for bind_coverage_reply.
pub(super) fn coverage(
    runner: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
    adoption: Option<Adoption>,
    previous: Option<&Endpoint>,
    candidate: &Endpoint,
    affected: &[String],
    methods: &BTreeMap<String, Vec<Method>>,
    operations: &[Operation],
    git: Value,
) -> Result<Reply<Value>, String> {
    let scopes: Vec<_> = methods
        .values()
        .flatten()
        .map(|m| {
            json!({
                "operation":m.operation,"owner":m.owner,"tool":m.tool
            })
        })
        .collect();
    let invocations: Vec<_> = operations.iter().map(|op| json!({
        "operation":op.method.operation,"argv":op.method.argv,"output_contract":op.method.output_contract,
        "output_limit_bytes":op.output_limit_bytes
    })).collect();
    let mut input = json!({"previous":previous, "candidate":candidate, "affected":affected,
        "scopes":scopes, "invocations":invocations, "git":git});
    if let Some(adoption) = adoption {
        input["adoption"] = json!(adoption);
    }
    let bytes = runner("source-coverage-v1", &input)?;
    let reply: Reply<Value> = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    bind_coverage_reply(
        previous.map(|endpoint| endpoint.commit.as_str()),
        &candidate.commit,
        reply,
    )
    .map_err(str::to_owned)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 27f8e2598e1b999ac877bdb121e00d2b282b77ade26b7b5dc720eb90fac7ac73 Connect the source request reader to the installed runner transport.
pub fn query(root: &Path, input: impl Read) -> Result<Value, String> {
    query_with(input, |op, value| {
        crate::registration::runner(root, op, value)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 40f8730bd664edff94cc2f6b5566321fc55d53bf29bc966ad5837e397b89096a Read observed Git objects and path bytes for adoption_inputs, valid_relative_path and valid_object_id.
pub fn query_with(
    input: impl Read,
    runner: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    if let Some(adoption) = &q.adoption {
        adoption_inputs(
            q.previous.is_some(),
            q.git.as_ref().is_some_and(|g| g.git_facts.is_object()),
        )?;
        crate::declarations::relative_path(&adoption.profile)?;
        if !valid_object_id(adoption.base.as_bytes(), true) {
            return Err("E_GIT_FACTS: invalid adoption base".into());
        }
    }
    let git = match q.git {
        None => json!({"mode":"legacy"}),
        Some(binding) => json!({"mode":"observed","config":binding.config,
            "observations":{"environment":binding.git_facts["environment"],"git_facts":binding.git_facts}}),
    };
    let checked = coverage(
        runner,
        q.adoption,
        q.previous.as_ref(),
        &q.candidate,
        &q.affected,
        &q.methods,
        &q.operations,
        git,
    )?;
    serde_json::to_value(checked).map_err(|e| e.to_string())
}

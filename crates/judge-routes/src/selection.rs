//! Route selection consumes the registration decision for the same pair of endpoints.
#[cfg(verus_keep_ghost)]
use super::{apply_retirement, predecessors_ready, protocol::request_matches};
#[cfg(not(verus_keep_ghost))]
use crate::{
    protocol::request_matches,
    verified_admission::{apply_retirement, predecessors_ready},
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use vstd::view::DeepView;

verus! {
pub enum Removal<'a> { Missing(&'a String), Failed(String) }

#[verifier::prophetic]
pub open spec fn covered<F: Fn(&String) -> Result<Option<String>, String>>(
    resolve: F, selected: Set<Seq<char>>, retired: Seq<String>, n: int, deferred: bool,
) -> bool {
    forall|i: int| 0 <= i < n ==> (
        (deferred && resolve.ensures((&(#[trigger] retired[i]),), Ok(None)))
        || exists|replacement: String| resolve.ensures((&retired[i],), Ok(Some(replacement)))
            && selected.contains(replacement@))
}

/// Process the original retirement sequence in order. Preserve every selected
/// requirement and stop at the first unresolved replacement or lookup error.
pub fn merge<'a, F>(mut selected: BTreeSet<String>, retired: &'a [String], deferred: bool, resolve: F)
    -> (out: Result<BTreeSet<String>, Removal<'a>>)
where F: Fn(&String) -> Result<Option<String>, String>,
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
        vstd::std_specs::btree::btree_set_inv(&selected),
        forall|test: &String| resolve.requires((test,)),
    ensures match out {
        Ok(names) => selected.deep_view().subset_of(names.deep_view())
            && covered(resolve, names.deep_view(), retired@, retired.len() as int, deferred),
        Err(Removal::Missing(test)) => !deferred && retired@.contains(*test)
            && resolve.ensures((test,), Ok(None)),
        Err(Removal::Failed(error)) => exists|i: int| 0 <= i < retired.len()
            && resolve.ensures((&retired@[i],), Err(error)),
    },
{
    let ghost initial = selected.deep_view();
    let mut i = 0usize;
    while i < retired.len()
        invariant i <= retired.len(), initial.subset_of(selected.deep_view()),
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            vstd::std_specs::btree::btree_set_inv(&selected),
            forall|test: &String| resolve.requires((test,)),
            covered(resolve, selected.deep_view(), retired@, i as int, deferred),
        decreases retired.len() - i,
    {
        let test = &retired[i];
        let decision = resolve(test);
        let ghost before = selected.deep_view();
        let ghost reply = decision;
        match apply_retirement(&mut selected, decision, deferred) {
            Err(error) => {
                assert(resolve.ensures((&retired@[i as int],), Err(error)));
                return Err(Removal::Failed(error));
            },
            Ok(false) => {
                assert(retired@.contains(*test));
                return Err(Removal::Missing(test));
            },
            Ok(true) => {},
        }
        assert(before.subset_of(selected.deep_view()));
        proof {
            if let Ok(Some(name)) = reply {
                assert(resolve.ensures((test,), Ok(Some(name))));
                assert(selected.deep_view().contains(name@));
            }
        }
        i += 1;
    }
    Ok(selected)
}

/// A registration decision belongs to the same query only when its nullable
/// request identity and its complete set of retired tests match.
pub fn retirement_reply_matches<K: Ord + DeepView>(
    expected: Option<&String>, returned: Option<&String>, requested: &BTreeSet<K>, decided: &BTreeSet<K>,
) -> (accepted: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        vstd::std_specs::btree::btree_set_inv(requested), vstd::std_specs::btree::btree_set_inv(decided),
    ensures accepted == (requested.deep_view() == decided.deep_view() && match (expected, returned) {
        (None, None) => true,
        (Some(a), Some(b)) => a@ == b@,
        _ => false,
    }),
{
    if !request_matches(expected, returned) || !predecessors_ready(requested, decided) || !predecessors_ready(decided, requested) {
        return false;
    }
    assert(requested.deep_view() =~= decided.deep_view());
    true
}

}

#[cfg(not(verus_keep_ghost))]
use crate::protocol::Request;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::{Read, Write},
    path::Path,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Documents {
    config: String,
    base: BTreeMap<String, Value>,
    candidate: BTreeMap<String, Value>,
    tests: Vec<String>,
    retired_tests: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Collection {
    request: Request,
    migration: Option<Value>,
    tests: Vec<String>,
    retired_tests: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Decisions {
    request_id: Value,
    downstream: bool,
    retirements: BTreeMap<String, Result<Option<String>, String>>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7ba0c574576f514bae661b825300f996ccf15be9862e63552c0e549487e21dd1 Decode Registration JSON and project the bound decisions into retirement_reply_matches and merge.
pub(crate) fn choose(
    judge: &str,
    endpoints: Value,
    expected: Option<&String>,
    tests: Vec<String>,
    retired: Vec<String>,
    run: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<BTreeSet<String>, String> {
    let query = json!({"judge":judge,"endpoints":endpoints,"retired_tests":retired});
    let reply: Decisions =
        serde_json::from_slice(&run("test-retirements-v1", &query)?).map_err(|e| e.to_string())?;
    let mismatch = "E_RETIREMENT: registration reply differs from requested tests or collection";
    let returned = match &reply.request_id {
        Value::Null => None,
        Value::String(id) => Some(id),
        _ => return Err(mismatch.into()),
    };
    if !retirement_reply_matches(
        expected,
        returned,
        &retired.iter().collect(),
        &reply.retirements.keys().collect(),
    ) {
        return Err(mismatch.into());
    }
    merge(
        tests.into_iter().collect(),
        &retired,
        reply.downstream,
        |test| reply.retirements[test].clone(),
    )
    .map_err(|problem| match problem {
        Removal::Missing(test) => format!("E_REQUIRED_TEST_REMOVED: {test}"),
        Removal::Failed(error) => error,
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary be15e502e6bc5eb20b5649646b44b4527c7f9248bfdd27ccc48cbb9cfdf5b58e Serialize and flush the validated selection to the supplied writer.
fn write_selection(
    endpoints: Value,
    expected: Option<&String>,
    tests: Vec<String>,
    retired: Vec<String>,
    mut output: impl Write,
    run: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let selected = choose("routes", endpoints, expected, tests, retired, run)?;
    serde_json::to_writer(&mut output, &selected).map_err(|e| e.to_string())?;
    output.flush().map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a2a9df98b20a6f6e886ba06d2dea2f2ffd2438624c6dfb9e56b4de94732c55c3 Deserialize the document request and encode both registries for Registration.
pub fn select_from_registries_with(
    input: impl Read,
    output: impl Write,
    run: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let q: Documents = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    write_selection(
        json!({"mode":"documents","config":q.config,"base":q.base,"candidate":q.candidate}),
        None,
        q.tests,
        q.retired_tests,
        output,
        run,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d3627694c6afcd848b803382de05d031cdc8a901cb3ab6da5c80681e68cf5f68 Decode collection input and supply native path equality to collection_request.
pub fn select_collected_with(
    root: &Path,
    input: impl Read,
    output: impl Write,
    run: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let q: Collection = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    if !crate::protocol::collection_request(&q.request.scope, q.request.candidate.root == root) {
        return Err("route collection requires this checkout and a collection scope".into());
    }
    write_selection(
        json!({"mode":"collection","request":q.request,"migration":q.migration}),
        Some(&q.request.request_id),
        q.tests,
        q.retired_tests,
        output,
        run,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eb052f40ac763a6ae0c611736be8faae6c271e133a9db486d300de68cd667d80 Read the process working directory for the installed Registration query.
pub fn select_from_registries(input: impl Read, output: impl Write) -> Result<(), String> {
    let root = std::env::current_dir().map_err(|e| e.to_string())?;
    select_from_registries_with(input, output, |operation, query| {
        crate::registration::query(&root, operation, query)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a1aecdff9b657a992cfd7e9d29c237e9df6c157f22a4cbf64b7cf9694dff00a Bind the installed Registration process to the collection reader and writer.
pub fn select_collected(root: &Path, input: impl Read, output: impl Write) -> Result<(), String> {
    select_collected_with(root, input, output, |operation, query| {
        crate::registration::query(root, operation, query)
    })
}

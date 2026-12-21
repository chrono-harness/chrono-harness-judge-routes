//! Decisions used by the route planner and the reader of retained process receipts.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::{
    btree::{btree_map_inv, btree_set_inv},
    iter::IteratorSpec,
};
#[cfg(not(verus_keep_ghost))]
use vstd::{prelude::Ghost, set::Set, view::DeepView};

#[cfg(verus_keep_ghost)]
#[path = "lib.rs"]
pub mod library;

#[cfg(verus_keep_ghost)]
#[path = "units.rs"]
mod units;
#[cfg(not(verus_keep_ghost))]
pub use crate::units::{PlanAssignment, assign_plan, shared_operation_matches, valid_shared_row};
#[cfg(verus_keep_ghost)]
pub use units::{PlanAssignment, assign_plan, shared_operation_matches, valid_shared_row};

#[cfg(verus_keep_ghost)]
#[path = "main.rs"]
pub mod cli;

#[cfg(verus_keep_ghost)]
#[path = "plan_query.rs"]
pub mod plan_query;

#[cfg(verus_keep_ghost)]
#[path = "source_plan.rs"]
pub mod source_plan;

#[cfg(verus_keep_ghost)]
#[path = "protocol.rs"]
pub mod protocol;
#[cfg(verus_keep_ghost)]
#[path = "registration.rs"]
pub mod registration;
#[cfg(verus_keep_ghost)]
#[path = "selection.rs"]
pub mod selection;
#[cfg(not(verus_keep_ghost))]
pub use crate::registration::view_identity_matches;
#[cfg(not(verus_keep_ghost))]
pub use crate::selection::retirement_reply_matches;
#[cfg(verus_keep_ghost)]
pub use registration::view_identity_matches;
#[cfg(verus_keep_ghost)]
pub use selection::retirement_reply_matches;

verus! {

/// Business outcome of a joined runner subprocess and its completed request writer.
pub enum RunnerError {
    ExitStatus,
    Diagnostic(Vec<u8>),
    Request(String),
}

pub fn runner_response(success: bool, stdout: Vec<u8>, stderr: Vec<u8>, sent: Result<(), String>)
    -> (reply: Result<Vec<u8>, RunnerError>)
    ensures match reply {
        Ok(data) => success && sent is Ok && data@ == stdout@,
        Err(RunnerError::ExitStatus) => !success && stderr@.len() == 0,
        Err(RunnerError::Diagnostic(data)) => !success && stderr@.len() > 0 && data@ == stderr@,
        Err(RunnerError::Request(message)) => success && sent == Err::<(), String>(message),
    },
{
    if success {
        match sent {
            Ok(()) => Ok(stdout),
            Err(message) => Err(RunnerError::Request(message)),
        }
    } else if stderr.is_empty() {
        Err(RunnerError::ExitStatus)
    } else {
        Err(RunnerError::Diagnostic(stderr))
    }
}

pub fn valid_resource(name: &[u8]) -> (valid: bool)
    ensures valid == (name.len() > 0 && !name@.contains(0u8)),
{
    let mut i = 0usize;
    while i < name.len()
        invariant i <= name.len(), forall|j: int| 0 <= j < i ==> name@[j] != 0u8,
        decreases name.len() - i,
    {
        if name[i] == 0 {
            assert(name@.contains(0u8));
            return false;
        }
        i += 1;
    }
    i > 0
}

pub fn claim_resources<K: Ord + DeepView>(operation: &str, requested: &BTreeSet<K>, resources: &BTreeSet<K>)
    -> (ok: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(requested), btree_set_inv(resources),
    ensures ok == (operation@.len() > 0 && requested.deep_view().subset_of(resources.deep_view())),
{
    !operation.is_empty() && predecessors_ready(requested, resources)
}

pub fn same_operations<K: Ord + DeepView>(actual: &BTreeSet<K>, declared: &BTreeSet<K>)
    -> (ok: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(actual), btree_set_inv(declared),
    ensures ok == (actual.deep_view() == declared.deep_view()),
{
    if !predecessors_ready(actual, declared) || !predecessors_ready(declared, actual) {
        return false;
    }
    assert(actual.deep_view() =~= declared.deep_view());
    true
}

pub(crate) fn stage_coverage<K: Ord + DeepView>(
    actual: &BTreeSet<K>, selected: &BTreeSet<K>, staged: &BTreeSet<K>,
) -> (result: Result<(), &'static str>)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(actual), btree_set_inv(selected), btree_set_inv(staged),
    ensures result.is_ok() == (actual.deep_view() == selected.deep_view()
        && actual.deep_view() == staged.deep_view()),
        result matches Err(e) ==> e@ == "E_PLAN_BINDING: selected operations, plan and stages differ"@,
{
    if same_operations(actual, selected) && same_operations(actual, staged) {
        Ok(())
    } else {
        Err("E_PLAN_BINDING: selected operations, plan and stages differ")
    }
}

/// Admit each claimed priority ID at the rank given by its registration order.
pub fn record_priority<K: Ord + DeepView>(ranks: &mut BTreeMap<K, usize>, id: K, name: &[u8], claimed: bool, rank: usize)
    -> (fresh: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_map_inv(old(ranks)),
    ensures btree_map_inv(final(ranks)),
        fresh == (claimed && name.len() > 0 && !name@.contains(0u8) && !old(ranks).deep_view().contains_key(id.deep_view())),
        final(ranks).deep_view() == (if claimed && name.len() > 0 && !name@.contains(0u8) {
            old(ranks).deep_view().insert(id.deep_view(), rank)
        } else { old(ranks).deep_view() }),
{
    if !claimed || !valid_resource(name) { return false; }
    ranks.insert(id, rank).is_none()
}

/// Stable sorting keeps equal keys (the unranked suffix) in plan order.
pub fn priority_key<K: Ord + DeepView>(ranks: &BTreeMap<K, usize>, id: &K) -> (key: usize)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_map_inv(ranks),
    ensures key == (if ranks.deep_view().contains_key(id.deep_view()) { ranks.deep_view()[id.deep_view()] } else { usize::MAX }),
{
    match ranks.get(id) { Some(rank) => *rank, None => usize::MAX }
}

pub fn insert_once<K: Ord + DeepView>(seen: &mut BTreeSet<K>, id: K) -> (fresh: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(old(seen)),
    ensures btree_set_inv(final(seen)), final(seen).deep_view() == old(seen).deep_view().insert(id.deep_view()),
        fresh == !old(seen).deep_view().contains(id.deep_view()),
{
    seen.insert(id)
}

/// Check each original set member against a collection's lookup operation.
pub(crate) fn members_in<K: Ord + DeepView, F: Fn(&K) -> bool>(
    members: &BTreeSet<K>, Ghost(domain): Ghost<Set<K::V>>, contains: F,
) -> (all: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), btree_set_inv(members),
        forall|k: &K| contains.requires((k,)),
        forall|k: &K, answer: bool| #[trigger] contains.ensures((k,), answer)
            ==> answer == domain.contains(k.deep_view()),
    ensures all == members.deep_view().subset_of(domain),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let mut items = members.iter();
    let ghost original = items.remaining();
    let ghost mut index: int = 0;
    loop
        invariant
            items.remaining() == original.skip(index), 0 <= index <= original.len(),
            original.unref().to_set() == members@,
            forall|j: int| 0 <= j < index ==> domain.contains((#[trigger] original[j]).deep_view()),
            forall|k: &K| contains.requires((k,)),
            forall|k: &K, answer: bool| #[trigger] contains.ensures((k,), answer)
                ==> answer == domain.contains(k.deep_view()),
        decreases original.len() - index,
    {
        match items.next() {
            Some(item) => {
                assert(*item == original.unref()[index]);
                assert(members@.contains(*item));
                if !contains(item) {
                    assert(members.deep_view().contains(item.deep_view()));
                    return false;
                }
                assert(items.remaining() =~= original.skip(index + 1));
                proof { index = index + 1; }
            },
            None => {
                assert forall|id: K::V| #[trigger] members.deep_view().contains(id)
                    implies domain.contains(id) by {
                    let key = choose|k: K| #[trigger] members@.contains(k) && k.deep_view() == id;
                    let j = choose|j: int| 0 <= j < original.len() && original.unref()[j] == key;
                    assert(*original[j] == key);
                }
                return true;
            },
        }
    }
}

pub fn predecessors_ready<K: Ord + DeepView>(required: &BTreeSet<K>, finished: &BTreeSet<K>) -> (ready: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(required), btree_set_inv(finished),
    ensures ready == required.deep_view().subset_of(finished.deep_view()),
{
    members_in(required, Ghost(finished.deep_view()), |key: &K| -> (yes: bool)
        ensures yes == finished.deep_view().contains(key.deep_view())
    { finished.contains(key) })
}


/// Only add the next operation when every predecessor is earlier. The caller
/// supplies the independently verified bound from the bounds proof root.
pub fn graph_step<K: Ord + DeepView>(seen: &mut BTreeSet<K>, predecessors: &BTreeSet<K>, id: K, bounds: bool)
    -> (result: Result<(), &'static str>)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(old(seen)), btree_set_inv(predecessors),
    ensures btree_set_inv(final(seen)),
        result.is_ok() == (bounds && predecessors.deep_view().subset_of(old(seen).deep_view())
            && !old(seen).deep_view().contains(id.deep_view())),
        final(seen).deep_view() == if result.is_ok() { old(seen).deep_view().insert(id.deep_view()) }
            else { old(seen).deep_view() },
        result matches Err(e) ==> e@ == "E_EXECUTION_PLAN: duplicate, unordered prerequisite or invalid bound"@,
{
    if bounds && predecessors_ready(predecessors, seen) && insert_once(seen, id) {
        Ok(())
    } else {
        assert(seen.deep_view() =~= old(seen).deep_view());
        Err("E_EXECUTION_PLAN: duplicate, unordered prerequisite or invalid bound")
    }
}

pub fn admit_methods<V>(methods: &BTreeMap<String, V>) -> (result: Result<(), &'static str>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
        btree_map_inv(methods),
    ensures result.is_ok() == !methods@.dom().map(|k: String| k@).contains("validate.delta"@),
        result matches Err(e) ==> e@ == "E_ROUTE_AMBIGUOUS: validate.delta"@,
{
    broadcast use vstd::set::Set::lemma_map_contains;
    proof { reveal(vstd::laws_cmp::obeys_cmp_ord); }
    let reserved = "validate.delta".to_string();
    if methods.contains_key(&reserved) {
        let ghost stored = choose|k: String| #[trigger] methods@.contains_key(k)
            && vstd::std_specs::cmp::OrdSpec::cmp_spec(&reserved, &k) is Equal;
        assert(stored@ == reserved@);
        Err("E_ROUTE_AMBIGUOUS: validate.delta")
    } else {
        assert forall|k: String| #[trigger] methods@.contains_key(k) implies k@ != reserved@ by {
            if k@ == reserved@ {
                assert(vstd::std_specs::cmp::OrdSpec::cmp_spec(&reserved, &k) is Equal);
            }
        }
        Ok(())
    }
}

/// A node carries its original operation data and the union of its declared predecessors.
pub type OperationGraph<V> = BTreeMap<String, (V, BTreeSet<String>)>;

/// Resolve a declaration without substituting for a missing route.
pub fn required_declaration<'a, T, E: Copy>(declaration: Option<&'a T>, error: E)
    -> (result: Result<&'a T, E>)
    ensures result == match declaration { Some(value) => Ok(value), None => Err(error) },
{
    match declaration { Some(value) => Ok(value), None => Err(error) }
}

/// Only one execute binding may enter the selected-action map.
pub fn unique_action<T>(actions: &[T]) -> (action: Option<&T>)
    ensures action == if actions@.len() == 1 { Some(&actions[0]) } else { None },
{
    if actions.len() == 1 { Some(&actions[0]) } else { None }
}

/// Match the original execute binding to a member of the declared sequence.
pub fn contains_action(operations: &[String], action: &String) -> (present: bool)
    ensures present == (exists|i: int| 0 <= i < operations@.len()
        && (#[trigger] operations@[i])@ == action@),
{
    let mut i = 0;
    while i < operations.len()
        invariant
            i <= operations@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] operations@[j])@ != action@,
        decreases operations@.len() - i,
    {
        if <String as PartialEq>::eq(&operations[i], action) {
            assert(operations@[i as int]@ == action@);
            return true;
        }
        i += 1;
    }
    false
}

pub enum MethodIssue {
    Missing,
    Ambiguous,
}

/// Missing methods precede the reserved name and cardinality checks.
pub fn admit_method<'a, T>(id: &str, definitions: Option<&'a Vec<T>>)
    -> (method: Result<&'a T, MethodIssue>)
    ensures match definitions {
        None => method is Err && method->Err_0 is Missing,
        Some(defs) => if defs@.len() == 1 && id@ != "validate.delta"@ {
            method matches Ok(value) && *value == defs@[0]
        } else {
            method is Err && method->Err_0 is Ambiguous
        },
    },
{
    match definitions {
        None => Err(MethodIssue::Missing),
        Some(defs) => {
            if defs.len() != 1 || str::eq(id, "validate.delta") {
                Err(MethodIssue::Ambiguous)
            } else {
                Ok(&defs[0])
            }
        },
    }
}

pub open spec fn operation_graph_wf<V>(graph: &OperationGraph<V>) -> bool {
    btree_map_inv(graph) && forall|id: String| #[trigger] graph@.contains_key(id)
        ==> btree_set_inv(&graph@[id].1)
}

pub open spec fn operation_key<V>(graph: Map<String, V>, id: String) -> String {
    if exists|k: String| #[trigger] graph.contains_key(k) && k@ == id@ {
        choose|k: String| #[trigger] graph.contains_key(k) && k@ == id@
    } else { id }
}

proof fn operation_name_equality()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
    ensures vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
{
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
}

pub proof fn stored_operation_key<V>(graph: &BTreeMap<String, V>, id: String)
    requires btree_map_inv(graph), vstd::laws_cmp::obeys_cmp::<String>(),
        graph@.contains_key(id),
    ensures operation_key(graph@, id) == id,
{
    operation_name_equality();
    assert(graph@.contains_key(operation_key(graph@, id)));
}

fn remove_operation_key<V>(graph: &mut BTreeMap<String, V>, id: &String) -> (out: Option<V>)
    requires btree_map_inv(old(graph)), vstd::laws_cmp::obeys_cmp::<String>(),
    ensures btree_map_inv(final(graph)),
        final(graph)@ == old(graph)@.remove(operation_key(old(graph)@, *id)),
        out == old(graph)@.get(operation_key(old(graph)@, *id)),
{
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    proof { operation_name_equality(); }
    let ghost before = *graph;
    let ghost key = operation_key(before@, *id);
    let out = graph.remove(id);
    let ghost observed = out;
    proof {
        if let Some(value) = observed {
            let removed = choose|k: String| #[trigger] before@.contains_key(k)
                && vstd::std_specs::cmp::OrdSpec::cmp_spec(id, &k) is Equal && before@[k] == value
                && graph@ == before@.remove(k);
            assert(key == removed);
        } else {
            assert(!before@.contains_key(key));
            assert(before@.remove(key) =~= before@);
        }
    }
    out
}

/// A later declaration contributes one predecessor and cannot replace the retained method.
pub fn merge_operation<T>(
    graph: &mut OperationGraph<(T, u64, usize)>,
    id: String,
    declaration: (T, u64, usize),
    previous: Option<String>,
) -> (admitted: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), operation_graph_wf(old(graph)),
    ensures operation_graph_wf(final(graph)), ({
        let before = old(graph)@;
        let after = final(graph)@;
        let key = operation_key(before, id);
        let existed = before.contains_key(key);
        &&& admitted == (!existed || (before[key].0.1 == declaration.1
            && before[key].0.2 == declaration.2))
        &&& before.contains_key(id) ==> key == id
        &&& after.contains_key(id)
        &&& after[id].0 == if existed { before[key].0 } else { declaration }
        &&& after == before.remove(key).insert(id, after[id])
        &&& !admitted ==> after[id] == before[key]
        &&& admitted ==> after[id].1@ == {
            let prior = if existed { before[key].1@ } else { Set::empty() };
            match previous {
                Some(p) if !operation_texts(prior).contains(p@) => prior.insert(p),
                _ => prior,
            }
        }
        &&& admitted ==> after[id].1.deep_view() =~= {
            let prior = if existed { before[key].1.deep_view() } else { Set::empty() };
            match previous { Some(p) => prior.insert(p@), None => prior }
        }
    }),
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_deep_eq;
    proof { operation_name_equality(); }
    let ghost before = *graph;
    let ghost key = operation_key(before@, id);
    proof { if before@.contains_key(id) { stored_operation_key(&before, id); } }
    let (method, mut predecessors) = match remove_operation_key(graph, &id) {
        Some(node) => {
            if node.0.1 != declaration.1 || node.0.2 != declaration.2 {
                graph.insert(id, node);
                return false;
            }
            node
        },
        None => (declaration, BTreeSet::new()),
    };
    if let Some(predecessor) = previous {
        predecessors.insert(predecessor);
    }
    graph.insert(id, (method, predecessors));
    true
}

fn first_ready<'a, V>(pending: &'a OperationGraph<V>, finished: &BTreeSet<String>)
    -> (ready: Option<&'a String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), operation_graph_wf(pending), btree_set_inv(finished),
    ensures match ready {
        Some(id) => {
            &&& pending@.contains_key(*id)
            &&& pending@[*id].1.deep_view().subset_of(finished.deep_view())
            &&& forall|other: String| #[trigger] pending@.contains_key(other)
                && pending@[other].1.deep_view().subset_of(finished.deep_view()) && other != *id ==>
                    vstd::std_specs::cmp::OrdSpec::cmp_spec(id, &other) is Less
        },
        None => forall|id: String| #[trigger] pending@.contains_key(id) ==>
            !pending@[id].1.deep_view().subset_of(finished.deep_view()),
    },
{
    broadcast use vstd::std_specs::btree::axiom_key_obeys_cmp_spec_meaning;
    broadcast use vstd::std_specs::btree::axiom_increasing_seq_meaning;
    let mut entries = pending.iter();
    proof { operation_name_equality(); }
    let ghost rows = entries.remaining();
    let ghost values = rows.unref();
    let ghost mut position = 0int;
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(),
            operation_graph_wf(pending), btree_set_inv(finished),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            entries.remaining() == rows.skip(position),
            values == rows.unref(), values.to_set() == pending@.kv_pairs(),
            vstd::std_specs::btree::increasing_seq(rows.map_values(|row: (&String, &(V, BTreeSet<String>))| *row.0)),
            0 <= position <= rows.len(),
            forall|i: int| 0 <= i < position ==> !(#[trigger] rows[i]).1.1.deep_view().subset_of(finished.deep_view()),
        decreases rows.len() - position + 1,
    {
        let ghost index = position;
        match entries.next() {
            Some((id, (_, required))) => {
                proof {
                    rows.lemma_seq_skip_skip(position);
                    assert(rows[index] == (id, &pending@[*id])) by {
                        assert(values[index] == (*id, *rows[index].1));
                        assert(values.to_set().contains(values[index]));
                    }
                    position = position + 1;
                    assert(entries.remaining() =~= rows.skip(position));
                }
                assert(values.to_set().contains(values[index]));
                assert(values[index].0 == *id && values[index].1.1 == *required);
                assert(pending@.contains_pair(*id, values[index].1));
                assert(btree_set_inv(required));
                if predecessors_ready(required, finished) {
                    assert forall|other: String| #[trigger] pending@.contains_key(other)
                        && pending@[other].1.deep_view().subset_of(finished.deep_view()) && other != *id implies
                            vstd::std_specs::cmp::OrdSpec::cmp_spec(id, &other) is Less by {
                        let item = (other, pending@[other]);
                        assert(values.to_set().contains(item));
                        let j = choose|j: int| 0 <= j < rows.len() && values[j] == item;
                        assert(j > index);
                        let keys = rows.map_values(|row: (&String, &(V, BTreeSet<String>))| *row.0);
                        assert(keys[index] == *id && keys[j] == other);
                    }
                    return Some(id);
                }
            },
            None => {
                assert forall|id: String| #[trigger] pending@.contains_key(id) implies
                    !pending@[id].1.deep_view().subset_of(finished.deep_view()) by {
                    let item = (id, pending@[id]);
                    assert(values.to_set().contains(item));
                    let j = choose|j: int| 0 <= j < rows.len() && values[j] == item;
                }
                return None;
            },
        }
    }
}

/// Schedule the smallest ready key each time. A blocked remainder cannot be scheduled.
pub fn order_operations<V>(graph: OperationGraph<V>)
    -> (result: Result<Vec<(String, (V, BTreeSet<String>))>, &'static str>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), operation_graph_wf(&graph),
    ensures
        result matches Ok(ordered) ==> operation_ids(ordered@).to_set() =~= graph@.dom(),
        result matches Ok(ordered) ==> valid_operation_prefix(graph@, ordered@),
        result matches Err(reason) ==> reason@ == "E_PLAN_CYCLE: inconsistent operation ordering"@,
        result is Err ==> has_blocked_operations(graph@),
{
    broadcast use vstd::std_specs::btree::axiom_key_obeys_cmp_spec_meaning;
    proof { operation_name_equality(); }
    let ghost graph_view = graph@;
    let mut pending = graph;
    let mut ordered = Vec::new();
    let mut finished = BTreeSet::new();
    broadcast use Set::lemma_map_contains;
    while pending.len() != 0
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(),
            graph_view == graph@, operation_graph_wf(&pending),
            btree_set_inv(&finished), operation_graph_wf(&graph),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            finished@ =~= operation_ids(ordered@).to_set(),
            finished@.subset_of(graph_view.dom()),
            valid_operation_prefix(graph_view, ordered@),
            pending@.dom() =~= graph_view.dom().difference(finished@),
            forall|id: String| #[trigger] pending@.contains_key(id) ==> pending@[id] == graph_view[id],
        decreases pending@.len(),
    {
        let id = match first_ready(&pending, &finished) {
            Some(id) => id.clone(),
            None => {
                let ghost blocked = pending@.dom();
                assert(blocked.subset_of(graph_view.dom()));
                assert(!blocked.is_empty());
                assert(graph_view.dom().difference(blocked) =~= finished@);
                assert forall|id: String| #[trigger] blocked.contains(id) implies
                    !graph_view[id].1.deep_view().subset_of(operation_texts(graph_view.dom().difference(blocked))) by {
                    assert(pending@.contains_key(id));
                }
                assert(blocked_operations(graph_view, blocked));
                reveal(has_blocked_operations);

                assert(has_blocked_operations(graph_view));
                assert(has_blocked_operations(graph@));
                let reason = "E_PLAN_CYCLE: inconsistent operation ordering";
                return Err(reason);
            },
        };
        let ghost before = pending@;
        proof { stored_operation_key(&pending, id); }
        let node = remove_operation_key(&mut pending, &id).unwrap();
        let ghost prefix = ordered@;
        let ghost placed = finished@;
        assert(!finished.deep_view().contains(id@)) by {
            if finished.deep_view().contains(id@) {
                let key = choose|k: String| #[trigger] placed.contains(k) && k@ == id@;
                assert(graph_view.contains_key(key) && graph_view.contains_key(id));
                assert(key == id);
            }
        }
        finished.insert(id.clone());
        ordered.push((id, node));
        assert(operation_ids(ordered@) =~= operation_ids(prefix).push(id));
        proof { operation_ids(prefix).lemma_push_to_set_commute(id); }
        assert(finished@ =~= operation_ids(ordered@).to_set());
        assert(pending@.dom() =~= before.dom().remove(id));
        assert(pending@.dom() =~= graph_view.dom().difference(finished@));
        assert(valid_operation_prefix(graph_view, ordered@)) by {
            assert forall|i: int| 0 <= i < ordered@.len() implies
                valid_operation_step(graph_view, ordered@, i) by {
                if i < prefix.len() {
                    assert(ordered@[i] == prefix[i]);
                    assert(operation_ids(ordered@).take(i) =~= operation_ids(prefix).take(i));
                    assert(valid_operation_step(graph_view, prefix, i));
                } else {
                    assert(operation_ids(ordered@).take(i) =~= operation_ids(prefix));
                    assert(operation_ids(prefix).to_set() =~= placed);
                    assert(ordered@[i] == (id, node));
                    assert(before.contains_key(id));
                    assert forall|other: String| #[trigger] graph_view.contains_key(other)
                        && !placed.contains(other) && graph_view[other].1.deep_view().subset_of(operation_texts(placed))
                        && other != id implies
                            vstd::std_specs::cmp::OrdSpec::cmp_spec(&id, &other) is Less by {
                        assert(before.contains_key(other));
                    }
                }
            }
        }
    }
    assert(pending@.dom().len() == 0);
    assert(pending@.dom() =~= Set::<String>::empty());
    assert forall|id: String| #[trigger] graph_view.dom().contains(id) implies finished@.contains(id) by {
        if !finished@.contains(id) {
            assert(graph_view.dom().difference(finished@).contains(id));
            assert(pending@.dom().contains(id));
        }
    }
    assert(operation_ids(ordered@).to_set() =~= graph_view.dom());
    Ok(ordered)
}

pub open spec fn operation_texts(names: Set<String>) -> Set<Seq<char>> {
    names.map(|id: String| id.deep_view())
}

#[verifier::opaque]
pub open spec fn has_blocked_operations<V>(graph: Map<String, (V, BTreeSet<String>)>) -> bool {
    exists|blocked: Set<String>| #[trigger] blocked_operations(graph, blocked)
}

pub open spec fn blocked_operations<V>(graph: Map<String, (V, BTreeSet<String>)>, blocked: Set<String>) -> bool {
    &&& blocked.subset_of(graph.dom())
    &&& !blocked.is_empty()
    &&& forall|id: String| #[trigger] blocked.contains(id) ==>
        !graph[id].1.deep_view().subset_of(operation_texts(graph.dom().difference(blocked)))
}

pub open spec fn operation_ids<V>(rows: Seq<(String, (V, BTreeSet<String>))>) -> Seq<String> {
    rows.map_values(|row: (String, (V, BTreeSet<String>))| row.0)
}

pub open spec fn valid_operation_step<V>(
    graph: Map<String, (V, BTreeSet<String>)>, rows: Seq<(String, (V, BTreeSet<String>))>, i: int,
) -> bool {
    let (id, node) = rows[i];
    let before = operation_ids(rows).take(i).to_set();
    &&& graph.contains_key(id) && graph[id] == node
    &&& !before.contains(id) && node.1.deep_view().subset_of(operation_texts(before))
    &&& forall|other: String| #[trigger] graph.contains_key(other)
        && !before.contains(other) && graph[other].1.deep_view().subset_of(operation_texts(before)) && other != id ==>
            vstd::std_specs::cmp::OrdSpec::cmp_spec(&id, &other) is Less
}

pub open spec fn valid_operation_prefix<V>(
    graph: Map<String, (V, BTreeSet<String>)>, rows: Seq<(String, (V, BTreeSet<String>))>,
) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> #[trigger] valid_operation_step(graph, rows, i)
}

pub fn apply_retirement<K: Ord + DeepView, E>(selected: &mut BTreeSet<K>, result: Result<Option<K>, E>, deferred: bool)
    -> (out: Result<bool, E>)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(), btree_set_inv(old(selected)),
    ensures btree_set_inv(final(selected)), match result {
        Err(e) => out == Err::<bool, E>(e) && final(selected).deep_view() == old(selected).deep_view(),
        Ok(Some(k)) => out == Ok::<bool, E>(true) && final(selected).deep_view() == old(selected).deep_view().insert(k.deep_view()),
        Ok(None) => out == Ok::<bool, E>(deferred) && final(selected).deep_view() == old(selected).deep_view(),
    },
{
    match result {
        Err(e) => Err(e),
        Ok(Some(replacement)) => { selected.insert(replacement); Ok(true) },
        Ok(None) => Ok(deferred),
    }
}

/// argv[0] must name the executable. No omitted, extra or reordered arguments.
pub fn invocation_matches(observed: &[String], executable: &str, argv: &[String]) -> (ok: bool)
    ensures ok == (observed.len() == argv.len() + 1 && observed@[0]@ == executable@
        && forall|i: int| 0 <= i < argv.len() ==> observed@[i + 1]@ == argv@[i]@),
{
    if observed.len() == 0 || observed.len() - 1 != argv.len()
        || !str::eq(observed[0].as_str(), executable) { return false; }
    let mut i = 0usize;
    while i < argv.len()
        invariant i <= argv.len(), observed.len() == argv.len() + 1, observed@[0]@ == executable@,
            forall|j: int| 0 <= j < i ==> observed@[j + 1]@ == argv@[j]@,
        decreases argv.len() - i,
    {
        if !String::eq(&observed[i + 1], &argv[i]) {
            assert(observed@[i as int + 1]@ != argv@[i as int]@);
            return false;
        }
        i += 1;
    }
    true
}

/// Preserve the first computation error. A mismatched earlier field must
/// never be rescued by later output or compiler evidence.
pub fn receipt_checks<E, S, I, O, D>(target: bool, seal: S, tool: bool, inputs: I, fits: bool, stdout: O, stderr: D)
    -> (result: Result<bool, E>)
where S: FnOnce() -> Result<bool, E>, I: FnOnce() -> Result<bool, E>, O: FnOnce() -> bool, D: FnOnce() -> bool,
    requires seal.requires(()), inputs.requires(()), stdout.requires(()), stderr.requires(()),
    ensures if !target { result == Ok::<bool, E>(false) } else {
        exists|s: Result<bool, E>| #[trigger] seal.ensures((), s) && match s {
            Err(_) | Ok(false) => result == s,
            Ok(true) => if !tool { result == Ok::<bool, E>(false) } else {
                exists|input: Result<bool, E>| #[trigger] inputs.ensures((), input) && match input {
                    Err(_) | Ok(false) => result == input,
                    Ok(true) => if !fits { result == Ok::<bool, E>(false) } else {
                        exists|out: bool| #[trigger] stdout.ensures((), out) && if !out {
                            result == Ok::<bool, E>(false)
                        } else {
                            exists|err: bool| #[trigger] stderr.ensures((), err)
                                && result == Ok::<bool, E>(err)
                        }
                    },
                }
            },
        }
    },
{
    if !target || !seal()? || !tool || !inputs()? || !fits { return Ok(false); }
    Ok(stdout() && stderr())
}

pub fn receipt_target_matches(plan: &String, expected_plan: &String, operation: &String, expected_operation: &String)
    -> (matches: bool)
    ensures matches == (plan@ == expected_plan@ && operation@ == expected_operation@),
{
    plan_identity_matches(plan, expected_plan) && String::eq(operation, expected_operation)
}

pub fn plan_identity_matches(plan: &String, expected: &String) -> (matches: bool)
    ensures matches == (plan@ == expected@),
{
    String::eq(plan, expected)
}

/// Standard-library path, argv and map comparisons describe the original invocation.
pub struct VersionInvocation {
    pub absolute_path: bool,
    pub same_basename: bool,
    pub same_executable: bool,
    pub same_argv: bool,
    pub same_directory: bool,
    pub same_environment: bool,
    pub same_stdout_bytes: bool,
}

pub fn retained_version_matches(
    invocation: VersionInvocation,
    program: &str,
    expected_program: &str,
    digest: &String,
    observed_digest: &String,
) -> (matches: bool)
    ensures matches == (
        program@ == expected_program@ && invocation.absolute_path && invocation.same_basename
        && invocation.same_executable && digest@ == observed_digest@ && invocation.same_argv
        && invocation.same_directory && invocation.same_environment
        && invocation.same_stdout_bytes
    ),
{
    if !str::eq(program, expected_program)
        || !invocation.absolute_path || !invocation.same_basename
        || !receipt_tool_matches(invocation.same_executable, digest, observed_digest)
        || !invocation.same_argv || !invocation.same_directory || !invocation.same_environment
    {
        return false;
    }
    invocation.same_stdout_bytes
}

/// An offline observation is sufficient only for collection. Live planning also verifies the file.
pub fn accept_tool_version<F>(matches: bool, live: bool, file_matches: F) -> (result: Result<(), &'static str>)
where
    F: FnOnce() -> bool,
    requires file_matches.requires(()),
    ensures
        !matches ==> result is Err,
        matches && !live ==> result is Ok,
        matches && live ==> exists|same: bool| #[trigger] file_matches.ensures((), same)
            && (result is Ok) == same,
        (result matches Err(e) ==> e@ == "E_TOOL_BINDING: path/version/digest/environment observation mismatch"@),
{
    if matches && (!live || file_matches()) {
        Ok(())
    } else {
        Err("E_TOOL_BINDING: path/version/digest/environment observation mismatch")
    }
}

pub fn retain_or_observe<T, E, F>(retained: Option<T>, observe: F) -> (result: Result<T, E>)
where
    F: FnOnce() -> Result<T, E>,
    requires observe.requires(()),
    ensures match retained {
        Some(tool) => result == Ok::<T, E>(tool),
        None => observe.ensures((), result),
    },
{
    match retained {
        Some(tool) => Ok(tool),
        None => observe(),
    }
}

/// A selected tool is acquired once, after expansion and dependency ordering.
pub(crate) fn resolve_tool<T, E, F: FnOnce() -> Result<T, E>>(
    tools: &mut BTreeMap<String, T>, id: &String, acquire: F,
) -> (out: Result<(), E>)
    requires btree_map_inv(old(tools)), vstd::laws_cmp::obeys_cmp::<String>(),
        acquire.requires(()),
    ensures btree_map_inv(final(tools)), ({
        let prior = old(tools)@;
        let seen = exists|k: String| #[trigger] prior.contains_key(k) && k@ == id@;
        if seen {
            out == Ok::<(), E>(()) && final(tools)@ == prior
        } else {
            exists|r: Result<T,E>| #[trigger] acquire.ensures((), r) && match r {
                Err(e) => out == Err::<(), E>(e) && final(tools)@ == prior,
                Ok(value) => out == Ok::<(), E>(()) && exists|key: String|
                    key@ == id@ && final(tools)@ == prior.insert(key, value),
            }
        }
    }),
{
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    proof { operation_name_equality(); }
    if tools.contains_key(id) { return Ok(()); }
    let value = acquire()?;
    let key = id.clone();
    tools.insert(key, value);
    Ok(())
}

/// Preserve the rejected probe with its original error for the failure report.
pub(crate) fn checked_probe<T, E>(tool: T, checked: Result<(), E>) -> (out: Result<T, (T, E)>)
    ensures match checked {
        Ok(()) => out == Ok::<T, (T, E)>(tool),
        Err(error) => out == Err::<T, (T, E)>((tool, error)),
    },
{
    match checked { Ok(()) => Ok(tool), Err(error) => Err((tool, error)) }
}

/// Only the observed launcher itself can establish an installed tool's origin.
pub fn launcher_matches(declared: bool, same_path: bool, present: bool, observed: &str, probe: &str)
    -> (accepted: bool)
    ensures accepted == (declared && same_path && present && observed@ == probe@),
{
    declared && same_path && present && str::eq(observed, probe)
}

/// A retained input or a workspace path cannot fall back to system command admission.
pub fn admit_tool_origin(retained: Option<bool>, candidate: Option<bool>, system: bool)
    -> (registered: bool)
    ensures
        retained.is_some() ==> registered == retained.unwrap(),
        retained.is_none() && candidate.is_some() ==> registered == candidate.unwrap(),
        retained.is_none() && candidate.is_none() ==> registered == system,
{
    match retained {
        Some(matches) => matches,
        None => match candidate {
            Some(listed) => listed,
            None => system,
        },
    }
}

/// Only compute the seal of the whole receipt when the declared method matches.
pub fn receipt_seal_matches<F>(method: &String, calculated: Result<String, String>, receipt: &String, seal: F)
    -> (result: Result<bool, String>)
where
    F: FnOnce() -> Result<String, String>,
    requires seal.requires(()),
    ensures match calculated {
        Err(error) => result == Err::<bool, String>(error),
        Ok(value) => if method@ != value@ { result == Ok::<bool, String>(false) } else {
            exists|d: Result<String, String>| #[trigger] seal.ensures((), d) && match d {
                Err(error) => result == Err::<bool, String>(error),
                Ok(digest) => result == Ok::<bool, String>(receipt@ == digest@),
            }
        },
    },
{
    let value = calculated?;
    if !String::eq(method, &value) { return Ok(false); }
    let digest = seal()?;
    Ok(String::eq(receipt, &digest))
}

/// The wire adapter uses Rust path equality for the working directory and executable.
pub fn receipt_tool_matches(same_paths: bool, observed: &String, expected: &String) -> (matches: bool)
    ensures matches == (same_paths && observed@ == expected@),
{
    same_paths && String::eq(observed, expected)
}

/// Map equality precedes its canonical digest; stdin is inspected last.
pub fn receipt_input_matches<H, I>(same_environment: bool, recorded: &String, hash: H, stdin: &String, empty: I)
    -> (result: Result<bool, String>)
where
    H: FnOnce() -> Result<String, String>, I: FnOnce() -> String,
    requires hash.requires(()), empty.requires(()),
    ensures if !same_environment { result == Ok::<bool, String>(false) } else {
        exists|d: Result<String, String>| #[trigger] hash.ensures((), d) && match d {
            Err(error) => result == Err::<bool, String>(error),
            Ok(value) => if recorded@ != value@ { result == Ok::<bool, String>(false) } else {
                exists|s: String| #[trigger] empty.ensures((), s) && result == Ok::<bool, String>(stdin@ == s@)
            }
        }
    },
{
    if !same_environment { return Ok(false); }
    let digest = hash()?;
    Ok(String::eq(recorded, &digest) && String::eq(stdin, &empty()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MissingSource { Receipt, Tool }

pub fn receipt_sources<'a, R, T>(receipt: Option<&'a R>, tool: Option<&'a T>)
    -> (out: Result<(&'a R, &'a T), MissingSource>)
    ensures match receipt {
        None => out == Err::<(&R, &T), _>(MissingSource::Receipt),
        Some(r) => match tool {
            None => out == Err::<(&R, &T), _>(MissingSource::Tool),
            Some(t) => out == Ok::<_, MissingSource>((r, t)),
        },
    },
{
    let r = required_declaration(receipt, MissingSource::Receipt)?;
    let t = required_declaration(tool, MissingSource::Tool)?;
    Ok((r, t))
}

/// Compiler evidence is checked only after the ordinary receipt has matched.
pub fn finish_receipt<E, M, C>(
    valid: Result<bool, E>, contract: bool, dependency: bool, artifact: bool,
    mismatch: M, compiler: C,
) -> (out: Result<(), E>)
    where M: FnOnce() -> E, C: FnOnce() -> Result<(), E>,
    requires valid matches Ok(false) ==> mismatch.requires(()),
        valid matches Ok(true) && (contract || dependency || artifact) ==> compiler.requires(()),
    ensures match valid {
        Err(e) => out == Err::<(), E>(e),
        Ok(false) => out.is_err() && mismatch.ensures((), out->Err_0),
        Ok(true) => if contract || dependency || artifact {
            compiler.ensures((), out)
        } else { out == Ok::<(), E>(()) },
    },
{
    if !valid? { return Err(mismatch()); }
    if compiler_check_required(contract, dependency, artifact) { compiler() } else { Ok(()) }
}

pub fn compiler_check_required(contract: bool, dependency: bool, artifact: bool) -> (required: bool)
    ensures required == (contract || dependency || artifact),
{
    contract || dependency || artifact
}

pub fn output_sizes_fit(stdout: usize, stderr: usize, limit: usize) -> (fit: bool)
    ensures fit == (stdout <= limit && stderr <= limit),
{
    stdout <= limit && stderr <= limit
}

pub fn stream_matches(digest: &String, calculated: &String, decoded_matches: bool) -> (matches: bool)
    ensures matches == (digest@ == calculated@ && decoded_matches),
{
    String::eq(digest, calculated) && decoded_matches
}

/// Check a completed version probe before accepting its recorded environment.
pub fn probe_matches<O, S, E>(
    exit_code: i32, failed: bool, stdout: O, stderr: S, environment: E,
) -> (result: Result<bool, String>)
where
    O: FnOnce() -> bool,
    S: FnOnce() -> bool,
    E: FnOnce() -> Result<bool, String>,
    requires stdout.requires(()), stderr.requires(()), environment.requires(()),
    ensures
        if exit_code != 0 || failed {
            result == Ok::<bool, String>(false)
        } else {
            exists|out: bool| #[trigger] stdout.ensures((), out) &&
                if !out {
                    result == Ok::<bool, String>(false)
                } else {
                    exists|err: bool| #[trigger] stderr.ensures((), err) &&
                        if !err { result == Ok::<bool, String>(false) }
                        else { environment.ensures((), result) }
                }
        },
{
    if exit_code != 0 || failed || !stdout() || !stderr() { return Ok(false); }
    environment()
}

pub fn admit_process(matches: bool) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == matches,
        result matches Err(e) ==> e@ == "E_PROCESS_EVIDENCE: unsuccessful or inconsistent retained process"@,
{
    if matches { Ok(()) }
    else { Err("E_PROCESS_EVIDENCE: unsuccessful or inconsistent retained process") }
}
}

/// Pure validation of successful retained observations, shared with full consumers.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a1bed6f42ad0d4d1d2110cab3bab1ff525170416147bde66a74d529f0f5b8190 Hash native process bytes and decode lossy UTF-8 for probe_matches and admit_process.
pub fn process_success(p: &crate::ProcessResult) -> Result<(), String> {
    let matches = probe_matches(
        p.exit_code,
        p.failure.is_some(),
        || {
            stream_matches(
                &p.stdout_sha256,
                &crate::sha256(&p.stdout_bytes),
                p.stdout == String::from_utf8_lossy(&p.stdout_bytes),
            )
        },
        || {
            stream_matches(
                &p.stderr_sha256,
                &crate::sha256(&p.stderr_bytes),
                p.stderr == String::from_utf8_lossy(&p.stderr_bytes),
            )
        },
        || Ok(p.environment_digest == crate::digest(&p.environment)?),
    )?;
    Ok(admit_process(matches)?)
}

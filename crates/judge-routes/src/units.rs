//! Global assignment and scoped selection for route plans.
#[cfg(verus_keep_ghost)]
use super::{insert_once, members_in, predecessors_ready};
#[cfg(not(verus_keep_ghost))]
use crate::verified_admission::{insert_once, members_in, predecessors_ready};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_set_inv};
#[cfg(not(verus_keep_ghost))]
use vstd::view::DeepView;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {

pub open spec fn id_byte(b: u8) -> bool {
    65 <= b <= 90 || 97 <= b <= 122 || 48 <= b <= 57 || b == 46 || b == 95 || b == 45
}

pub fn valid_unit_id(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==> id_byte(bytes@[i])),
{
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==> id_byte(bytes@[j]),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(b'A' <= b && b <= b'Z' || b'a' <= b && b <= b'z' || b'0' <= b && b <= b'9'
            || b == b'.' || b == b'_' || b == b'-') {
            assert(!id_byte(bytes@[i as int]));
            return false;
        }
        i += 1;
    }
    i > 0
}

pub fn unit_required(tests: &[String], selected: &BTreeSet<String>) -> (yes: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
        btree_set_inv(selected),
    ensures yes == (exists|i: int| 0 <= i < tests.len() &&
        selected.deep_view().contains((#[trigger] tests@[i])@)),
{
    let mut i = 0usize;
    while i < tests.len()
        invariant i <= tests.len(), btree_set_inv(selected),
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            forall|j: int| 0 <= j < i ==> !selected.deep_view().contains((#[trigger] tests@[j])@),
        decreases tests.len() - i,
    {
        if selected.contains(&tests[i]) {
            assert(selected.deep_view().contains(tests@[i as int]@));
            return true;
        }
        i += 1;
    }
    false
}

pub fn selected_tests(tests: &[String], selected: &BTreeSet<String>) -> (out: BTreeSet<String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
        btree_set_inv(selected),
    ensures btree_set_inv(&out),
        out.deep_view() == tests@.map_values(|s: String| s@).to_set().intersect(selected.deep_view()),
{
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut i = 0usize;
    let ghost ids = tests@.map_values(|s: String| s@);
    assert(out.deep_view() =~= ids.take(0).to_set().intersect(selected.deep_view()));
    while i < tests.len()
        invariant i <= tests.len(), btree_set_inv(selected), btree_set_inv(&out),
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            ids == tests@.map_values(|s: String| s@),
            out.deep_view() == ids.take(i as int).to_set().intersect(selected.deep_view()),
        decreases tests.len() - i,
    {
        let test = &tests[i];
        if selected.contains(test) { out.insert(test.clone()); }
        proof {
            ids.take(i as int).lemma_push_to_set_commute(test@);
            assert(ids.take(i as int + 1) =~= ids.take(i as int).push(test@));
            assert(out.deep_view() =~= ids.take(i as int + 1).to_set().intersect(selected.deep_view()));
        }
        i += 1;
    }
    assert(ids.take(i as int) =~= ids);
    out
}

pub enum PlanAssignment { Accepted, Unknown, Duplicate }

pub fn assign_plan<K: Ord + DeepView>(plans: &BTreeSet<K>, assigned: &mut BTreeSet<K>, plan: K)
    -> (result: PlanAssignment)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(plans), btree_set_inv(old(assigned)),
    ensures btree_set_inv(final(assigned)), match result {
        PlanAssignment::Unknown => !plans.deep_view().contains(plan.deep_view()) && final(assigned).deep_view() == old(assigned).deep_view(),
        PlanAssignment::Duplicate => plans.deep_view().contains(plan.deep_view()) && old(assigned).deep_view().contains(plan.deep_view())
            && final(assigned).deep_view() == old(assigned).deep_view(),
        PlanAssignment::Accepted => plans.deep_view().contains(plan.deep_view()) && !old(assigned).deep_view().contains(plan.deep_view())
            && final(assigned).deep_view() == old(assigned).deep_view().insert(plan.deep_view()),
    },
{
    if !plans.contains(&plan) {
        PlanAssignment::Unknown
    } else if insert_once(assigned, plan) {
        PlanAssignment::Accepted
    } else {
        assert(assigned.deep_view() =~= old(assigned).deep_view());
        PlanAssignment::Duplicate
    }
}

pub enum AssignmentIssue<'a> { Unknown(&'a String), Duplicate(&'a String) }

/// Accumulate the exact plan names for this unit. Failed insertions
/// identify either an unknown plan or a duplicate in the visited prefix.
pub fn assign_tests<'a>(plans: &BTreeSet<String>, assigned: &mut BTreeSet<String>, tests: &'a [String])
    -> (result: Result<(), AssignmentIssue<'a>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
        btree_set_inv(plans), btree_set_inv(old(assigned)),
    ensures btree_set_inv(final(assigned)), ({
        let names = tests@.map_values(|s: String| s@);
        let before = old(assigned).deep_view();
        match result {
            Ok(()) => names.no_duplicates() && names.to_set().disjoint(before)
                && names.to_set().subset_of(plans.deep_view())
                && final(assigned).deep_view() == before.union(names.to_set()),
            Err(AssignmentIssue::Unknown(id)) => names.contains(id@) && !plans.deep_view().contains(id@),
            Err(AssignmentIssue::Duplicate(id)) => names.contains(id@)
                && (before.contains(id@) || !names.no_duplicates()),
        }
    }),
{
    let ghost names = tests@.map_values(|s: String| s@);
    let ghost before = old(assigned).deep_view();
    let mut i = 0usize;
    assert(names.take(0).to_set() =~= Set::<Seq<char>>::empty());
    assert(before.union(names.take(0).to_set()) =~= before);
    while i < tests.len()
        invariant i <= tests.len(), names == tests@.map_values(|s: String| s@),
            before == old(assigned).deep_view(),
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            btree_set_inv(plans), btree_set_inv(assigned),
            names.take(i as int).no_duplicates(), names.take(i as int).to_set().disjoint(before),
            names.take(i as int).to_set().subset_of(plans.deep_view()),
            assigned.deep_view() == before.union(names.take(i as int).to_set()),
        decreases tests.len() - i,
    {
        let test = &tests[i];
        let ghost prefix = names.take(i as int);
        assert(names[i as int] == test@);
        assert(names.contains(test@));
        match assign_plan(plans, assigned, test.clone()) {
            PlanAssignment::Unknown => return Err(AssignmentIssue::Unknown(test)),
            PlanAssignment::Duplicate => {
                proof {
                    if !before.contains(test@) {
                        assert(prefix.contains(test@));
                        let j = choose|j: int| 0 <= j < prefix.len() && prefix[j] == test@;
                        assert(names[j] == names[i as int]);
                        assert(!names.no_duplicates());
                    }
                }
                assert(before.contains(test@) || !names.no_duplicates());
                return Err(AssignmentIssue::Duplicate(test));
            },
            PlanAssignment::Accepted => {},
        }
        proof {
            prefix.lemma_push_to_set_commute(test@);
            assert(names.take(i as int + 1) =~= prefix.push(test@));
            assert(assigned.deep_view() =~= before.union(names.take(i as int + 1).to_set()));
        }
        i += 1;
    }
    assert(names.take(i as int) =~= names);
    Ok(())
}

/// A shared row must name at least two distinct registered units, without repeated names.
pub fn valid_shared_row<K: Ord + DeepView, V>(members: &BTreeSet<K>, list_len: usize, units: &BTreeMap<K,V>)
    -> (valid: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(members), btree_map_inv(units),
    ensures valid == (members@.len() == list_len && list_len >= 2
        && members.deep_view().subset_of(units@.dom().map(|k: K| k.deep_view()))),
{
    if members.len() != list_len || list_len < 2 { return false; }
    registered_keys(members, units)
}

pub fn registered_keys<K: Ord + DeepView, V>(members: &BTreeSet<K>, units: &BTreeMap<K,V>)
    -> (valid: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(members), btree_map_inv(units),
    ensures valid == members.deep_view().subset_of(units@.dom().map(|k: K| k.deep_view())),
{
    let ghost domain = units@.dom().map(|k: K| k.deep_view());
    members_in(members, Ghost(domain), |key: &K| -> (yes: bool)
        ensures yes == domain.contains(key.deep_view()),
    {
        broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
        broadcast use vstd::set::Set::lemma_map_contains;
        proof { reveal(vstd::laws_cmp::obeys_cmp_ord); }
        let yes = units.contains_key(key);
        proof {
            if yes {
                let stored = choose|k: K| #[trigger] units@.contains_key(k)
                    && vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &k) is Equal;
                assert(stored.deep_view() == key.deep_view());
            } else if domain.contains(key.deep_view()) {
                let stored = choose|k: K| #[trigger] units@.contains_key(k) && k.deep_view() == key.deep_view();
                assert(vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &stored) is Equal);
            }
        }
        yes
    })
}

/// An operation repeated by several units needs one declaration with exactly those members.
pub fn shared_operation_matches<K: Ord + DeepView>(actual: &BTreeSet<K>, declared: Option<&BTreeSet<K>>)
    -> (matched: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_set_inv(actual), declared matches Some(members) ==> btree_set_inv(members),
    ensures matched == (match declared {
        None => actual@.len() <= 1,
        Some(members) => actual@.len() > 1 && actual.deep_view() == members.deep_view(),
    }),
{
    broadcast use vstd::std_specs::btree::axiom_spec_btree_set_len;
    match declared {
        None => actual.len() <= 1,
        Some(members) => {
            if actual.len() <= 1 || !predecessors_ready(actual, members) || !predecessors_ready(members, actual) {
                return false;
            }
            assert(actual.deep_view() =~= members.deep_view());
            true
        }
    }
}

}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Unit {
    pub tests: Vec<String>,
    pub report_path: String,
}

pub open spec fn needed(definition: Unit, selected: Set<Seq<char>>) -> bool {
    exists|i: int| 0 <= i < definition.tests.len()
        && selected.contains((#[trigger] definition.tests@[i])@)
}

pub fn required(units: &BTreeMap<String, Unit>, selected: &BTreeSet<String>) -> (out: Vec<String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
        btree_set_inv(selected), btree_map_inv(units),
    ensures out@.map_values(|s: String| s@).to_set() ==
        units@.dom().filter(|k: String| needed(units@[k], selected.deep_view())).map(|k: String| k@),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let mut entries = units.iter();
    let ghost rows = entries.remaining();
    let ghost mut i = 0int;
    let mut out: Vec<String> = Vec::new();
    let ghost domain = units@.dom().filter(|k: String| needed(units@[k], selected.deep_view()));
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            btree_set_inv(selected), btree_map_inv(units),
            entries.remaining() == rows.skip(i), rows.unref().to_set() == units@.kv_pairs(),
            0 <= i <= rows.len(),
            domain == units@.dom().filter(|k: String| needed(units@[k], selected.deep_view())),
            out@.map_values(|s: String| s@).to_set().subset_of(domain.map(|k: String| k@)),
            forall|j: int| 0 <= j < i && needed(*(#[trigger] rows[j]).1, selected.deep_view())
                ==> out@.map_values(|s: String| s@).to_set().contains(rows[j].0@),
        decreases rows.len() - i + 1,
    {
        match entries.next() {
            Some((id, definition)) => {
                let ghost names = out@.map_values(|s: String| s@);
                assert(rows[i] == (id, definition));
                assert(rows.unref()[i] == (*id, *definition));
                assert(rows.unref().to_set().contains((*id, *definition)));
                if unit_required(&definition.tests, selected) {
                    assert(domain.contains(*id));
                    out.push(id.clone());
                    proof {
                        names.lemma_push_to_set_commute(id@);
                        assert(out@.map_values(|s: String| s@) =~= names.push(id@));
                    }
                }
                proof {
                    rows.lemma_seq_skip_skip(i);
                    i = i + 1;
                    assert(entries.remaining() =~= rows.skip(i));
                }
            },
            None => {
                let ghost ids = out@.map_values(|s: String| s@).to_set();
                let ghost expected = domain.map(|k: String| k@);
                assert forall|name: Seq<char>| #[trigger] expected.contains(name)
                    implies ids.contains(name) by {
                    let k = choose|k: String| #[trigger] domain.contains(k) && k@ == name;
                    assert(rows.unref().to_set().contains((k, units@[k])));
                    let j = choose|j: int| 0 <= j < rows.len() && rows.unref()[j] == (k, units@[k]);
                    assert(rows[j] == (&k, &units@[k]));
                }
                assert(ids =~= domain.map(|k: String| k@));
                return out;
            },
        }
    }
}
}

/// Validate and select the explicitly registered full execution units.  This
/// is deliberately a pure map operation shared by the full route and the
/// scoped adapter; it never discovers plans or derives ownership from paths.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0b264e12bb36bcd8422d22fd5fbb007b2f5873680f112ccc3ce2f05119dacf3d Project registered unit rows into assign_tests, valid_shared_row, shared_operation_matches and registered_keys with per-ID diagnostics.
pub fn assignments(
    units: &BTreeMap<String, Unit>,
    plans: &BTreeSet<String>,
    shared: &BTreeMap<String, Vec<String>>,
    operation_sets: &BTreeMap<String, BTreeSet<String>>,
) -> Result<(), String> {
    let mut assigned = BTreeSet::new();
    for (unit, definition) in units {
        if !valid_unit_id(unit.as_bytes()) {
            return Err(format!("invalid CI unit ID: {unit:?}"));
        }
        assign_tests(plans, &mut assigned, &definition.tests).map_err(|issue| match issue {
            AssignmentIssue::Unknown(test) => format!("unknown CI unit plan: {test}"),
            AssignmentIssue::Duplicate(test) => {
                format!("duplicate CI unit plan assignment: {test}")
            }
        })?;
    }
    if !predecessors_ready(plans, &assigned) {
        return Err("missing CI unit plan assignment".into());
    }
    let mut expected = BTreeMap::<String, BTreeSet<String>>::new();
    for (operation, names) in shared {
        let set: BTreeSet<_> = names.iter().cloned().collect();
        if !valid_shared_row(&set, names.len(), units) {
            return Err(format!("invalid shared operation assignment: {operation}"));
        }
        expected.insert(operation.clone(), set);
    }
    if operation_sets
        .iter()
        .any(|(op, members)| !shared_operation_matches(members, expected.get(op)))
        || !registered_keys(&expected.keys().cloned().collect(), operation_sets)
    {
        return Err(
            "shared operations must explicitly name exactly the units that repeat them".into(),
        );
    }
    Ok(())
}

verus! {
pub enum SelectionError { InvalidId, Unregistered }

pub fn select(id: &[u8], definition: Option<&Unit>, selected: &BTreeSet<String>)
    -> (result: Result<BTreeSet<String>, SelectionError>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
        btree_set_inv(selected),
    ensures ({
        let valid = id.len() > 0 && forall|i: int| 0 <= i < id.len() ==> id_byte(id@[i]);
        match result {
            Err(SelectionError::InvalidId) => !valid,
            Err(SelectionError::Unregistered) => valid && definition.is_none(),
            Ok(out) => valid && (definition matches Some(unit)
                && out.deep_view() == unit.tests@.map_values(|s: String| s@).to_set().intersect(selected.deep_view())),
        }
    }),
{
    if !valid_unit_id(id) { return Err(SelectionError::InvalidId); }
    match definition {
        None => Err(SelectionError::Unregistered),
        Some(unit) => Ok(selected_tests(&unit.tests, selected)),
    }
}
}

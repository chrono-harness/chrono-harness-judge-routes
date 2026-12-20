//! Execution declarations as consumed by the route planner and retained plan reader.
#[cfg(verus_keep_ghost)]
use super::{execution_bounds_valid, valid_execution_bounds};
#[cfg(not(verus_keep_ghost))]
use crate::verified_bounds::valid_execution_bounds;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::{num::NonZeroUsize, path::Path};

verus! {
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Bounds {
    #[cfg_attr(not(verus_keep_ghost), serde(with = "crate::declarations::timeout_wire"))]
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}

#[cfg(verus_keep_ghost)]
impl DeepView for Bounds {
    type V = Bounds;
    open spec fn deep_view(&self) -> Bounds { *self }
}

impl Bounds {
    pub open spec fn valid(self) -> bool {
        execution_bounds_valid(self.timeout_seconds, self.output_limit_bytes)
    }

    fn admissible(self) -> (valid: bool)
        ensures valid == self.valid(),
    {
        valid_execution_bounds(self.timeout_seconds, self.output_limit_bytes)
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Plan {
    pub operations: Vec<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(with = "crate::declarations::timeout_wire"))]
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "BTreeMap::is_empty"))]
    pub operation_bounds: BTreeMap<String, Bounds>,
}

impl Plan {
    pub open spec fn default_bounds(&self) -> Bounds {
        Bounds { timeout_seconds: self.timeout_seconds, output_limit_bytes: self.output_limit_bytes }
    }

    pub open spec fn names(&self) -> Seq<Seq<char>> {
        self.operations@.map_values(|name: String| name@)
    }

    pub open spec fn valid_steps(&self) -> bool {
        let names = self.names();
        let overrides = self.operation_bounds.deep_view();
        &&& names.len() > 0
        &&& self.default_bounds().valid()
        &&& names.no_duplicates()
        &&& forall|i: int| 0 <= i < names.len() ==> (#[trigger] names[i]).len() > 0
        &&& overrides.dom().subset_of(names.to_set())
        &&& forall|id: Seq<char>| #[trigger] overrides.contains_key(id) ==> overrides[id].valid()
    }

    pub open spec fn bounds_for(&self, name: String) -> Bounds {
        let overrides = self.operation_bounds.deep_view();
        if overrides.contains_key(name@) { overrides[name@] } else { self.default_bounds() }
    }

    /// Resolve every bound before the planner looks up any methods or observes tools.
    pub fn steps(&self) -> (result: Result<Vec<(&String, Bounds)>, &'static str>)
        requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
            vstd::std_specs::btree::btree_map_inv(&self.operation_bounds),
        ensures
            result.is_ok() == self.valid_steps(),
            result matches Ok(steps) ==> steps@.len() == self.operations@.len()
                && (forall|i: int| 0 <= i < steps@.len() ==>
                    *(#[trigger] steps@[i]).0 == self.operations@[i]
                    && steps@[i].1 == self.bounds_for(self.operations@[i])),
            result matches Err(reason) ==> reason@ == "E_EXECUTION_PLAN: invalid operations or bounds"@,
    {
        proof {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        }
        let ghost names = self.names();
        let ghost overrides = self.operation_bounds.deep_view();
        let error = "E_EXECUTION_PLAN: invalid operations or bounds";
        let default = Bounds {
            timeout_seconds: self.timeout_seconds,
            output_limit_bytes: self.output_limit_bytes,
        };
        if self.operations.len() == 0 || !default.admissible() {
            return Err(error);
        }
        let mut seen: BTreeSet<&String> = BTreeSet::new();
        let mut steps: Vec<(&String, Bounds)> = Vec::with_capacity(self.operations.len());
        assert(seen.deep_view() =~= Set::<Seq<char>>::empty());
        assert(seen.deep_view().intersect(overrides.dom()) =~= Set::<Seq<char>>::empty());
        let mut used_overrides = 0usize;
        let mut i = 0;
        while i < self.operations.len()
            invariant
                i <= names.len(), names == self.names(), names.len() > 0,
                error@ == "E_EXECUTION_PLAN: invalid operations or bounds"@,
                default == self.default_bounds(), default.valid(),
                vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
                vstd::laws_cmp::obeys_cmp::<&String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<&String>(),
                vstd::std_specs::btree::btree_set_inv(&seen),
                vstd::std_specs::btree::btree_map_inv(&self.operation_bounds),
                overrides == self.operation_bounds.deep_view(),
                seen.deep_view() == names.take(i as int).to_set(),
                names.take(i as int).no_duplicates(),
                used_overrides == seen.deep_view().intersect(overrides.dom()).len(),
                used_overrides <= i, steps@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] names[j]).len() > 0,
                forall|j: int| 0 <= j < i ==> *(#[trigger] steps@[j]).0 == self.operations@[j]
                    && steps@[j].1 == self.bounds_for(self.operations@[j]) && steps@[j].1.valid(),
            decreases names.len() - i,
        {
            let name = &self.operations[i];
            assert(names[i as int] == name@);
            if name.as_str().is_empty() {
                assert(names[i as int].len() == 0);
                return Err(error);
            }
            let ghost prefix = names.take(i as int);
            let ghost before = seen.deep_view();
            if !seen.insert(name) {
                assert(prefix.contains(name@));
                let ghost j = choose|j: int| 0 <= j < prefix.len() && prefix[j] == name@;
                assert(names[j] == names[i as int]);
                assert(!names.no_duplicates());
                return Err(error);
            }
            proof {
                prefix.lemma_push_to_set_commute(name@);
                assert(names.take(i as int + 1) =~= prefix.push(name@));
            }
            let bounds = match self.operation_bounds.get(name) {
                Some(bounds) => {
                    if !bounds.admissible() { return Err(error); }
                    assert(seen.deep_view().intersect(overrides.dom()) =~=
                        before.intersect(overrides.dom()).insert(name@));
                    used_overrides += 1;
                    *bounds
                },
                None => {
                    assert(seen.deep_view().intersect(overrides.dom()) =~=
                        before.intersect(overrides.dom()));
                    default
                },
            };
            steps.push((name, bounds));
            i += 1;
        }
        assert(names.take(i as int) =~= names);
        let ghost used = seen.deep_view().intersect(overrides.dom());
        assert(used.subset_of(overrides.dom()));
        proof {
            let dom = self.operation_bounds@.dom();
            let view = |key: String| key.deep_view();
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(self.operation_bounds);
            assert forall|a: String, b: String| dom.contains(a) && dom.contains(b) && view(a) == view(b)
                implies a == b by {
                assert(vstd::std_specs::cmp::OrdSpec::cmp_spec(&a, &b) is Equal);
            }
            vstd::set_lib::lemma_map_size(dom, overrides.dom(), view);
        }
        if used_overrides != self.operation_bounds.len() {
            assert(!overrides.dom().subset_of(names.to_set())) by {
                if overrides.dom().subset_of(names.to_set()) {
                    assert(used =~= overrides.dom());
                }
            }
            return Err(error);
        }
        proof {
            assert(used == overrides.dom()) by {
                vstd::set_lib::lemma_subset_equality(used, overrides.dom());
            }
            assert forall|id: Seq<char>| #[trigger] overrides.contains_key(id) implies overrides[id].valid() by {
                assert(names.to_set().contains(id));
                let ghost j = choose|j: int| 0 <= j < names.len() && names[j] == id;
                assert(steps@[j].1.valid());
            }
        }
        Ok(steps)
    }
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Claims {
    pub resources: Vec<String>,
    pub outputs: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Scheduling {
    pub max_running: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub priority: Vec<String>,
    pub resources: Vec<String>,
    pub claims: BTreeMap<String, Claims>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
pub struct Dispatch {
    pub max_running: NonZeroUsize,
    pub order: Vec<usize>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9322504c2a8d0f3e4f395f6f0ddf2faf1c452650fac62ed8fa35191052995e06 Borrow UTF-8 resource names and insert their original slices via valid_resource and insert_once.
fn named<'a>(names: &'a [String]) -> Option<BTreeSet<&'a str>> {
    let mut result = BTreeSet::new();
    for name in names {
        if !crate::verified_admission::valid_resource(name.as_bytes())
            || !crate::verified_admission::insert_once(&mut result, name.as_str())
        {
            return None;
        }
    }
    Some(result)
}

#[cfg(not(verus_keep_ghost))]
impl Scheduling {
    // verus-boundary 2fac248ffa882b7f8b58ce192db5ee806040a1a1f0fb4ea37245dd7fe67e48ce Supply native Path equality, NonZeroUsize and per-operation diagnostics to resource and priority checks.
    pub(super) fn indices(
        &self,
        operations: &[super::Operation],
    ) -> Result<(NonZeroUsize, BTreeMap<&str, usize>), String> {
        let capacity_error =
            "E_SCHEDULING: positive max_running and unique resource names required";
        let cap =
            NonZeroUsize::new(dispatch_capacity(Some(self.max_running))?).ok_or(capacity_error)?;
        let resources = named(&self.resources).ok_or(capacity_error)?;
        let mut ranks = BTreeMap::new();
        for (rank, name) in self.priority.iter().enumerate() {
            if !crate::verified_admission::record_priority(
                &mut ranks,
                name.as_str(),
                name.as_bytes(),
                self.claims.contains_key(name),
                rank,
            ) {
                return Err(
                    "E_SCHEDULING: priority must list distinct registered operation IDs".into(),
                );
            }
        }
        for (op, claim) in &self.claims {
            let error = || format!("E_SCHEDULING: invalid claims for {op}");
            let requested = named(&claim.resources).ok_or_else(error)?;
            if !crate::verified_admission::claim_resources(op, &requested, &resources) {
                return Err(error());
            }
            let mut paths = BTreeSet::new();
            for output in &claim.outputs {
                if relative_path(output.trim_end_matches('/')).is_err()
                    || !paths.insert(Path::new(output))
                {
                    return Err(error());
                }
            }
        }

        for op in operations {
            crate::verified_admission::required_declaration(
                self.claims.get(&op.method.operation),
                (),
            )
            .map_err(|()| format!("E_SCHEDULING: missing claims for {}", op.method.operation))?;
        }
        Ok((cap, ranks))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Dispatch {
    // verus-boundary ddb39552d78b422c3c21a98580f095ccdea1feb149f5bd5e94d7130cf31a972d Construct NonZeroUsize dispatch output and apply the standard stable sort with priority_key.
    pub(super) fn for_plan(plan: &super::Execution) -> Result<Self, String> {
        let mut order: Vec<_> = (0..plan.operations.len()).collect();
        let Some(policy) = &plan.scheduling else {
            return Ok(Self {
                max_running: NonZeroUsize::new(dispatch_capacity(None)?).expect("positive default"),
                order,
            });
        };
        let (max_running, ranks) = policy.indices(&plan.operations)?;
        if !ranks.is_empty() {
            order.sort_by_key(|i| {
                crate::verified_admission::priority_key(
                    &ranks,
                    &plan.operations[*i].method.operation.as_str(),
                )
            });
        }
        Ok(Self { max_running, order })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4c0436bdfa8dc366bd5b35e2f1ece347e9fca028876ed74292af258049da07fd Format the original UTF-8 input when valid_relative_path rejects its bytes.
pub(super) fn relative_path(value: &str) -> Result<(), String> {
    if !valid_relative_path(value.as_bytes()) {
        return Err(format!("invalid relative path: {value:?}"));
    }
    Ok(())
}

/// Public execution bounds use JSON numbers in the interoperable range and
/// canonical decimal strings above it so a v1 JCS transport preserves them.
#[cfg(not(verus_keep_ghost))]
pub(crate) mod timeout_wire {
    use serde::{Deserialize, Deserializer, Serializer, de::Error};

    // verus-boundary c2abc40338addf353b4b0faaa44be16ae763d78f3879375b1ec3712fa0e10ee9 Emit the Serde number or string chosen by decimal_timeout.
    pub fn serialize<S: Serializer>(seconds: &u64, s: S) -> Result<S::Ok, S::Error> {
        if !super::decimal_timeout(*seconds) {
            s.serialize_u64(*seconds)
        } else {
            s.collect_str(seconds)
        }
    }

    // verus-boundary 637aff0d78462a4d1b2db9089a4eac7f87c4a8f7261a77fa6e0ccdde2d262dd6 Encode the exact_observation_timeout projection through Serde.
    pub fn observation<S: Serializer>(
        process: &crate::ProcessResult,
        s: S,
    ) -> Result<S::Ok, S::Error> {
        use serde::Serialize;
        if let Some(seconds) = crate::evidence::exact_observation_timeout(process.timeout_seconds) {
            let mut value = serde_json::to_value(process).map_err(serde::ser::Error::custom)?;
            value["timeout_seconds"] = serde_json::Value::String(seconds.to_string());
            value.serialize(s)
        } else {
            process.serialize(s)
        }
    }

    pub mod optional {
        use super::*;
        #[derive(Deserialize)]
        struct Wrapped(#[serde(deserialize_with = "super::deserialize")] u64);

        // verus-boundary 9187af3605138b352b009dcbf6eed2265705d1085de72fb31dfe709e15e5169c Decode the optional Serde wrapper with the common timeout decoder.
        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<u64>, D::Error> {
            Ok(Option::<Wrapped>::deserialize(d)?.map(|wrapped| wrapped.0))
        }
    }

    // verus-boundary be429afb674693722ebc8fd8254ae9711ba71a6b6cbcce2289bfe62364f02778 Parse JSON and supply decimal round-trip text equality to exact_decimal.
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<u64, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Timeout {
            Number(u64),
            Decimal(String),
        }
        match Timeout::deserialize(d)? {
            Timeout::Number(value) => Ok(value),
            Timeout::Decimal(text) => text
                .parse::<u64>()
                .ok()
                .filter(|n| super::exact_decimal(*n, n.to_string() == text))
                .ok_or_else(|| D::Error::custom("invalid exact timeout")),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Reject parent components, including a final ".." without a trailing slash.
/// Internal "." and repeated separators remain valid as in the wire protocol.
pub open spec fn allowed_at(path: Seq<u8>, i: int) -> bool {
    &&& path[i] != 0 && path[i] != 10 && path[i] != 13 && path[i] != 92
    &&& !(path[i] == 46 && (i == 0 || path[i - 1] == 47)
        && i + 1 < path.len() && path[i + 1] == 46
        && (i + 2 == path.len() || path[i + 2] == 47))
}

pub fn valid_relative_path(path: &[u8]) -> (ok: bool)
    ensures ok == (path@.len() > 0 && path@[0] != 47
        && !(path@[0] == 46 && (path@.len() == 1 || path@[1] == 47))
        && forall|i: int| 0 <= i < path@.len() ==> allowed_at(path@, i)),
{
    if path.is_empty() || path[0] == b'/'
        || (path[0] == b'.' && (path.len() == 1 || path[1] == b'/')) {
        return false;
    }
    let mut i = 0usize;
    while i < path.len()
        invariant
            i <= path.len(), path.len() > 0, path@[0] != 47,
            !(path@[0] == 46 && (path.len() == 1 || path@[1] == 47)),
            forall|j: int| 0 <= j < i ==> allowed_at(path@, j),
        decreases path.len() - i,
    {
        let c = path[i];
        if c == 0 || c == b'\n' || c == b'\r' || c == b'\\'
            || (c == b'.' && (i == 0 || path[i - 1] == b'/')
                && i + 1 < path.len() && path[i + 1] == b'.'
                && (i + 2 == path.len() || path[i + 2] == b'/')) {
            assert(!allowed_at(path@, i as int));
            return false;
        }
        i += 1;
    }
    true
}

pub fn dispatch_capacity(limit: Option<usize>) -> (value: Result<usize, &'static str>)
    ensures match limit {
        None => value == Ok::<usize, &'static str>(1usize),
        Some(n) => if n > 0 { value == Ok::<usize, &'static str>(n) }
            else { value matches Err(e) && e@ == "E_SCHEDULING: positive max_running and unique resource names required"@ },
    },
{
    match limit {
        None => Ok(1),
        Some(0) => Err("E_SCHEDULING: positive max_running and unique resource names required"),
        Some(n) => Ok(n),
    }
}

pub fn exact_decimal(seconds: u64, canonical: bool) -> (ok: bool)
    ensures ok == (seconds >= 9007199254740992u64 && canonical),
{
    decimal_timeout(seconds) && canonical
}

/// Only JSON's interoperable integer range can use a number token on the v2 wire.
pub fn decimal_timeout(seconds: u64) -> (use_text: bool)
    ensures use_text == (seconds as int >= 9007199254740992),
{ seconds >= 9007199254740992u64 }
}

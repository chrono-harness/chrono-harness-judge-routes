//! Read and replay route evidence without executing operations or acquiring tools.
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;
use vstd::string::StringExecFns;
#[cfg(not(verus_keep_ghost))]
use vstd::view::DeepView;

#[cfg(verus_keep_ghost)]
use super::source_plan::valid_object_id;
#[cfg(not(verus_keep_ghost))]
use crate::source_plan::valid_object_id;

verus! {
pub fn valid_owner(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==>
        (97 <= bytes@[i] <= 122 || 48 <= bytes@[i] <= 57 || bytes@[i] == 45)),
{
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==>
            (97 <= bytes@[j] <= 122 || 48 <= bytes@[j] <= 57 || bytes@[j] == 45),
        decreases bytes.len() - i,
    {
        let c = bytes[i];
        if !(b'a' <= c && c <= b'z' || b'0' <= c && c <= b'9' || c == b'-') {
            assert(bytes@[i as int] == c);
            return false;
        }
        i += 1;
    }
    i > 0
}

pub fn check_candidate(commit: &[u8], same_binding: bool) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (same_binding && (commit.len() == 40 || commit.len() == 64)
        && forall|i: int| 0 <= i < commit.len() ==> super::source_plan::lower_hex(commit@[i])),
        result matches Err(e) ==> e@ == "E_PLAN_BINDING: candidate"@,
{
    if !valid_object_id(commit, true) || !same_binding { Err("E_PLAN_BINDING: candidate") }
    else { Ok(()) }
}

pub fn native_entry(command: &str, program: &str, run_present: bool) -> (ok: bool)
    ensures ok == (command@ == "check"@ && program@ == "chrono-harness"@ && run_present),
{
    str::eq(command, "check") && str::eq(program, "chrono-harness") && run_present
}

pub fn native_stage(has_contract: bool) -> (stage: &'static str)
    ensures stage@ == if has_contract { "verify"@ } else { "check"@ },
{
    if has_contract { "verify" } else { "check" }
}

/// Even an empty explicit list must go through the operation coverage check.
pub(crate) fn stage_rows<T, F: FnOnce() -> Vec<T>>(
    explicit: Option<Vec<T>>, command: &str, program: &str, run_present: bool, derive: F,
) -> (rows: Result<Vec<T>, &'static str>)
    requires derive.requires(()),
    ensures match explicit {
        Some(list) => rows == Ok::<Vec<T>, &'static str>(list),
        None => if command@ == "check"@ && program@ == "chrono-harness"@ && run_present {
            rows matches Ok(list) && derive.ensures((), list)
        } else {
            rows matches Err(e) && e@ == "E_PLAN_BINDING: missing stages or native check identity"@
        },
    },
{
    match explicit {
        Some(list) => Ok(list),
        None if native_entry(command, program, run_present) => Ok(derive()),
        None => Err("E_PLAN_BINDING: missing stages or native check identity"),
    }
}

pub fn stage_allowed(blank: bool, reserved: bool, repeated: bool) -> (ok: bool)
    ensures ok == (!blank && !reserved && !repeated),
{
    !blank && !reserved && !repeated
}

pub(crate) fn record_stage<K: Ord + DeepView>(
    stages: &mut BTreeMap<K, String>, operation: K, stage: String, blank: bool, reserved: bool,
) -> (accepted: bool)
    requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_cmp::obeys_cmp_deep_eq::<K>(),
        btree_map_inv(old(stages)),
    ensures btree_map_inv(final(stages)),
        accepted == (!blank && !reserved && !old(stages).deep_view().contains_key(operation.deep_view())),
        final(stages).deep_view() == (if accepted {
            old(stages).deep_view().insert(operation.deep_view(), stage@)
        } else { old(stages).deep_view() }),
{
    if !stage_allowed(blank, reserved, stages.contains_key(&operation)) { return false; }
    stages.insert(operation, stage);
    true
}

pub fn scoped_identity(same_binding: bool) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == same_binding,
        result matches Err(e) ==> e@ == "E_PLAN_BINDING: scoped plan differs from the original request and report"@,
{
    if same_binding { Ok(()) }
    else { Err("E_PLAN_BINDING: scoped plan differs from the original request and report") }
}

/// Only the planner can supply the derived operation directory. Preserve the original run.
pub(crate) fn scoped_run<T>(supplied: bool, run: Option<&T>) -> (result: Result<&T, &'static str>)
    ensures
        supplied ==> (result matches Err(e) && e@ == "E_PLAN_BINDING: operation_state is derived from the report"@),
        !supplied ==> match run {
            Some(value) => result == Ok::<&T, &'static str>(value),
            None => result matches Err(e) && e@ == "E_PLAN_BINDING: missing scoped run identity"@,
        },
{
    if supplied { return Err("E_PLAN_BINDING: operation_state is derived from the report"); }
    match run { Some(value) => Ok(value), None => Err("E_PLAN_BINDING: missing scoped run identity") }
}

/// Use the original report and the canonical digest of its run for the operation directory.
pub(crate) fn operation_directory(report: &str, run_digest: &str) -> (directory: String)
    ensures directory@ == report@ + ".operations-"@ + run_digest@,
{
    let mut directory = report.to_string();
    directory.append(".operations-");
    directory.append(run_digest);
    directory
}
}

#[cfg(not(verus_keep_ghost))]
use crate::declarations as execution;
#[cfg(not(verus_keep_ghost))]
use crate::protocol::Request;
#[cfg(not(verus_keep_ghost))]
use crate::{Execution, Method, Receipt, compare_validated, unique_actions};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeSet, io::Read, path::PathBuf};

/// Compare the supplied original receipts against a single validated plan, in plan order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 46b40cde2d5a087cedc0d483510d677b16421d3562b25d309f1d88a7b5793b7f Deserialize original receipts in plan order and encode per-operation comparison errors.
pub fn check_plan_receipts(input: impl std::io::Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        plan: Execution,
        receipts: BTreeMap<String, Receipt>,
    }
    let Query { plan, receipts } =
        serde_json::from_reader(input).map_err(|error| error.to_string())?;
    plan.validate()?;
    let mut errors = BTreeMap::new();
    for operation in &plan.operations {
        let name = &operation.method.operation;
        errors.insert(
            name,
            compare_validated(&plan, operation, receipts.get(name)).err(),
        );
    }
    Ok(json!({"plan":plan.identity,"operations":errors}))
}

/// Check the receipt for one operation taken from the caller's already admitted plan.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0965f31939b3e250f03bc949f8d09878072a969ae512e372293af7b74fab483d Map the JSON request to the shared receipt comparison and serialize the outcome.
pub fn check_operation_receipt(input: impl Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        plan: String,
        root: PathBuf,
        environment: BTreeMap<String, String>,
        operation: crate::Operation,
        tool: Option<crate::Tool>,
        receipt: Option<Receipt>,
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let problem = crate::compare_operation_receipt(
        &q.plan,
        &q.root,
        &q.environment,
        &q.operation,
        q.tool.as_ref(),
        q.receipt.as_ref(),
    )
    .err();
    Ok(json!({"plan":q.plan, "operation":q.operation.method.operation, "error":problem}))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Context {
    request: Request,
    effective_inputs: Value,
    templates: BTreeMap<String, Vec<String>>,
}

/// Compute the request binding and expand only the original declaration templates.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6df54b8ce7552fd34ef5bc8e954087fa4ffd9cf7dfdd565732b705b1ee67f344 Deserialize request templates and emit the JSON binding and expanded arguments.
pub fn plan_context(input: impl Read) -> Result<Value, String> {
    let query: Context = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let binding = crate::binding(&query.request, &query.effective_inputs);
    let expanded: BTreeMap<_, _> = query
        .templates
        .into_iter()
        .map(|(id, argv)| Ok((id, crate::expand(&argv, &binding)?)))
        .collect::<Result<_, String>>()?;
    Ok(json!({"request_id":query.request.request_id,"binding":binding,"expanded":expanded}))
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Collection {
    root: PathBuf,
    binding: Value,
    selected: BTreeSet<String>,
    filemap: Value,
    projects: Value,
    test_operations: BTreeMap<String, Vec<String>>,
    environment: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Declarations {
    plans: BTreeMap<String, execution::Plan>,
    methods: Result<BTreeMap<String, Vec<Method>>, String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a34daeff26191ed85c42dd63538458c04068c0421a2f5597012f503f1a422bd Transport Filemap and project JSON to Registration and decode declarations.
fn declarations(
    filemap: Value,
    projects: Value,
    read: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<Declarations, String> {
    let response = read(
        "execution-declarations-v1",
        &json!({"filemap":filemap,"projects":projects}),
    )?;
    serde_json::from_slice(&response)
        .map_err(|e| format!("invalid registration execution declarations: {e}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d3ffa9ff9bb498781988d63d64ec5f554dc908d9e5577d0016dc02c66bfc1405 Resolve the current directory for the installed Registration executable.
fn installed(operation: &str, input: &Value) -> Result<Vec<u8>, String> {
    let root = std::env::current_dir().map_err(|e| e.to_string())?;
    crate::registration::query(&root, operation, input)
}

/// Reconstruct the global declaration plan at its original coordinates.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 068e51d3de228b7ffdc43a64906ff86bfd81dbdd766b9744a85dd370fc295d73 Bind the installed Registration query to the collection input stream.
pub fn collection_plan(input: impl Read) -> Result<Value, String> {
    collection_plan_with(input, installed)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d97943e2e6f0d774c9fc2fdac2d84cf5c8403429be672aa10d79be0331f282d0 Decode the collection request and encode the reconstructed global plan.
pub fn collection_plan_with(
    input: impl Read,
    read: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    let q: Collection = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let declared = declarations(q.filemap, q.projects, read)?;
    let plan = crate::prepare_collection(
        &q.root,
        q.binding,
        &q.selected,
        &declared.plans,
        &declared.methods?,
        &unique_actions(q.test_operations),
        q.environment,
    )?;
    serde_json::to_value(plan).map_err(|e| e.to_string())
}

/// Registration readiness already holds the interpreted plans and unit declarations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 95fdd3b06be11e41a04960db739dac48b90ae8352b63b59ece30ac1cc5f5aad1 Project the assignment JSON into the shared unit checks.
pub fn check_unit_assignments(input: impl Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Assignment {
        execution_units: Value,
        plans: BTreeMap<String, crate::Plan>,
    }
    let data: Assignment = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    crate::validate_unit_assignments(&data.execution_units, &data.plans)?;
    Ok(Value::Null)
}

/// Plan the full CI obligations from the interpreted endpoint, without running tools.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8d6ade96b6804e0143d98c5e1606f27894724f33ee0173fc048a0cc341bebe58 Bind the installed declaration provider to the full-plan reader.
pub fn full_operations(input: impl Read) -> Result<Value, String> {
    full_operations_with(input, installed)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0e2ae8c530dedfb355ce52119604161d8066595c9db856a2308e44ed300409ca Decode the optional unit block and project required units and ordered operations to JSON.
pub fn full_operations_with(
    input: impl Read,
    read: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        selected: BTreeSet<String>,
        filemap: Value,
        projects: Value,
        test_operations: BTreeMap<String, Vec<String>>,
        execution_units: Option<Value>,
    }
    let query: Query = serde_json::from_reader(input).map_err(|error| error.to_string())?;
    let declared = declarations(query.filemap, query.projects, read)?;
    let plans = declared.plans;
    let required_units = query
        .execution_units
        .as_ref()
        .map(|block| {
            let units = crate::validate_unit_assignments(block, &plans)?;
            Ok::<_, String>(crate::units::required(&units, &query.selected))
        })
        .transpose()?;
    let methods = declared.methods?;
    let (selected, operations) = crate::order(
        &query.selected,
        &plans,
        &methods,
        &unique_actions(query.test_operations),
    )?;
    Ok(
        json!({"selected": selected, "operations": operations, "methods": methods,
        "required_units": required_units}),
    )
}

/// Rebuild the global operation graph and a unit's expanded operations at its original coordinates.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 94fd469ce3a109451b9659c5a91c64d0a549885f86a6bccc876fc08a37eb0599 Supply the installed Registration process to the unit reader.
pub fn unit_declarations(input: impl Read) -> Result<Value, String> {
    unit_declarations_with(input, installed)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 29c17c6af7c95fa14ee87c499f630bf681ba7a4b15eb251e83c94cecfa7c5b69 Decode global and unit sets for predecessors_ready and serialize expanded plan coordinates.
pub fn unit_declarations_with(
    input: impl Read,
    read: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        request: Request,
        effective_inputs: Value,
        filemap: Value,
        projects: Value,
        test_operations: BTreeMap<String, Vec<String>>,
        global: BTreeSet<String>,
        unit: BTreeSet<String>,
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    if !crate::verified_admission::predecessors_ready(&q.unit, &q.global) {
        return Err("E_UNIT_ASSIGNMENT: unit selection exceeds global selection".into());
    }
    let binding = crate::binding(&q.request, &q.effective_inputs);
    let declared = declarations(q.filemap, q.projects, read)?;
    let plans = declared.plans;
    let methods = declared.methods?;
    let actions = unique_actions(q.test_operations);
    let (chosen, ordered) = crate::order(&q.global, &plans, &methods, &actions)?;
    let (selected, mut operations) = crate::order(&q.unit, &plans, &methods, &actions)?;
    for operation in &mut operations {
        operation.method.argv = crate::expand(&operation.method.argv, &binding)?;
    }
    Ok(json!({
        "request_id":q.request.request_id, "binding":binding,
        "global_graph":{"schema":"chrono-global-operation-graph/v1","selected":chosen,"operations":ordered},
        "selected":selected,"operations":operations,
    }))
}

/// Check a retained tool against its original declaration without observing a live tool.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4885d3706ca3cf2365addb4a93cfc9615461bc9af8365b4a6c29f16dad358222 Connect the retained-tool JSON reader to the installed version query.
pub fn retained_tool(input: impl Read) -> Result<Value, String> {
    retained_tool_with(input, crate::commands::query)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b8d70f4ab2cea9947845974cb9ceebba65fb31fbb4d71e1b84861cda02e15241 Deserialize version declarations and provide the external feature query for retained tools.
pub fn retained_tool_with(
    input: impl Read,
    query: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        tool: crate::Tool,
        program: String,
        version_argv: Vec<String>,
        environment: BTreeMap<String, String>,
        root: PathBuf,
        #[serde(default, deserialize_with = "requirements")]
        version_requirements: Option<Vec<Value>>,
        #[serde(default)]
        consumers: Vec<String>,
    }
    // verus-boundary 06e1fa9debddbac3191340f1a79843507212db029d61ecbb88939a74fee63a0b Serde hook distinguishes missing requirements from a malformed array.
    fn requirements<'de, D: serde::Deserializer<'de>>(
        d: D,
    ) -> Result<Option<Vec<Value>>, D::Error> {
        Vec::deserialize(d).map(Some)
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let mut declared = json!({});
    if let Some(requirements) = q.version_requirements {
        declared["version_requirements"] = Value::Array(requirements);
    }
    crate::validate_retained_tool(
        &q.tool,
        &q.program,
        &q.version_argv,
        &q.environment,
        &q.root,
    )?;
    crate::check_features(
        &declared,
        &q.tool,
        || q.consumers.iter().map(String::as_str).collect(),
        query,
    )?;
    Ok(json!({"sha256":q.tool.sha256}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 166ca1371ddba695a60a3972a5ae82f8064d025a68dbfc5067007fddbb47ba24 Decode the retained plan and serialize its validated identity.
pub fn check_plan(input: impl Read) -> Result<Value, String> {
    let plan: Execution = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    plan.validate()?;
    Ok(json!({"plan":plan.identity}))
}

/// Project a retained plan without running tools or equating existing tools with future outputs.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 986cdb1b0215d8ae72472a52105a053b8f0f4d65f5d150ed731df262947caf22 Supply native path, whitespace and JSON observations to stage_rows, record_stage and stage_coverage and encode concept nodes and edges.
pub fn plan_concepts(input: impl Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Stage {
        operation: String,
        stage: String,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        repository: String,
        commit: String,
        plan: Execution,
        declarations: Vec<Value>,
        stages: Option<Vec<Stage>>,
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let plan = q.plan;
    plan.validate()?;
    let owner = q
        .repository
        .strip_prefix("chrono-harness/chrono-harness-")
        .filter(|s| valid_owner(s.as_bytes()))
        .ok_or("E_PLAN_BINDING: repository")?;
    check_candidate(
        q.commit.as_bytes(),
        plan.binding["candidate"].as_str() == Some(q.commit.as_str()),
    )?;
    let mut stages = BTreeMap::new();
    let argv = &plan.binding["entry"]["argv"];
    let program = argv[0]
        .as_str()
        .and_then(|p| std::path::Path::new(p).file_name())
        .and_then(|p| p.to_str())
        .unwrap_or_default();
    let declared = stage_rows(
        q.stages,
        argv[1].as_str().unwrap_or_default(),
        program,
        plan.binding["run"]
            .as_str()
            .is_some_and(|run| !run.trim().is_empty()),
        || {
            plan.operations
                .iter()
                .map(|op| Stage {
                    operation: op.method.operation.clone(),
                    stage: native_stage(op.method.output_contract.is_some()).into(),
                })
                .collect()
        },
    )?;
    for row in declared {
        let blank = row.stage.trim().is_empty();
        let reserved = row.stage.contains(':');
        if !record_stage(
            &mut stages,
            row.operation.clone(),
            row.stage,
            blank,
            reserved,
        ) {
            return Err(format!(
                "E_PLAN_BINDING: invalid or duplicate stage for {}",
                row.operation
            ));
        }
    }
    let selected: BTreeSet<_> = plan
        .selected
        .values()
        .flat_map(|p| p.operations.iter())
        .collect();
    let actual: BTreeSet<_> = plan
        .operations
        .iter()
        .map(|op| &op.method.operation)
        .collect();
    crate::verified_admission::stage_coverage(&actual, &selected, &stages.keys().collect())?;
    let prefix = format!("{owner}@{}", q.commit);
    let instance = &plan.identity;
    let operation = |key: &str| format!("{prefix}:operation:{}:{instance}:{key}", stages[key]);
    let mut nodes = Vec::new();
    let mut edges = Vec::new();
    let mut observed = BTreeSet::new();
    let mut produced = BTreeMap::new();
    for (index, op) in plan.operations.iter().enumerate() {
        let name = &op.method.operation;
        let key = &op.method.tool;
        let source = format!("{instance}#/operations/{index}");
        nodes.push(
            json!({"kind":"operation","stage":stages[name],"instance":instance,
            "key":name,"source":source,"owner":op.method.owner,"tool":key,
            "outputs":plan.scheduling.as_ref().map(|s| &s.claims[name].outputs)}),
        );
        let tool = plan
            .tools
            .get(key)
            .ok_or_else(|| format!("E_TOOL_BINDING: missing {key}"))?;
        if crate::verified_admission::insert_once(&mut observed, key) {
            if !valid_object_id(tool.sha256.as_bytes(), false) {
                return Err(format!("E_TOOL_BINDING: invalid digest {key}"));
            }
            let declarations: Vec<_> = q.declarations.iter().filter(|d| d["id"] == *key).collect();
            let Some(&declared) = crate::verified_admission::unique_action(&declarations) else {
                return Err(format!("E_ROUTE_AMBIGUOUS: tool {key}"));
            };
            let argv: Vec<String> = serde_json::from_value(declared["version_argv"].clone())
                .map_err(|e| e.to_string())?;
            crate::validate_declaration(declared)?;
            crate::validate_retained_tool(
                tool,
                declared["program"]
                    .as_str()
                    .ok_or("E_TOOL_BINDING: tool program")?,
                &argv,
                &plan.environment,
                &plan.root,
            )?;
            crate::check_features(
                declared,
                tool,
                || {
                    crate::consumers(&plan.operations, key, |op| {
                        (&op.method.tool, &op.method.operation)
                    })
                },
                crate::commands::query,
            )?;
            nodes.push(
                json!({"kind":"artifact","stage":"available","instance":tool.sha256,
                "key":key,"version":tool.version.stdout.trim_end(),
                "source":format!("{instance}#/tools/{}",key.replace('~',"~0").replace('/',"~1"))}),
            );
        }
        edges.push(json!({"from":operation(name),"relation":"consumes",
            "to":format!("{prefix}:artifact:available:{}:{key}",tool.sha256),"source":source}));
        for predecessor in &op.predecessors {
            let origin = produced
                .get(predecessor)
                .ok_or_else(|| format!("E_PLAN_BINDING: missing producer {predecessor}"))?;
            edges.push(json!({"from":operation(name),"relation":"waits",
                "to":operation(predecessor),"source":origin}));
        }
        // A predecessor guarantees ordered completion. Its declared outputs are
        // context, not a claim that the consumer read every output.
        let outputs = plan.scheduling.as_ref().map(|s| &s.claims[name].outputs);
        produced.insert(name.clone(), format!("{source} result {}", json!(outputs)));
    }
    Ok(
        json!({"schema":"chrono-concepts/v1","repository":q.repository,
        "commit":q.commit,"nodes":nodes,"edges":edges}),
    )
}

/// Admit a plan and resolve the order in which its executor considers ready operations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7eea67f9efeb98b7ef317ef39d2e9d4cd11e9a0dc7d3151120692f2b1991d0c8 Deserialize a plan and serialize validated dispatch indices.
pub fn dispatch_plan(input: impl Read) -> Result<Value, String> {
    let plan: Execution = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    plan.validate_graph()?;
    let dispatch = execution::Dispatch::for_plan(&plan)?;
    Ok(json!({"plan": plan.identity, "dispatch": dispatch}))
}

/// Expand the caller's scoped request fields using the same original-directory
/// convention as the full planner.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e9eaa7323ed2d2f7289a6acda60cd3284ee6a11047989d7b1b0d2e212173d50f Read the original JSON fields for scoped_run and insert the derived directory.
fn scoped_binding(mut binding: Value, report_path: &str) -> Result<Value, String> {
    crate::declarations::relative_path(report_path)?;
    let fields = binding
        .as_object_mut()
        .ok_or("E_PLAN_BINDING: expected scoped request fields")?;
    let run = scoped_run(
        fields.contains_key("operation_state"),
        fields.get("run").filter(|run| run.is_string()),
    )?;
    let directory = crate::operation_state_path(report_path, run);
    fields.insert("operation_state".into(), Value::String(directory));
    Ok(binding)
}

/// Replay the original report selection without acquiring tools or running operations.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 65720d368a015dca0c412511e1507da5e86e167361dccb78a6b5d0352299409d Supply JSON binding equality to scoped_identity and serialize the resulting plan ID.
pub fn check_scoped_plan(input: impl Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        plan: Execution,
        binding: Value,
        report_path: String,
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    q.plan.validate()?;
    scoped_identity(q.plan.binding == scoped_binding(q.binding, &q.report_path)?)?;
    Ok(json!({"plan":q.plan.identity}))
}

/// Scoped CI can order the same declarations for scheduling and replay them
/// for a particular request without probing an executable during collection.
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ScopedGraph {
    selected: BTreeSet<String>,
    plans: BTreeMap<String, execution::Plan>,
    methods: BTreeMap<String, Vec<Method>>,
    execute: BTreeMap<String, String>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e9281fa49f78b53ee55d5fdc97f599f436774c554e216b484cdb12a615cc6d7 Deserialize a scoped graph and optional expansion binding and encode ordered operations.
pub fn scoped_operations(input: impl Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        graph: ScopedGraph,
        binding: Option<Value>,
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let graph = q.graph;
    let (selected, mut operations) = crate::order(
        &graph.selected,
        &graph.plans,
        &graph.methods,
        &graph.execute,
    )?;
    if let Some(binding) = q.binding {
        for op in &mut operations {
            op.method.argv = crate::expand(&op.method.argv, &binding)?;
        }
    }
    Ok(json!({"selected": selected, "operations": operations}))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 580e7e0b036cd26c25698af9fd5f4297f1607795868d6c844a84f5ae38535d2b Bind the native root and decoded report request to plan preparation and serialize the result.
pub fn prepare_scoped_plan(root: &std::path::Path, input: impl Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        graph: ScopedGraph,
        binding: Value,
        report_path: Option<String>,
        declarations: Value,
        environment: BTreeMap<String, String>,
        reused: BTreeMap<String, crate::Tool>,
        scheduling: Option<execution::Scheduling>,
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let binding = match q.report_path {
        Some(path) => scoped_binding(q.binding, &path)?,
        None => q.binding,
    };
    let graph = q.graph;
    let plan = crate::prepare_scheduled(
        root,
        binding,
        &graph.selected,
        &graph.plans,
        &graph.methods,
        &graph.execute,
        &q.declarations,
        q.environment,
        &q.reused,
        q.scheduling,
        &mut BTreeMap::new(),
    )?;
    serde_json::to_value(plan).map_err(|e| e.to_string())
}

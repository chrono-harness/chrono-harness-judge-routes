//! Read and replay route evidence without executing operations or acquiring tools.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use vstd::string::StringExecFns;

verus! {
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
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read,
    path::PathBuf,
};

/// Compare the supplied original receipts against a single validated plan, in plan order.
#[cfg(not(verus_keep_ghost))]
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
fn installed(operation: &str, input: &Value) -> Result<Vec<u8>, String> {
    let root = std::env::current_dir().map_err(|e| e.to_string())?;
    crate::registration::query(&root, operation, input)
}

/// Reconstruct the global declaration plan at its original coordinates.
#[cfg(not(verus_keep_ghost))]
pub fn collection_plan(input: impl Read) -> Result<Value, String> {
    collection_plan_with(input, installed)
}

#[cfg(not(verus_keep_ghost))]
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
pub fn full_operations(input: impl Read) -> Result<Value, String> {
    full_operations_with(input, installed)
}

#[cfg(not(verus_keep_ghost))]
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
pub fn unit_declarations(input: impl Read) -> Result<Value, String> {
    unit_declarations_with(input, installed)
}

#[cfg(not(verus_keep_ghost))]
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
pub fn retained_tool(input: impl Read) -> Result<Value, String> {
    retained_tool_with(input, crate::commands::query)
}

#[cfg(not(verus_keep_ghost))]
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
        expected_version: Option<String>,
        #[serde(default, deserialize_with = "requirements")]
        version_requirements: Option<Vec<Value>>,
        #[serde(default)]
        consumers: Vec<String>,
    }
    fn requirements<'de, D: serde::Deserializer<'de>>(
        d: D,
    ) -> Result<Option<Vec<Value>>, D::Error> {
        Vec::deserialize(d).map(Some)
    }
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let mut declared = json!({"expected_version":q.expected_version});
    if let Some(requirements) = q.version_requirements {
        declared["version_requirements"] = Value::Array(requirements);
    }
    crate::validate_retained_tool(
        &q.tool,
        &q.program,
        &q.version_argv,
        &q.environment,
        &q.root,
        crate::expected_version(&declared)?,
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
pub fn check_plan(input: impl Read) -> Result<Value, String> {
    let plan: Execution = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    plan.validate()?;
    Ok(json!({"plan":plan.identity}))
}

/// Project a retained plan without running tools or equating existing tools with future outputs.
#[cfg(not(verus_keep_ghost))]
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
        .filter(|s| {
            !s.is_empty()
                && s.bytes()
                    .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
        })
        .ok_or("E_PLAN_BINDING: repository")?;
    let lower_hex = |s: &str| {
        s.bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    };
    if !matches!(q.commit.len(), 40 | 64)
        || !lower_hex(&q.commit)
        || plan.binding["candidate"].as_str() != Some(q.commit.as_str())
    {
        return Err("E_PLAN_BINDING: candidate".into());
    }
    let mut stages = BTreeMap::new();
    let declared = if let Some(explicit) = q.stages {
        explicit
    } else {
        // The native check binds both the run and each verification contract
        // inside the validated plan. Never infer stages from operation names.
        let argv = &plan.binding["entry"]["argv"];
        if argv[1] != "check"
            || !argv[0].as_str().is_some_and(|program| {
                std::path::Path::new(program)
                    .file_name()
                    .is_some_and(|name| name == "chrono-harness")
            })
            || !plan.binding["run"]
                .as_str()
                .is_some_and(|run| !run.trim().is_empty())
        {
            return Err("E_PLAN_BINDING: missing stages or native check identity".into());
        }
        plan.operations
            .iter()
            .map(|op| Stage {
                operation: op.method.operation.clone(),
                stage: if op.method.output_contract.is_some() {
                    "verify"
                } else {
                    "check"
                }
                .into(),
            })
            .collect()
    };
    for row in declared {
        if row.stage.trim().is_empty()
            || row.stage.contains(':')
            || stages.insert(row.operation.clone(), row.stage).is_some()
        {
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
    if actual != selected || actual != stages.keys().collect() {
        return Err("E_PLAN_BINDING: selected operations, plan and stages differ".into());
    }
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
        if observed.insert(key) {
            if tool.sha256.len() != 64 || !lower_hex(&tool.sha256) {
                return Err(format!("E_TOOL_BINDING: invalid digest {key}"));
            }
            let declarations: Vec<_> = q.declarations.iter().filter(|d| d["id"] == *key).collect();
            let Some(&declared) = crate::verified_admission::unique_action(&declarations) else {
                return Err(format!("E_ROUTE_AMBIGUOUS: tool {key}"));
            };
            let argv: Vec<String> = serde_json::from_value(declared["version_argv"].clone())
                .map_err(|e| e.to_string())?;
            let expected = crate::expected_version(declared)?;
            crate::validate_retained_tool(
                tool,
                declared["program"]
                    .as_str()
                    .ok_or("E_TOOL_BINDING: tool program")?,
                &argv,
                &plan.environment,
                &plan.root,
                expected,
            )?;
            crate::check_features(
                declared,
                tool,
                || crate::consumers(&plan.operations, key),
                crate::commands::query,
            )?;
            nodes.push(
                json!({"kind":"artifact","stage":"available","instance":tool.sha256,
                "key":key,"version":tool.version.stdout.trim_end(),
                "expected_version":expected,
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
pub fn dispatch_plan(input: impl Read) -> Result<Value, String> {
    let plan: Execution = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    plan.validate_graph()?;
    let dispatch = execution::Dispatch::for_plan(&plan)?;
    Ok(json!({"plan": plan.identity, "dispatch": dispatch}))
}

/// Expand the caller's scoped request fields using the same original-directory
/// convention as the full planner.
#[cfg(not(verus_keep_ghost))]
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
    if q.plan.binding != scoped_binding(q.binding, &q.report_path)? {
        return Err(
            "E_PLAN_BINDING: scoped plan differs from the original request and report".into(),
        );
    }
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

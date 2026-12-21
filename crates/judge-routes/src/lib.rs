#![allow(unexpected_cfgs)]
// Routes owns method planning and comparison with runner-produced observations.
#[cfg(not(verus_keep_ghost))]
mod commands;
#[cfg(not(verus_keep_ghost))]
pub use commands::runner_program;
#[cfg(not(verus_keep_ghost))]
pub mod evidence;
#[cfg(not(verus_keep_ghost))]
mod units;
#[cfg(not(verus_keep_ghost))]
pub use evidence::{CompiledArtifact, OutputContract, ProcessResult, Tool};
#[cfg(not(verus_keep_ghost))]
pub mod protocol;
#[cfg(not(verus_keep_ghost))]
use protocol::Request;

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Keep exactly the operations bound to the requested tool, in plan order.
/// The caller projects the borrowed wire fields without copying strings.
pub fn consumers<'a, T, F>(operations: &'a [T], id: &str, fields: F) -> (out: Vec<&'a str>)
where F: Fn(&'a T) -> (&'a str, &'a str),
    requires forall|op: &'a T| fields.requires((op,)),
    ensures exists|rows: Seq<(&str, &str)>| rows.len() == operations.len()
        && (forall|j: int| 0 <= j < rows.len() ==> fields.ensures((&operations@[j],), #[trigger] rows[j]))
        && out@ == rows.filter(|row: (&str, &str)| row.0@ == id@).map_values(|row: (&str, &str)| row.1),
{
    let mut out = Vec::<&str>::new();
    let mut i = 0usize;
    let ghost mut rows: Seq<(&str, &str)> = Seq::empty();
    let ghost accepts = |row: (&str, &str)| row.0@ == id@;
    let ghost name = |row: (&str, &str)| row.1;
    while i < operations.len()
        invariant i <= operations.len(), rows.len() == i,
            accepts == (|row: (&str, &str)| row.0@ == id@),
            name == (|row: (&str, &str)| row.1),
            forall|op: &'a T| fields.requires((op,)),
            forall|j: int| 0 <= j < i ==> fields.ensures((&operations@[j],), #[trigger] rows[j]),
            out@ == rows.filter(accepts).map_values(name),
        decreases operations.len() - i,
    {
        let pair = fields(&operations[i]);
        if str::eq(pair.0, id) { out.push(pair.1); }
        proof {
            rows.lemma_filter_push(pair, accepts);
            let kept = rows.filter(accepts);
            assert(accepts(pair) == (pair.0@ == id@));
            if accepts(pair) {
                assert(rows.push(pair).filter(accepts) == kept.push(pair));
                assert(kept.push(pair).map_values(name) =~= kept.map_values(name).push(pair.1));
            } else {
                assert(rows.push(pair).filter(accepts) == kept);
            }
            assert(out@ =~= rows.push(pair).filter(accepts).map_values(name));
            rows = rows.push(pair);
        }
        i += 1;
    }
    assert(rows.len() == operations.len());
    out
}

/// Preserve the original observations on rejection. Only a completed
/// evaluation may substitute successful outputs and emit a passing status.
pub fn verdict<T, E>(outcome: Result<T, E>, original: T) -> (reply: (&'static str, T, Option<E>))
    ensures match outcome {
        Ok(result) => reply.0@ == "pass"@ && reply.1 == result && reply.2.is_none(),
        Err(message) => reply.0@ == "fail"@ && reply.1 == original && reply.2 == Some(message),
    },
{
    match outcome {
        Ok(result) => ("pass", result, None),
        Err(message) => ("fail", original, Some(message)),
    }
}

/// Only retired tests require a Registration decision. Pass the original
/// obligations to exactly one branch, including an empty current selection.
pub fn global_selection<T, U, E, D, R>(tests: T, retired: Vec<String>, direct: D, resolve: R)
    -> (result: Result<U, E>)
where D: FnOnce(T) -> U, R: FnOnce(T, Vec<String>) -> Result<U, E>,
    requires direct.requires((tests,)), resolve.requires((tests, retired)),
    ensures if retired.len() == 0 {
        result matches Ok(names) && direct.ensures((tests,), names)
    } else { resolve.ensures((tests, retired), result) },
{
    if retired.is_empty() { Ok(direct(tests)) } else { resolve(tests, retired) }
}

/// Collection reconstructs the unobserved graph. Unit and full execution
/// must prepare the actual tools. Both paths consume the same inputs.
pub fn prepare_for_scope<A, T, E, C, L>(collect: bool, inputs: A, collection: C, live: L)
    -> (result: Result<T, E>)
where C: FnOnce(A) -> Result<T, E>, L: FnOnce(A) -> Result<T, E>,
    requires collection.requires((inputs,)), live.requires((inputs,)),
    ensures if collect { collection.ensures((inputs,), result) } else { live.ensures((inputs,), result) },
{
    if collect { collection(inputs) } else { live(inputs) }
}

pub fn version_constraint(has_identity: bool)
    -> (result: Result<(), &'static str>)
    ensures
        result.is_ok() == !has_identity,
        result matches Err(reason) ==> reason@ == "E_TOOL_BINDING: declare capabilities instead of an executable identity"@,
{
    if has_identity {
        Err("E_TOOL_BINDING: declare capabilities instead of an executable identity")
    } else {
        Ok(())
    }
}

pub fn feature_request(consumers: usize, requirements: Option<usize>) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (consumers > 0 && (requirements matches Some(n) && n > 0)),
        result matches Err(reason) ==> reason@ == "E_TOOL_BINDING: missing version_requirements or consumers"@,
{
    match requirements {
        Some(n) if n > 0 && consumers > 0 => Ok(()),
        _ => Err("E_TOOL_BINDING: missing version_requirements or consumers"),
    }
}

pub fn feature_response(keys: Option<usize>, ok: Option<bool>) -> (result: Result<(), &'static str>)
    ensures result.is_ok() == (keys == Some(1usize) && ok == Some(true)),
        result matches Err(reason) ==> reason@ == "E_TOOL_BINDING: invalid tool-version-v1 reply"@,
{
    match (keys, ok) {
        (Some(1), Some(true)) => Ok(()),
        _ => Err("E_TOOL_BINDING: invalid tool-version-v1 reply"),
    }
}

pub fn live_failure_details(live: bool, exit: i32, failure: bool) -> (show: bool)
    ensures show == (live && (exit != 0 || failure)),
{
    live && (exit != 0 || failure)
}

pub fn normalize_integer(unsigned: Option<u64>, signed: Option<i64>) -> (convert: bool)
    ensures convert == ((unsigned matches Some(n) && n > 9007199254740991)
        || (signed matches Some(n) && n < -9007199254740991)),
{
    match (unsigned, signed) {
        (Some(n), _) if n > 9007199254740991u64 => true,
        (_, Some(n)) if n < -9007199254740991i64 => true,
        _ => false,
    }
}

/// ASCII encoding of one hexadecimal digit of a digest.
fn hex_digit(n: u8) -> (digit: u8)
    requires n < 16,
    ensures digit as int == if n < 10 { 48 + n as int } else { 87 + n as int },
{
    if n < 10 { 48 + n } else { 87 + n }
}

pub(crate) fn hex_pair(byte: u8) -> (digits: (u8, u8))
    ensures
        digits.0 as int == if byte / 16 < 10 { 48 + byte as int / 16 } else { 87 + byte as int / 16 },
        digits.1 as int == if byte % 16 < 10 { 48 + byte as int % 16 } else { 87 + byte as int % 16 },
{
    (hex_digit(byte / 16), hex_digit(byte % 16))
}

/// Select the coordinates of the original request without interpolating literals.
pub fn endpoint_argument<'a>(literal: &'a str, base: &'a str, candidate: &'a str)
    -> (expanded: &'a str)
    ensures expanded@ == if literal@ == "{base}"@ { base@ }
        else if literal@ == "{candidate}"@ { candidate@ } else { literal@ },
{
    if str::eq(literal, "{base}") { base }
    else if str::eq(literal, "{candidate}") { candidate }
    else { literal }
}

/// A registered consumer receives the same run directory as its producer.
/// The placeholder is a complete argument, never a substring substitution.
pub fn plan_argument<'a>(literal: &'a str, base: &'a str, candidate: &'a str, directory: Option<&'a str>)
    -> (expanded: Result<&'a str, &'static str>)
    ensures
        literal@ == "{operation_state}"@ ==> match directory {
            Some(path) if path@ != ""@ => expanded matches Ok(bound) && bound@ == path@,
            _ => expanded matches Err(message) && message@ == "E_PLAN_BINDING: missing operation_state for registered argument"@,
        },
        literal@ != "{operation_state}"@ ==> (expanded matches Ok(text)
            && text@ == (if literal@ == "{base}"@ { base@ }
                else if literal@ == "{candidate}"@ { candidate@ } else { literal@ })),
{
    if str::eq(literal, "{operation_state}") {
        match directory {
            Some(path) if !str::eq(path, "") => Ok(path),
            _ => Err("E_PLAN_BINDING: missing operation_state for registered argument"),
        }
    } else {
        Ok(endpoint_argument(literal, base, candidate))
    }
}

/// The runner's compiler protocol places its output argument at slot ten.
pub fn compiler_output(argv: &[String]) -> (output: Option<&String>)
    ensures match output {
        Some(arg) => argv@.len() > 10 && *arg == argv@[10],
        None => argv@.len() <= 10,
    },
{
    if argv.len() > 10 { Some(&argv[10]) } else { None }
}

pub fn compiler_directory<T>(directory: Option<T>, output_template: bool) -> (result: Option<T>)
    ensures result == if output_template { directory } else { None },
{
    if output_template { directory } else { None }
}

/// JSON and canonical hashing supply the ordered DELTA comparison and plan digest.
pub fn admit_impact(schema: &str, same_delta: bool) -> (result: Result<(), &'static str>)
    ensures
        (result is Ok) == (schema@ == "chrono-filemap-impact/v6"@ && same_delta),
        (result matches Err(e) ==> e@ == "E_IMPACT: identity"@),
{
    if str::eq(schema, "chrono-filemap-impact/v6") && same_delta {
        Ok(())
    } else {
        Err("E_IMPACT: identity")
    }
}

pub fn admit_plan_schema<F>(schema: &str, legacy_has_large_timeout: F) -> (result: Result<(), &'static str>)
where
    F: FnOnce() -> bool,
    requires legacy_has_large_timeout.requires(()),
    ensures
        schema@ == "chrono-execution-plan/v2"@ ==> result is Ok,
        schema@ != "chrono-execution-plan/v2"@ && schema@ != "chrono-execution-plan/v1"@
            ==> (result matches Err(e) && e@ == "E_PLAN_IDENTITY: unknown plan schema"@),
        schema@ == "chrono-execution-plan/v1"@ ==>
            exists|large: bool| #[trigger] legacy_has_large_timeout.ensures((), large) &&
                if large {
                    result matches Err(e) &&
                        e@ == "E_PLAN_IDENTITY: regenerate legacy plan from its exact timeout declarations"@
                } else { result is Ok },
{
    proof {
        reveal_strlit("chrono-execution-plan/v1");
        reveal_strlit("chrono-execution-plan/v2");
        assert("chrono-execution-plan/v1"@[23] != "chrono-execution-plan/v2"@[23]);
    }
    if str::eq(schema, "chrono-execution-plan/v2") { return Ok(()); }
    if !str::eq(schema, "chrono-execution-plan/v1") {
        return Err("E_PLAN_IDENTITY: unknown plan schema");
    }
    if legacy_has_large_timeout() {
        Err("E_PLAN_IDENTITY: regenerate legacy plan from its exact timeout declarations")
    } else {
        Ok(())
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 78604ffcc399b0f39e1bed58e47df47cb2cff712f16aff671172fe22214d0520 The sha2 implementation supplies digest bytes for the verified hex_pair encoder.
pub fn sha256(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let mut encoded = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        let (high, low) = hex_pair(byte);
        encoded.push(char::from(high));
        encoded.push(char::from(low));
    }
    encoded
}
/// Semantic JSON identities use RFC 8785 binary64 numbers. Execution bounds
/// provide their exact typed wire representation before this shared hash.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9de2a158262c7f27e0c956d7d0fbf34493780b917a19cd728712647f9c7a60f1 Convert arbitrary Serialize implementations to JSON before canonical hashing.
pub fn digest<T: serde::Serialize>(value: &T) -> Result<String, String> {
    let value = serde_json::to_value(value).map_err(|e| e.to_string())?;
    digest_value(value)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3c087676e9acceb37f6da76aa4aaa3dc8bf924579e45ce286968c08ded13387e Canonicalize JSON with serde_jcs before hashing the encoded bytes.
fn digest_value(mut value: Value) -> Result<String, String> {
    // verus-boundary d3b32840f74a761423272a09896f69411bb630ea37f186081de2fa694abc01ab Walk serde_json containers and convert numbers selected by normalize_integer through binary64.
    fn binary64(value: &mut Value) {
        match value {
            Value::Array(values) => values.iter_mut().for_each(binary64),
            Value::Object(fields) => fields.values_mut().for_each(binary64),
            Value::Number(n) if normalize_integer(n.as_u64(), n.as_i64()) => {
                *value = Value::from(n.as_f64().expect("finite JSON number"));
            }
            _ => {}
        }
    }
    binary64(&mut value);
    Ok(sha256(
        &serde_jcs::to_vec(&value).map_err(|e| e.to_string())?,
    ))
}

#[cfg(not(verus_keep_ghost))]
mod declarations;
#[cfg(not(verus_keep_ghost))]
pub mod verified_admission;
#[cfg(not(verus_keep_ghost))]
pub mod verified_bounds;
#[cfg(not(verus_keep_ghost))]
pub use declarations::{Plan, Scheduling};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

/// The declared method carried by each operation in the public route plan.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Method {
    pub owner: String,
    pub operation: String,
    pub tool: String,
    pub argv: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output_contract: Option<OutputContract>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Operation {
    pub method: Method,
    pub predecessors: BTreeSet<String>,
    #[serde(with = "crate::declarations::timeout_wire")]
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Execution {
    pub schema: String,
    pub identity: String,
    pub binding: Value,
    pub root: PathBuf,
    pub environment: BTreeMap<String, String>,
    pub selected: BTreeMap<String, Plan>,
    pub operations: Vec<Operation>,
    pub tools: BTreeMap<String, Tool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scheduling: Option<Scheduling>,
}
#[cfg(not(verus_keep_ghost))]
impl Execution {
    // verus-boundary 48186909c6bec43c7932b187549154796d5231aed3ef83ee306533361b51dbb2 Remove identity from serialized plan JSON and observe exact wire bounds for admit_plan_schema.
    fn digest(&self) -> Result<String, String> {
        let mut value = serde_json::to_value(self).map_err(|e| e.to_string())?;
        value.as_object_mut().unwrap().remove("identity");
        admit_plan_schema(&self.schema, || {
            use declarations::decimal_timeout;
            self.operations
                .iter()
                .any(|op| decimal_timeout(op.timeout_seconds))
                || self.selected.values().any(|plan| {
                    decimal_timeout(plan.timeout_seconds)
                        || plan
                            .operation_bounds
                            .values()
                            .any(|bounds| decimal_timeout(bounds.timeout_seconds))
                })
        })?;
        digest_value(value)
    }
    // verus-boundary 0ca57f8c0d612892ce799d40d631fd206aedf6562d212926bcc0e4bf3df12f22 Supply the canonical plan digest and native operation fields to plan_identity_matches and graph_step.
    fn validate_graph(&self) -> Result<(), String> {
        if !verified_admission::plan_identity_matches(&self.identity, &self.digest()?) {
            return Err("E_PLAN_IDENTITY".into());
        }
        let mut preceding = BTreeSet::new();
        for op in &self.operations {
            verified_admission::graph_step(
                &mut preceding,
                &op.predecessors,
                op.method.operation.clone(),
                verified_bounds::valid_execution_bounds(op.timeout_seconds, op.output_limit_bytes),
            )?;
        }
        Ok(())
    }
    // verus-boundary 3061bf4ccf3739273c05806e173833801d115f71f82eac2f59736ecc13083788 Bind the optional serialized scheduling policy to graph and dispatch validation.
    pub fn validate(&self) -> Result<(), String> {
        self.validate_graph()?;
        if let Some(policy) = &self.scheduling {
            policy.indices(&self.operations)?;
        }
        Ok(())
    }
    // verus-boundary e58775256945a4834ccf356db3f39d0a1f2344e8e92c8f57309812bb16edeb1c Replace policy on a validated native plan and reseal its wire identity before revalidation.
    pub fn with_scheduling(mut self, policy: Option<Scheduling>) -> Result<Self, String> {
        self.validate()?;
        self.schema = "chrono-execution-plan/v2".into();
        self.scheduling = policy;
        self.identity = self.digest()?;
        self.validate()?;
        Ok(self)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 778c2fab72cc965530850fb72e2bfbed892aba7ef2572c19d51e159299121c79 Project opaque request observations and effective inputs into the JSON binding.
pub fn binding(req: &Request, inputs: &Value) -> Value {
    json!({"base":req.base.commit,"base_tree":req.base.tree,"candidate":req.candidate.commit,"candidate_tree":req.candidate.tree,"registry":req.registries.digest,"context":req.context.sha256,"inputs":inputs,"entry":req.observations["entry"],"run":req.observations["run"],"operation_state":req.observations["report_path"].as_str().map(|path| operation_state_path(path, &req.observations["run"]))})
}
/// Keep operation originals beside the report selected by the existing owner.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ecfe0a98984d5a979f6cda5de6312ed1ab45d1bea24950b4a8a56cf2c8124cff Hash the JSON run value for operation_directory.
pub fn operation_state_path(report_path: &str, run: &Value) -> String {
    plan_query::operation_directory(
        report_path,
        &digest(run).expect("JSON run identity serializes"),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 53407d1483b8fda80020096c95197086759ddee4b7b31fa60c4cda11621f0b2b Read JSON coordinates for plan_argument and send compiler output templates to the binding owner.
pub fn expand(argv: &[String], binding: &Value) -> Result<Vec<String>, String> {
    let base = binding["base"].as_str().unwrap_or("");
    let candidate = binding["candidate"].as_str().unwrap_or("");
    let operation_state = binding["operation_state"].as_str();
    let args: Vec<String> = argv
        .iter()
        .map(|arg| plan_argument(arg, base, candidate, operation_state).map(str::to_owned))
        .collect::<Result<_, _>>()?;
    let directory = compiler_directory(
        operation_state,
        compiler_output(&args).is_some_and(|arg| arg.starts_with("{operation_state}/")),
    );
    if let Some(directory) = directory {
        return serde_json::from_value(evidence::compiler(
            json!({"operation":"bind","directory":directory,"argv":args}),
        )?)
        .map_err(|e| e.to_string());
    }
    Ok(args)
}
/// Merge explicit sequences into a DAG before observing tools or launching any command.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3d966b58344b2dc859db897eb486694bc6f3c0a3926267ce2f7d65009433cde2 Project Serde plan steps and borrowed methods through admit_method, merge_operation and order_operations with named diagnostics.
pub fn order(
    selected: &BTreeSet<String>,
    plans: &BTreeMap<String, Plan>,
    methods: &BTreeMap<String, Vec<Method>>,
    execute: &BTreeMap<String, String>,
) -> Result<(BTreeMap<String, Plan>, Vec<Operation>), String> {
    let mut operations = verified_admission::OperationGraph::new();
    let mut chosen = BTreeMap::new();
    for test in selected {
        let plan = verified_admission::required_declaration(plans.get(test), ())
            .map_err(|()| format!("E_ROUTE_MISSING: execution plan {test}"))?;
        let steps = plan.steps().map_err(|e| format!("{e}: {test}"))?;
        let action = verified_admission::required_declaration(execute.get(test), ())
            .map_err(|()| format!("E_ROUTE_MISSING: unique execute action for {test}"))?;
        if !verified_admission::contains_action(&plan.operations, action) {
            return Err(format!("E_EXECUTION_PLAN: {test} omits its execute action"));
        }
        let mut previous = None;
        for (id, bounds) in steps {
            let method = verified_admission::admit_method(id.as_str(), methods.get(id)).map_err(
                |issue| match issue {
                    verified_admission::MethodIssue::Missing => format!("E_ROUTE_MISSING: {id}"),
                    verified_admission::MethodIssue::Ambiguous => {
                        format!("E_ROUTE_AMBIGUOUS: {id}")
                    }
                },
            )?;
            if !verified_admission::merge_operation(
                &mut operations,
                id.to_owned(),
                (method, bounds.timeout_seconds, bounds.output_limit_bytes),
                previous,
            ) {
                return Err(format!("E_PLAN_BOUNDS: inconsistent shared operation {id}"));
            }
            previous = Some(id.to_owned());
        }
        chosen.insert(test.clone(), plan.clone());
    }
    let ordered = verified_admission::order_operations(operations)?
        .into_iter()
        .map(
            |(_, ((method, timeout_seconds, output_limit_bytes), predecessors))| Operation {
                method: method.clone(),
                predecessors,
                timeout_seconds,
                output_limit_bytes,
            },
        )
        .collect();
    Ok((chosen, ordered))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 82965803ff2bca66f60a45efa76333ec40d0f1e3026fe6091abf7ca2aad1b828 Bind the filesystem root and unscheduled caller inputs to the shared preparation entry.
pub fn prepare(
    root: &Path,
    binding: Value,
    selected: &BTreeSet<String>,
    plans: &BTreeMap<String, Plan>,
    methods: &BTreeMap<String, Vec<Method>>,
    execute: &BTreeMap<String, String>,
    declarations: &Value,
    environment: BTreeMap<String, String>,
    reused: &BTreeMap<String, Tool>,
) -> Result<Execution, String> {
    prepare_scheduled(
        root,
        binding,
        selected,
        plans,
        methods,
        execute,
        declarations,
        environment,
        reused,
        None,
        &mut BTreeMap::new(),
    )
}
/// Registered full/scoped callers share one preparation owner and process engine.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5647701aad38a382f47bdda6aafd3d79ea536277a1495f376e5145f1d2f6cc02 Supply JSON, path and probe observations to resolve_tool, retain_or_observe and checked_probe and serialize the original rejected tool.
pub fn prepare_scheduled(
    root: &Path,
    binding: Value,
    selected: &BTreeSet<String>,
    plans: &BTreeMap<String, Plan>,
    methods: &BTreeMap<String, Vec<Method>>,
    execute: &BTreeMap<String, String>,
    declarations: &Value,
    mut environment: BTreeMap<String, String>,
    reused: &BTreeMap<String, Tool>,
    scheduling: Option<Scheduling>,
    failure_outputs: &mut BTreeMap<String, Value>,
) -> Result<Execution, String> {
    #[cfg(unix)]
    environment.remove("CHRONO_PROCESS_FDS");
    let (selected, mut operations) = order(selected, plans, methods, execute)?;
    if let Some(policy) = &scheduling {
        policy.indices(&operations)?;
    }
    let root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let mut tools = BTreeMap::new();
    for op in &mut operations {
        op.method.argv = expand(&op.method.argv, &binding)?;
    }
    for op in &operations {
        let id = &op.method.tool;
        verified_admission::resolve_tool(&mut tools, id, || {
            let defs: Vec<_> = declarations
                .as_array()
                .ok_or("E_ROUTE_MISSING: tool declarations")?
                .iter()
                .filter(|t| t["id"] == *id)
                .collect();
            let Some(&t) = verified_admission::unique_action(&defs) else {
                return Err(format!("E_ROUTE_AMBIGUOUS: tool {id}"));
            };
            validate_declaration(t).map_err(|cause| {
                format!(
                    "{cause}: {} operation {} (tool {id})",
                    op.method.owner, op.method.operation
                )
            })?;
            let program = t["program"].as_str().ok_or("tool program")?;
            let argv: Vec<String> =
                serde_json::from_value(t["version_argv"].clone()).map_err(|e| e.to_string())?;
            let tool = verified_admission::retain_or_observe(reused.get(id).cloned(), || {
                evidence::tool(
                    &root,
                    program,
                    &argv,
                    &environment,
                    op.timeout_seconds,
                    op.output_limit_bytes,
                )
            })?;
            let checked =
                validate_tool_inner(&tool, program, &argv, &environment, &root, ToolUse::Live);
            let tool =
                verified_admission::checked_probe(tool, checked).map_err(|(tool, cause)| {
                    // Keep the original probe even though no executable plan can be admitted.
                    failure_outputs.insert("tools".into(), json!({(id): &tool}));
                    format!(
                        "{cause}: {} operation {} (tool {id})",
                        op.method.owner, op.method.operation
                    )
                })?;
            check_features(
                t,
                &tool,
                || {
                    consumers(&operations, id, |op| {
                        (&op.method.tool, &op.method.operation)
                    })
                },
                commands::query,
            )?;
            Ok(tool)
        })?;
    }
    let mut plan = Execution {
        schema: "chrono-execution-plan/v2".into(),
        identity: String::new(),
        binding,
        root,
        environment,
        selected,
        operations,
        tools,
        scheduling,
    };
    plan.identity = plan.digest()?;
    Ok(plan)
}
#[cfg(not(verus_keep_ghost))]
pub use verified_admission::process_success;

/// Construct the current global declaration graph without observing any business executable.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7ff3994efd0aca43060c7c4d966de44a5e161efb387305716729b11297c36bb7 Encode the ordered declaration graph at the original root and calculate its wire identity.
pub fn prepare_collection(
    root: &Path,
    binding: Value,
    selected: &BTreeSet<String>,
    plans: &BTreeMap<String, Plan>,
    methods: &BTreeMap<String, Vec<Method>>,
    execute: &BTreeMap<String, String>,
    environment: BTreeMap<String, String>,
) -> Result<Execution, String> {
    let (selected, mut operations) = order(selected, plans, methods, execute)?;
    for op in &mut operations {
        op.method.argv = expand(&op.method.argv, &binding)?;
    }
    let mut plan = Execution {
        schema: "chrono-execution-plan/v2".into(),
        identity: String::new(),
        binding,
        root: root.into(),
        environment,
        selected,
        operations,
        tools: BTreeMap::new(),
        scheduling: None,
    };
    plan.identity = plan.digest()?;
    Ok(plan)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary fa8438105089a515d4964f438be4bfa92fe49f6d488d3080cd017369f671be32 Supply recorded paths and environment to the retained branch of accept_tool_version.
pub fn validate_retained_tool(
    tool: &Tool,
    program: &str,
    argv: &[String],
    env: &BTreeMap<String, String>,
    root: &Path,
) -> Result<(), String> {
    validate_tool_inner(tool, program, argv, env, root, ToolUse::Retained)
}
#[cfg(not(verus_keep_ghost))]
enum ToolUse {
    Live,
    Retained,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 20ad6a8636017fb9a082342a1f2a85858a3d456834596a3fa50745ac1f58919b Project the allowed JSON declaration fields into version_constraint.
fn validate_declaration(declared: &Value) -> Result<(), String> {
    let fields = declared
        .as_object()
        .ok_or("E_TOOL_BINDING: tool declaration")?;
    Ok(version_constraint(fields.keys().any(|key| {
        !matches!(
            key.as_str(),
            "id" | "program" | "resolution" | "version_argv" | "version_requirements"
        )
    }))?)
}

/// Run the owner's pure version check only after validating the observed process.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 920bd58686c4e6e1836bf04142c66fbcfd895f743a82c493ea8b4bdd326ff1bb Transport feature_request inputs and project the tool-version JSON response for feature_response.
fn check_features<'a>(
    declaration: &Value,
    tool: &Tool,
    selected: impl FnOnce() -> Vec<&'a str>,
    query: impl FnOnce(&str, &Value) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let Some(requirements) = declaration.get("version_requirements") else {
        return Ok(());
    };
    let selected = selected();
    feature_request(selected.len(), requirements.as_array().map(Vec::len))?;
    let input =
        json!({"requirements":requirements,"consumers":selected,"stdout":tool.version.stdout});
    let result: Value =
        serde_json::from_slice(&query("tool-version-v1", &input)?).map_err(|e| e.to_string())?;
    feature_response(result.as_object().map(|m| m.len()), result["ok"].as_bool())?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary bc2b3f736621e4af3947b2a4b9f0e31daa6686aa13abd3a5b87731886d1a2c9d Supply filesystem, lossy stderr and process observations to retained_version_matches and accept_tool_version.
fn validate_tool_inner(
    tool: &Tool,
    program: &str,
    argv: &[String],
    env: &BTreeMap<String, String>,
    root: &Path,
    usage: ToolUse,
) -> Result<(), String> {
    let actual = &tool.version;
    process_success(actual).map_err(|e| {
        let mut message = format!("E_TOOL_BINDING: {e}");
        if live_failure_details(
            matches!(usage, ToolUse::Live),
            actual.exit_code,
            actual.failure.is_some(),
        ) {
            let stderr: String = String::from_utf8_lossy(&actual.stderr_bytes)
                .chars()
                .take(256)
                .collect();
            message.push_str(&format!(
                " (version probe exit {}, stderr {stderr:?})",
                actual.exit_code
            ));
            if let Some(failure) = &actual.failure {
                message.push_str(&format!(" {failure}"));
            }
        }
        message
    })?;
    let executable = tool.path.to_str().ok_or("tool path")?;
    let matches = verified_admission::retained_version_matches(
        verified_admission::VersionInvocation {
            absolute_path: tool.path.is_absolute(),
            same_basename: tool.path.file_name().and_then(|s| s.to_str()) == Some(&tool.basename),
            same_executable: actual.executable == tool.path,
            same_argv: verified_admission::invocation_matches(&actual.argv, executable, argv),
            same_directory: actual.cwd == root,
            same_environment: actual.environment == *env,
            same_stdout_bytes: actual.stdout.as_bytes() == actual.stdout_bytes,
        },
        &tool.program,
        program,
        &tool.sha256,
        &actual.sha256,
    );
    verified_admission::accept_tool_version(matches, matches!(usage, ToolUse::Live), || {
        fs::read(&tool.path)
            .map(|bytes| crate::sha256(&bytes))
            .is_ok_and(|digest| digest == tool.sha256)
    })?;
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7fcf86777a1c3ce1c9311a2eadda3bf44d1a648330e8f8db4d6d7ba0f374449f Resolve selected tool paths and Registration's effective candidate files for launcher_matches and admit_tool_origin.
pub fn tool_origin_matches(
    root: &Path,
    id: &str,
    program: &str,
    path: &Path,
    sha256: &str,
    config: &Value,
    observed: &Value,
    files: &Value,
) -> bool {
    let Some(inputs) = config["environment"]["inputs"].as_array() else {
        return false;
    };
    let present = |i: &Value| {
        i["presence"] == "present" && i.get("sha256").is_none() && i.get("length").is_none()
    };
    let mut origins = inputs.iter().filter(|i| {
        i.get("relative_to_tool").is_none()
            && i["location"].as_str().is_some_and(|p| root.join(p) == path)
    });
    let retained = origins
        .next()
        .map(|i| {
            origins.next().is_none()
                && present(i)
                && (root.join(program) == path
                    || (path.strip_prefix(root).is_err()
                        && path.file_name() == Some(Path::new(program).as_os_str())))
        })
        .or_else(|| {
            // prepare_scheduled already bound this ID to one declaration and checked the live probe.
            let name = program.strip_prefix(".chrono-harness/bin/")?;
            let mut members = inputs
                .iter()
                .filter(|i| i["relative_to_tool"] == id && i["location"] == name);
            let member = members.next()?;
            let file = member["id"].as_str().and_then(|key| observed.get(key));
            Some(verified_admission::launcher_matches(
                config["schema_version"] == 5
                    && !id.is_empty()
                    && members.next().is_none()
                    && present(member),
                root.join(program) == path
                    && path.file_name().and_then(|p| p.to_str()) == Some(name),
                file.is_some_and(|f| {
                    f["location"] == name
                        && f["presence"] == "present"
                        && f["length"].is_u64()
                        && f["sha256"].is_string()
                }),
                file.and_then(|f| f["sha256"].as_str()).unwrap_or_default(),
                sha256,
            ))
        });
    let candidate = path.strip_prefix(root).ok().map(|relative| {
        relative.to_str().is_some_and(|p| {
            files
                .as_array()
                .is_some_and(|v| v.iter().any(|f| f["path"] == p))
        })
    });
    // The plan already binds a unique declaration, observation and required features.
    let declared = Path::new(program);
    let system =
        path.is_absolute() && (declared == path || path.file_name() == Some(declared.as_os_str()));
    verified_admission::admit_tool_origin(retained, candidate, system)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ea393226ffef847cbbe3dcdc9bea05b576f0539537aacb1cb364e55d47db1bf5 Send the template and binding JSON to the installed invocation checker.
pub fn validate_invocation(
    root: &Path,
    entry: &Value,
    template: &[String],
    binding: &Value,
) -> Result<(), String> {
    let bytes = registration::runner(
        root,
        "check-invocation-v1",
        &json!({"mode":"template","root":root,
        "entry":entry,"argv":template,"binding":binding}),
    )?;
    serde_json::from_slice::<()>(&bytes).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary bcbe3f2c1fb345e7a7ab5620f39fc8d1beef122cd4d013ea5ce12e2f1503a1f0 Serialize the original request for the runner invocation checker.
fn canonical(req: &Request, config: &Value) -> Result<(), String> {
    let bytes = registration::runner(
        &req.candidate.root,
        "check-invocation-v1",
        &json!({"mode":"request","request":req,"config":config}),
    )?;
    serde_json::from_slice::<()>(&bytes).map_err(|e| e.to_string())
}

/// Validate the complete registered unit assignment before filtering a unit.
/// The full route owns this check so projects receives an already ordered,
/// contribution-sized plan and cannot make a selector hide a global cycle or
/// replacement obligation.
#[cfg(not(verus_keep_ghost))]
// verus-boundary fa67551b0ba3e939a84fea1da027dc11cb26452b9bfbe43bbba59a681e0df203 Decode registered units for route_scope and map select errors to the original request ID.
fn unit_selection(
    req: &Request,
    selected: &BTreeSet<String>,
    plans: &BTreeMap<String, Plan>,
) -> Result<BTreeSet<String>, String> {
    let (unit, collection) = protocol::route_scope(&req.scope);
    if unit.is_none() && !collection {
        return Ok(selected.clone());
    };
    let definitions = validate_unit_assignments(&req.observations["execution_units"], plans)?;
    match unit {
        Some(unit) => crate::units::select(unit.as_bytes(), definitions.get(unit), selected)
            .map_err(|error| match error {
                units::SelectionError::InvalidId => {
                    format!("E_UNIT_ASSIGNMENT: invalid CI unit ID: {unit:?}")
                }
                units::SelectionError::Unregistered => {
                    "E_UNIT_ASSIGNMENT: unregistered CI unit".to_owned()
                }
            }),
        None => Ok(selected.clone()),
    }
}

/// Validate the explicit assignment independently of invocation or SDK acquisition.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3183d8b46ba977c0aab4f2c23e3bea369642acda4e53a54396723082c337fb9e Project Serde unit declarations and operation membership into assignments.
pub fn validate_unit_assignments(
    block: &Value,
    plans: &BTreeMap<String, Plan>,
) -> Result<BTreeMap<String, crate::units::Unit>, String> {
    let units = block["units"]
        .as_object()
        .ok_or("E_UNIT_ASSIGNMENT: missing execution_units")?;
    let mut definitions = BTreeMap::new();
    for (name, value) in units {
        let unit: crate::units::Unit =
            serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
        definitions.insert(name.clone(), unit);
    }
    let mut operation_sets = BTreeMap::<String, BTreeSet<String>>::new();
    for (name, unit) in &definitions {
        for test in &unit.tests {
            let plan = plans
                .get(test)
                .ok_or_else(|| format!("E_UNIT_ASSIGNMENT: unknown plan {test}"))?;
            for operation in &plan.operations {
                operation_sets
                    .entry(operation.clone())
                    .or_default()
                    .insert(name.clone());
            }
        }
    }
    let shared: BTreeMap<String, Vec<String>> =
        serde_json::from_value(block["shared_operations"].clone()).map_err(|e| e.to_string())?;
    let plan_ids = plans.keys().cloned().collect();
    crate::units::assignments(&definitions, &plan_ids, &shared, &operation_sets)
        .map_err(|e| format!("E_UNIT_ASSIGNMENT: {e}"))?;
    Ok(definitions)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Receipt {
    pub plan: String,
    pub operation: String,
    pub method: String,
    #[serde(serialize_with = "crate::declarations::timeout_wire::observation")]
    pub process: ProcessResult,
    pub compiler_dependency: Option<Result<Vec<u8>, String>>,
    pub compiler_artifact: Option<Result<CompiledArtifact, String>>,
    pub digest: String,
}

#[cfg(not(verus_keep_ghost))]
impl Receipt {
    // verus-boundary 16428cd8ad3ee4eac78b1f0c25de1f9e4557baabdff6b102ae7d10df8d01f5fe Remove the self-referential digest field from serialized receipt JSON for canonical hashing.
    fn identity(&self) -> Result<String, String> {
        let mut v = serde_json::to_value(self).map_err(|e| e.to_string())?;
        v.as_object_mut().unwrap().remove("digest");
        digest_value(v)
    }
}
/// Compare actual producer observations, never populate missing observations from a plan.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e8de217ae1525bb14db696f96d49fd514389702d281e26c42c99f6e0d7d1d642 Validate the serialized plan identity before comparing a supplied native receipt.
pub fn compare(plan: &Execution, op: &Operation, receipt: Option<&Receipt>) -> Result<(), String> {
    plan.validate()?;
    compare_validated(plan, op, receipt)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1ae2e06a314e9027654fce04690ee88f472860c92513549edb3441ed42d562aa Project a retained tool and native execution coordinates into the shared receipt reader.
fn compare_validated(
    plan: &Execution,
    op: &Operation,
    receipt: Option<&Receipt>,
) -> Result<(), String> {
    compare_operation_receipt(
        &plan.identity,
        &plan.root,
        &plan.environment,
        op,
        plan.tools.get(&op.method.tool),
        receipt,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6c6ebf02790656e13110ed9ae206abf1b0bd99dd19fcf7f4613cc060181d0622 Supply paths, streams and compiler observations to receipt_sources, invocation_matches, receipt_checks and finish_receipt.
fn compare_operation_receipt(
    plan_identity: &String,
    root: &Path,
    environment: &BTreeMap<String, String>,
    op: &Operation,
    tool: Option<&Tool>,
    receipt: Option<&Receipt>,
) -> Result<(), String> {
    let problem = |code: &str, message: &str| {
        format!(
            "{code}: {} operation {} ({}): {message}",
            op.method.owner, op.method.operation, op.method.tool
        )
    };
    let (r, tool) =
        verified_admission::receipt_sources(receipt, tool).map_err(|source| match source {
            verified_admission::MissingSource::Receipt => {
                problem("E_ROUTE_MISSING", "missing execution receipt")
            }
            verified_admission::MissingSource::Tool => problem("E_TOOL_BINDING", "missing tool"),
        })?;
    let p = &r.process;
    if !verified_admission::invocation_matches(
        &p.argv,
        tool.path.to_str().ok_or("tool path")?,
        &op.method.argv,
    ) {
        return Err(problem("E_RECEIPT_MISMATCH", "invocation arguments differ"));
    }
    let valid = verified_admission::receipt_checks(
        verified_admission::receipt_target_matches(
            &r.plan,
            plan_identity,
            &r.operation,
            &op.method.operation,
        ),
        || {
            verified_admission::receipt_seal_matches(
                &r.method,
                digest(&op.method),
                &r.digest,
                || r.identity(),
            )
        },
        verified_admission::receipt_tool_matches(
            p.cwd == root && p.executable == tool.path,
            &p.sha256,
            &tool.sha256,
        ),
        || {
            verified_admission::receipt_input_matches(
                &p.environment == environment,
                &p.environment_digest,
                || digest(environment),
                &p.stdin_sha256,
                || crate::sha256(&[]),
            )
        },
        verified_admission::output_sizes_fit(
            p.stdout_bytes.len(),
            p.stderr_bytes.len(),
            op.output_limit_bytes,
        ),
        || {
            verified_admission::stream_matches(
                &p.stdout_sha256,
                &crate::sha256(&p.stdout_bytes),
                p.stdout == String::from_utf8_lossy(&p.stdout_bytes),
            )
        },
        || {
            verified_admission::stream_matches(
                &p.stderr_sha256,
                &crate::sha256(&p.stderr_bytes),
                p.stderr == String::from_utf8_lossy(&p.stderr_bytes),
            )
        },
    );
    verified_admission::finish_receipt(
        valid,
        op.method.output_contract.is_some(),
        r.compiler_dependency.is_some(),
        r.compiler_artifact.is_some(),
        || {
            problem(
                "E_RECEIPT_MISMATCH",
                "plan/method/tool/cwd/input/environment/output",
            )
        },
        || {
            evidence::compiler(json!({
                "operation":"check","contract":op.method.output_contract,"stdout":p.stdout_bytes,
                "argv":op.method.argv,"exit":p.exit_code,"process_failed":p.failure.is_some(),
                "dependency":r.compiler_dependency,"limit":op.output_limit_bytes,
                "artifact":r.compiler_artifact
            }))
            .map(|_| ())
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 22e9194be06a40c2013197b99a4e7dc024961a96c8fd4978eb60e1d3b3ce7257 Project the registration iterator into a map of unique_action results.
fn unique_actions(
    bindings: impl IntoIterator<Item = (String, Vec<String>)>,
) -> BTreeMap<String, String> {
    bindings
        .into_iter()
        .filter_map(|(id, operations)| {
            verified_admission::unique_action(&operations).map(|operation| (id, operation.clone()))
        })
        .collect()
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary be5d63310cabe84f85ad7f7d3326598b6d886522d083a78f33e54005181158c6 Decode the judge envelope and serialize verdict, retained observations and findings.
pub fn judge(input: impl std::io::Read) -> Result<Value, String> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Envelope {
        request: Request,
    }
    let envelope: Envelope = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let mut git = Value::Null;
    let mut outputs = BTreeMap::new();
    let result = evaluate(&envelope.request, &mut git, &mut outputs);
    let (status, mut outputs, failure) = verdict(result, outputs);
    let findings: Vec<_> = failure
        .into_iter()
        .map(|message| {
            json!({"code":message.split(':').next().unwrap_or("E_ROUTES"),
            "level":"error","message":message,"delta_refs":["/request"],"causes":[]})
        })
        .collect();
    if !git.is_null() {
        outputs.insert("git_facts".into(), git);
    }
    Ok(json!({"status":status,"findings":findings,"outputs":outputs}))
}

#[cfg(not(verus_keep_ghost))]
mod impact;
#[cfg(not(verus_keep_ghost))]
pub mod plan_query;
#[cfg(not(verus_keep_ghost))]
mod registration;
#[cfg(not(verus_keep_ghost))]
pub mod selection;
#[cfg(not(verus_keep_ghost))]
pub mod source_plan;

#[cfg(not(verus_keep_ghost))]
// verus-boundary bd7788cc9852e8199c5842bb87bc3319df80cf7d4107f26ad4f110260501c5ce Decode artifact path strings from the host JSON configuration.
fn artifact_directories(config: &Value) -> Result<Vec<&str>, String> {
    config["artifacts"]
        .as_array()
        .ok_or("missing artifact declarations")?
        .iter()
        .map(|row| {
            row["path"]
                .as_str()
                .ok_or_else(|| "invalid artifact path".to_owned())
        })
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 268954895572e5dc09c6d34456f4e8306e4215578d89b0cb25d3f3cf5842666e Bind Registration, FILEMAP, source coverage and tool observations to admission, global_selection, finish_coverage and prepare_for_scope.
fn evaluate(
    req: &Request,
    git: &mut Value,
    failure_outputs: &mut BTreeMap<String, Value>,
) -> Result<BTreeMap<String, Value>, String> {
    let views = registration::views(req, git)?;
    let old = views.base;
    let r = views.candidate;
    let view = views.registration_view;
    canonical(req, &r.config)?;
    let methods = views.methods?;
    verified_admission::admit_methods(&methods)?;
    let env = serde_json::from_value(req.observations["environment"]["effective"].clone())
        .map_err(|e| e.to_string())?;
    let impact = impact::decode(
        &req.impact,
        &r.config["protocol"],
        &env,
        |command, input| commands::run(&req.candidate.root, command, input),
    )?;
    admit_impact(&impact.schema, impact.delta == req.delta)?;
    let selected = global_selection(
        impact.tests,
        impact.retired_tests,
        |tests| tests.into_iter().collect(),
        |tests, retired| {
            selection::choose(
                &req.judge_id,
                json!({"mode":"view","view":view,"config":req.config_path}),
                None,
                tests,
                retired,
                |op, input| registration::query(&req.candidate.root, op, input),
            )
        },
    )?;
    let inputs = registration::effective_inputs(req, &view, &selected)?;
    let reused = views.reused?;
    let global_plans = views.plans?;
    let actions = unique_actions(views.test_operations);
    let (global_chosen, global_operations) = order(&selected, &global_plans, &methods, &actions)?;
    let old_outputs = artifact_directories(&old.config)?
        .into_iter()
        .map(str::to_owned)
        .collect();
    let outputs = artifact_directories(&r.config)?
        .into_iter()
        .map(str::to_owned)
        .collect();
    let previous = source_plan::Endpoint {
        commit: req.base.commit.clone(),
        filemap: old.filemap,
        projects: old.projects,
        artifacts: old_outputs,
    };
    let candidate = source_plan::Endpoint {
        commit: req.candidate.commit.clone(),
        filemap: r.filemap,
        projects: r.projects,
        artifacts: outputs,
    };
    let coverage = source_plan::coverage(
        |op, value| registration::runner(&req.candidate.root, op, value),
        None,
        Some(&previous),
        &candidate,
        &impact.reached,
        &methods,
        &global_operations,
        json!({"mode":"request","request":req}),
    )?;
    let observed = !coverage.git_facts.is_null();
    source_plan::finish_coverage(coverage, observed, |facts| {
        registration::append_source_facts(git, facts)
    })?;
    let global_selected = selected.clone();
    let selected = unit_selection(req, &selected, &global_plans)?;
    let scheduling = views.scheduling?;
    let plan = prepare_for_scope(
        protocol::route_scope(&req.scope).1,
        (env, scheduling),
        |(env, scheduling)| {
            prepare_collection(
                &req.candidate.root,
                binding(req, &inputs),
                &selected,
                &global_plans,
                &methods,
                &actions,
                env,
            )?
            .with_scheduling(scheduling)
        },
        |(env, scheduling)| {
            prepare_scheduled(
                &req.candidate.root,
                binding(req, &inputs),
                &selected,
                &global_plans,
                &methods,
                &actions,
                &r.config["tools"],
                env,
                &reused,
                scheduling,
                failure_outputs,
            )
        },
    )?;
    for (id, tool) in &plan.tools {
        if !tool_origin_matches(
            &req.candidate.root,
            id,
            &tool.program,
            &tool.path,
            &tool.sha256,
            &r.config,
            &inputs["endpoints"]["candidate"]["files"],
            &candidate.filemap["files"],
        ) {
            return Err(format!("E_INPUT_UNDECLARED: tool {}", tool.path.display()));
        }
    }
    let judge_registry = r.config["registries"]["judges"]
        .as_str()
        .ok_or("judge registry path")?;
    let judges = &view["candidate"][judge_registry]["judges"];
    let needs_forwarding = |field, output: &Value| {
        impact::needs_forwarding(&req.judge_id, field, output, &req.prior_results, judges)
    };
    let forward_impact = needs_forwarding("impact", &req.impact);
    let forward_view = needs_forwarding("registration_view", &view);
    let mut outputs = BTreeMap::from([
        (
            "execution_plan".into(),
            serde_json::to_value(&plan).unwrap(),
        ),
        (
            "global_graph".into(),
            json!({"schema":"chrono-global-operation-graph/v1","selected":global_chosen,"operations":global_operations}),
        ),
        (
            "global_selected".into(),
            serde_json::to_value(&global_selected).unwrap(),
        ),
        ("tools".into(), serde_json::to_value(&plan.tools).unwrap()),
        ("effective_inputs".into(), inputs),
    ]);
    if forward_view {
        outputs.insert("registration_view".into(), view);
    }
    if forward_impact {
        outputs.insert("impact".into(), req.impact.clone());
    }
    Ok(outputs)
}

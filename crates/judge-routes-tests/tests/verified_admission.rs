//! Independent examples and universal boundary checks for admitted route operations.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use chrono_judge_routes::verified_admission as policy;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
#[path = "../../judge-routes/src/verified_admission.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

#[path = "support/process.rs"]
mod fixture_process;

#[cfg(verus_keep_ghost)]
mod routes;

#[path = "../examples/release_observation.rs"]
mod release_observation;

#[cfg(not(verus_keep_ghost))]
#[test]
fn feature_consumers_retain_only_the_target_tools_plan_order() {
    let rows = [("build", "third"), ("verify", "second"), ("build", "first")];
    let names = library::consumers(&rows, "build", |row| *row);
    assert_eq!(names, ["third", "first"]);
    assert!(library::consumers(&rows, "unused", |row| *row).is_empty());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn object_ids_and_stage_bindings_are_unambiguous() {
    use library::plan_query::{check_candidate, native_entry, stage_allowed, valid_owner};
    use library::source_plan::valid_object_id;
    for n in [0, 39, 40, 41, 63, 64, 65] {
        let id = vec![b'a'; n];
        assert_eq!(valid_object_id(&id, true), n == 40 || n == 64);
        assert_eq!(valid_object_id(&id, false), n == 64);
        assert!(check_candidate(&id, false).is_err());
    }
    for bad in [b'A', b'g', b'/', 0, 255] {
        let mut id = [b'0'; 40];
        id[39] = bad;
        assert!(check_candidate(&id, true).is_err());
    }
    assert!(valid_owner(b"owner-9"));
    assert!(!valid_owner(b"") && !valid_owner(b"X") && !valid_owner(b"a_b"));
    assert!(native_entry("check", "chrono-harness", true));
    assert!(!native_entry("check", "other", true));
    assert!(!native_entry("check", "chrono-harness", false));
    assert!(!stage_allowed(true, false, false));
    assert!(!stage_allowed(false, true, false));
    assert!(!stage_allowed(false, false, true));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn receipt_sources_and_compiler_evidence_preserve_error_order() {
    use policy::{MissingSource, finish_receipt, receipt_sources};

    let receipt = 3u8;
    let tool = 7u8;
    assert_eq!(
        receipt_sources::<u8, u8>(None, None),
        Err(MissingSource::Receipt)
    );
    assert_eq!(
        receipt_sources::<u8, u8>(None, Some(&tool)),
        Err(MissingSource::Receipt)
    );
    assert_eq!(
        receipt_sources::<u8, u8>(Some(&receipt), None),
        Err(MissingSource::Tool)
    );
    assert_eq!(
        receipt_sources(Some(&receipt), Some(&tool)),
        Ok((&receipt, &tool))
    );
    for mask in 0..8 {
        let (contract, dependency, artifact) = (mask & 1 != 0, mask & 2 != 0, mask & 4 != 0);
        for (valid, expected) in [(Err(1), Err(1)), (Ok(false), Err(2))] {
            let result = finish_receipt(valid, contract, dependency, artifact, || 2, || panic!());
            assert_eq!(result, expected);
        }
        let mut calls = 0;
        let result = finish_receipt(
            Ok(true),
            contract,
            dependency,
            artifact,
            || panic!(),
            || {
                calls += 1;
                Err(3)
            },
        );
        assert_eq!(result, if mask == 0 { Ok(()) } else { Err(3) });
        assert_eq!(calls, i32::from(mask != 0));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn receipt_rejection_preserves_the_first_error_and_skips_later_hashes() {
    use policy::{invocation_matches, receipt_checks};
    let args = vec![String::from("a"), String::from("b")];
    let mut actual = vec![String::from("exe"), String::from("a"), String::from("b")];
    assert!(invocation_matches(&actual, "exe", &args));
    actual.swap(1, 2);
    assert!(!invocation_matches(&actual, "exe", &args));
    let error = receipt_checks(
        true,
        || Err("seal"),
        true,
        || panic!(),
        true,
        || panic!(),
        || panic!(),
    );
    assert_eq!(error, Err("seal"));
    let streams = receipt_checks(
        true,
        || Ok::<_, ()>(true),
        true,
        || Ok(true),
        true,
        || false,
        || panic!(),
    );
    assert_eq!(streams, Ok(false));
    let bad_stderr = receipt_checks(
        true,
        || Ok::<_, ()>(true),
        true,
        || Ok(true),
        true,
        || true,
        || false,
    );
    assert_eq!(bad_stderr, Ok(false));
}

verus! {
#[cfg(verus_keep_ghost)]
fn usage_language_examples() {
    let zh = policy::cli::chinese_usage("zh_CN");
    let tag = policy::cli::chinese_usage("zh-CN");
    let fallback = policy::cli::chinese_usage("");
    let other = policy::cli::chinese_usage("en_US");
    assert(zh && tag && !fallback && !other);
}

pub fn release_workflow() -> &'static str {
    include_str!("../../../.github/workflows/release.yml")
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_build_exercises_the_binary_before_upload() {
    let workflow: serde_yaml::Value = serde_yaml::from_str(release_workflow()).unwrap();
    let steps = workflow["jobs"]["build"]["steps"].as_sequence().unwrap();
    let upload = steps
        .iter()
        .position(|step| {
            step["uses"]
                .as_str()
                .is_some_and(|name| name.starts_with("actions/upload-artifact@"))
        })
        .expect("release artifact upload");
    let command = "cargo run --quiet --release --locked --manifest-path crates/judge-routes-tests/Cargo.toml --example release_observation -- --build";
    let observer = steps[..upload]
        .iter()
        .find(|step| {
            step["run"]
                .as_str()
                .is_some_and(|run| run.lines().any(|line| line.trim() == command))
        })
        .expect("run the locked release observer before upload");
    assert_eq!(observer["env"]["PLATFORM"], "${{ matrix.platform }}");
    assert!(
        observer.get("if").is_none(),
        "exercise all release platforms"
    );
}

#[cfg(not(verus_keep_ghost))]
use chrono_judge_routes as library;
#[cfg(not(verus_keep_ghost))]
use chrono_judge_routes::source_plan::{Reply, bind_coverage_reply};

#[cfg(not(verus_keep_ghost))]
#[test]
fn source_observations_precede_coverage_errors() {
    use chrono_judge_routes::source_plan::finish_coverage;
    for observed in [false, true] {
        for error in [None, Some("coverage".to_owned())] {
            for append_error in [false, true] {
                let mut recorded = Vec::new();
                let reply = Reply {
                    previous: Some("base".into()),
                    candidate: "candidate".into(),
                    git_facts: 27,
                    error: error.clone(),
                };
                let result = finish_coverage(reply, observed, |facts| {
                    recorded.push(facts);
                    if append_error {
                        Err("binding".to_owned())
                    } else {
                        Ok(())
                    }
                });
                assert_eq!(recorded, if observed { vec![27] } else { vec![] });
                let expected = if observed && append_error {
                    Some("binding".to_owned())
                } else {
                    error.clone()
                };
                assert_eq!(result.err(), expected);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn first_registration_coordinates_require_observed_git_and_no_existing_registry() {
    use chrono_judge_routes::source_plan::query_with;
    use serde_json::{Value, json};

    let head = "b".repeat(40);
    let endpoint = json!({"commit":head,"filemap":{},"projects":{},"artifacts":[]});
    let git = json!({"config":"config.json","git_facts":{"environment":{}}});
    let adoption = json!({"base":"a".repeat(40),"profile":"ci/check.json"});
    let mut request = json!({"previous":null,"candidate":endpoint,"affected":[],"methods":{},
        "operations":[],"git":git});
    for first in [false, true] {
        if first {
            request["adoption"] = adoption.clone();
        }
        let reply = query_with(request.to_string().as_bytes(), |op, input| {
            assert_eq!(op, "source-coverage-v1");
            assert_eq!(input.get("adoption"), first.then_some(&adoption));
            assert!(input["previous"].is_null());
            assert_eq!(input["git"]["mode"], "observed");
            assert_eq!(input["git"]["observations"]["git_facts"], git["git_facts"]);
            Ok(
                json!({"previous":null,"candidate":head,"git_facts":null,"error":null})
                    .to_string()
                    .into_bytes(),
            )
        })
        .unwrap();
        assert!(reply["previous"].is_null());
    }
    for (key, bad) in [
        ("previous", endpoint),
        ("git", Value::Null),
        ("git", json!({"config":"config.json","git_facts":null})),
        ("adoption", json!({"base":"dev","profile":"ci/check.json"})),
        (
            "adoption",
            json!({"base":"a".repeat(40),"profile":"../check.json"}),
        ),
        (
            "adoption",
            json!({"base":"a".repeat(40),"profile":"ci/check.json","extra":true}),
        ),
    ] {
        let mut invalid = request.clone();
        invalid[key] = bad;
        assert!(
            query_with(invalid.to_string().as_bytes(), |_, _| panic!(
                "invalid request reached runner"
            ))
            .is_err()
        );
    }
}

#[cfg(verus_keep_ghost)]
use policy::library;
#[cfg(verus_keep_ghost)]
use policy::source_plan::{Reply, bind_coverage_reply};

#[rustfmt::skip]
#[path = "../../../.chrono-harness/ci/host_adapters.rs"]
mod host_adapters;

verus! {

#[cfg_attr(not(verus_keep_ghost), test)]
fn cargo_fixture_path_or_binary_sibling() {
    let absolute = "/build/profile/chrono-judge-routes-test-tool";
    let cargo = fixture_process::fixture_target(Some(absolute));
    if !str::eq(cargo, absolute) { panic!("expected Cargo's target"); }
    let sibling = fixture_process::fixture_target(None);
    if !str::eq(sibling, "chrono-judge-routes-test-tool") { panic!("expected sibling"); }
}

/// The deployed check is an input of this proof and its native consumer.
pub fn native_check_script() -> &'static str {
    include_str!("../../../check.sh")
}

pub fn native_check_recipe() -> &'static str {
    include_str!("../../../.chrono-harness/ci/native-check.json")
}

#[cfg(verus_keep_ghost)]
fn scoped_run_requires_an_original_run_and_a_derived_directory(
    report: &str, digest: &str, identity: &u64,
) {
    let original = policy::plan_query::scoped_run(false, Some(identity));
    assert(original == Ok::<&u64, &'static str>(identity));
    let absent = policy::plan_query::scoped_run::<u64>(false, None);
    assert(absent matches Err(e) && e@ == "E_PLAN_BINDING: missing scoped run identity"@);
    let supplied = policy::plan_query::scoped_run::<u64>(true, None);
    let both = policy::plan_query::scoped_run(true, Some(identity));
    assert(supplied matches Err(e) && e@ == "E_PLAN_BINDING: operation_state is derived from the report"@);
    assert(both matches Err(e) && e@ == "E_PLAN_BINDING: operation_state is derived from the report"@);
    let state = policy::plan_query::operation_directory(report, digest);
    assert(state@ == report@ + ".operations-"@ + digest@);
}

fn check_coverage_reply(previous: Option<&str>, candidate: &str, old: Option<String>,
    reported: String, facts: u8, error: Option<String>) {
    let previous_equal = match (previous, &old) {
        (Some(wanted), Some(seen)) => wanted.to_string() == *seen,
        _ => previous.is_none() && old.is_none(),
    };
    let candidate_equal = candidate.to_string() == reported;
    let reply = Reply { previous: old, candidate: reported, git_facts: facts, error };
    let result = bind_coverage_reply(previous, candidate, reply);
    match result {
        Ok(kept) => {
            expect(candidate_equal && previous_equal);
            expect(kept.git_facts == facts);
            assert(kept.previous == old && kept.candidate == reported && kept.error == error);
        },
        Err(reason) => {
            expect(!candidate_equal || !previous_equal);
            expect(reason.to_string() == "E_GIT_FACTS: source coverage endpoint identity mismatch".to_string());
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn coverage_replies_keep_matching_endpoints_and_reject_replacements_or_omissions() {
    check_coverage_reply(None, "head", None, "head".to_string(), 0, None);
    check_coverage_reply(Some("base"), "head", Some("base".to_string()), "head".to_string(),
        255, Some("coverage error".to_string()));
    check_coverage_reply(None, "head", Some("base".to_string()), "head".to_string(), 1, None);
    check_coverage_reply(Some("base"), "head", None, "head".to_string(), 2, None);
    check_coverage_reply(Some("base"), "head", Some("wrong".to_string()), "head".to_string(), 3, None);
    check_coverage_reply(Some("base"), "head", Some("base".to_string()), "other".to_string(), 4, None);
    check_coverage_reply(Some("base"), "head", Some("wrong".to_string()), "other".to_string(), 5, None);
}

#[cfg(verus_keep_ghost)]
fn documented_commands_and_arity(name: &str, extra: bool) {
    use policy::cli::{command, Query, Command};
    let result = command(name, extra);
    proof {
        let named = name@ == "evaluate-routes-v1"@
            || name@ == "global-selection"@
            || name@ == "collected-selection-v1"@
            || name@ == "check-plan-receipts-v1"@
            || name@ == "check-operation-receipt-v1"@
            || name@ == "plan-context-v1"@
            || name@ == "collection-plan-v1"@
            || name@ == "full-operations-v1"@
            || name@ == "source-plan-v1"@
            || name@ == "check-unit-assignments-v1"@
            || name@ == "unit-declarations-v1"@
            || name@ == "retained-tool-v1"@
            || name@ == "check-plan-v1"@
            || name@ == "dispatch-plan-v1"@
            || name@ == "plan-concepts-v1"@
            || name@ == "check-scoped-plan-v1"@
            || name@ == "scoped-operations-v1"@
            || name@ == "prepare-scoped-plan-v1"@;
        assert((result is Version) == (name@ == "--version"@ && !extra));
        assert((result is Judge) == (!named && (name@ != "--version"@ || extra)));
        assert((result is Usage) == (named && extra));
        assert((result is Query) == (named && !extra));
        let observed = result;
        if let Command::Query(query) = observed {
            match query {
                Query::Evaluate => assert(name@ == "evaluate-routes-v1"@),
                Query::GlobalSelection => assert(name@ == "global-selection"@),
                Query::CollectedSelection => assert(name@ == "collected-selection-v1"@),
                Query::PlanReceipts => assert(name@ == "check-plan-receipts-v1"@),
                Query::OperationReceipt => assert(name@ == "check-operation-receipt-v1"@),
                Query::PlanContext => assert(name@ == "plan-context-v1"@),
                Query::CollectionPlan => assert(name@ == "collection-plan-v1"@),
                Query::FullOperations => assert(name@ == "full-operations-v1"@),
                Query::SourcePlan => assert(name@ == "source-plan-v1"@),
                Query::UnitAssignments => assert(name@ == "check-unit-assignments-v1"@),
                Query::UnitDeclarations => assert(name@ == "unit-declarations-v1"@),
                Query::RetainedTool => assert(name@ == "retained-tool-v1"@),
                Query::CheckPlan => assert(name@ == "check-plan-v1"@),
                Query::DispatchPlan => assert(name@ == "dispatch-plan-v1"@),
                Query::PlanConcepts => assert(name@ == "plan-concepts-v1"@),
                Query::ScopedPlan => assert(name@ == "check-scoped-plan-v1"@),
                Query::ScopedOperations => assert(name@ == "scoped-operations-v1"@),
                Query::PrepareScopedPlan => assert(name@ == "prepare-scoped-plan-v1"@),
            }
        }
    }
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn release_accepts_the_expected_observations_only() {
    let accepted = release_observation::accepts(2, 4, Some(1), true);
    assert(accepted);
    let refused_1 = release_observation::accepts(0, 4, Some(1), true);
    assert(!refused_1);
    let refused_2 = release_observation::accepts(2, 0, Some(1), true);
    assert(!refused_2);
    let refused_3 = release_observation::accepts(2, 4, None, true);
    assert(!refused_3);
    let refused_4 = release_observation::accepts(2, 4, Some(2), true);
    assert(!refused_4);
    let refused_5 = release_observation::accepts(2, 4, Some(1), false);
    assert(!refused_5);
}


/// The same real stdout and stderr may occur with either request-write outcome.
fn required_runner_response(success: bool, raw: Vec<u8>, err: Vec<u8>, sent: Result<(), String>) {
    let ghost out = raw@;
    let ghost diagnostic = err@;
    let ghost wrote = sent;
    match policy::runner_response(success, raw, err, sent) {
        Ok(bytes) => { proof { assert(success && wrote is Ok && bytes@ == out); } }
        Err(policy::RunnerError::ExitStatus) => {
            proof { assert(!success && diagnostic.len() == 0); }
        }
        Err(policy::RunnerError::Diagnostic(bytes)) => {
            proof { assert(!success && diagnostic.len() > 0 && bytes@ == diagnostic); }
        }
        Err(policy::RunnerError::Request(message)) => {
            proof { assert(success && wrote == Err::<(), String>(message)); }
        }
    }
}


fn expect(value: bool)
    requires value,
{ if !value { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn route_impact_preserves_original_schema_and_delta_admission() {
    proof {
        reveal_strlit("chrono-filemap-impact/v6");
        reveal_strlit("chrono-filemap-impact/v5");
        assert("chrono-filemap-impact/v6"@[23] != "chrono-filemap-impact/v5"@[23]);
    }
    let accepted = library::admit_impact("chrono-filemap-impact/v6", true);
    let wrong_delta = library::admit_impact("chrono-filemap-impact/v6", false);
    let wrong_schema = library::admit_impact("chrono-filemap-impact/v5", true);
    let both = library::admit_impact("chrono-filemap-impact/v5", false);
    expect(accepted.is_ok());
    expect(wrong_delta.is_err());
    expect(wrong_schema.is_err());
    expect(both.is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_coordinates_expand_only_complete_endpoint_arguments() {
    proof {
        reveal_strlit("{base}");
        reveal_strlit("{candidate}");
        reveal_strlit("before");
        reveal_strlit("after");
        reveal_strlit("prefix{candidate}");
        assert("{base}"@.len() != "{candidate}"@.len());
        assert("prefix{candidate}"@.len() != "{base}"@.len());
        assert("prefix{candidate}"@.len() != "{candidate}"@.len());
    }
    let base = library::endpoint_argument("{base}", "before", "after");
    let candidate = library::endpoint_argument("{candidate}", "before", "after");
    let literal = library::endpoint_argument("prefix{candidate}", "before", "after");
    expect(base.to_string() == "before".to_string());
    expect(candidate.to_string() == "after".to_string());
    expect(literal.to_string() == "prefix{candidate}".to_string());
    let directory = library::compiler_directory(Some(7u8), true);
    let no_template = library::compiler_directory(Some(7u8), false);
    let no_directory = library::compiler_directory::<u8>(None, true);
    expect(directory == Some(7u8));
    expect(no_template.is_none());
    expect(no_directory.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn consumers_receive_only_the_bound_operation_directory() {
    proof {
        reveal_strlit("{operation_state}"); reveal_strlit("{operation_state}/literal");
        reveal_strlit("{base}"); reveal_strlit("{candidate}"); reveal_strlit("run-1");
        reveal_strlit("");
        assert("run-1"@.len() != ""@.len());
        assert("{operation_state}/literal"@.len() != "{operation_state}"@.len());
        assert("{operation_state}/literal"@.len() != "{base}"@.len());
        assert("{operation_state}/literal"@.len() != "{candidate}"@.len());
    }
    let path = library::plan_argument("{operation_state}", "base", "head", Some("run-1"));
    let literal = library::plan_argument("{operation_state}/literal", "base", "head", Some("run-1"));
    let missing = library::plan_argument("{operation_state}", "base", "head", None);
    let empty = library::plan_argument("{operation_state}", "base", "head", Some(""));
    expect(match path { Ok(value) => value.to_string() == "run-1".to_string(), Err(_) => false });
    expect(match literal { Ok(value) => value.to_string() == "{operation_state}/literal".to_string(), Err(_) => false });
    expect(missing.is_err());
    expect(empty.is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn plan_schema_keeps_v2_and_rejects_inexact_legacy_timeouts() {
    proof {
        reveal_strlit("chrono-execution-plan/v1");
        reveal_strlit("chrono-execution-plan/v2");
        reveal_strlit("chrono-execution-plan/v3");
        assert("chrono-execution-plan/v3"@[23] != "chrono-execution-plan/v1"@[23]);
        assert("chrono-execution-plan/v3"@[23] != "chrono-execution-plan/v2"@[23]);
    }
    let legacy = library::admit_plan_schema("chrono-execution-plan/v1", || -> (large: bool)
        ensures !large { false });
    let inexact = library::admit_plan_schema("chrono-execution-plan/v1", || -> (large: bool)
        ensures large { true });
    let current = library::admit_plan_schema("chrono-execution-plan/v2", || true);
    let unknown = library::admit_plan_schema("chrono-execution-plan/v3", || false);
    expect(legacy.is_ok());
    expect(inexact.is_err());
    expect(current.is_ok());
    expect(unknown.is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tool_version_replay_does_not_require_the_live_file() {
    let retained = policy::accept_tool_version(true, false, || false);
    let live = policy::accept_tool_version(true, true, || -> (same: bool)
        ensures !same { false });
    let mismatch = policy::accept_tool_version(false, false, || true);
    expect(retained.is_ok());
    expect(live.is_err());
    expect(mismatch.is_err());
    let reused = policy::retain_or_observe(Some(7u8), || Err::<u8, u8>(8));
    let unavailable = policy::retain_or_observe(None, || -> (observed: Result<u8, u8>)
        ensures observed == Err::<u8, u8>(8) { Err(8) });
    let newly_observed = policy::retain_or_observe(None, || -> (observed: Result<u8, u8>)
        ensures observed == Ok::<u8, u8>(9) { Ok(9) });
    expect(matches!(reused, Ok(7)));
    expect(matches!(unavailable, Err(8)));
    expect(matches!(newly_observed, Ok(9)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn plan_admission_requires_present_and_unique_declarations() {
    broadcast use vstd::string::group_string_axioms;
    let missing = policy::required_declaration::<u8, _>(None, 7);
    expect(matches!(missing, Err(7)));
    let found = policy::required_declaration(Some(&9u8), 7);
    expect(matches!(found, Ok(value) if *value == 9));
    let none: [u8; 0] = [];
    expect(policy::unique_action(&none).is_none());
    expect(policy::unique_action(&[7u8, 7u8]).is_none());
    let one_action = [9u8];
    expect(policy::unique_action(&one_action) == Some(&9u8));

    let mut definitions = Vec::new();
    let missing = policy::admit_method::<u8>("validate.delta", None);
    expect(matches!(missing, Err(policy::MethodIssue::Missing)));
    let empty = policy::admit_method("compile", Some(&definitions));
    expect(matches!(empty, Err(policy::MethodIssue::Ambiguous)));
    definitions.push(9u8);
    proof {
        reveal_strlit("compile");
        reveal_strlit("validate.delta");
    }
    let reserved = policy::admit_method("validate.delta", Some(&definitions));
    expect(matches!(reserved, Err(policy::MethodIssue::Ambiguous)));
    proof {
        assert("compile"@.len() == 7);
        assert("validate.delta"@.len() == 14);
        assert("compile"@ != "validate.delta"@);
        assert(definitions@ =~= seq![9u8]);
    }
    let one = policy::admit_method("compile", Some(&definitions));
    expect(matches!(one, Ok(value) if *value == 9));
    definitions.push(9);
    let ambiguous = policy::admit_method("compile", Some(&definitions));
    expect(matches!(ambiguous, Err(policy::MethodIssue::Ambiguous)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn execute_binding_and_shared_predecessors_follow_the_plan()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
        reveal_strlit("first");
        reveal_strlit("right");
        reveal_strlit("shared");
    }
    let first = "first".to_string();
    let right = "right".to_string();
    let shared = "shared".to_string();
    let mut operations = Vec::new();
    operations.push(first.clone());
    operations.push(shared.clone());
    proof {
        assert(operations@ =~= seq![first, shared]);
        assert(operations@[1]@ == shared@);
        assert(first@[0] == 'f' && shared@[0] == 's' && right@[0] == 'r');
        assert(first@ != right@ && shared@ != right@);
        assert forall|i: int| 0 <= i < operations@.len()
            implies (#[trigger] operations@[i])@ != right@ by {
            assert(i == 0 || i == 1);
        }
    }
    expect(policy::contains_action(&operations, &shared));
    expect(!policy::contains_action(&operations, &right));

    let mut graph = policy::OperationGraph::new();
    expect(policy::merge_operation(&mut graph, shared.clone(), (1u8, 10, 4096), Some(first.clone())));
    expect(!policy::merge_operation(&mut graph, shared.clone(), (2u8, 11, 4096), Some(right.clone())));
    expect(!policy::merge_operation(&mut graph, shared.clone(), (2u8, 10, 4097), Some(right.clone())));
    expect(policy::merge_operation(&mut graph, shared.clone(), (2u8, 10, 4096), Some(right.clone())));
    expect(policy::merge_operation(&mut graph, shared.clone(), (2u8, 10, 4096), Some(first.clone())));
    proof {
        assert(graph@.contains_key(shared));
    }
    match graph.get(&shared) {
        Some((method, predecessors)) => {
            expect(method.0 == 1 && method.1 == 10 && method.2 == 4096);
            proof {
                assert(predecessors@ =~= Set::empty().insert(first).insert(right));
                assert(first != right);
                vstd::set::lemma_set_insert_len(Set::empty().insert(first), right);
            }
            expect(predecessors.len() == 2);
        },
        None => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn dispatch_ranks_admit_distinct_claims_and_place_unranked_operations_last() {
    let mut ranks = BTreeMap::<u8, usize>::new();
    proof {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(ranks);
        assert(ranks.deep_view().dom() =~= Set::<u8>::empty());
    }
    let good = [97u8, 98u8];
    let bad = [97u8, 0u8, 98u8];
    let empty: [u8; 0] = [];
    expect(!policy::record_priority(&mut ranks, 1, &empty, true, 0));
    expect(!policy::record_priority(&mut ranks, 1, &bad, true, 0));
    expect(!policy::record_priority(&mut ranks, 1, &good, false, 0));
    expect(policy::record_priority(&mut ranks, 2, &good, true, 0));
    expect(policy::record_priority(&mut ranks, 1, &good, true, 1));
    expect(policy::priority_key(&ranks, &2) == 0);
    expect(policy::priority_key(&ranks, &1) == 1);
    expect(policy::priority_key(&ranks, &3) == usize::MAX);
    expect(!policy::record_priority(&mut ranks, 2, &good, true, 2));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn assignment_rejects_unknown_and_repeated_plans_without_changing_membership() {
    let mut plans = BTreeSet::<u64>::new();
    let mut assigned = BTreeSet::<u64>::new();
    plans.insert(3);
    expect(matches!(policy::assign_plan(&plans, &mut assigned, 7), policy::PlanAssignment::Unknown));
    expect(!policy::predecessors_ready(&plans, &assigned));
    expect(matches!(policy::assign_plan(&plans, &mut assigned, 3), policy::PlanAssignment::Accepted));
    expect(matches!(policy::assign_plan(&plans, &mut assigned, 3), policy::PlanAssignment::Duplicate));
    expect(policy::predecessors_ready(&plans, &assigned));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn shared_rows_bind_the_entire_set_of_registered_units() {
    let mut known = BTreeMap::<u64, u64>::new();
    known.insert(1, 0);
    known.insert(2, 0);
    let mut actual = BTreeSet::<u64>::new();
    actual.insert(1);
    expect(policy::shared_operation_matches(&actual, None));
    expect(!policy::valid_shared_row(&actual, 1, &known));
    actual.insert(2);
    expect(!policy::shared_operation_matches(&actual, None));
    expect(policy::valid_shared_row(&actual, 2, &known));
    expect(!policy::valid_shared_row(&actual, 3, &known));
    let mut declared = BTreeSet::<u64>::new();
    declared.insert(1);
    declared.insert(2);
    assert(actual@ =~= declared@);
    expect(policy::shared_operation_matches(&actual, Some(&declared)));
    declared.insert(3);
    assert(declared@.contains(3) && !actual@.contains(3));
    expect(!policy::shared_operation_matches(&actual, Some(&declared)));
    expect(!policy::valid_shared_row(&declared, 3, &known));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn an_operation_is_fresh_only_once_and_every_predecessor_must_have_finished() {
    broadcast use vstd::set::Set::lemma_map_contains;
    let mut required = BTreeSet::<u64>::new();
    let mut finished = BTreeSet::<u64>::new();
    expect(policy::predecessors_ready(&required, &finished));
    expect(policy::insert_once(&mut required, 3));
    expect(policy::insert_once(&mut required, 8));
    expect(!policy::insert_once(&mut required, 3));
    assert(required.deep_view().contains(3) && !finished.deep_view().contains(3));
    expect(!policy::predecessors_ready(&required, &finished));
    finished.insert(8);
    assert(required.deep_view().contains(3) && !finished.deep_view().contains(3));
    expect(!policy::predecessors_ready(&required, &finished));
    finished.insert(3);
    finished.insert(11);
    expect(policy::predecessors_ready(&required, &finished));
}

fn check_merged_operation_order(cyclic: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use Set::lemma_map_contains;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let a = "A".to_string();
    let b = "B".to_string();
    let mut before_a = BTreeSet::new();
    let mut before_b = BTreeSet::new();
    if cyclic {
        before_a.insert(b.clone());
    }
    before_b.insert(a.clone());
    let mut graph = BTreeMap::new();
    proof {
        reveal_strlit("A");
        reveal_strlit("B");
        assert(a@[0] == 'A' && b@[0] == 'B');
        assert(a@ != b@);
        assert(a != b);
        assert(before_b@ =~= Set::empty().insert(a));
        assert(before_a@ =~= if cyclic { Set::empty().insert(b) } else { Set::empty() });
    }
    graph.insert(a.clone(), (1u8, before_a));
    assert(graph@.dom() =~= Set::empty().insert(a));
    graph.insert(b.clone(), (2u8, before_b));
    let ghost declared = graph@;
    assert(declared.dom() =~= Set::empty().insert(a).insert(b));
    match policy::order_operations(graph) {
        Ok(ordered) => {
            proof {
                let ids = policy::operation_ids(ordered@);
                assert(ids.to_set().contains(a) && ids.to_set().contains(b));
                assert(ids.len() > 0);
                assert(policy::valid_operation_step(declared, ordered@, 0));
                assert(ids.take(0).to_set() =~= Set::<String>::empty());
                assert(policy::operation_texts(Set::empty()) =~= Set::<Seq<char>>::empty());
                assert(before_b.deep_view().contains(a@));
                assert(ordered@[0].0 == a);
                assert(0 < ids.len() && exists|i: int| 0 <= i < ids.len() && ids[i] == b);
                let i = choose|i: int| 0 <= i < ids.len() && ids[i] == b;
                assert(i > 0);
                assert(policy::valid_operation_step(declared, ordered@, 1));
                assert(ids.take(1) =~= seq![a]);
                Seq::<String>::empty().lemma_push_to_set_commute(a);
                assert(seq![a] =~= Seq::<String>::empty().push(a));
                assert(ids.take(1).to_set() =~= Set::empty().insert(a));
                assert(ordered@[1].0 == b);
                if ids.len() > 2 {
                    assert(policy::valid_operation_step(declared, ordered@, 2));
                    assert(ids.take(2) =~= seq![a,b]);
                    seq![a].lemma_push_to_set_commute(b);
                    assert(seq![a,b] =~= seq![a].push(b));
                    assert(ids.take(2).to_set() =~= Set::empty().insert(a).insert(b));
                    assert(false);
                }
            }
            expect(!cyclic);
            expect(ordered.len() == 2);
            expect(ordered[0].0 == a && ordered[0].1.0 == 1);
            expect(ordered[1].0 == b && ordered[1].1.0 == 2);
        },
        Err(reason) => {
            proof {
                if !cyclic {
                    reveal(policy::has_blocked_operations);
                    let blocked = choose|blocked: Set<String>| policy::blocked_operations(declared, blocked);
                    assert(!blocked.contains(a));
                    assert(blocked.contains(b));
                    assert(declared.dom().difference(blocked).contains(a));
                    assert(policy::operation_texts(declared.dom().difference(blocked)).contains(a@));
                    assert(before_b.deep_view().subset_of(policy::operation_texts(declared.dom().difference(blocked))));
                    assert(false);
                }
            }
            expect(cyclic);
            expect(reason.to_string() == "E_PLAN_CYCLE: inconsistent operation ordering".to_string());
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn merged_operation_order_rejects_a_cycle_and_orders_the_remaining_edge()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    check_merged_operation_order(true);
    check_merged_operation_order(false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_decisions_cover_the_exact_retirement_query() {
    broadcast use vstd::set::Set::lemma_map_contains;
    let mut request = BTreeSet::<u64>::new();
    let mut decisions = BTreeSet::<u64>::new();
    let id = "collect".to_string();
    expect(policy::retirement_reply_matches(None, None, &request, &decisions));
    expect(!policy::retirement_reply_matches(Some(&id), None, &request, &decisions));
    expect(!policy::retirement_reply_matches(None, Some(&id), &request, &decisions));
    request.insert(2);
    assert(request.deep_view().contains(2) && !decisions.deep_view().contains(2));
    expect(!policy::retirement_reply_matches(Some(&id), Some(&id), &request, &decisions));
    decisions.insert(3);
    assert(request.deep_view().contains(2) && !decisions.deep_view().contains(2));
    expect(!policy::retirement_reply_matches(Some(&id), Some(&id), &request, &decisions));
    decisions.insert(2);
    assert(!request.deep_view().contains(3) && decisions.deep_view().contains(3));
    expect(!policy::retirement_reply_matches(Some(&id), Some(&id), &request, &decisions));
    request.insert(3);
    assert(request.deep_view() =~= decisions.deep_view());
    expect(policy::retirement_reply_matches(Some(&id), Some(&id), &request, &decisions));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registration_views_bind_each_endpoint_in_order() {
    let id = "id".to_string();
    let old = "base".to_string();
    let new = "candidate".to_string();
    proof {
        reveal_strlit("id"); reveal_strlit("base"); reveal_strlit("candidate");
        assert("id"@.len() != "base"@.len());
        assert("base"@.len() != "candidate"@.len());
    }
    expect(policy::view_identity_matches(&id, &id, &old, &new, &old, &new));
    expect(!policy::view_identity_matches(&id, &old, &old, &new, &old, &new));
    expect(!policy::view_identity_matches(&id, &id, &old, &new, &new, &old));
    expect(!policy::view_identity_matches(&id, &id, &old, &new, &old, &old));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn removal_requires_downstream_or_a_replacement_and_propagates_the_original_error() {
    let mut selected = BTreeSet::<u64>::new();
    let absent: Result<Option<u64>, u64> = Ok(None);
    let answer = policy::apply_retirement(&mut selected, absent, false);
    expect(matches!(answer, Ok(false)));
    let answer = policy::apply_retirement(&mut selected, absent, true);
    expect(matches!(answer, Ok(true)));
    let answer = policy::apply_retirement(&mut selected, Ok::<_,u64>(Some(7)), false);
    expect(matches!(answer, Ok(true)));
    expect(!policy::insert_once(&mut selected, 7));
    let answer = policy::apply_retirement(&mut selected, Err(9u64), true);
    expect(matches!(answer, Err(9)));
}

// Independent of the wire decoder and the implementation's comparison order.
fn receipt_contract(method: &String, recorded: &String, other: &String, error: &String)
    requires method@ != other@, recorded@ != other@,
{
    let correct = || -> (d: Result<String,String>) ensures d == Ok::<String,String>(*recorded) { Ok(recorded.clone()) };
    let failed = || -> (d: Result<String,String>) ensures d == Err::<String,String>(*error) { Err(error.clone()) };
    expect(matches!(policy::receipt_seal_matches(method, Ok(method.clone()), recorded, correct), Ok(true)));
    expect(matches!(policy::receipt_seal_matches(method, Ok(other.clone()), recorded, failed), Ok(false)));
    expect(matches!(policy::receipt_seal_matches(method, Ok(method.clone()), other, correct), Ok(false)));
    let first = policy::receipt_seal_matches(method, Err(other.clone()), recorded, failed);
    proof { assert(first == Err::<bool,String>(*other)); }
    let second = policy::receipt_seal_matches(method, Ok(method.clone()), recorded, failed);
    proof { assert(second == Err::<bool,String>(*error)); }
}

fn context_contract(cwd: bool, executable: bool, seen: &String, wanted: &String,
    same_environment: bool, environment: &String, calculated: &String, stdin: &String, empty: &String, error: &String)
{
    let tool = policy::receipt_tool_matches(cwd && executable, seen, wanted);
    proof { assert(tool == (cwd && executable && seen@ == wanted@)); }
    let hash = || -> (r: Result<String,String>) ensures r == Ok::<String,String>(*calculated) { Ok(calculated.clone()) };
    let input = || -> (s: String) ensures s@ == empty@ { empty.clone() };
    let checked = policy::receipt_input_matches(same_environment, environment, hash, stdin, input);
    proof { assert(checked == Ok::<bool,String>(same_environment && environment@ == calculated@ && stdin@ == empty@)); }
    let failure = || -> (r: Result<String,String>) ensures r == Err::<String,String>(*error) { Err(error.clone()) };
    let checked = policy::receipt_input_matches(same_environment, environment, failure, stdin, input);
    proof { assert(checked == (if same_environment { Err::<bool,String>(*error) } else { Ok::<bool,String>(false) })); }
}

fn compiler_dispatch(contract: bool, dependency: bool, artifact: bool) {
    let selected = policy::compiler_check_required(contract, dependency, artifact);
    proof { assert(!selected == (!contract && !dependency && !artifact)); }
}

fn check_target_identity(plan: String, operation: String, other: String)
    requires plan@ != other@, operation@ != other@,
{
    expect(policy::receipt_target_matches(&plan, &plan, &operation, &operation));
    expect(!policy::receipt_target_matches(&plan, &other, &operation, &operation));
    expect(!policy::receipt_target_matches(&plan, &plan, &operation, &other));
    expect(policy::stream_matches(&operation, &operation, true));
    expect(!policy::stream_matches(&operation, &other, true));
    expect(!policy::stream_matches(&operation, &operation, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn a_sealed_receipt_keeps_run_identity_and_checks_each_stream_at_the_limit() {
    proof {
        reveal_strlit("plan"); reveal_strlit("op"); reveal_strlit("");
        assert("plan"@.len() != ""@.len());
        assert("op"@.len() != ""@.len());
    }
    check_target_identity("plan".to_string(), "op".to_string(), "".to_string());
    expect(policy::output_sizes_fit(4, 4, 4));
    expect(!policy::output_sizes_fit(5, 0, 4));
    expect(!policy::output_sizes_fit(0, 5, 4));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tool_probe_requires_both_streams_before_reading_the_environment() {
    // The error must survive only when all earlier observations succeed.
    let good = || -> (v: bool) ensures v { true };
    let bad = || -> (v: bool) ensures !v { false };
    let matching_env = || -> (r: Result<bool, String>) ensures r == Ok::<bool, String>(true) { Ok(true) };
    let other_env = || -> (r: Result<bool, String>) ensures r == Ok::<bool, String>(false) { Ok(false) };
    let read_error = || -> (r: Result<bool, String>)
        ensures match r { Err(e) => e@ == "environment encoding"@, Ok(_) => false }
    { Err("environment encoding".to_string()) };
    expect(matches!(policy::probe_matches(1, false, good, good, read_error), Ok(false)));
    expect(matches!(policy::probe_matches(0, true, good, good, read_error), Ok(false)));
    expect(matches!(policy::probe_matches(0, false, bad, good, read_error), Ok(false)));
    expect(matches!(policy::probe_matches(0, false, good, bad, read_error), Ok(false)));
    expect(matches!(policy::probe_matches(0, false, good, good, other_env), Ok(false)));
    expect(matches!(policy::probe_matches(0, false, good, good, matching_env), Ok(true)));
    match policy::probe_matches(0, false, good, good, read_error) {
        Err(error) => {
            assert(error@ == "environment encoding"@);
            expect(error == "environment encoding".to_string());
        },
        Ok(_) => panic!("environment error lost"),
    }
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn public_digest_preserves_sha256_and_canonical_key_order() {
    use chrono_judge_routes::{digest, sha256};

    assert_eq!(
        sha256(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let value: serde_json::Value = serde_json::from_str(r#"{"z":2,"a":1}"#).unwrap();
    assert_eq!(digest(&value).unwrap(), sha256(br#"{"a":1,"z":2}"#));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_identity_accepts_the_largest_admitted_timeout() {
    use chrono_judge_routes::{Method, Operation, digest, verified_bounds::valid_execution_bounds};

    let operation = Operation {
        method: Method {
            owner: "example".into(),
            operation: "check".into(),
            tool: "example-tool".into(),
            argv: Vec::new(),
            output_contract: None,
        },
        predecessors: BTreeSet::new(),
        timeout_seconds: u64::MAX,
        output_limit_bytes: 1,
    };
    assert!(valid_execution_bounds(
        operation.timeout_seconds,
        operation.output_limit_bytes
    ));
    digest(&operation).expect("each admitted operation must have a plan identity");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn declared_system_commands_do_not_need_a_machine_digest() {
    use library::tool_origin_matches;
    use serde_json::json;
    use std::path::Path;

    let root = Path::new("/repo");
    let retained = json!([{"location":"/bin/bash","sha256":"original"}]);
    let files = json!([{"path":"bin/check"}]);
    let admits = |program: &str, path: &str, inputs: &serde_json::Value| {
        tool_origin_matches(
            root,
            "tool",
            program,
            Path::new(path),
            "digest",
            &json!({"schema_version":5,"environment":{"inputs":inputs}}),
            &json!({}),
            &files,
        )
    };
    assert!(admits("bash", "/bin/bash", &json!([])));
    assert!(admits("/bin/bash", "/bin/bash", &json!([])));
    assert!(!admits("bash", "/bin/bash", &retained));
    let installed = json!([{"location":".chrono-harness/bin/tool","presence":"present"}]);
    let location = ".chrono-harness/bin/tool";
    let path = "/repo/.chrono-harness/bin/tool";
    assert!(admits(location, path, &installed));
    assert!(!admits("bash", path, &installed));
    assert!(!admits(
        location,
        path,
        &json!([installed[0], installed[0]])
    ));
    assert!(!admits(
        location,
        path,
        &json!([{"location":location,"presence":"absent"}])
    ));
    assert!(!admits(
        location,
        path,
        &json!([{"location":location,"presence":"present","sha256":"original"}])
    ));
    assert!(admits("bin/check", "/repo/bin/check", &retained));
    assert!(!admits("bash", "/repo/bash", &retained));
    assert!(!admits("bin/check", "/elsewhere/check", &retained));
    assert!(!admits("/bin/bash", "/other/bash", &json!([])));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn installed_launcher_is_a_tool_member() {
    use serde_json::json;
    use std::path::Path;

    let root = Path::new("/repo");
    let program = ".chrono-harness/bin/cc";
    let launcher =
        json!({"id":"launcher","relative_to_tool":"compiler","location":"cc","presence":"present"});
    let digest = library::sha256(b"abc");
    let observed =
        json!({"launcher":{"location":"cc","presence":"present","length":3,"sha256":digest}});
    let origin = |schema: u64,
                  id: &str,
                  command: &str,
                  path: &Path,
                  inputs: &serde_json::Value,
                  files: &serde_json::Value| {
        library::tool_origin_matches(
            root,
            id,
            command,
            path,
            &digest,
            &json!({"schema_version":schema,"environment":{"inputs":inputs}}),
            files,
            &json!([]),
        )
    };
    let path = root.join(program);
    let members = json!([launcher]);
    let admits = |inputs: &serde_json::Value, files: &serde_json::Value| {
        origin(5, "compiler", program, &path, inputs, files)
    };
    assert!(admits(&members, &observed));
    assert!(!origin(4, "compiler", program, &path, &members, &observed));
    assert!(!origin(5, "other", program, &path, &members, &observed));
    assert!(!origin(
        5,
        "compiler",
        "cc",
        &root.join("cc"),
        &members,
        &observed
    ));
    assert!(!origin(
        5,
        "compiler",
        program,
        &root.join("cc"),
        &members,
        &observed
    ));
    assert!(!admits(&json!([launcher, launcher]), &observed));
    assert!(!admits(&members, &json!({})));
    for (key, bad) in [
        ("location", json!("lib/cc")),
        ("location", json!("backend")),
        ("location", json!(".chrono-harness/bin/cc")),
        ("location", json!("../cc")),
        ("presence", json!("absent")),
        ("relative_to_tool", json!("other")),
        ("length", json!(null)),
        ("sha256", json!(digest)),
        ("id", json!("other")),
    ] {
        let mut changed = members.clone();
        changed[0][key] = bad;
        assert!(!admits(&changed, &observed), "{key}");
    }
    for (key, bad) in [
        ("sha256", json!(library::sha256(b"xyz"))),
        ("location", json!("backend")),
        ("presence", json!("absent")),
        ("length", json!(null)),
        ("sha256", json!(null)),
    ] {
        let mut changed = observed.clone();
        changed["launcher"][key] = bad;
        assert!(!admits(&members, &changed), "{key}");
    }
    let mut both = json!([launcher, {"id":"direct","location":program,"presence":"present"}]);
    assert!(admits(&both, &observed));
    both[1]["presence"] = json!("absent");
    assert!(!admits(&both, &observed));
    both[1]["presence"] = json!("present");
    both[1]["sha256"] = json!(null);
    assert!(!admits(&both, &observed));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn unpinned_tools_still_bind_the_process_and_distinguish_actual_versions() {
    use serde_json::{Value, json};
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path().canonicalize().unwrap();
    let path = root.join("python");
    std::fs::write(&path, b"mock").unwrap();
    let hash = library::sha256(b"mock");
    let observe = |stdout: &str| {
        json!({"python":{"program":"python","path":path,
        "basename":"python","sha256":hash,"version":{
        "argv":[path,"--version"],"cwd":root,"environment":{},
        "environment_digest":library::digest(&json!({})).unwrap(),
        "stdin_sha256":library::sha256(b""),"stdout_bytes":stdout.as_bytes(),"stderr_bytes":[],
        "stdout_complete":true,"stderr_complete":true,"stdout_sha256":library::sha256(stdout.as_bytes()),
        "stderr_sha256":library::sha256(b""),"failure":null,"exit_code":0,"owned_work_joined":true,
        "stdout":stdout,"stderr":"","executable":path,"sha256":hash}}})
    };
    let graph = json!({"selected":["test:book"],"plans":{"test:book":{
        "operations":["build"],"timeout_seconds":5,"output_limit_bytes":4096}},
        "methods":{"build":[{"owner":"book","operation":"build","tool":"python","argv":[]}]},
        "execute":{"test:book":"build"}});
    let declarations = json!([{"id":"python","program":"python","version_argv":["--version"]}]);
    let first = library::prepare(
        &root,
        json!({}),
        &serde_json::from_value(graph["selected"].clone()).unwrap(),
        &serde_json::from_value(graph["plans"].clone()).unwrap(),
        &serde_json::from_value(graph["methods"].clone()).unwrap(),
        &serde_json::from_value(graph["execute"].clone()).unwrap(),
        &declarations,
        BTreeMap::new(),
        &serde_json::from_value(observe("Python 3.11.1\n")).unwrap(),
    )
    .unwrap();
    let mut request = json!({"graph":graph,"binding":{},"declarations":declarations,
        "environment":{},"reused":observe("Python 3.11.2\n")});
    let query =
        |q: &Value| library::plan_query::prepare_scoped_plan(&root, q.to_string().as_bytes());
    let second = query(&request).unwrap();
    assert_ne!(second["identity"], first.identity);
    assert_eq!(
        second["tools"]["python"]["version"]["stdout"],
        "Python 3.11.2\n"
    );
    request["reused"]["python"]["version"]["exit_code"] = json!(3);
    assert!(query(&request).unwrap_err().contains("E_PROCESS_EVIDENCE"));
    let stderr = b"unknown probe option\n\xff";
    let probe = &mut request["reused"]["python"]["version"];
    probe["stderr_bytes"] = json!(stderr);
    probe["stderr"] = json!(String::from_utf8_lossy(stderr));
    probe["stderr_sha256"] = json!(library::sha256(stderr));
    let mut outputs = BTreeMap::new();
    let error = library::prepare_scheduled(
        &root,
        json!({}),
        &serde_json::from_value(graph["selected"].clone()).unwrap(),
        &serde_json::from_value(graph["plans"].clone()).unwrap(),
        &serde_json::from_value(graph["methods"].clone()).unwrap(),
        &serde_json::from_value(graph["execute"].clone()).unwrap(),
        &declarations,
        BTreeMap::new(),
        &serde_json::from_value(request["reused"].clone()).unwrap(),
        None,
        &mut outputs,
    )
    .unwrap_err();
    assert!(
        error.contains("version probe exit 3") && error.contains("unknown probe option"),
        "{error}"
    );
    assert!(error.contains("book operation build (tool python)"));
    assert!(!outputs.contains_key("execution_plan"));
    let original = &outputs["tools"]["python"]["version"];
    for key in [
        "argv",
        "exit_code",
        "stdout_bytes",
        "stderr_bytes",
        "stderr_sha256",
        "sha256",
    ] {
        assert_eq!(original[key], request["reused"]["python"]["version"][key]);
    }
    request["reused"] = observe("Python 3.11.2\n");
    std::fs::write(&path, b"changed").unwrap();
    assert!(query(&request).unwrap_err().contains("E_TOOL_BINDING"));

    // The same output from a separately observed build is valid in a fresh plan.
    let rebuilt = library::sha256(b"changed");
    request["reused"]["python"]["sha256"] = json!(rebuilt);
    request["reused"]["python"]["version"]["sha256"] = json!(rebuilt);
    let third = query(&request).unwrap();
    assert_ne!(second["identity"], third["identity"]);
    assert_eq!(third["tools"]["python"]["sha256"], rebuilt);
    request["declarations"][0]["expected_version"] = Value::Null;
    assert!(query(&request).unwrap_err().contains("E_TOOL_BINDING"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn plan_concepts_keep_stage_waits_separate_from_observed_tools() {
    use serde_json::{Value, json};
    let commit = "a".repeat(40);
    let tool_hash = "b".repeat(64);
    let op = |name: &str, predecessors: &[&str]| {
        json!({
            "method":{"owner":"script:tool","operation":name,"tool":"tool","argv":[]},
            "timeout_seconds":20,"output_limit_bytes":4096,"predecessors":predecessors
        })
    };
    let mut plan = json!({
        "schema":"chrono-execution-plan/v2","binding":{"candidate":commit},
        "root":"/fixture","environment":{},
        "selected":{"test:tool":{"operations":["build","check"],"timeout_seconds":20,"output_limit_bytes":4096}},
        "operations":[op("build",&[]),op("check",&["build"])],
        "tools":{"tool":{"program":"tool","path":"/bin/tool","basename":"tool","sha256":tool_hash,
           "version":{"argv":["/bin/tool","--version"],"cwd":"/fixture","environment":{},
           "environment_digest":library::digest(&json!({})).unwrap(),"stdin_sha256":"","stdout_bytes":[49],"stderr_bytes":[],
           "stdout_complete":true,"stderr_complete":true,"stdout_sha256":library::sha256(b"1"),
           "stderr_sha256":library::sha256(b""),"failure":null,"exit_code":0,"owned_work_joined":true,
           "stdout":"1","stderr":"","executable":"/bin/tool","sha256":tool_hash}}},
        "scheduling":{"max_running":1,"resources":[],"claims":{
            "build":{"resources":[],"outputs":["out/tool"]},"check":{"resources":[],"outputs":[]}}}
    });
    plan["identity"] = json!(library::digest(&plan).unwrap());
    let request = json!({"repository":"chrono-harness/chrono-harness-judge-routes",
        "commit":commit,"plan":plan,"stages":[{"operation":"build","stage":"compile"},
        {"operation":"check","stage":"test"}]});
    let mut request = request;
    request["declarations"] = json!([{"id":"tool","program":"tool","version_argv":["--version"]}]);
    let query = |value: &Value| library::plan_query::plan_concepts(value.to_string().as_bytes());
    let graph = query(&request).unwrap();
    let mut unpinned = request.clone();
    for field in ["expected_version", "binary_id", "sha256"] {
        let mut pinned = request.clone();
        pinned["declarations"][0][field] = json!("1");
        assert!(query(&pinned).is_err());
        pinned["declarations"][0][field] = Value::Null;
        assert!(query(&pinned).is_err());
    }
    let mut retained = json!({"tool":plan["tools"]["tool"],"program":"tool",
        "version_argv":["--version"],"environment":{},"root":"/fixture"});
    let replay = |q: &Value, response: Result<Vec<u8>, String>| {
        library::plan_query::retained_tool_with(q.to_string().as_bytes(), |op, request| {
            assert_eq!(op, "tool-version-v1");
            assert_eq!(
                request,
                &json!({"requirements":q["version_requirements"],
                "consumers":q["consumers"],"stdout":"1"})
            );
            response
        })
    };
    assert_eq!(
        replay(&retained, Err("unexpected query".into())).unwrap()["sha256"],
        tool_hash
    );
    retained["version_requirements"] = json!([
        {"consumer":"check","feature":"indexed report","minimum":"2.0.0"}
    ]);
    let ok = || Ok(br#"{"ok":true}"#.to_vec());
    assert!(replay(&retained, ok()).is_err());
    retained["consumers"] = json!(["build"]);
    assert_eq!(replay(&retained, ok()).unwrap()["sha256"], tool_hash);
    retained["consumers"] = json!(["build", "check"]);
    let missing = "E_TOOL_VERSION: check needs indexed report >= 2.0.0";
    assert_eq!(replay(&retained, Err(missing.into())).unwrap_err(), missing);
    assert!(replay(&retained, Ok(br#"{"ok":false}"#.to_vec())).is_err());
    retained["expected_version"] = json!("1");
    assert!(replay(&retained, ok()).is_err());
    retained["expected_version"] = Value::Null;
    assert!(replay(&retained, ok()).is_err());
    retained.as_object_mut().unwrap().remove("expected_version");
    retained["tool"]["version"]["exit_code"] = json!(3);
    assert!(
        replay(&retained, ok())
            .unwrap_err()
            .contains("E_PROCESS_EVIDENCE")
    );
    assert_eq!(graph["nodes"][1]["version"], "1");
    assert!(graph["nodes"][1].get("expected_version").is_none());
    let mut malformed = unpinned.clone();
    malformed["declarations"][0]["expected_version"] = json!(false);
    assert!(query(&malformed).is_err());
    unpinned["declarations"][0]["version_argv"] = json!(["--wrong"]);
    assert!(query(&unpinned).is_err());
    assert_eq!(graph["schema"], "chrono-concepts/v1");
    let waits: Vec<_> = graph["edges"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["relation"] == "waits")
        .collect();
    assert_eq!(waits.len(), 1);
    assert!(
        waits[0]["from"]
            .as_str()
            .unwrap()
            .contains(":operation:test:")
    );
    assert!(
        waits[0]["to"]
            .as_str()
            .unwrap()
            .contains(":operation:compile:")
    );
    assert!(waits[0]["source"].as_str().unwrap().contains("out/tool"));
    assert!(
        graph["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|node| node["stage"] == "available" && node["instance"] == tool_hash)
    );

    let mut native = request.clone();
    native.as_object_mut().unwrap().remove("stages");
    assert!(query(&native).is_err());
    let fix = |request: &mut Value| {
        let plan = &mut request["plan"];
        plan.as_object_mut().unwrap().remove("identity");
        plan["identity"] = json!(library::digest(plan).unwrap());
    };
    native["plan"]["binding"]["entry"] =
        json!({"argv":[".chrono-harness/bin/chrono-harness","check"]});
    fix(&mut native);
    assert!(query(&native).is_err());
    native["plan"]["binding"]["run"] = json!("run1");
    native["plan"]["operations"][0]["method"]["output_contract"] =
        json!({"version":"1","commit":"c".repeat(40)});
    fix(&mut native);
    let first = query(&native).unwrap();
    assert_eq!(first["nodes"][0]["stage"], "verify");
    assert_eq!(first["nodes"][2]["stage"], "check");
    let mut explicit = native.clone();
    explicit["stages"] = request["stages"].clone();
    let overridden = query(&explicit).unwrap();
    assert_eq!(overridden["nodes"][0]["stage"], "compile");
    assert_eq!(overridden["nodes"][2]["stage"], "test");
    let mismatch = "E_PLAN_BINDING: selected operations, plan and stages differ";
    for stages in [
        json!([]),
        json!([{"operation":"build","stage":"compile"}]),
        json!([{"operation":"build","stage":"compile"},{"operation":"extra","stage":"test"}]),
    ] {
        explicit["stages"] = stages;
        assert_eq!(query(&explicit).unwrap_err(), mismatch);
    }
    for stage in ["  ", "test:local", "valid"] {
        explicit["stages"] = request["stages"].clone();
        if stage == "valid" {
            explicit["stages"][1]["operation"] = json!("build");
        } else {
            explicit["stages"][0]["stage"] = json!(stage);
        }
        assert_eq!(
            query(&explicit).unwrap_err(),
            "E_PLAN_BINDING: invalid or duplicate stage for build"
        );
    }
    let mut partial = native.clone();
    partial["plan"]["selected"]["test:tool"]["operations"] = json!(["check"]);
    fix(&mut partial);
    assert_eq!(query(&partial).unwrap_err(), mismatch);
    let mut no_run = native.clone();
    no_run["plan"]["binding"]["run"] = json!("  ");
    fix(&mut no_run);
    assert_eq!(
        query(&no_run).unwrap_err(),
        "E_PLAN_BINDING: missing stages or native check identity"
    );
    assert_ne!(first["nodes"][0]["instance"], graph["nodes"][0]["instance"]);
    assert_eq!(first["nodes"][1]["instance"], graph["nodes"][1]["instance"]);
    native["plan"]["binding"]["run"] = json!("run2");
    assert!(query(&native).is_err());
    fix(&mut native);
    let second = query(&native).unwrap();
    assert_ne!(
        first["nodes"][0]["instance"],
        second["nodes"][0]["instance"]
    );
    assert_eq!(
        first["nodes"][1]["instance"],
        second["nodes"][1]["instance"]
    );
    native["plan"]["tools"]["tool"]["sha256"] = json!("d".repeat(64));
    native["plan"]["tools"]["tool"]["version"]["sha256"] = json!("d".repeat(64));
    fix(&mut native);
    let changed_tool = query(&native).unwrap();
    assert_ne!(
        changed_tool["nodes"][1]["instance"],
        second["nodes"][1]["instance"]
    );
    let mut missing = request.clone();
    missing["stages"].as_array_mut().unwrap().remove(0);
    assert!(query(&missing).is_err());
    let mut wrong = request.clone();
    wrong["declarations"][0]["expected_version"] = json!("2");
    assert!(query(&wrong).is_err());
    let mut wrong = request.clone();
    wrong["commit"] = json!("c".repeat(40));
    assert!(query(&wrong).is_err());
    let mut absent = request.clone();
    let mut changed = absent["plan"].clone();
    changed["operations"][1]["predecessors"] = json!(["not-built"]);
    changed.as_object_mut().unwrap().remove("identity");
    changed["identity"] = json!(library::digest(&changed).unwrap());
    absent["plan"] = changed;
    assert!(query(&absent).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_check_matches_the_compiled_host_input() {
    let deployed = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../check.sh");
    assert_eq!(
        std::fs::read(&deployed)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", deployed.display())),
        native_check_script().as_bytes()
    );
    let request = deployed.with_file_name(".chrono-harness/ci/native-check.json");
    assert_eq!(
        std::fs::read(&request)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", request.display())),
        native_check_recipe().as_bytes()
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn version_query_writes_complete_version_to_stdout() {
    let manifest: toml::Table = include_str!("../../judge-routes/Cargo.toml")
        .parse()
        .unwrap();
    let version = manifest["package"]["version"].as_str().unwrap();
    let output = std::process::Command::new(std::env::var_os("CHRONO_TEST_ROUTES").unwrap())
        .arg("--version")
        .output()
        .unwrap();

    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(
        output.stdout,
        format!("chrono-judge-routes {version}\n").as_bytes()
    );
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn version_query_reports_closed_stdout_without_panicking() {
    use std::io::{self, pipe};
    use std::process::{Command, Stdio};

    let (reader, writer) = pipe().unwrap();
    drop(reader);
    let output = Command::new(std::env::var_os("CHRONO_TEST_ROUTES").unwrap())
        .arg("--version")
        .stdout(Stdio::from(writer))
        .output()
        .unwrap();

    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert_eq!(stderr, format!("{}\n", io::Error::from_raw_os_error(32)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_consumers_share_the_directory_derived_from_the_original_report() {
    use serde_json::json;
    let report = ".chrono-harness/state/collection/check.json";
    let graph = json!({
        "selected":["test:spec"],
        "plans":{"test:spec":{"operations":["observe"],"timeout_seconds":10,"output_limit_bytes":4096}},
        "methods":{"observe":[{"owner":"script:spec","operation":"observe","tool":"observer",
                               "argv":["--producer-directory","{operation_state}"]}]},
        "execute":{"test:spec":"observe"}
    });
    let mut paths = Vec::new();
    for run in ["first", "second"] {
        let binding = json!({"run":run});
        let input = json!({"graph":{"selected":[],"plans":{},"methods":{},"execute":{}},
                           "report_path":report,"binding":binding,"declarations":{},
                           "environment":{},"reused":{},"scheduling":null});
        let host = tempfile::tempdir().unwrap();
        let plan =
            library::plan_query::prepare_scoped_plan(host.path(), input.to_string().as_bytes())
                .unwrap();
        let operations = json!({"graph":graph,"binding":plan["binding"]});
        let result =
            library::plan_query::scoped_operations(operations.to_string().as_bytes()).unwrap();
        let expected = library::operation_state_path(report, &binding["run"]);
        assert_eq!(
            result["operations"][0]["method"]["argv"],
            json!(["--producer-directory", expected])
        );
        let collection = json!({"plan":plan,"binding":binding,"report_path":report});
        let collected =
            library::plan_query::check_scoped_plan(collection.to_string().as_bytes()).unwrap();
        assert_eq!(collected["plan"], plan["identity"]);
        paths.push(expected);
    }
    assert_ne!(paths[0], paths[1]);
}

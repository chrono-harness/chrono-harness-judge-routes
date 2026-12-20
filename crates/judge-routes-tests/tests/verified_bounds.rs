//! Independent lower and upper boundaries of an executable route operation.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use chrono_judge_routes::verified_bounds as policy;
#[cfg(verus_keep_ghost)]
#[path = "../../judge-routes/src/verified_bounds.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

#[cfg(not(verus_keep_ghost))]
#[test]
fn path_components_are_checked_at_both_ends() {
    use policy::timeout_bounds::valid_relative_path;
    for path in [
        "", "/", ".", "./p", "p/..", "../p", "a/../b", "a\0b", "a\rb", "a\nb", "a\\b",
    ] {
        assert!(!valid_relative_path(path.as_bytes()), "{path:?}");
    }
    for path in ["x", ".hidden", "a/./b", "a//b", "a/.../b", "a/..b", "..a/b"] {
        assert!(valid_relative_path(path.as_bytes()), "{path:?}");
    }
}

verus! {

#[cfg_attr(not(verus_keep_ghost), test)]
fn canonical_decimal_and_capacity_edges() {
    use policy::timeout_bounds::{dispatch_capacity, exact_decimal};
    let below = exact_decimal(9007199254740991, true);
    let exact = exact_decimal(9007199254740992, true);
    let padded = exact_decimal(9007199254740992, false);
    expect(!below && exact && !padded);
    let default = dispatch_capacity(None);
    let zero = dispatch_capacity(Some(0));
    let max = dispatch_capacity(Some(usize::MAX));
    expect(default.unwrap() == 1 && zero.is_err() && max.unwrap() == usize::MAX);
}

#[cfg(verus_keep_ghost)]
fn exact_timeout_edges() {
    let before = policy::timeout_bounds::decimal_timeout(9007199254740991);
    let boundary = policy::timeout_bounds::decimal_timeout(9007199254740992);
    let next = policy::timeout_bounds::decimal_timeout(9007199254740993);
    let last = policy::timeout_bounds::decimal_timeout(u64::MAX);
    assert(!before && boundary && next && last);
    let missing = policy::observed_timeouts::exact_observation_timeout(None);
    let safe = policy::observed_timeouts::exact_observation_timeout(Some(9007199254740991));
    let maximum = policy::observed_timeouts::exact_observation_timeout(Some(u64::MAX));
    assert(missing.is_none() && safe.is_none() && maximum == Some(u64::MAX));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn forward_only_for_an_unserved_consumer() {
    let isolated = policy::forward_output_edge(false, false);
    let other = policy::forward_output_edge(false, true);
    let shared = policy::forward_output_edge(true, true);
    let dependent = policy::forward_output_edge(true, false);
    expect(!isolated && !other && !shared && dependent);
}


fn expect(condition: bool)
    requires condition,
{
    if !condition { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn default_and_override_limits_resolve_before_method_lookup()
    requires vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp::<&String>(),
{
    use policy::timeout_bounds::{Bounds, Plan};
    use std::collections::BTreeMap;
    broadcast use vstd::string::group_string_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal_strlit("compile");
        reveal_strlit("check");
    }
    let mut plan = Plan {
        operations: Vec::new(),
        timeout_seconds: 1,
        output_limit_bytes: 1,
        operation_bounds: BTreeMap::new(),
    };
    expect(plan.steps().is_err());
    let compile = "compile".to_string();
    let check = "check".to_string();
    plan.operations.push(compile.clone());
    plan.operations.push(check.clone());
    proof {
        assert(compile@[1] == 'o' && check@[1] == 'h');
        assert(compile@ != check@);
        assert(plan.operations@ =~= seq![compile, check]);
    }
    proof {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(plan.operation_bounds);
        assert(plan.operation_bounds.deep_view().dom() =~= Set::<Seq<char>>::empty());
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    plan.operation_bounds.insert(check, Bounds { timeout_seconds: u64::MAX, output_limit_bytes: 67_108_864 });
    proof {
        assert(plan.names() =~= seq![compile@, check@]);
        assert(plan.names().to_set() =~= Set::empty().insert(compile@).insert(check@));
        assert(plan.operation_bounds.deep_view().dom() =~= Set::empty().insert(check@));
        assert(plan.names().no_duplicates());
        assert(plan.valid_steps());
    }
    match plan.steps() {
        Ok(steps) => {
            expect(steps.len() == 2);
            expect(steps[0].1.timeout_seconds == 1);
            expect(steps[1].1.timeout_seconds == u64::MAX);
            expect(steps[1].1.output_limit_bytes == 67_108_864);
        },
        Err(_) => { panic!(); },
    }

    plan.output_limit_bytes = 0;
    expect(plan.steps().is_err());
    plan.output_limit_bytes = 1;
    plan.operations.push(compile);
    assert(plan.names()[0] == plan.names()[2]);
    assert(!plan.names().no_duplicates());
    expect(plan.steps().is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn both_streams_fit_the_declared_limit_and_fill_the_frame() {
    expect(policy::valid_stream_lengths(3, 3, 6, 3));
    expect(policy::valid_stream_lengths(0, 0, 0, 0));
    expect(!policy::valid_stream_lengths(4, 2, 6, 3));
    expect(!policy::valid_stream_lengths(2, 4, 6, 3));
    expect(!policy::valid_stream_lengths(1, 1, 3, 3));
    expect(!policy::valid_stream_lengths(usize::MAX, 1, 0, usize::MAX));
    expect(!policy::valid_stream_lengths(1, usize::MAX, 0, usize::MAX));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_empty_or_single_lf_uses_the_original_exit_status() {
    expect(policy::use_exit_status(&[]));
    expect(policy::use_exit_status(&[10]));
    expect(!policy::use_exit_status(&[10, 10]));
    expect(!policy::use_exit_status(&[13, 10]));
    expect(!policy::use_exit_status(&[255]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn limits_of_executable_operations() {
    expect(!policy::valid_execution_bounds(0, 1));
    expect(!policy::valid_execution_bounds(1, 0));
    expect(policy::valid_execution_bounds(1, 1));
    expect(policy::valid_execution_bounds(u64::MAX, 64 * 1024 * 1024));
    expect(!policy::valid_execution_bounds(1, 64 * 1024 * 1024 + 1));
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn exact_plan_bounds_survive_jcs_and_retained_plan_readers() {
    use chrono_judge_routes::{Execution, plan_query, prepare_collection};
    use serde_json::json;
    use std::collections::BTreeMap;
    let method = chrono_judge_routes::Method {
        owner: "checker".into(),
        operation: "run".into(),
        tool: "unused".into(),
        argv: Vec::new(),
        output_contract: None,
    };
    let methods = BTreeMap::from([("run".to_owned(), vec![method])]);
    let actions = BTreeMap::from([("unit".to_owned(), "run".to_owned())]);
    let mut identities = std::collections::BTreeSet::new();
    for n in [
        1,
        (1_u64 << 53) - 1,
        1_u64 << 53,
        (1_u64 << 53) + 1,
        u64::MAX - 1,
        u64::MAX,
    ] {
        let plans = serde_json::from_value(json!({"unit":{"operations":["run"], "timeout_seconds":n,
            "output_limit_bytes":8, "operation_bounds":{"run":{"timeout_seconds":n, "output_limit_bytes":8}}}})).unwrap();
        let plan = prepare_collection(
            std::path::Path::new("/retained"),
            json!({"run":"~i:9007199254740993"}),
            &actions.keys().cloned().collect(),
            &plans,
            &methods,
            &actions,
            BTreeMap::new(),
        )
        .unwrap();
        assert_eq!(plan.schema, "chrono-execution-plan/v2");
        assert!(identities.insert(plan.identity.clone()));
        let bytes = serde_json::to_vec(&plan).unwrap();
        let wire: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        let timeout = &wire["operations"][0]["timeout_seconds"];
        if n < 1_u64 << 53 {
            assert_eq!(timeout.as_u64(), Some(n));
        } else {
            assert_eq!(timeout.as_str().unwrap(), n.to_string());
        }
        assert_eq!(
            serde_json::from_slice::<Execution>(&bytes)
                .unwrap()
                .operations[0]
                .timeout_seconds,
            n
        );
        assert_eq!(
            plan_query::check_plan(&*bytes).unwrap()["plan"],
            plan.identity
        );
        assert_eq!(
            plan_query::dispatch_plan(&*bytes).unwrap()["plan"],
            plan.identity
        );
        let mut old = wire;
        old["schema"] = json!("chrono-execution-plan/v1");
        old["binding"] = json!({});
        old.as_object_mut().unwrap().remove("identity");
        for bound in [
            "/operations/0/timeout_seconds",
            "/selected/unit/timeout_seconds",
            "/selected/unit/operation_bounds/run/timeout_seconds",
        ] {
            *old.pointer_mut(bound).unwrap() = json!(n);
        }
        // The v1 fixture uses ordinary integer tokens. All safe inputs have the
        // old JCS spelling; wider historical identities must be regenerated.
        old["identity"] = json!(chrono_judge_routes::sha256(old.to_string().as_bytes()));
        let legacy: Execution = serde_json::from_value(old).unwrap();
        assert_eq!(legacy.validate().is_ok(), n < 1_u64 << 53);
        assert_eq!(legacy.with_scheduling(None).is_ok(), n < 1_u64 << 53);
    }
}

#[cfg(not(verus_keep_ghost))]
use chrono_judge_routes::protocol;
#[cfg(not(verus_keep_ghost))]
#[path = "../../judge-routes/src/impact.rs"]
mod impact;

#[cfg(not(verus_keep_ghost))]
#[test]
fn filemap_impact_keeps_exit_code_and_decodes_only_the_success_stream() {
    let input = serde_json::json!({});
    let protocol = serde_json::json!({"timeout_seconds": 13, "stdout_limit_bytes": 4096});
    let env = std::collections::BTreeMap::new();
    let ok = br#"{"schema":"chrono-filemap-impact/v6","delta":[],"reached":[],"tests":[],"retired_tests":[]}"#;
    let reply = impact::decode(&input, &protocol, &env, |_, _| {
        Ok((0, ok.to_vec(), vec![255]))
    })
    .unwrap();
    assert_eq!(reply.schema, "chrono-filemap-impact/v6");
    assert!(
        reply.delta.is_empty()
            && reply.reached.is_empty()
            && reply.tests.is_empty()
            && reply.retired_tests.is_empty()
    );
    for (bytes, expected) in [
        (
            Vec::new(),
            "E_IMPACT: FILEMAP impact-summary exited with -3",
        ),
        (
            vec![b'\n'],
            "E_IMPACT: FILEMAP impact-summary exited with -3",
        ),
        (b"detail\n\n".to_vec(), "E_IMPACT: detail\n"),
        (b"reason\r\n".to_vec(), "E_IMPACT: reason\r"),
        (
            vec![255],
            "E_IMPACT: invalid utf-8 sequence of 1 bytes from index 0",
        ),
    ] {
        assert_eq!(
            impact::decode(&input, &protocol, &env, |_, _| {
                Ok((-3, b"ignored".to_vec(), bytes))
            })
            .unwrap_err(),
            expected
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn impact_forwarding_follows_the_declared_consumers_and_actual_producer() {
    use serde_json::json;
    let impact = json!({"tests":["test:one"]});
    let sources = [json!({"judge_id":"changed-filemap-id","outputs":{"impact":impact}})];
    let routes = json!({"id":"route-a","after":["changed-filemap-id"]});
    let direct = json!({"id":"direct","after":["route-a","changed-filemap-id"]});
    let transitive = json!({"id":"transitive","after":["route-a"]});
    let needs = |registry: serde_json::Value| {
        impact::needs_forwarding("route-a", "impact", &impact, &sources, &registry)
    };
    let view = json!({"base":{},"candidate":{}});
    let registration = [json!({"judge_id":"registration","outputs":{"registration_view":view}})];
    let registered = json!({"id":"both","after":["route-a","registration"]});
    assert!(!impact::needs_forwarding(
        "route-a",
        "registration_view",
        &view,
        &registration,
        &json!([routes, registered])
    ));
    assert!(impact::needs_forwarding(
        "route-a",
        "registration_view",
        &view,
        &registration,
        &json!([routes, transitive])
    ));
    assert!(impact::needs_forwarding(
        "route-a",
        "registration_view",
        &view,
        &sources,
        &json!([routes, direct])
    ));
    assert!(!needs(json!([routes, direct])));
    assert!(needs(json!([routes, direct, transitive])));
    assert!(needs(json!(null)));
    assert!(needs(json!([direct])));
    assert!(needs(json!([routes,{"id":"unknown"}])));
    assert!(impact::needs_forwarding(
        "route-a",
        "impact",
        &json!({"different":true}),
        &sources,
        &json!([routes, direct])
    ));
}

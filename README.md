# chrono-harness-judge-routes

[简体中文](README.zh-CN.md) · [Setup and checks](.chrono-harness/USAGE.md) · [Requirements](spec/catalog.json) · [Contributor guide](CLAUDE.md)

Routes resolves test obligations to registered methods and tools. It builds plans for Projects and checks the receipts consumers return. The read-only graph query shows which operations wait for others.

Route queries accept raw JSON or a negotiated file. Each nested Registration, Runner or FILEMAP request gets its own exchange. Both directions select the file channel independently at 64 MiB or above a smaller pipe budget. The caller supplies a private directory in `CHRONO_BULK_V1`. Check the operation, length, file identity and SHA-256 before decoding. Only a successful process can return a file. Keep existing validation and never rerun a failed command to switch channels.

## Start with the installed tool

Follow [setup](.chrono-harness/USAGE.md) at the repository root, then run `mise exec -- chrono-judge-routes --version`. Expect the installed command name and version. For manual installation or a version change, verify the platform binary against SHA256SUMS from the same [release](https://github.com/chrono-harness/chrono-harness-judge-routes/releases).

<a id="查询实际等待关系"></a>
## Inspect waits in a plan

1. Take `response.outputs.execution_plan` from the Routes judge in the native report. Get `tools` from the platform configuration selected for that candidate. Match declarations by tool `id` to recover `program`, `version_argv` and any `version_requirements`. Verify that the report matches the host, registration and revision.
2. Send one JSON object to `chrono-judge-routes plan-concepts-v1` on stdin. Supply full repository name `repository`, full candidate commit `commit`, execution plan `plan` and original tool declaration array `declarations`.
3. A plan bound to a run and the `chrono-harness check` entry may omit `stages`. Verus output contracts imply `verify`. Other operations use `check`. For other entry points supply a complete array such as `[{"operation":"check","stage":"test"}]`. List each operation exactly once. Explicit gaps fail.
4. On exit 0, feed the `chrono-concepts/v1` stdout fragment to `chrono-spec graph --fragment`. On exit 2, check for a wrong candidate, omitted operation or global declaration without a tool observation. The query checks plan identity, candidate, selected operations, predecessors, scheduling and tool receipts without running business processes.

Plan digests distinguish operation instances. SHA-256 and original version output distinguish observed tools. A `consumes` edge reuses a tool without making it wait for its next build. A `waits` edge points from a consumer to an unfinished predecessor even across stages. Provenance gives the producer’s plan position and registered artifacts. With no declared output it only establishes the wait. Inspect receipts to identify actual bytes. Graph queries confer no execution or collection authority.

## Resolve planning errors

- For `E_ROUTE_MISSING`, register the required method for the full operation ID and use that entry point. For `E_ROUTE_AMBIGUOUS`, remove duplicate or conflicting bindings and verify the arguments. Rebuild the plan.
- For `E_PLAN_CYCLE`, inspect the remaining predecessors. Break the actual dependency cycle. For `E_EVIDENCE_UNRESOLVED`, recover the report bound to this operation and candidate.
- A failed version query blocks full plan creation. In the Routes response, find the tool ID under `response.outputs.tools`. Inspect `version.argv`, `exit_code`, `stderr_bytes` and stream digests. Diagnostics show only the first 256 stderr characters. No process result means no such record.

### Declare a tool version

Full plans accept registered system commands such as `bash` or `/bin/bash`. Declare minimum versions for specific capabilities. No stored machine file digest is needed. Each execution records and checks the actual program. Release inputs still require digest checks. Register other repository executables in FILEMAP.

For a v5 tool at `.chrono-harness/bin/<name>` without a direct path input, declare the launcher with `relative_to_tool` set to the tool ID and `location` equal to `<name>`. Routes compares the effective candidate file digest to the checked process. A sibling file cannot stand in for the launcher.

Full and partial plans, offline replay and `plan-concepts-v1` reject `expected_version`, including null. Register the capabilities used by each operation. The observed version and executable digest still identify the actual process. Verify the command, directory, environment, output bytes and result.

For a capability, use a nonempty `version_requirements` array instead of an exact version. Each item names a `consumer` operation, `feature` and `minimum`. For example, `[{"consumer":"verify","feature":"tomllib","minimum":"3.11.0"}]` requires Python 3.11 for `verify` alone. Routes sends Runner’s `tool-version-v1` original output and actual consuming operations. Selecting only `build` skips this requirement. For offline `retained-tool-v1`, supply original requirements and the original consuming operation IDs as `consumers`.

## Query reference

Use one JSON input on stdin per query. JSON results go to stdout. Input or output errors write diagnostics to stderr and exit 2. Check any per-operation errors even when the query exits 0.

### Select tests and dispatch work

| Command | Input and result |
| --- | --- |
| `global-selection` | Input composition supplies configuration entry path `config`, registration documents by path at `base` and `candidate`, and FILEMAP ID lists `tests` and `retired_tests`. Return sorted unique IDs including replacements. Joint retirement needs a registered downstream judge. This query reads only supplied data. |
| `collected-selection-v1` | Run at host root for full CI. Supply collect `request` bound to the checkout, `tests` and `retired_tests`. Historical conversion needs `migration` with required execution `units` and original inventories in `originals`. Check replacement or retirement against both interpreted endpoints. Return sorted unique tests. |
| `check-unit-assignments-v1` | Registration readiness supplies `execution_units` and interpreted `plans`. Success writes `null`. Invalid assignments exit 2. |
| `check-plan-v1` | Projects submits the original plan to check identity, operation order, resources and execution limits. Return the `plan` identity. |
| `dispatch-plan-v1` | Validate the same plan before execution. Return `plan`, concurrency cap `dispatch.max_running` and `dispatch.order` covering every zero-based index. Priorities follow declaration order, then remaining operations follow plan order. Projects scans ready items in this order and checks running resources and output paths against the plan. Query and replay work with empty PATH. |
| `unit-declarations-v1` | Provide `request`, `effective_inputs`, `filemap`, `projects`, per-test `test_operations`, global selection `global` and one unit selection `unit`. Return request identity, binding, global operation graph and expanded unit operations. |
| `retained-tool-v1` | Check collected `tool`, `program`, `version_argv`, `environment`, `root` and any declared capability requirements. Return tool `sha256` even after removal of the original directory and tool, given valid evidence. |

### Replay receipts

- `check-plan-receipts-v1` accepts `{plan, receipts}` with receipts by operation name. It returns `plan` identity and an `operations` map. Matching receipts yield null. Missing or mismatched ones preserve the original error. Consumers determine completeness and execution success. Invalid plans exit 2.
- After one operation, Projects sends `check-operation-receipt-v1` the verified plan identity in `plan`, its `root`, `environment`, `operation`, `tool` and the original `receipt`. The response identifies `plan` and `operation`. Its `error` is null or the original validation error. Use the whole-plan command for offline collection.
- `plan-context-v1` takes `request`, `effective_inputs` and raw argument `templates` by operation. It returns `request_id`, `binding` and `expanded`. To rebuild the complete native plan with the same binding and sorting logic, pass `collection-plan-v1` the original `root`, `binding`, globally `selected` tests, interpreted `filemap` and `projects`, per-test `test_operations` and `environment`.

### Prepare CI plans

Scoped CI sends `graph` with `selected`, `plans`, `methods` and `execute`.

1. Scheduling and collection send `{graph, binding}` to `scoped-operations-v1`. Omit the binding for raw templates or include it to expand arguments. The result includes selected plans and dependency-ordered operations.
2. At the host root, send `prepare-scoped-plan-v1` the `graph`, `binding`, `declarations`, `environment`, `reused` and optional `scheduling`. Routes validates methods, limits and scheduling, obtains missing version observations and emits a complete plan with identity.
3. For operation directories, include host-relative `report_path` and the original request fields and string `run` in `binding`. The report path and run identity determine `operation_state`. Register `{operation_state}` as one argv argument. A missing directory yields `E_PLAN_BINDING`. During collection, `check-scoped-plan-v1` verifies `{plan, binding, report_path}` against the original identity and complete binding and returns `{"plan":"<identity>"}`.

Full CI sends `full-operations-v1` the interpreted `filemap`, `projects`, final operation declarations by test in `test_operations` and `selected`. Scheduling also supplies `execution_units`. Routes checks unit ownership of all tests and shared operations before returning `required_units`. Collection omits the field and receives null for `required_units`. Both calls return the selected plans, dependency-ordered operations and full method declarations for proof checks.

Both modes can check source proofs using `source-plan-v1` from the host checkout. Supply interpreted `previous` (null on initial commit) and `candidate` with fixed `commit`, `filemap`, `projects` and output directory `artifacts` for each endpoint. Include `affected` nodes, registered `methods` and ordered `operations`. Git-bound callers pass `git.config` and original reader `git.git_facts` (process array optional). Unbound readers pass null.

When continuity evidence is needed, observe trees and files at fixed commits and check Git and environment against configuration. Empty path sets can be checked in memory. Output identifies `previous` and `candidate` commits and retains observations in `git_facts`. Inspect `error` for null on acceptance or the original rejection string. Undecodable requests and malformed commits exit 2.

## How hosts supply inputs

Judge mode calls the pinned `chrono-judge-filemap impact-summary` on PATH. The mise recipe includes both platform checksums. Filemap decodes the complete impact document. Routes checks schema and change identity and plans for affected files and tests.

`global-selection` and `collected-selection-v1` ask `chrono-judge-registration test-retirements-v1` on PATH to interpret both endpoints. Document mode passes fixed registrations. Collection mode passes the original sealed request and migration originals. Process decisions in input order and combine replacements with FILEMAP tests.

`collection-plan-v1`, `full-operations-v1` and `unit-declarations-v1` forward unchanged FILEMAP and project documents to `chrono-judge-registration execution-declarations-v1`. Routes uses returned plans and methods to check ownership, merge shared operations and expand arguments. Collection rebuilds at original execution coordinates and resolves Registration on the current checkout’s PATH.

The regular judge sends the sealed request to `route-views-v1`, reads FILEMAP impact, handles retirements and checks selected inputs via `route-inputs-v1`. It preserves the original working directory and Git observations. Receipts remain queryable after removal of tools and checkout.

The host supplies Runner on PATH. When absent, an explicit Routes path in the caller’s tool directory allows the adjacent `chrono-harness` alias. Each alias may point to its own installation and release directory. Routes checks candidate judge registration and predecessors supplying impact or registration views. If dependent judges all read the same source directly, Routes publishes only its own selections and plan. Values available only through Routes still reach consumers unchanged.

<a id="排序前的计划准入"></a>
## Validate plans before sorting

| Entry | Decision |
| --- | --- |
| Full CI | Scheduling checks unit assignment first. Read plans and methods from interpreted endpoints and extract a unique execute from each test binding. |
| Scoped CI | Read equivalent declarations from the supplied graph. Preparation checks the original run and report directory first. |
| Unit reconstruction | Require unit selection to be a subset of global selection. Rebuild global then unit declarations from the same endpoint before expanding unit arguments. |
| Collection and `evaluate-routes-v1` | Share plan admission and ordering. |

Check plan existence, default limits, operation sequence and overrides in that order. Require one execute in the plan and a unique method per operation. With method declarations, reject reserved `validate.delta`. Combine direct predecessors for duplicate operation names with equal limits. Different limits fail before sorting.

New plans use `chrono-execution-plan/v2`. Timeouts, operation limits and tool observations use JSON integers from 0 to 9007199254740991 inclusive. Larger u64 values use decimal strings without leading zeros. Compute identity using JCS and SHA-256 on the complete wire form excluding `identity`. Readers verify safe-range v1 plans. Rebuild potentially rounded v1 timeouts and receipts from original declarations. Verify the original identity before reissuing scheduling changes in v2.

### Proof coverage and limits

Run `mise exec -- ./check.sh` for the Git-selected Routes units. The product and dedicated tests use only crates.io Rust dependencies. The host’s pinned `chrono-harness` verifies native requests, observes tool processes and reads fixed sources. Runner supplies compiler output, source classification and selected Verus root checks.

- `operation-bounds` and `operation-bounds-tests` cover declared and retained plan limits. Check positive timeouts and the inclusive range from 1 byte to 64 MiB.
- `route-admission` and `route-admission-tests` cover first and duplicate insertion into `Plan::steps`, one missing versus all complete predecessors and cycles with and without a reverse edge. Each step chooses the smallest ready key. Remaining work without a ready key yields `E_PLAN_CYCLE`. Check document or collection request identity and exact retirement set before accepting Registration decisions. Cover missing, extra and substituted tests, replacements, original errors and missing replacements without a downstream judge. Downstream owners decide whether absent replacements permit deferral. Receipts bind plan and operation. Check each stream’s length, digest and text independently, including wrong identities, overflow and digest mismatch.

`verify.route-bounds` and its `-tests` operation check step parsing in `declarations.rs`. `verify.route-admission` and its `-tests` operation check methods, execute, shared operation merging and unit subsets. Four Verus operations emit original JSON, libraries and dep-info. Native operations check the declaration, selection and comparison sources Cargo actually compiled and run independent consumer cases. CI aggregates receipts for one candidate.

Proofs start from decoded Rust values. Ordering uses verified predecessor checks and Rust ordered-map iteration and comparison contracts. It preserves operations and predecessors, selects the smallest ready key and identifies unschedulable operations on rejection. External assumptions include serde types and required fields, Registration interpretations and retirement evidence, Rust strings and ordered collections, and Runner process and compiler observations. Native adapters and their registered checks cover argument templates, paths, environment, serialization, hashing, lossy UTF-8, tool observations, process communication, signed plans and provenance receipts.

<a id="本地检查产物"></a>
## Local check outputs

Run the repository check from the primary checkout. It holds a worktree lease and prints the original report path at completion. Under `.chrono-harness/state/`, find preparation inputs and reports in `preparation/`, unit results in `routes/` and aggregate results in `collection/`. Proof builds and dependency records live with the execution report. Transfer required files to durable storage before rotation. Actions keeps unit results for one day. Aggregate retention follows repository settings, about 90 days in the observed upload.

From the primary checkout, run `mise exec -- chrono-worktree maintain --host-root . --config .chrono-harness/worktree.json` for one pass. The exclusive maintainer checks identity, leases and source preservation before reclaiming eligible outputs. A single batch deadline applies even to recent writes in registered preparation, unit, collection and native scratch directories (`.chrono-harness/state/native-check/`). Active leases defer work until an exclusive lease is available. Scheduled maintenance needs the system service, primary checkout and tools available. Existing directories at first registration are protected. Inspect and transfer necessary contents before adopting each through worktree’s historical cache interface. Packages live in shared mise storage. `.chrono-harness/bin/` holds only local tool links.

Use registered worktrees for new tasks. Both reuse and removal require [24 continuous idle hours](.chrono-harness/USAGE.md#maintain-local-worktrees). Preserve source and Git changes before disposal. Worktree operation records have a one-day window. Once checks finish, results are handed over and cache disposal succeeds, later expiry maintenance also releases the first report and final disposal receipt for that generation. Keep originals while disposal is underway.

## Maintain the specification

Update behavior, acceptance and prerequisites in the implementation PR. [The English catalog](spec/catalog.json) supplies criterion bindings. Keep [the Chinese translation](spec/catalog.zh-CN.json) aligned by ID and acceptance order. From the [entry repository](https://github.com/chrono-harness/chrono-harness-main), run `mise exec -- chrono-spec list judge-routes` to browse its indexed revision. See the [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).

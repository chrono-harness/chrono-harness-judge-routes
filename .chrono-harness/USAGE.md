<a id="chrono-harness-judge-routes-使用说明"></a>
# Develop chrono-harness-judge-routes

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Requirements](../spec/catalog.json) · [Chrono Harness](https://github.com/chrono-harness/chrono-harness-main)

Resolve test obligations to registered methods and tools. Open routine PRs against `dev`. Stable versions ship from `main`.

## Install and restore tools

Run these commands from the repository root on first checkout.

```sh
mise trust
mise run harness-setup
```

Ordinary setup resolves the latest stable release of each selected Chrono command. The [installation request](installer/request.json) follows the [template answers](template-answers.yml). Keep both in sync when setting a per-tool `tool_versions` override. [mise](../.config/mise/conf.d/selected-chrono-harness.toml) reads versions and platform checksums from the resulting receipt.

Use `CHRONO_TOOL_CHANNEL=preview mise run harness-setup` to try a preview. You can also specify `stable` or an exact `v` tag. Rerun ordinary setup to restore the repository choices. [CI](ci/install.sh) uses fixed component actions and its registered recipe. Check the run for the versions used.

Run setup when starting a task and reread [CLAUDE.md](../CLAUDE.md) or its [AGENTS.md](../AGENTS.md) alias after a successful refresh. An unavailable rule source leaves the previous text intact and returns an error. Follow reminders returned during PR operations. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` using the PR number and full head commit.

<a id="本地工作树维护"></a>
## Maintain local worktrees

In a primary checkout, `mise run harness-setup` installs or refreshes this clone’s two-hour maintenance schedule using the [pinned worker](maintenance-worker.toml). CI and linked worktrees skip installation. Use `CHRONO_WORKTREE_TIMER=off mise run harness-setup` to skip installation once. To disable an existing service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` in the primary checkout.

After upgrading, check registrations and protection reasons with `mise exec -- chrono-worktree status --host-root .`. Existing registrations stay unchanged. Check ownership, pending handoffs and [cleanup policy](cleanup.json) before migrating each registered absolute path from the primary checkout with `mise exec -- chrono-worktree migrate --host-root . --path "$path" --adopt-cleanup-policy`. On rejection, preserve the checkout and follow the receipt.

The old thresholds were 23 hours from creation for reuse and 24 for removal. Both now require 24 continuous idle hours since first observation, managed use and last write. Use leases even for read-only access. Work stays protected while active, unidentified, pending diagnostic handoff or awaiting successful preservation. Maintenance keeps the original branch. Use `original_ref`, `index_ref` and `retained_ref` under `source_preservation` in the receipt to [restore and compare in a new directory](https://github.com/chrono-harness/chrono-harness-example/blob/4f6083cd8f3e1ee8147cf6ff7ed9ef2041fd7d55/README.md#L50).

<a id="本仓验证"></a>
## Verify a change

For invalid command arguments, `E_USAGE` uses the first nonempty value of `LC_ALL`, `LC_MESSAGES` or `LANG`. Use `zh`, `zh_CN` or `zh-CN` for Chinese, optionally with a suffix such as `.UTF-8`. Other or missing values select English. Exit status stays 2. Protocol and receipt data stay unchanged.

Run `mise exec -- ./check.sh` from the repository root. See the [product](../crates/judge-routes) and [native tests](../crates/judge-routes-tests).

Git changes select route proofs, resource limits and native consumer tests. CI checks the unit results against one fixed candidate.

## Switch the project language

On a clean checkout, select English or Simplified Chinese. Commit the answers and generated files together. Check local additions and the translation links before committing.

```sh
uvx --from copier==9.19.1 copier update --vcs-ref :current: --answers-file .chrono-harness/template-answers.yml --skip-answered --ask language
```

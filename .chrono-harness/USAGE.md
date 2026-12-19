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

Setup uses [pinned versions and platform checksums](../.config/mise/conf.d/chrono-harness.toml) on branches, tags and detached HEAD. The [template answers](template-answers.yml) can select stable, preview or an exact tag per tool in `tool_versions`. To temporarily install the latest previews of selected organization tools, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. You can substitute `stable` or an exact `v` tag. Run normal setup again to restore repository choices. CI installs registered check tools through `.chrono-harness/ci/install.sh`.

Run setup when starting a task and reread [CLAUDE.md](../CLAUDE.md) or its [AGENTS.md](../AGENTS.md) alias after a successful refresh. An unavailable rule source leaves the previous text intact and returns an error. Follow reminders returned during PR operations. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` using the PR number and full head commit.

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

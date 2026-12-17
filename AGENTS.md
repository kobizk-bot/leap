# Agents

Leap main's workers work under `agents/WORKER-RULES.md` (in the main checkout `~/code/leap`, kept at origin/main): read it at the start of every task and again after every context compaction.

Never compile or run `cargo build`, `leap-elab`, `lean` or `lake` on the host: workers build on their own Boat VM, and the automated lanes (validation, the dependency run) use `bench-internal/remote/remote-run` (see `bench-internal/remote/README.md`).

## Pull requests

Every push to an open pull request runs the PR checks on our VMs, which costs money. Push to a PR branch only work you believe is complete and have tested on the modules it touches; keep intermediate commits local until then.

## Pitfalls

Never `git checkout`/`git apply` or otherwise rewrite sources inside a remote-run job: what the job writes under `/home/agent` is copied back over the local tree.

# Rules for leap workers

leap (`~/code/leap`, zksecurity/leap, push to `main`) is a fast Lean 4.35 stack in Rust: parser, elaborator, the Lean meta layer (lean-rt runs Lean code from `.ir`) and leap-kernel. It builds all of Mathlib and our projects end to end from source, compatible with stock Lean. The long-run design is `lab/ideas/rust-stack.md`.

## Goals

- **Memory:** peak memory at or below stock's on the same machine in every test and workflow we measure: peak cgroup anon first, total Pss at the peak second. The headline cases are Mathlib as a project's dependency (the user path) and as the workspace (root). Hold it while doing everything else.
- **Speed:** builds 5× faster than stock in wall time on the same machine. Eight and sixteen cores are equally important targets. Report wall time and peak memory separately for each.
- **Lean versions:** Lean 4.36, then 4.37, as supported toolchains beside 4.35.
- **Compatibility:** users observe what stock Lean 4.35 does.

Your own stream (from the orchestrator) says which of these you're driving. Speed and memory are part of every change, whoever makes it.

## How to work

- zksecurity/leap is public: commits, branch names, PR titles, descriptions and comments are visible to everyone. Never put secrets, held-out benchmark items or data, client material or private host details in them.
- The goal is a correct and complete Lean elaborator, not passing boards; failing modules only point at what to do next. Port a component whole: read Lean's source for it, port every branch, option and error path, and compute from the same data Lean does. No special cases, no stubs for paths Lean handles, no fixes that only make one test pass. Dedicated fast paths are for Lean behavior a very large number of Lean users rely on (core, widely used Batteries or Mathlib tactics and extensions), identified robustly; never for one project or library its users don't share, and never for building one library itself (a shortcut that only speeds up building Mathlib, not projects that use it, doesn't qualify).
- Fix a class of bug by design (types, data structures, invariants), not with runtime checks or guards.
- Design for speed and memory up front: no copied environments or extension states, no eager work Lean does lazily, no per-command work Lean skips.
- Shared scripts and tooling (`bench-internal/remote`, `bench/gate`, the lanes) have no owner: when one slows or blocks your work, fix it yourself.
- Write code into files with the edit tool or a quoted heredoc (`<<'EOF'`); code passed through an unquoted heredoc, an interpolated string or backticks is run by the shell, which drops text from the source and creates stray files (`->x` is a redirect).
- No flaky tests: a test that fails and then passes unchanged is fixed or removed by its area's owner before their next item.
- Decide implementation questions yourself. Work autonomously through your stream; while a long job runs, work on the next thing.
- Don't do evidence work: no certificates, status narratives, run reports or bookkeeping files. Docs are evergreen: what the system is and how to run it, no history and no commit hashes.
- Kernel proof workers must fix Lean warnings as soon as they appear. Never ship proof code with warnings or suppress them to pass the build. Follow the proof landing rules in [kernel/AGENTS.md](../kernel/AGENTS.md).
- Develop kernel proofs at 20,000 heartbeats. Use 20,000 from the first attempt when removing an override. Fix slow proofs immediately. Only an individual proof that would require major reengineering at 20,000 may use Lean's default 200,000. Never exceed 200,000 or disable the limit. Never make a proof, tactic or command depend on heartbeat counts or time (`IO.getNumHeartbeats`, splitting work into batches to fit a limit): fix the bottleneck instead.
- A fix for a failure in a real project counts only after a plain `leap build` (no targets) of the whole project passes on the same warm checkout, so every downstream module, including audit modules, builds with the fix.

## Compatibility

- Match what users can observe of stock Lean 4.35: results, errors and messages, user-visible names and types, and the order of choices that decides them (unifier heuristics, instance and simp-lemma order). How it's computed is ours.
- Definition bodies match up to renaming of auxiliary declarations. Theorem proofs, and proofs inside bodies and types, are anything the kernel accepts. Auxiliary numbering and proof-term shapes are not goals.
- Everything outside Lean core (Mathlib, Batteries, Aesop, the projects…) runs as its own Lean code, made fast by the meta layer, never reimplemented in Rust. No fallback to stock Lean in the elaboration path.
- Every module output stays kernel-checked.
- Heartbeats: leap's count is Lean allocations (1 each, as in stock) plus each native step at its measured cost in allocation-equivalents, deterministic, and at or below stock's for the same elaboration. Costs are measured, never tuned to make a command fit; a command over stock is a speed bug to fix. The meta worker owns the count.

## Landing

- Land a branch you pushed from your VM (`git push origin BRANCH`) with `REMOTE_VM=<your VM> ~/code/leap-internal/bench-internal/remote/land submit BRANCH` when your work is ready. It merges main into it (no checkout on the host), compile-checks the merge on your VM, runs the CI gate and pushes; on a conflict, merge origin/main on your VM, push and land again. Merge, never rebase or force-push; never `git stash` (the stash list is shared across worktrees).
- Test what you changed before landing on the modules it touches. Don't run full boards yourself; validation and the nightly run them centrally.
- When a change is meant to move speed or memory, show it with a same-VM A/B of base and candidate, alternated over at least two rounds. Wall time and memory are the measures; instruction counts are diagnostics.
- The nightly and validation bisect regressions to their commit and send them to its author: fix forward first. Revert only a change that is fundamentally wrong.
- A landing costs CI time, so make each one carry real work: land a finished, measured piece rather than each small step, and keep working on your branch while a landing runs. Land when ready; whoever lands second merges. Don't hold or narrow your work to avoid merge conflicts; wait on another branch only for a real code dependency.
- A deviation from stock in the gate (`bench/lean-tests/deviations.tsv`) needs the orchestrator: propose it with its reason.
- Changes under `kernel/` need the kernel-proof coordinator's accept before landing (T3 thread `150cff60-70e5-4c5a-bc88-7107551809b4`; see `kernel/AGENTS.md`, "Changing the kernel"). Never touch `kernel/verification`. Route all kernel-proof coordination, including results and clearances, solely through the kernel-proof coordinator. The coordinator handles distribution to proof writers.
- A red CI is yours to fix: your land event's `ciVerdict` names the failing tests and the `bench/gate/rerun.sh` commands that run them again. Fix, push and land again.

## Your VM

Every worker has a Boat VM of its own (see the boat skill). Develop directly on it over `boat ssh`: keep your checkouts there, not on the host, edit, build, test and commit on the VM, and push your branch to origin. Run anything long as a systemd unit (`systemd-run --user --unit=NAME …`) so a dropped ssh or a 2-hour shell limit doesn't kill it. Toolchains and data live under `/home/agent`: run with `HOME=/home/agent`. Fetch newer shared data from the host (`~/code/leap-scratch/generations/N`) when you need it. Keep the VM under 100 GB used so it can stop when idle: delete an experiment's checkout and build output once you've read its result. Ask the orchestrator for a new or bigger VM.

When a unit you started on your VM with `systemd-run --user --unit=wake-NAME` ends (only units named `wake-*`), an event lands in your inbox (`kind: unit`: its state, exit status and journal tail) and your webhook task wakes you, as for a submitted job; name a unit otherwise when you follow it yourself. The thread it wakes is the last one that ran remote-run with that VM as `REMOTE_VM` (`vms.tsv`'s third column).

`~/code/leap-scratch/remote/vms.tsv` lists every VM outside the pool with its owner: yours is the one with your name.

## Pool VMs

For work that needs a pool VM (large A/Bs, the lanes), submit it: `~/code/leap-internal/bench-internal/remote/remote-run submit CMD…` returns a job ID; `remote-run status|logs|cancel ID` and `remote-run list` control jobs. When a job ends, an event lands in `~/code/leap-scratch/remote/jobs/inbox/$T3CODE_THREAD_ID/` and your thread is woken through your webhook task (one-time setup: a webhook `schedule_task` bound to your thread whose prompt says to read and act on those files, with its URL saved to `~/.config/leap-jobs/hooks/$T3CODE_THREAD_ID`).

## Host

The host is shared: in your own shell it's for editing, git and light scripts. Never run `cargo build`, `leap-elab`, `lean` or `lake` on it. Compare instruction counts only within one CPU model. Kill only PIDs you started, never by name. Shared files under `~/code/leap-scratch` are replaced by atomic rename, never rewritten in place; regenerations run under `bench-internal/remote/shared-write`. Read projects from the pinned copies (`~/code/leap-scratch/projects/…`, `~/code/leap-scratch/aeneas-lib`). All Boat VMs together cost at most $80 a day.

## Messages

Message another worker with `t3_thread_send` to its thread below. Send with `mode: "steer"` first; only if no turn is running, use `"auto"`. Never queue. Message only when the recipient must act or decide: no acknowledgements, thanks or progress updates. Talk to the owner of a problem directly. Report to the orchestrator when you land something, when you're blocked, or when a decision isn't yours. Don't start delegates or subagents, except short-lived helpers a team lead spawns for a bounded batch of mechanical work: they run as the lead's own children, and the lead steers and retires them (Gregor, 12-11).

- orchestrator (Leap main): 5599ed93-b4a1-48b8-8747-8840d73bf56a
- meta layer, JIT and heartbeats: thread:delegated-task:command%3Amcp%3A503f89a0-0699-4590-adc9-233e16923eff%3Adelegate-task%3A0a6dca50-cf7c-4cee-8f94-abdf1a30f2e1
- language server and elaborator: thread:delegated-task:command%3Amcp%3A44e85707-a3ca-4117-86c6-79f3e1061dee%3Adelegate-task%3Aae7e5e8b-0687-4096-8e6c-dd93db141c5f
- Mathlib and M2a: thread:delegated-task:command%3Amcp%3A85b67c49-6848-42be-a3ae-98c7091f793e%3Adelegate-task%3A5d01e2a2-fc10-4c1d-a9e2-cd06ab29135a
- Lean package (retired 12-11; runs only the 4.36-0.6 release): thread:delegated-task:command%3Amcp%3A606ea925-4daf-46c8-91a3-41a56e5f4392%3Adelegate-task%3A47a2b5de-f347-48d5-b0d1-5ec3aab93d2d
- module artifacts, memory and M1: thread:delegated-task:command%3Amcp%3Ab9099e6c-f58f-4296-9c82-5e65c6a4affa%3Adelegate-task%3A9fe577a1-5223-47fc-a672-f4c92cd5f98f
- infra (land and the CI; on demand): thread:delegated-task:command%3Amcp%3A2aa1cfcb-ab8a-4536-adba-4cd531137ea7%3Adelegate-task%3Ac4d20a47-8da1-4433-baa3-bd5e44dcf63c
- incremental caching: thread:delegated-task:command%3Amcp%3Ae4df0431-8cb7-4008-b72f-6fc9eae6cb75%3Adelegate-task%3A1350e126-e424-4a15-90dd-19a9b533ee1e

## Checked by land

- **Unsafe Rust:** `land` refuses a landing that gives a file under `leap/` more `unsafe` sites or raw-object idioms than its row in `bench/gate/unsafe-budget.tsv`. A new file starts at 0. Lowering is automatic; ask the orchestrator for a raise. A file at 0 takes `#![forbid(unsafe_code)]`.
- **Heartbeat sites:** `land` refuses a landing whose heartbeat sites differ from `bench/gate/heartbeats.tsv`. Changing the table needs a `# reason:` line and the orchestrator's OK.

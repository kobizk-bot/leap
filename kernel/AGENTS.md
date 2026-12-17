# Agents

## Changing the kernel

Every change under `kernel/` is decided by the kernel-proof coordinator (T3 thread `150cff60-70e5-4c5a-bc88-7107551809b4`) before it lands. Send that thread the branch and its commits, what the change does, which kernel operations and caches it touches (inference, evaluation, conversion, readback, declaration admission, native arithmetic, snapshots), and why soundness is unaffected. The coordinator answers in your thread and arranges any review itself. A later change to an accepted branch goes back to the coordinator.

The decision is whether the change is compatible with the soundness argument in [`lab/ideas/kernel-soundness/kernel-contract.md`](../lab/ideas/kernel-soundness/kernel-contract.md) (with [`calculus-boundary.md`](../lab/ideas/kernel-soundness/calculus-boundary.md) and the two nested-inductive pages), or the argument and the Lean kernel can be adapted to cover it. Shortcuts that reuse results across scopes, prune captured environments or publish equality results speculatively are the expensive kind. A change that cannot affect what the kernel accepts (diagnostics, error messages, benchmarks, tests) says so and is confirmed quickly.

## Working on the proof

The goal and the layers are in [`verification/README.md`](verification/README.md). Paths below are relative to `verification/`.

- The metalean copy here is the development: change it in place. Its `README.md` and licence stay.
- All builds run on the worker's Boat VM, never on the host.
- Fix Lean warnings at the source as soon as they appear, including style and unused-binder warnings. Do not suppress diagnostics or disable linters to get a clean build.
- Develop at 20,000 heartbeats and fix slow proofs immediately. When removing an override, run every attempt at 20,000, including the first diagnostic run. Check that file settings, generated commands, tactics and elaborators do not override that budget. Only if the 20,000-heartbeat attempts show that an individual proof would require major reengineering may that proof use Lean's default 200,000. Never exceed 200,000 or disable the limit.
- Before landing proof changes, reviewers check the Git diff against the proof plan for unexpected premises, weakened statements and proof gaps. One builder confirms that a full `lake build` in `kernel/verification/refinement` passes without warnings on the exact landing tree. Merge, never rebase.
- A proof starts from a paper blueprint: an idea page with the statement and the proof's structure, reviewed by two reviewers of different model families. No large formalisation without one.
- The Lean kernel is the intermediate specification for the Rust kernel, not a product: no work on its speed, on reading export files, or on running it over real libraries.
- Progress is a headline theorem that holds for more of Lean, proved from fewer hypotheses. Lines of proof, lemma counts and intermediate interfaces are not progress. Do not introduce structures of proposition-valued hypotheses to hand obligations between parts of the proof.
- When a statement turns out false or a paper proof is wrong, fix the mathematics first and update the idea page; do not work around it case by case.
- Prefer short proofs with high automation. Delete what the headline theorems cannot reach.
- No status reports, certificates or progress logs in the repository. Docs describe what is, not how it got there.

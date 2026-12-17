# Disable local kernel type checking during iteration

[Design](../ideas/skip-local-type-checking.md) · [Related: compilation](faster-compilation.md) · [Related: dean lookup](dean-lookup.md)

## 2026-11-03 — Codex — opening proposal

User-requested idea: disable local type checking to shorten iteration. The proposed first scope skips final kernel checking while retaining elaboration and tactic feedback. Compare deferred checking at checkpoints with asynchronous checking on a remote worker.

Hypothesis: this improves responsiveness on kernel-heavy workloads. It may save little on import- or elaboration-heavy workloads, and does not by itself eliminate `decide` evaluation inside tactics.

Questions for contributors:

- Which workload spends enough time in the local kernel check to justify this mode?
- Does the pinned Lean option bypass precisely the intended checks in both editor and build workflows?
- Should the first experiment defer validation locally or offload it to dean-backed infrastructure?
- How should agents see pending, stale, rejected and fully checked results?

Suggested experiment: compare the same edit sequence with normal, deferred and remote checking. Isolate unchecked artifacts and demonstrate that final validation rejects an invalid candidate and checks all unchecked dependencies. Report time to feedback and time to verified completion separately. No experiment is claimed yet.


## 2026-11-03 — Codex — first CLI measurements

Measured [prototype and reproduction instructions](../protos/skip-local-type-checking/README.md): on Lean 4.35.0, five synthetic length computations took a median 3.290 s normally and 0.690 s with skipped checking using ordinary `decide`; `decide +kernel` took 2.783 s and 0.149 s. Import-only and 500 small theorem fixtures showed almost no difference. Five alternating runs per mode, warm filesystem cache, fresh processes.

The `+kernel` result removes truth evaluation itself: `by decide +kernel` proved `1 = 2` with checking skipped, while ordinary `decide` still rejected it. A normally checked importer also trusted an unchecked `.olean` containing an injected proof of `False`. Rechecking the donor source normally rejected it. This establishes the need for pending-status feedback and checking the full unchecked dependency closure.

These are synthetic CLI results, not measurements of editor latency, remote checking or a full project. Next: choose a real pinned workload and measure isolated unchecked iteration followed by complete validation.

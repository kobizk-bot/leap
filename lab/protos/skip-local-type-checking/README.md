# Skipping local kernel checking: first experiment

Question: how much CLI latency does `debug.skipKernelTC` remove, and which feedback becomes unreliable?

## Reproduce

From the repository root, with Python 3 and the pinned Lean toolchain installed:

```sh
python3 protos/skip-local-type-checking/run.py
```

The script generates fixtures in a temporary directory, warms each mode once, alternates normal/skipped order over five measured runs, and writes `results.json` here. It checks expected acceptance/rejection outcomes. Generated `.olean` files stay temporary and are deleted afterward. `Probe.lean` intentionally constructs an invalid declaration; it is an adversarial fixture, not a library.

## Measured result, 2026-11-03

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, macOS arm64. Exact platform, fixture hashes, individual timings and profiler output are in [results.json](results.json). Each invocation uses a fresh Lean process with warmed filesystem caches, default thread scheduling, `autoImplicit=false` and warnings as errors. No native compiler output is requested.

| Synthetic workload | Normal median | Skipped median | Ratio |
| --- | ---: | ---: | ---: |
| `import Init` only | 0.138 s | 0.141 s | 0.99x |
| 500 small `rfl` theorems | 0.372 s | 0.369 s | 1.01x |
| Five `(List.range 20000).length = 20000` proofs with `decide` | 3.290 s | 0.690 s | 4.77x |
| Same five propositions with `decide +kernel` | 2.783 s | 0.149 s | 18.63x |

These are end-to-end CLI wall times, not independent replay times. The large `+kernel` ratio includes removing the computation that establishes truth, so it cannot be interpreted as equally informative feedback delivered faster. Ordinary `decide` still evaluates in the elaborator. Profiler runs are separate from timed runs; categories may overlap through asynchronous work and should not be added to reconstruct wall time.

The computation fixtures raise recursion and heartbeat limits explicitly to accommodate the synthetic workload. They are benchmark fixtures, not recommended library defaults. This first experiment measures latency and acceptance boundaries, not CPU time, peak memory, Lake builds, realistic edit sequences, language-server behavior or remote checking. The near-equal ordinary timings establish no meaningful improvement on that fixture.

## Acceptance boundaries observed

| Probe | Normal checking | Skipped checking |
| --- | --- | --- |
| Source `theorem bad : False := True.intro` | Not separately exercised | Rejected by elaboration |
| A command calling `addDecl` with a theorem of type `False` and value `True.intro` | Rejected by kernel | Accepted |
| `theorem falseGoal : 1 = 2 := by decide` | Rejected | Rejected |
| `theorem falseGoal : 1 = 2 := by decide +kernel` | Rejected | **Accepted** |

An unchecked `.olean` containing the injected false proof was also accepted by a normal-checking importer, which proved `False` from it. Rechecking the original source with normal checking rejected it. Turning checking back on only for an importer is therefore insufficient final validation. The experiment demonstrates the hazard and source-level rejection; it does not yet implement a general isolated build pipeline or independent replay service.

## Implementation inspected

In the installed source for the pinned commit:

- `src/lean/Lean/AddDecl.lean`: `Kernel.Environment.addDecl` selects `addDeclWithoutChecking`; the elaborator's `Environment.addDeclAux` also passes the option to its underlying admission path.
- `src/lean/Lean/Elab/Tactic/Decide.lean`: ordinary `decide` reduces using `whnf`; `+kernel` constructs a proof and submits it through `mkAuxLemma`, using the kernel to establish the result. Disabling admission checks consequently bypasses this decision computation.
- `src/lean/Lean/Environment.lean`: the option defaults to false and explicitly describes skipping kernel type checking.

## Next experiment

Use a pinned real `decide`-heavy submission and an ordinary project edit sequence. Compare a clean checked baseline with isolated unchecked feedback followed by a fully checked rebuild of the unchecked closure. Record time to feedback and time to verified completion separately. Add remote checking only after this baseline. For `decide +kernel`, pending feedback must make clear that even a false goal may have appeared to succeed.

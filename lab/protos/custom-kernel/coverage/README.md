# Coverage probes for zkPi and a kernel inside SP1

These tests measure which stages handle specific Lean features. They are hand-picked probes, not an estimate of library-wide coverage. All seven declarations compile with stock Lean on both tested releases. Each is exported with its own full dependency closure; no library theorems are elided into a trusted base.

## Results, 2026-11-03

Original zkPi binary/source hashes match the earlier experiment. zkPi uses its pinned Lean 4.8.0-rc1 exporter at `16a67b51bda8b968ba14e703f9d1f2f3f8ad7451`. The SP1 guest remains the previously pinned zklean 6.10.0 guest and uses Lean 4.35.0 NDJSON. Source declarations are shared across releases; exported proof terms and dependencies can differ. This is a feature probe, not a same-export speed comparison.

| Probe | zkPi native check | Certificate generation/simulation | Circuit/proof outcome | SP1 guest instructions |
| --- | --- | --- | --- | ---: |
| Identity control | Accepted | Passed | Proof verified; 11,364 constraints | 364,008 |
| Quotient lift reduction | Failed: undefined `Quot.lift` axiom | Failed: cannot find `Quot.lift` | Not attempted | 5,449,584 |
| Quotient equality via `Quot.sound` | Failed during export | Explicitly unsupported `Quot.sound` | Not attempted | 5,050,973 |
| Small recursive indexed `Chain` case | Accepted | Passed | Compiled: 2,769,591 constraints; proof exceeds configured budget | 10,794,950 |
| Function eta | Accepted | Failed: `eta unsupported` | Not attempted | 2,688,140 |
| Structure eta | Failed conversion | Failed | Not attempted | 4,904,688 |
| `Nat.le_trans` wrapper | Accepted | Certificate produced; simulation assertion failed | Not attempted | 30,434,039 |

The actual SP1 guest accepted all seven and its public statement matched native zklean checking in every case. The quotient-equality case reports the standard `Quot.sound` axiom; the other six report no axioms. No application-specific axioms were supplied. These are execution results, not SP1 proofs. See [main results](results.json) and [recursive-case results](recursion/results.json). The `cycles` fields are the SDK's `total_instruction_count`, not a circuit-constraint count.

The identity proof's measured phases were 0.268 s compilation, 1.441 s fresh setup, 0.283 s proving and 2.63 ms verification; total command 2.057 s, peak RSS 147,865,600 bytes. This is one feasibility run, not a repeated timing benchmark.

The `Chain` case has an indexed recursive constructor but only a shallow case-analysis proof. Its success through simulation must not be generalized to recursive indexed elimination. The `Nat.le_trans` case is stronger: its certificate simulation fails at `src/zk/sim.rs:639` with a context assertion. This records a pipeline disagreement, not a diagnosis that the index handling specifically caused it. A successful native check or a successful `count` command does not establish that the certificate is valid.

A 200,000-constraint proof budget avoids spending setup/prover resources on large exploratory cases. Exceeding that budget is an unattempted proof, not a timeout or an unsupported feature. In particular, no acceptance result is claimed for the `Chain` circuit.

As a negative control, each modern export was also mutated by replacing only its root proof with expression zero. Stock Lean's independent checker, native zklean and the real SP1 guest all rejected all seven modified inputs. These 21 rejection checks exercise malformed terms, not a comprehensive soundness suite. See [negative results](negative-results.json).

## Reproduce

First install `leanprover/lean4:v4.8.0-rc1` alongside Lean 4.35.0. Clone the original exporter and check out the exact zkPi submodule revision:

```sh
git clone https://github.com/leanprover/lean4export.git /tmp/leap-exporter
git -C /tmp/leap-exporter fetch origin 16a67b51bda8b968ba14e703f9d1f2f3f8ad7451
git -C /tmp/leap-exporter checkout 16a67b51bda8b968ba14e703f9d1f2f3f8ad7451
cd /tmp/leap-exporter
ELAN_TOOLCHAIN=leanprover/lean4:v4.8.0-rc1 lake build
```

Build zkPi/CirC and the SP1 executor as described in the [parent experiment](../README.md). From leap:

```sh
python3 protos/custom-kernel/coverage/run.py \
  --legacy-exporter-root /tmp/leap-exporter \
  --zklean-root /path/to/zklean --prove

python3 protos/custom-kernel/coverage/run.py \
  --legacy-exporter-root /tmp/leap-exporter \
  --zklean-root /path/to/zklean \
  --source protos/custom-kernel/coverage/Recursion.lean --case leTrans \
  --output-dir protos/custom-kernel/coverage/recursion --prove
```

Run the invalid-proof controls with:

```sh
python3 protos/custom-kernel/coverage/check_negatives.py --zklean-root /path/to/zklean
```

Use `--zkpi-root` if zkPi is not a sibling of leap. Omit `--prove` to stop after compilation; change `--constraint-limit` deliberately to attempt larger proofs. Each command replaces its output directory's results/logs. Subprocesses have time limits; a timeout is recorded separately from a rejection. All generated `.olean` files and backend working files stay temporary. Public example exports and logs are retained for diagnosis. Large logs may be gzip-compressed.

## zkPi+ candidate availability

The [zkPi+ authors' report](https://pps-lab.com/student-blogs/zkpi-plus/) describes extensions for quotients and indexed families. We fetched the linked [fork](https://codeberg.org/mtoohey/zkpi) at `15adc7c9708d869947cfb18592336c7f1d15a489`, but could not build it: its pinned nanoda parser dependency uses an SSH remote, and the two attempted public HTTPS locations required authentication. The SSH attempt was interrupted. See [availability record](zkpi-plus-availability.json) for exact revisions and attempted remotes. This is an acquisition blocker, not a failed feature test, and no runtime result is claimed for zkPi+.

## Implication for a custom kernel

The next checker comparison needs an explicit acceptance matrix, including actual certificate validation and negative tests. The quotient and eta cases demonstrate missing paths on small inputs; the indexed cases demonstrate that superficially similar feature labels can behave differently. Before optimizing a custom circuit, establish whether it supports the intended proofs and whether its certificates survive the whole checking pipeline.

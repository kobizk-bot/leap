# Full Mathlib kernel baseline

This experiment checks the complete safe, total environment imported by a pinned Mathlib. **Con-ron accepted the full original export.** This is a native result; no zk proof of Mathlib was produced.

## Corpus and accounting

Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`, Lean 4.34.0-rc2 (`6a10ac8c22beadecabdbb0919c2b50214762f91d`), 8,370 Mathlib source modules. The existing Mathlib source checkout was clean. The pinned project/manifest is in [corpus/](corpus).

The [audited exporter](AuditExport.lean) roots every safe, total constant, including internal helpers. It does not elide a library base or replace dependency proofs by axioms. Its audit reconciles exactly with the declaration records counted independently from the completed export:

| Quantity | Count |
| --- | ---: |
| Imported environment constants | 774,999 |
| Unsafe or partial declarations excluded | 4,441 |
| Selected / visited / represented safe, total constants | 770,558 / 770,558 / 770,558 |
| Missing selected roots / elided constants | 0 / 0 |
| Theorems | 536,276 |
| Definitions / opaque constants | 207,874 / 3,049 |
| Inductive blocks / types / constructors / recursors | 6,783 / 6,816 / 9,604 / 6,928 |
| Quotient records / axiom declarations | 4 / 7 |

Unsafe and partial declarations are implementation/metaprogramming code that cannot be used as safe proof definitions; their exclusion is explicit, not an unreported checker failure. The count includes Lean/Std and package dependencies, not just declarations whose source is under `Mathlib/`.

The original export has 110,611,863 lines and 6,256,573,054 bytes; SHA-256 `e6beb7a276e77f6251fd3eb35a423eecd429eeb33694eb0fa3cf9595e4008df7`. Export took 268.0 s with peak RSS 13.85 GB. The large export stays outside Git in temporary storage. Exact metadata, counts, axiom names and hashes are in [export-results.json](export-results.json).

Seven axioms are declared: `Quot.sound`, `propext`, `Classical.choice`, `Lean.trustCompiler`, `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`. Merely declaring these is different from a theorem depending on them. This experiment inventories declarations; it does not yet audit every theorem's transitive axiom use or establish a source-to-export fidelity proof. A later zk claim must state its axiom policy and preserve that distinction.

## Native replay results

| Kernel | Input | Outcome | Observed time |
| --- | --- | --- | ---: |
| Bundled con-ron, Lean 4.35.0, `--verified --jobs=4` | Original audited export | Accepted all 753,993 declaration records; completed all 747,182 pending checks | 139.281 s reported internally |
| nano-lean `06827472144ab9e23bea62594c758339bbdf50c3`, `nl-fast`, 4 threads, no cache | Original audited export | Import failed before checking: declaration-group metadata | 1.46 s wall |
| Same `nl-fast` | Metadata-adapted export | Accepted all 770,558 constants, 0 cached, 0 failed | 25.08 s wall; 5.56 GB peak RSS |

Con-ron's record count is smaller because each inductive block represents multiple constants. Its phases were parse 32.176 s, install 25.313 s, check 81.792 s. The supplied export contained all of its prelude records; its parser reported zero synthesized prelude records. A [summary transcribed from process output](conron-summary.txt) and [structured result](conron-results.json) are retained; the full progress log and external wall/peak-RSS measurements were not captured for that diagnostic run. Consequently do not interpret the two timing columns as a controlled speedup measurement. Both kernels used the same host while other preparation work could run.

The con-ron implementation is bundled with Lean 4.35.0, while the source/export snapshot is 4.34.0-rc2. Acceptance is observed on this exact input and binary, not asserted across all future Lean/Mathlib versions.

### Group-metadata adapter

Raw `nl-fast` rejected an `all` field that omitted its definition's own name. Lean's `DefinitionVal.all` documentation explicitly says this field is not used by the kernel (`src/lean/Lean/Declaration.lean`, Lean 4.34.0-rc2). The same applies to theorem/opaque grouping fields.

[normalize_groups.py](normalize_groups.py) omits that optional field only on malformed def/theorem/opaque group records: 106 records changed. It preserves all types, values, term records and inductive metadata. The original export remains intact; normalized SHA-256 is recorded separately in [normalization-results.json](normalization-results.json). This adapter resolves parser compatibility; it is not a soundness repair for the fast kernel.

## Invalid-input gate

We ran the 132 locally available fixtures marked must-reject in con-leche `67f04630d88718e81aa4d07ab64501f68f105398`'s `tests/e2e-expected.txt`. Two listed fixtures were missing and are recorded as unattempted. These are selected regression cases, not a proof of soundness or the complete larger suite described elsewhere in the repo.

- Con-ron rejected all 132, with exit 1 and no timeouts.
- `nl-fast` accepted 20. We then checked each of those with stock Lean 4.35.0: **13 were rejected by stock Lean**. The remaining seven stock acceptances reflect a difference from con-ron's stricter expectations/pins and are not counted as stock-kernel disagreements.
- The fast-kernel negative runs used a 1,000,000-step budget and 64 MiB arena to bound adversarial cases. No accepted-result cache was used. Every accepted negative completed under those limits.

For example, `nested_nonuniform_param.ndjson` is accepted by `nl-fast` but rejected by stock Lean and con-ron for an invalid occurrence of a datatype applied to inconsistent parameters/universe levels. Full fixture hashes, outcomes and the stock cross-check are in [negative-results.json](negative-results.json). Raw output is archived in `negative-logs.tar.gz`.

**Decision:** con-ron is the stronger observed baseline for continuing the zk experiment. The tested fast kernel is not eligible to authorize zk acceptance or verified-cache admissions until its stock-kernel disagreements are resolved. Accepting Mathlib by itself is an insufficient selection criterion.

## Reproduce

Build the pinned nano-lean `nl-fast` in a separate checkout with `cargo build --release --locked --bin nl-fast`. Use con-ron from Lean 4.35.0. Build the export library from dean-monorepo `3f00ab8383b1583e055a3cbc68b8bcf321b8a659`, **overriding its toolchain with 4.34.0-rc2** to match the corpus oleans. A 4.34.0 stable exporter failed with an incompatible-header error; merely selecting a different toolchain in the caller's environment cannot relink an existing exporter binary.

Copy `AuditExport.lean` beside that export library and add this executable target to its `lakefile.toml`, then run `ELAN_TOOLCHAIN=leanprover/lean4:v4.34.0-rc2 lake build auditExport`:

```toml
[[lean_exe]]
name = "auditExport"
root = "AuditExport"
supportInterpreter = true
```

Use a built project matching [corpus/lake-manifest.json](corpus/lake-manifest.json). Commands from leap:

```sh
python3 protos/mathlib-kernel/export.py --project /path/to/project \
  --exporter /path/to/auditExport --workdir /tmp/leap-mathlib

con-ron --verified --jobs=4 --progress=10000 /tmp/leap-mathlib/mathlib.ndjson

python3 protos/mathlib-kernel/normalize_groups.py \
  /tmp/leap-mathlib/mathlib.ndjson /tmp/leap-mathlib/mathlib-groups.ndjson
python3 protos/mathlib-kernel/replay.py --kernel /path/to/nl-fast \
  --export /tmp/leap-mathlib/mathlib-groups.ndjson --workdir /tmp/leap-mathlib/normalized

python3 protos/mathlib-kernel/negative.py --tests /path/to/con-leche/tests \
  --fast /path/to/nl-fast --conron /path/to/con-ron
python3 protos/mathlib-kernel/reference_negatives.py --tests /path/to/con-leche/tests
```

The scripts record timeouts separately, stop on incomplete export accounting, and do not mutate the source project. They require macOS for `/usr/bin/time -l` resource metrics. A restricted sandbox may require permission for those counters. Replay limits and configuration are recorded with the results. Source/input hashes and pinned commits identify these observations; the binaries were not reproducibly rebuilt from a formal toolchain specification.

## Real Mathlib closures in the published SP1 guest

The [shard probe](trace_shards.py) exports individual theorems with all reachable proof dependencies, without library elision:

| Claim | Export bytes | Outcome against the pinned zklean guest computation |
| --- | ---: | --- |
| `Set.inter_comm` | 43,731 | Native/guest statements agree; actual guest reports 20,199,824 instructions, command 0.567 s |
| `Nat.Prime.two_le` | 988,784 | Native guest computation rejects: `Char.ofNat differs from Lean's definition` |
| `Real.sqrt_sq_eq_abs` | 42,237,664 | Same primitive-identity rejection |

See [shard-results.json](shard-results.json). The guest is pinned to Lean 4.35.0; this Mathlib corpus uses 4.34.0-rc2. The latter two are compatibility/policy rejections, not evidence that those mathematical features are unsupported by nanoda. VM execution was not attempted after the identical native guest computation rejected them. The identity guard was retained; definitions were not substituted or whitelisted away to force acceptance. The successful set theorem reports `propext` and `Quot.sound` and is execution only, not a cryptographic proof.

Reproduce with:

```sh
python3 protos/mathlib-kernel/trace_shards.py --project /path/to/project \
  --exporter /path/to/matching/lean4export --zklean-root /path/to/zklean \
  --workdir /tmp/leap-mathlib/shards
```

For further zk measurements, build a guest for this corpus's exact toolchain or obtain a consistently built Mathlib 4.35 corpus. Version alignment is a prerequisite, not a proof-system optimization.

## Next zk milestone

Native coverage is now demonstrated for this complete Mathlib environment. The next gate is actual zk execution/proving of real Mathlib theorem or module closures, then authenticated dependency sharding and aggregation. The full con-ron state is too large to assume it fits a zkVM without measurement. Full-Mathlib zk proving time, memory, proof size and soundness of a port remain unestablished.

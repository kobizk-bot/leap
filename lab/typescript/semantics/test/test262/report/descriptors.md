# Descriptor and arguments test262 comparison

Official suite: `d11543772591a5c24b3229e6195a74c73e56032e`. This run uses sources at `71dac6d90244aa6df3c39940196a4631c612e236` and compares against [classes-frontend.md](classes-frontend.md), whose sources are `f0eb151ebbcae9ae84309348e9c142caa5e51f9a`. Both runs use Node v26.12.1, Lean 4.35.0, 10,000 fuel, twelve workers, a 20-second wall deadline and a 4 GiB address-space cap per worker. The feature allow-list, official harness includes and test sources are identical.

## Counts

| Outcome | Class frontend | Descriptors and arguments | Change |
| --- | ---: | ---: | ---: |
| pass | 6912 | 9232 | +2320 |
| fail | 0 | 0 | +0 |
| unsupported | 4299 | 2280 | -2019 |
| frontend-rejected | 3657 | 3341 | -316 |
| out-of-fuel | 3 | 3 | +0 |
| resource-limit | 9 | 0 | -9 |
| module-incompatible | 44 | 68 | +24 |
| early-negative | 2084 | 2084 | +0 |
| skipped | 16260 | 16260 | +0 |

All 33,268 files in the configured roots are accounted for. Exact directory counts are in [summary.md](summary.md) and [summary.json](summary.json); individual JavaScript failures, resource limits and module incompatibilities are in [failures.json](failures.json). These counts describe strict module execution of the selected subset, rather than an official test262 conformance score.

Early negatives: 2,052 correctly rejected; 10 unsupported or module-only; 22 resolution cases outside the module model.

## Fidelity and resources

The selected run has zero fidelity failures, matching the class frontend baseline. There are no new fidelity failures requiring minimal reproductions.

Resource-limit cases change from 9 to 0. All nine sparse-array cases that exceeded the baseline cap pass. Arrays store indexed property descriptors sparsely, with length and length writability tracked separately. The [sparse-array reproduction](../repros/sparse-array.js), `new Array(4294967295).length`, returns 4294967295 in both Node and Lean without materializing holes.

The 24 newly reached module-incompatible cases produce identical serialized outcomes in Node and Lean. Inspected cases depend on script-global assumptions, including top-level `this`; they are separate from fidelity failures.

## Node oracle discrepancies

Node v26.12.1 disagrees with ECMA-262 (2025) on some non-extensible arrays with writable length. [TestIntegrityLevel, §7.3.16](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-testintegritylevel) must inspect every own data descriptor, including length; [SetIntegrityLevel, §7.3.15](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-setintegritylevel) must make that descriptor non-writable when freezing. The interpreter follows those algorithms. These discrepancies are separate from the test262 fidelity count.

| Minimal program | Node | Lean / specification |
| --- | --- | --- |
| [Non-extensible empty array](../repros/array-frozen-length.js): `[length.writable, Object.isFrozen(array)]` | `[true, true]` | `[true, false]` |
| [Sealed array with an accessor element](../repros/array-frozen-accessor-length.js): same observations | `[true, true]` | `[true, false]` |
| [Freeze after preventExtensions](../repros/array-freeze-prevented-length.js): `length.writable` | `true` | `false` |

[test/Descriptors.lean](../../Descriptors.lean) checks both integrity testing and freezing independently of Node. Run `node reproduce.mjs` to execute the minimal examples; [reproductions.json](reproductions.json) records their exact outcomes. Its JSON reviver-context example exercises `json-parse-with-source`, which is excluded by both compared allow-lists.

## Corpus and implementation validation

| Differential corpus | Pass | Fail | Unsupported | Out of fuel |
| --- | ---: | ---: | ---: | ---: |
| descriptors | 131 | 0 | 0 | 0 |
| root | 124 | 0 | 4 | 0 |
| builtins | 185 | 0 | 0 | 0 |
| builtins-primitive | 218 | 0 | 0 | 0 |
| classes | 151 | 0 | 0 | 0 |

`lake build`, `npm run check`, all sixteen frontend tests, all three test262 runner checks, `test/Descriptors.lean`, the built-in unsupported-boundary checks, the primitive boundary and quoting checks, and the JSON/import Lean checks pass. The root corpus’s four unsupported cases match the class frontend report.

The descriptor corpus covers conversion order and inherited fields, non-configurable and non-writable transitions, accessor receivers, array length conversion and partial truncation, array/object integrity, prototype cycles, strict arguments descriptors and unmapped elements, and iteration with live length and indexed reads. Implicit @@iterator descriptors participate in descriptor copies, integrity operations, assignment and spread. The Node serializer inspects accessor descriptors without calling their getters, matching the interpreter’s `accessor` serialization marker.

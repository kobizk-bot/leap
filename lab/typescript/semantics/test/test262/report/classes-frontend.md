# Class frontend test262 comparison

Official suite: `d11543772591a5c24b3229e6195a74c73e56032e`. The baseline is the checked-in report at semantics commit `b181eeebd576386f16e9688b8859160d505437f1`; this run uses translator and semantics sources at `f0eb151ebbcae9ae84309348e9c142caa5e51f9a`. Both runs use Node v26.12.1, Lean 4.35.0, 10,000 fuel, twelve workers, a 20-second deadline and a 4 GiB address-space limit per worker. No interpreter, `JS.Syntax` or JSON-decoder definitions are changed by the class frontend branch.

## Counts

| Outcome | Baseline | Class frontend | Change |
| --- | ---: | ---: | ---: |
| pass | 5627 | 6912 | +1285 |
| fail | 18 | 0 | -18 |
| unsupported | 4000 | 4299 | +299 |
| frontend-rejected | 4525 | 3657 | -868 |
| out-of-fuel | 3 | 3 | +0 |
| resource-limit | 9 | 9 | +0 |
| module-incompatible | 43 | 44 | +1 |
| early-negative | 1812 | 2084 | +272 |
| skipped | 17231 | 16260 | -971 |

All 33,268 files in the configured roots are accounted for: 17,008 selected and 16,260 skipped. The baseline selected 16,037. Correctly rejected early negatives increase from 1,780 to 2,052; the ten unsupported/module-only negatives and 22 unmodelled resolution negatives are unchanged. No early negative is accepted.

The feature allow-list adds `class`, `class-fields-public`, `class-static-fields-public`, `destructuring-assignment`, `optional-chaining` and `super`. The checkout’s existing allow-list also excludes `json-parse-with-source`, which the baseline report admitted. The comparison therefore includes a broader class-related selection, that existing exclusion, and the semantics changes between the two source commits; the differences cannot all be attributed to the translator.

## Fidelity and resource limits

There are no new fidelity failures and no fidelity failures in the selected run. Seventeen of the baseline’s eighteen failures pass: the fifteen Math/JSON string-tag cases and two method-constructor cases. The JSON.parse reviver-context failure is skipped because of `json-parse-with-source`; its exclusion is not evidence of a semantic fix. The exact outcomes are in [summary.md](summary.md), [summary.json](summary.json) and [failures.json](failures.json).

All nine resource-limit paths match the baseline: large sparse-array lengths and indices exhaust the address-space cap. The runner exits with status 1 for these resource limits. The executable minimal program is [sparse-array.js](../repros/sparse-array.js): `export function main() { return new Array(4294967295).length; }`. Node returns 4294967295; Lean exceeds the memory limit. These cases are separate from JavaScript-result fidelity failures.

One additional module-incompatible test, `test/language/global-code/decl-lex.js`, reaches execution with class declarations supported. It reads `this.hasOwnProperty(...)` at module top level; `this` is undefined in both Node and Lean, so both throw TypeError. It is a script-global assumption rather than a fidelity failure.

## Frontend and corpus validation

`npm run check` and all fifteen frontend tests pass, including JSON decoding of every root and class corpus module. `lake build`, `lake env lean test/Json.lean`, `lake env lean test/Import.lean` and the three test262 runner tests pass. The existing decoder covers every emitted constructor without changes.

The class corpus adds 41 programs covering getters, built-in inheritance, optional method calls, destructuring swaps, erased TypeScript class syntax and static methods named `constructor`. The original 110 class programs pass. The complete differential results are:

| Command in `typescript/parse` | Pass | Fail | Unsupported | Out of fuel |
| --- | ---: | ---: | ---: | ---: |
| `node difftest.mjs ../semantics/test/programs/classes` | 151 | 0 | 0 | 0 |
| `node difftest.mjs ../semantics/test/programs` | 124 | 0 | 4 | 0 |
| `node difftest.mjs ../semantics/test/programs/builtins` | 185 | 0 | 0 | 0 |
| `node difftest.mjs ../semantics/test/programs/builtins-primitive` | 218 | 0 | 0 | 0 |

The four root-suite unsupported cases are `binary_exp.js` and `compound_exp.js` (implementation-approximated exponentiation), plus `reference_error.js` and `typeof.js` (the unmodelled global `missing`).

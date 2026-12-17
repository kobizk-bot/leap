# Regular expression test262 comparison

Official suite: `d11543772591a5c24b3229e6195a74c73e56032e`. This run uses sources at `9e82097f`, the regular expression semantics on top of the main branch, and compares the String method directories with [async.md](async.md)'s run at `f7d075d2d7ca0c5062072ab4b4acef241017e420`. Both runs use Node v26.12.1, Lean 4.35.0, 10,000 fuel, twelve workers, a 20-second wall deadline and a 4 GiB address-space cap per worker.

The feature allow-list adds `regexp-dotall`, `regexp-lookbehind`, `regexp-named-groups`, `regexp-match-indices`, `regexp-v-flag`, `regexp-modifiers`, `regexp-duplicate-named-groups`, `regexp-unicode-property-escapes`, `String.prototype.matchAll` and `RegExp.escape`. The roots add the RegExp and RegExpStringIteratorPrototype built-in directories; `test/language/literals/regexp` was already under `test/language`.

## Counts

| Directory | pass | fail | unsupported | frontend-rejected | resource-limit | module-incompatible | early-negative | skipped |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| built-ins/RegExp | 1053 | 0 | 58 | 102 | 448 | 1 | 192 | 25 |
| built-ins/RegExpStringIteratorPrototype | 13 | 0 | 0 | 4 | 0 | 0 | 0 | 0 |
| language/literals/regexp | 28 (was 1) | 0 | 0 | 24 (was 48) | 0 | 0 | 188 (was 51) | 0 (was 139) |
| built-ins/String/prototype/match | 39 (was 0) | 3 | 2 (was 23) | 6 (was 24) | 0 | 0 | 0 | 1 (was 4) |
| built-ins/String/prototype/matchAll | 17 (was 0) | 2 | 0 (was 3) | 5 (was 6) | 0 | 0 | 0 | 1 (was 16) |
| built-ins/String/prototype/replace | 39 (was 0) | 3 | 7 (was 25) | 3 (was 26) | 0 | 0 | 0 | 3 (was 4) |
| built-ins/String/prototype/replaceAll | 37 (was 0) | 3 | 0 (was 32) | 4 (was 12) | 0 | 0 | 0 | 1 |
| built-ins/String/prototype/search | 32 (was 0) | 3 | 2 (was 29) | 5 (was 11) | 0 | 0 | 0 | 1 (was 3) |
| built-ins/String/prototype/split | 91 (was 60) | 3 | 18 (was 30) | 7 (was 26) | 0 | 0 | 0 | 1 |

Every early negative of these directories is correctly rejected: 380 tests. The frontend checks a JavaScript module with Node's parser and a TypeScript module with TypeScript's, and the semantics' decoder parses each regular expression literal itself. Decoding the literals of the RegExp, `literals/regexp` and Annex B RegExp tests directly, without the frontend's checks, accepts every literal of the 1290 positive tests and rejects a literal of each of the 371 parse negatives whose error is in a pattern or its flags; the other 6 parse negatives are lexical errors of the literal token. Exact directory counts are in [summary.md](summary.md) and [summary.json](summary.json); failures and module incompatibilities are in [failures.json](failures.json).

## Fidelity failures

The 17 failures in the String method directories are `cstm-*-on-{boolean,number,string}-primitive.js` of `match`, `matchAll`, `replace`, `replaceAll`, `search` and `split`; the three of `split` failed before. They test the normative change after ECMA-262 (2025) described in [iterators.md](iterators.md): steps 2 of [String.prototype.match, §22.1.3.13](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.match), `matchAll` (§22.1.3.14), `replace` (§22.1.3.19), `replaceAll` (§22.1.3.20), `search` (§22.1.3.21) and `split` (§22.1.3.23) call GetMethod on every argument that is neither undefined nor null, so a getter on `Number.prototype[Symbol.match]` runs for a Number argument. The pinned test262 and Node follow the later edition, which skips primitives. The interpreter follows the 2025 algorithms.

| Minimal program | Node | Lean / ECMA-262 (2025) |
| --- | --- | --- |
| [Primitive dispatch](../repros/regexp-primitive-dispatch.js): `["a1b".match(1)[0], …, "a1b".search(1), getterReads]` | `["1",1,"axb","axb",1,[]]` | `["1",1,"axb","axb",1,["match","matchAll","replace","replace","search"]]` |

The run's remaining failure, `language/module-code/ambiguous-export-bindings/namespace-unambiguous-if-import-star-as-and-export.js`, is a module namespace resolution case outside regular expressions.

## Resource limits and unmodelled cases

The 448 resource limits are the generated `property-escapes` tests (441) and the `CharacterClassEscapes` tests and `character-class-escape-non-whitespace.js` (7). Each builds strings of up to 1,114,112 code points with `String.fromCodePoint` in a loop of the harness, which the interpreter does not finish in 20 seconds; matching itself is not the bottleneck (a `\P{ASCII}+` match over 20,000 characters takes under a second).

Across these directories, 46 tests abort as unsupported for the binary properties of strings of the `v` flag (`\p{RGI_Emoji}` and the others), which are not modelled; their early errors are. The other 41 unsupported aborts are outside regular expressions: Number and Boolean wrapper objects (32), approximated exponentiation (4), function source text (2), bound function slots, `Date` and `print`. The frontend rejects `delete` (99), `eval` (33), BigInt literals (16), `for-in` (10) and two tests whose harness and body declare the same name in one module.

A match found from a `lastIndex` inside a surrogate pair under the `u` or `v` flag aborts: RegExpBuiltinExec ([§22.2.7.2](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-regexpbuiltinexec)) starts matching at the pair and reports `lastIndex` as the match's index, which an empty match's end then precedes, while engines report the pair's start. `RegExp.prototype.compile` (B.2.4.1) and V8's legacy static properties such as `RegExp.$1` are unmodelled properties.

The module incompatibility, `RegExp/prototype/toString/called-as-function.js`, gives the same TypeError in Node and Lean; it defines accessors on the script-global `this`, which is undefined in a module.

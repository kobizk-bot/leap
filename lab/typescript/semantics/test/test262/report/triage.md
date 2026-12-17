# test262 fidelity triage

This report covers tc39/test262 commit `d11543772591a5c24b3229e6195a74c73e56032e` and the semantics at leap commit `b181eeebd576386f16e9688b8859160d505437f1`, with the module-reporting entry point added by this test runner. The interpreter, realm, and built-in definitions are unchanged. All 18 fidelity failures are positive tests that complete normally in Node with the identical official harness and test body evaluated as an ES module. Their Lean executions throw. The exact affected paths are in [triage.json](triage.json), the actual/expected outcomes in [failures.json](failures.json), and every directory's recursive counts in [summary.md](summary.md).

| Rank | Root cause | Affected fidelity tests |
| --- | --- | ---: |
| 1 | Missing intrinsic string tags on Math and JSON | 15 |
| 2 | Object methods receive constructor behavior | 2 |
| 3 | Missing JSON.parse reviver context argument | 1 |

## 1. Math and JSON string tags: 15 tests

Minimal program, also available as [namespace-tags.js](../repros/namespace-tags.js):

```js
export function main() {
  return [Object.prototype.toString.call(Math), Object.prototype.toString.call(JSON)];
}
```

Node returns `["[object Math]", "[object JSON]"]`. Lean returns `["[object Object]", "[object Object]"]`. Fourteen Array tests borrow every, filter, forEach, map, reduce, reduceRight, or some on Math/JSON and inspect the callback receiver using `Object.prototype.toString`; one String.prototype.split test coerces Math to a string. These tests do not rely on sloppy mode or the global object, and their source does not use Symbol.

The responsible definition is [`JS.Builtins.Object.toString`](../../../JS/Builtins/Object.lean#L156), which chooses a tag from object kind and prototype identity without the intrinsics' default `@@toStringTag` values. [`JS.Builtins.Math.install`](../../../JS/Builtins/Math.lean#L133) and [`JS.Builtins.JSON.install`](../../../JS/Builtins/JSON.lean#L281) allocate ordinary objects. Although explicit Symbol operations are outside the selected subset, the observable default tags of these intrinsic objects still affect supported string conversions. Returning an ordinary-object tag produces a JavaScript result that disagrees with Node.

## 2. Object methods as constructors: 2 tests

Minimal program, also available as [method-constructor.js](../repros/method-constructor.js):

```js
export function main() {
  const method = { m() {} }.m;
  let result = 'constructed';
  try { new method(); } catch (error) { result = error.name; }
  return [method.prototype !== undefined, result];
}
```

Node returns `[false, "TypeError"]`. Lean returns `[true, "constructed"]`. The two tests are `language/expressions/object/method-definition/name-invoke-ctor.js` and `name-prototype-prop.js`. Neither uses global-object or sloppy-mode behavior.

[`JS.makeClosure`](../../../JS/Interp.lean#L136) gives every non-arrow closure a `prototype` property, and [`JS.construct`](../../../JS/Interp.lean#L560) accepts every non-arrow closure as a constructor. The frontend's [`func`](../../../../parse/ts2ast.ts#L102) translates method declarations to the same function representation as ordinary functions, and [`JS.Function`](../../../JS/Syntax.lean) distinguishes arrows but does not retain method constructibility. The representation cannot express the non-constructible ordinary methods required by ECMAScript.

## 3. Missing JSON.parse reviver context: 1 test

Minimal program, also available as [json-reviver-context.js](../repros/json-reviver-context.js):

```js
export function main() {
  return JSON.parse('1', (key, value, context) => context.source);
}
```

Node returns `"1"`. Lean throws `TypeError`, because `context` is undefined. The official failing test is `built-ins/JSON/parse/reviver-call-args-after-forward-modification.js`; its destructured third parameter fails before the forward-mutation assertions. The root cause is the missing context argument, rather than evidence of incorrect mutation traversal.

[`JS.Builtins.JSON.internalize`](../../../JS/Builtins/JSON.lean#L250) calls the reviver with only `[key, value]`. The `json-parse-with-source` feature uses ordinary objects and property reads expressible in the subset, so the runner admits it. The two-argument implementation neither supplies the specified context object nor aborts as unsupported; it exposes a wrong JavaScript exception. This is distinct from explicit Symbol, class, async, or other excluded features.

## Resource limits: 9 large sparse-array tests

All nine resource-limit cases terminate with `INTERNAL PANIC: out of memory` under the 4 GiB per-process address-space limit. They are not counted among the 18 JavaScript-result failures. Their paths are listed under `resources` in [triage.json](triage.json).

Minimal program, also available as [sparse-array.js](../repros/sparse-array.js):

```js
export function main() {
  return new Array(4294967295).length;
}
```

Node returns `4294967295` without materializing the holes. Lean exits with an out-of-memory panic under the runner's cap. [`JS.arraySetLength`](../../../JS/Object.lean#L125), [`JS.setElem`](../../../JS/Object.lean#L120), and [`JS.Builtins.Array.arrayCreate`](../../../JS/Builtins/Array.lean#L24) represent array holes by entries in a dense Lean array. The official cases create lengths or indices near the 32-bit array boundary. Increasing the cap does not address the representation's allocation cost.

## Module adaptation and early-error audit

All 43 module-incompatible cases produce the same reported outcome in Node and Lean. Source inspection identifies 42 tests that depend on the script global object, including top-level `this`, global `var` properties, and callbacks returning the global object. The remaining test, `language/global-code/decl-lex-restricted-global.js`, expects script GlobalDeclarationInstantiation to reject `let undefined`; that declaration is legal in a module. [triage.json](triage.json) records an explanation for each path. These cases are excluded from fidelity failures.

Of 1812 selected early negatives, 1780 receive syntax/early-error rejections confirmed by Node. Another 22 exercise module resolution, which is outside the frontend's supported module graph. Ten receive only unsupported syntax rejections: eight call-expression assignment targets that Node accepts syntactically, and two script-only import/export syntax negatives that are valid module syntax. None is accepted by the frontend. These counts are separate from the 4525 frontend rejections of assembled positive/runtime-negative tests.

The three fuel-exhausted tests are `built-ins/parseFloat/S15.1.2.3_A6.js`, `built-ins/parseInt/S15.1.2.2_A8.js`, and `built-ins/String/prototype/repeat/repeat-string-n-times.js`. No JavaScript result is claimed for them. Unsupported aborts are also outside the failure count. Harness includes are unchanged: for example, `propertyHelper.js` contains `arguments`, so dependent tests are frontend-rejected before evaluation. This limits coverage of descriptor-heavy APIs.

## Validation and reproduction

`lake build`, `npm run check` in `typescript/parse`, and the three focused `node --test test.mjs` module-reporting checks pass. The focused checks cover normal module completion, thrown primitives, native and user-defined error constructors, unsupported aborts, and fuel exhaustion. The full runner processes all 33268 non-fixture tests in the requested roots using twelve workers; the selected runtime corpus contains 14225 tests and the separate early-error audit contains 1812 tests.

The existing frontend `npm test` suite passes 8 of 9 tests. Its pre-existing serialization assertion expects `serialize(new Error('x'))` to encode the message `x`, while `serialize.mjs` and the documented serialization encode the error name `Error`. The runner uses the name serialization and reports constructor names separately; no serialization implementation or existing test is changed.

Run `node reproduce.mjs` from the runner directory after building the package. [reproductions.json](reproductions.json) records the exact Node/Lean serializations for all four minimal programs, including the resource-limit case. No fidelity definition is modified by this branch.

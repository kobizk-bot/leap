# Strict JavaScript differential fuzzing

The two seeded campaigns contain 21,000 cases and 20,827 distinct source modules across 65 scenario families. The generator and semantics are pinned by the hashes and commits in `runs.json`; the semantics baseline is `e21fd1e94671f67b2b07980f34247f128e8414d0`, Node is v26.12.1, TypeScript is 5.9.3 and Lean is v4.35.0. The initial evaluator is recorded in commit `b2b1953`; the resumed evaluator is recorded in `8db7259`. Evaluator time limits and source hashes are recorded per execution segment.

| Classification | Cases |
| --- | ---: |
| pass | 20,034 |
| mismatch | 395 |
| unsupported | 571 |
| out-of-fuel | 0 |
| frontend-rejected | 0 |

All 395 mismatches have saved automatic reductions, with 8 distinct printed minima. The 395 differences comprise 355 Lean mismatches and 40 Node deviations. The unsupported results are function source-text conversion (352) and resolving the unmodelled global `y` (219). Neither unsupported nor fuel exhaustion counts as a JavaScript result.

## Ranked causes and implementation sites

| Rank | Site | Cases | Responsible engine |
| ---: | --- | ---: | --- |
| 1 | Binding elisions read `value` | 229 | Lean |
| 2 | Assignment elisions read `value` | 126 | Lean |
| 3 | A sealed function is reported frozen | 40 | Node v26.12.1 |

Binding and assignment elisions are independent implementations of the same semantic error. Their separate regressions identify both responsible Lean branches. Ranking uses the observed case frequencies of this generator.

## Binding elisions read `value`

The array branch of [`JS.bindPattern`](https://github.com/zksecurity/leap/blob/e21fd1e94671f67b2b07980f34247f128e8414d0/typescript/semantics/JS/Interp.lean#L1000) calls `stepUnlessDone` for every element before checking whether that element is an elision. [`JS.stepUnlessDone`](https://github.com/zksecurity/leap/blob/e21fd1e94671f67b2b07980f34247f128e8414d0/typescript/semantics/JS/Iterator.lean#L84) calls `iteratorStepValue`, which reads the iterator result's `value`. A skipped element can consequently invoke a getter, mutate state or throw. The same binding implementation serves declarations, parameters, catch patterns and `for-of` bindings.

The compact [binding regression](../../programs/fuzz-found/binding-elision.js) is:

```js
export function main() {
  const [,] = {
    [Symbol.iterator]() { return this; },
    next() { return { get value() { throw 0; } }; }
  };
}
```

Node returns `undefined` (`u`). Lean throws positive zero (`throw:n:0000000000000000`). The program requests one iterator result and terminates; the absence of a `return` method is permitted by IteratorClose.

ECMA-262 (2025) [§8.6.3, `ArrayBindingPattern : [ Elision ]`, step 1](https://262.ecma-international.org/16.0/#sec-runtime-semantics-iteratorbindinginitialization) delegates to IteratorDestructuringAssignmentEvaluation of the elision. [§13.15.5.5, `Elision : ,`, step 1.a](https://262.ecma-international.org/16.0/#sec-runtime-semantics-iteratordestructuringassignmentevaluation) says “Perform ? IteratorStep(iteratorRecord).” [§7.4.9, steps 1–6](https://262.ecma-international.org/16.0/#sec-iteratorstep) call `next`, inspect `done`, and return the result object without reading `value`. Reading `value` belongs to [§7.4.10, IteratorStepValue, step 3](https://262.ecma-international.org/16.0/#sec-iteratorstepvalue), which the elision does not request. Node agrees with the specification.

## Assignment elisions read `value`

The hole branch of [`JS.assignElems`](https://github.com/zksecurity/leap/blob/e21fd1e94671f67b2b07980f34247f128e8414d0/typescript/semantics/JS/Interp.lean#L922) independently uses `stepUnlessDone` and has the same observable defect in destructuring assignment. This is a second implementation site of the elision error, with a separate regression so correcting binding initialization alone cannot hide it.

The compact [assignment regression](../../programs/fuzz-found/assignment-elision.js) is:

```js
export function main() {
  [,] = {
    [Symbol.iterator]() { return this; },
    next() { return { get value() { throw 0; } }; }
  };
}
```

Node returns `undefined` (`u`); Lean throws positive zero (`throw:n:0000000000000000`). [§13.15.5.5, `Elision : ,`, step 1.a](https://262.ecma-international.org/16.0/#sec-runtime-semantics-iteratordestructuringassignmentevaluation) directly decides this case: the required operation is IteratorStep, without IteratorValue. Node agrees with the specification.

## Node reports a sealed function as frozen

The compact [Node regression](../node-deviations/sealed-function.js) is:

```js
export function main() {
  const f = function () {};
  Object.seal(f);
  return Object.isFrozen(f);
}
```

Node v26.12.1 returns `true`; Lean returns `false`. The specification requires `false`. [`JS.Builtins.Object.testIntegrityLevel`](https://github.com/zksecurity/leap/blob/e21fd1e94671f67b2b07980f34247f128e8414d0/typescript/semantics/JS/Builtins/Object.lean#L226) agrees with ECMA-262 here.

[§10.2.5 MakeConstructor, steps 4 and 6](https://262.ecma-international.org/16.0/#sec-makeconstructor) give an ordinary function its own `prototype` data property with `[[Writable]]: true`. Sealing makes properties non-configurable without making their data values non-writable. [§20.1.2.17 Object.isFrozen, step 2](https://262.ecma-international.org/16.0/#sec-object.isfrozen) calls TestIntegrityLevel with `frozen`; [§7.3.16 TestIntegrityLevel, step 5.b.ii.1](https://262.ecma-international.org/16.0/#sec-testintegritylevel) requires returning false for a writable own data property. This rule has no implementation-defined allowance.

An independent fresh Node process confirms all three observations simultaneously: `Object.isFrozen(f)` is true, `Object.getOwnPropertyDescriptor(f, "prototype").writable` is true, and assigning `f.prototype = 17` succeeds. `node-deviation.json` records that observation. The regression runner checks Lean against `false` and Node against its observed baseline `true`, keeping the Node defect separate from the semantics defects.

## Evidence and validation

`runs.json` contains campaign metadata, evaluator versions and per-family counts. `summary.json` contains aggregate counts, distinct source and minimum counts, and the two unsupported reason frequencies. `triage.json` assigns every mismatch's seed/index to one of the three implementation sites above. Binding and assignment elisions share a semantic cause; their separate counts identify the two responsible Lean branches.

`outcomes.jsonl.gz` contains every generated case's classification, both supported outcomes or the unsupported/frontend reason, and the source hash. `reductions.jsonl.gz` contains every mismatch's original source and both outcomes, its automatically minimized source and both outcomes, and its reduction statistics. The small regression witnesses omit the generated result-collection scaffolding. Every minimum is re-evaluated before it is saved, and aggregation verifies every saved minimum's hash and mismatch classification. The original process-based runners additionally verify the distinct minima.

The harness tests check reproducibility independent of scheduling, acceptance of every grammar family by the real frontend, isolated Node realms, unsupported/frontend classification, agreement with `jsrun` and `node-run.mjs` across every family, mismatch-preserving reduction, and resumption without duplicate outcomes. `regressions.mjs` exposes the two outstanding Lean failures and recognizes the Node deviation. The interpreter, operations, built-ins and frontend are unchanged.

Approximate numerical behavior is excluded from the counted corpus. In particular, [§19.2.5 parseInt, step 14](https://262.ecma-international.org/16.0/#sec-parseint-string-radix) permits an implementation-approximated integer for radices other than 2, 4, 8, 10, 16 and 32, and permits discarding decimal significant digits after the twentieth; the generator's inputs avoid both allowances. A difference within those allowances would not establish a defect in either engine.

# TypeScript examples

This Lean 4.35.0 Lake package contains TypeScript programs and correctness proofs for shallow models over the reference semantics' binary64 `JS.Number`. It requires [`../semantics`](../semantics) by path and uses Lean's standard library without Mathlib.

Run `lake build` in this directory to check all definitions and proofs.

The [`sorting/`](sorting) sources contain insertion sort and merge sort, with their correctness stated as [contracts](#contracts) in JSDoc tags. Insertion sort is two modules: [`insert.ts`](sorting/insert.ts) defines `insert` and the `@spec` predicate `isSorted`, and [`sort.ts`](sorting/sort.ts) imports both, `insert` for its body and `isSorted` for its contract. [`Sorting/Insert.lean`](Sorting/Insert.lean), [`Sorting/Insertion.lean`](Sorting/Insertion.lean) and [`Sorting/Merge.lean`](Sorting/Merge.lean) invoke `verify_ts` for the three modules, in the namespaces `Sorting.Insertion` and `Sorting.Merge`, and prove the obligations the automation leaves open; `Sorting/Insertion.lean` imports `Sorting/Insert.lean`, so `sort.ts`'s model calls `insert.ts`'s, its link uses `insert_link`, and its proofs use `insert_spec`, each checked once. The models are Lean functions over an explicit state with the programs' variable names ([the generator](../parse/README.md#generating-verified-models)): array lengths are naturals, counters are integers with checked arithmetic, and JavaScript's `a <= b` tests `JS.Number.lessThan b a = some false`. A model returns `some` of the program's result, or `none` where the program leaves the modelled fragment, for instance an allocation beyond the array capacity `2^32 - 1`.

The semantics package's [`JS.Verify.Lib`](../semantics/JS/Verify/Lib/README.md) defines `le`, `Sorted` (all earlier elements compare `<=` all later elements), and `NoNaN` (every element's `isNaN` is false), with the Number, array, sortedness, permutation and merge-invariant lemmas the hand proofs use, and bridges from the contracts' forms (`isSorted_some_iff`, `sorted_contract_iff`, `noNaN_contract_iff`, `bounds_contract_iff`).

The contracts of `insert`, `sort`, `merge` and `mergeSort` state that each returns a permutation of its input, for every input including NaN, and a sorted array when no element is NaN (and, for `insert` and `merge`, when the inputs are sorted). `insert` and `merge` require that their result fits in an array. The loop of `merge` has an invariant: what is in `result` and what remains of the inputs is a permutation of the inputs, and, under the same condition, `result` is sorted and no greater than anything that remains; its `@decreases` tag counts what remains of both inputs. `sort_spec`, `mergeSort_spec` and the other `_spec` theorems are generated from these contracts once their obligations are proved. For both sorts, the counterexample theorems prove that `[1, NaN, 0]` produces `[0, NaN, 1]` and that this output is not sorted, by kernel evaluation of the models.

[`Sorting/LinkSort.lean`](Sorting/LinkSort.lean) and [`Sorting/LinkMergeSort.lean`](Sorting/LinkMergeSort.lean) combine the generated link theorems with the `_spec` theorems: a call of the deep `sort` or `mergeSort`, from a world whose closure environment binds the module's functions, and for `sort` the imported `insert` with the environment of `insert.ts`, on an array of at most `2^32 - 1` elements without NaN, returns an array holding a sorted permutation of it, and keeps every other cell of the caller.

[`Sorting/Safety.lean`](Sorting/Safety.lean) applies the [type system](../semantics/JS/Types)'s safety theorem to the programs of `sort.ts`, which imports `insert` and `isSorted` from `insert.ts`, and of `mergeSort.ts`. The type checker, evaluated in the kernel, accepts them (`sort_hasProgram`, `mergeSort_hasProgram`). So evaluating either program from the initial realm, for any fuel, never reaches unsupported behavior, and every module whose evaluation completes binds its exports to functions of their declared types; `sort_callSafety` calls the evaluated `sort` on number arrays.

[`Generated.lean`](Generated.lean) verifies the modules in [`generated/`](generated), including recursive array operations, loop accumulators, assignment expressions, counter-loop exits, `for-of` iteration, boolean and string arrays, UTF-16 strings and templates, flat records and record arrays, an argument-array effect, mutually recursive functions, and pairs: literals, their elements, destructuring declarations and arrays of pairs. Contracts in the sources state a functional specification for each extension: copying returns its input, reversal its reverse, concatenation the two inputs in order, the accumulator result is three times the input length (with a loop invariant), string copying preserves code units, formatted labels have the expected UTF-16 length, swapping record fields is an involution, in-place append adds the value after the old contents, the mutually recursive length predicates are complementary, and destructuring a pair literal returns the difference of its elements. The nested counter-loop and guarded-call contracts are automatic. In [`callbacks.ts`](generated/callbacks.ts), `countAll` requires its callback to accept every element, and `countAbove` passes it an arrow function that captures a bound, which discharges that requirement from its own precondition. The residual proofs in `Generated.lean` are induction on length for the parity predicates and preservation of the consumed-prefix invariant for an exact iterator copy.

Lake tracks the TypeScript sources and generator files as dependencies, so editing a program or the translator rechecks the generated links.

[`estoolkit/`](estoolkit/README.md) holds `sum`, `mean` and the numeric fast path of `sortedIndex` from [es-toolkit](https://github.com/toss/es-toolkit) at commit `c70e15eab45a4b6e34a3c29041ded945266a20d7` ([LICENSE](estoolkit/LICENSE)), where `mean` imports `sum`. The sources are es-toolkit's `src/math/sum.ts` and `src/math/mean.ts` with contract tags added. Their contracts are the documented results for an empty array: `sum` returns `0`, which its loop invariant carries, and `mean` returns `NaN`. [`EsToolkit/Sum.lean`](EsToolkit/Sum.lean) verifies `sum.ts`; [`EsToolkit/Mean.lean`](EsToolkit/Mean.lean) imports it and verifies `mean.ts`, whose generated proof of termination and hand proof of the postcondition use `sum_spec`, and states `mean_empty`: a call of the deep `mean`, from a world binding `mean` and the imported `sum`, on an empty array returns NaN. [`EsToolkit/SortedIndex.lean`](EsToolkit/SortedIndex.lean) proves the least insertion index of a sorted dense NaN-free numeric array, with bounded unsigned midpoint arithmetic and duplicate values allowed. Its source patches, pin and differential checks are in the corpus README. Seven more es-toolkit functions are higher-order: `partition`, `takeWhile` and `dropWhile` take predicate callbacks, `dropWhile` passes `findIndex` an arrow function that captures the array and the predicate, and `difference`, `intersection`, `uniq` and `compact` use `filter`, `includes` and number truthiness. Their contracts state the results as filters, prefixes and suffixes of the input and as membership by SameValueZero; [`EsToolkit/`](EsToolkit) proves them.

The [TheAlgorithms case study](thealgorithms/README.md) pins sixteen real search, sort and arithmetic implementations. [`TheAlgorithms/`](TheAlgorithms) verifies linear search and merge sort with contracts; [`TheAlgorithmsShallow/`](TheAlgorithmsShallow) generates the models and links of nine more algorithms with in-place writes, swaps, nested loops and calls between helpers, and states the correctness of bubble, insertion and selection sort and of both binary searches as contracts whose obligations their hand proofs discharge. Its [data structures](thealgorithms/README.md#data-structures) are classes: [`TheAlgorithms/Heap.lean`](TheAlgorithms/Heap.lean) verifies the min-heap, with the heap order as its class invariant and the multiset behavior of `insert` and `extract` as contracts, after fixing the [bug](thealgorithms/HEAP_BUG.md) that a zero-valued child stops `sinkDown`, and carries the contracts to the deep semantics through the links of the class: a deep `extract` returns a smallest element (`extract_min`), and inserting 0, 0 and 1 into a new heap and extracting three times returns 0, 0 and 1 (`insert_extract_001`); [`TheAlgorithms/Stack.lean`](TheAlgorithms/Stack.lean) verifies the stack and the array queue. [`TheAlgorithms/CalculateMean.lean`](TheAlgorithms/CalculateMean.lean) verifies the mean, a `reduce` with an arrow function. [`TheAlgorithms/Knapsack.lean`](TheAlgorithms/Knapsack.lean) verifies the 0-1 knapsack table down to optimality, and [`TheAlgorithms/BellmanFord.lean`](TheAlgorithms/BellmanFord.lean) Bellman-Ford over adjacency lists of pairs: its distances are the least costs of walks from the start, and it returns `undefined` exactly when a cycle of negative cost is reachable. [`TheAlgorithms/QuickSort.lean`](TheAlgorithms/QuickSort.lean) verifies quick sort with its random pivot: for every random sequence, `QuickSort` returns a permutation of its input that agrees with it outside the interval `[left, right]` and is sorted on it when it has no NaN, with the interval's length as the measure of its recursion. [`TheAlgorithms/Dijkstra.lean`](TheAlgorithms/Dijkstra.lean) verifies Dijkstra's algorithm and its priority queue, after fixing [the queue's key](thealgorithms/DIJKSTRA_BUG.md), and carries the result to the deep semantics through the links of the queue and of `dijkstra` (`dijkstra_correct`): for natural weights, a deep call returns the least costs of walks from the start.

## TypeScript display and counterexamples

Import `JS.Verify` and use `set_option ts.pp true` to display the shallow model vocabulary in goals and hovers. `verify_ts` enables this option in its surrounding scope. Set `ts.pp false` to inspect the Lean representation. Proofs still use ordinary Lean syntax: the display translates comparisons to `<`, `<=`, `===` and `!==`, array sizes and extracts to `.length` and `.slice(...)`, immutable pushes to `[...xs, x]`, Number arithmetic to `+`, `-` and `*`, model applications to calls, and generated records to object literals. Number bit patterns print as round-tripping decimal literals, with `NaN`, infinities and `-0` preserved; UTF-16 strings preserve lone surrogates as `\uXXXX` escapes. Expressions outside this vocabulary retain their Lean notation.

[`Display.lean`](Display.lean) checks the presentation on the generated models and a sort-proof goal. It also demonstrates `#ts_check`:

```lean
#ts_check ∀ left right : Array JS.Number,
  JS.Verify.Lib.Sorted left → JS.Verify.Lib.Sorted right →
    (Sorting.Merge.merge left right).all (decide <| JS.Verify.Lib.Sorted ·)
```

The command evaluates executable models on 512 repeatable edge-case and pseudorandom inputs and reports the first falsifying assignment in TypeScript syntax. The merge conjecture fails because the singleton inputs can contain NaN, even though each input is sorted. `#ts_check ∀ xs : Array JS.Number, (Sorting.Merge.mergeSort xs).all (·.size = xs.size)` exercises a true property and reports that no counterexample was found. This is bounded testing, not a proof; the kernel-checked correctness theorems are the sorts' `_spec` theorems.

Inputs may be `JS.Number`, `Nat`, `Int`, `Bool`, `JS.JSString`, small arrays of these, or generated records. Number cases include both zeros, NaN payloads, infinities, subnormals and safe-integer boundaries; string cases include lone and paired surrogates. State the property with leading universally quantified inputs followed by decidable preconditions and a decidable conclusion. An executable `Decidable` instance is required; unsupported input types and non-executable propositions produce an error. Inside a proof, `ts_counterexample` tests the current goal with local hypotheses as preconditions, reports the same diagnostic, and leaves the proof goal untouched.

## Contracts

A function's contract is a set of JSDoc tags on its declaration, and a loop's invariant a JSDoc comment on the loop. Their expressions are TypeScript, which the frontend parses with the TypeScript parser at their position in the module and type-checks with `tsc` against [`spec.d.ts`](../parse/spec.d.ts), the ambient declaration of the contract vocabulary; the checker binds `result` to the function's return type and each quantified variable to `number`. `node ../parse/contracts.ts FILE.ts` prints the module's JSON with its contracts next to it, each with its kind, position, text and the expression in the module's syntax.

| tag | on | Lean |
| --- | --- | --- |
| `@requires e` | function | the hypothesis `requires_k : ⟦e⟧` of each of the function's obligations and of its `_spec` theorem, where `k` is the tag's index among the function's `@requires` tags; a call of the function obliges its caller to establish it (below) |
| `@ensures e` | function | the obligation `f.ensures_k : ∀ params, oks → requires → ∀ r, f params = some r → ⟦e⟧`, where `k` is the tag's index among the function's `@ensures` tags and `result` is `r`; with `f.returns : ∀ params, oks → requires → ∃ r, f params = some r`, the generated `f_spec` states that the model returns a result with every postcondition |
| `@invariant e` | `while`, `for` or supported `for-of` loop, including loops nested in annotated loops or blocks | the definitions `f.loop_k.invariant`, the conjunction of the loop's invariant tags over the state, and `f.loop_k.frame`, what the loop keeps (the variables it does not write, unchanged parameters equal to their function arguments or, for mutable parameters of inner loops, their enclosing entry values, the size bounds of arrays and integers and the counters' signs), where `k` is the loop's index in its function; the obligations `f.loop_k.init` (both hold of the state at the loop, `f.loop_k.entry`, after the declaration in a `for (let …)` head, whose variable the tags may mention) and `f.loop_k.preserved` (`SM.LoopStep`: from them an iteration whose test holds is not stuck, and keeps them and decreases the measure unless it leaves the loop); and the generated `f.loop_k.exit` (`SM.LoopExit`: the loop ends at a false test or by the body's `break` or `return`) |
| `@decreases e` | recursive function or loop | the measure of the model's well-founded recursion or loop, replacing the sizes of the array parameters or the counter's distance to its bound; on a loop, integer arithmetic over integer variables and array lengths, and contract expressions of integer value |
| `@spec` | function | the model stays reducible and has no obligations; contracts call it as a function |
| `@invariant e` | class | the definition `C.Inv this`, the conjunction of the class's invariant tags over the instance's state `this`; the constructor's obligation `C.constructor.invariant` establishes it, every method assumes it as the hypothesis `invariant`, and a method that writes its receiver has the obligation `C.m.invariant` that preserves it; an instance passed to a function satisfies it, and a function that writes an instance parameter `x` has the obligation `f.invariant_x` |
| `@noinvariant` | private or protected method | the method neither assumes nor preserves the class invariant, for helpers that run while it is broken |

Every obligation also has the implicit hypotheses `hok_i` of its parameters: arrays have at most `2^32 - 1` elements and integers are safe. The models' pieces for the automation and for hand proofs are named: a loop's `f.loop_k.cond`, `.body`, `.update` and `.measure`, and for a loop body without `break` or `return` the rewrites `f.loop_k.no_break` and `f.loop_k.no_return`.

The meaning of a contract expression is its translation over the models, so a contract means what the code means: comparisons and arithmetic on numbers are binary64. Lengths and quantified variables are naturals, counters and integer variables are `Int`; a comparison between a natural and an integer converts the natural.

| TypeScript | Lean |
| --- | --- |
| `xs.length`, `s.length` | `xs.size`, `s.length` (a natural) |
| `a + b`, `a - b`, `a * b` on naturals and integers | the same operations on `Int` |
| `a + b`, `a - b` on numbers | `JS.Number.add a b`, `JS.Number.sub a b` |
| `a < b`, `a <= b`, `a > b`, `a >= b` on numbers | `lessThan a b = some true`, `lessThan b a = some false`, `lessThan b a = some true`, `lessThan a b = some false` |
| `a === b`, `a !== b` on numbers | `JS.Number.equal a b = true`, `= false` |
| `===`, `!==`, `<`, `<=` on integers and strings | `=`, `≠`, `<`, `≤` |
| `a === b` on Booleans | `⟦a⟧ ↔ ⟦b⟧` |
| `!e`, `a && b`, `a \|\| b` | `¬⟦e⟧`, `⟦a⟧ ∧ ⟦b⟧`, `⟦a⟧ ∨ ⟦b⟧` |
| `!a \|\| b` | `⟦a⟧ → ⟦b⟧` |
| `xs[i]` | `xs[i]` with its range proof inside a quantifier that establishes `i < xs.length`; `xs[i]!` otherwise |
| `xs.slice(i, j)`, `[...a, x]`, `c ? a : b`, `p.x`, templates, string methods | as in code |
| `f(x)` | `f x = some ⟦…⟧` in a comparison with a value, `f x` otherwise |
| `result` | the model's result `r`; of a function returning `T \| null`, `r.getD 0` |
| `result === null`, `result !== null` | `r = none`, `r ≠ none` |
| `forall(i, range, body)` | `∀ i : Nat, ∀ h_i : ⟦range⟧, ⟦body⟧` |
| `exists(i, range, body)` | `∃ i : Nat, ∃ h_i : ⟦range⟧, ⟦body⟧` |
| `same(a, b)` | `⟦a⟧ = ⟦b⟧`: the same numbers bit for bit, arrays element by element, records field by field; a Number and an integer: the Number is the integer's |
| `permutation(a, b)` | `⟦a⟧.toList.Perm ⟦b⟧.toList` |
| `snapshot(e)` | the value at entry to the annotated loop; a ghost argument of its invariant and exit theorem |
| `old(e)` | `⟦e⟧` over the arguments as passed, also inside loop invariants; in `@ensures`, a parameter the function writes denotes its final contents |
| `this`, `this.f` | the receiver's state `this : C` of a method and its field; in `@ensures`, the final state of a receiver the method writes, and of a constructor the constructed instance |
| `x.m(...)`, `x.g` | `C.m x …`, a call of a method or getter that writes nothing, compared like `f(x)` |
| `Number.isNaN(x)` | `x.isNaN` |
| `String(n)` | `n.toJSString` |
| `xs.toReversed()` | `xs.reverse` |
| `p(x, i, a)` of a callback parameter `p` | `p (x, i, a)`, the callback's model applied to the tuple of its arguments; it is total, so the value is not an `Option` |
| `xs.filter(x => e)`, `xs.map(x => e)`, `xs.some(x => e)`, `xs.every(x => e)` | `xs.filter (fun x => ⟦e⟧)`, `xs.map …`, `xs.any …`, `xs.all …`; with an index parameter `(x, i) => e`, `filterI`, `mapI`, `someI` and `everyI` of `fun x i => ⟦e⟧` with `i : Nat`; a callback parameter in place of the arrow is its model |
| `xs.includes(v)`, `xs.indexOf(v)` of an array | `includesA xs v` (SameValueZero), `indexOfA xs v` (strict equality, `-1` when absent) |
| `xs.reduce((a, x) => e, init)` | `xs.foldl (fun a x => ⟦e⟧) init` |
| `a / b` on numbers | `JS.Number.div a b` |
| `subsequence(a, b)` | `⟦a⟧.toList.Sublist ⟦b⟧.toList`: `a` is `b` with some elements removed, in order |
| `result[0]`, `result[1]` of a function returning a pair of arrays | `r.1`, `r.2` |
| `p[0]`, `p[1]` of a pair of primitives, such as an element of an array of pairs | `p.1`, `p.2` |
| `Infinity` | the Number `+∞` |

A callback parameter's contract is a property of its model in the higher-order function's `@requires`, such as `forall(i, i < xs.length, pred(xs[i]))`, and the function's postconditions speak of the model: `partition`'s are `same(result[0], arr.filter((x, i) => isInTruthy(x, i, arr)))` and its complement. At a call with an arrow function, the model is the arrow's model applied to the values it captures, which unfolds to its body: the obligation `f.«g_k».requires` states the callee's preconditions of it, and the caller's facts from the callee's `_spec` theorem hold of it. The higher-order function and its contract are verified once, and every call site instantiates them; the arrow's certificate (`«f.arrow_k».callback`) discharges the callee's `Callback` hypothesis in the link.
| `a[i][j]`, `a[i].length` on arrays of arrays | `a[i]![j]!`, `a[i]!.size` |
| `Number.isSafeInteger(x)` | `JS.Shallow.isSafeInteger x` |
| `thrown` | in `@ensures` of a function that may throw, `r = .throw`: the call threw |
| `result` of a function that may throw | `r.result`, the returned value of `r = .ret v` |
| `result === undefined`, `result !== undefined` | `r = none`, `r ≠ none` for a function returning `T \| undefined` |

A function with a `throw new Error(message)` statement may throw: its model's result is `Thrown R`, `.ret v` for a returned value and `.throw` for a thrown exception, and its link's call postcondition has the exception case, a thrown value that leaves the caller's cells as they were. The thrown value is `new Error(message)` with a literal message, through the realm's `Error`; such a function returns no object or `undefined`, and has no `for-of` loop. Contracts say when the function throws with the reserved name `thrown`, and what it returns otherwise with `result`; calls of a function that may throw are not supported. A function returning `T | undefined` for an object type `T` returns `undefined` or an object variable, `Option T` in its model. JSDoc `@throws` stays prose. Any other `throw` leaves the modelled fragment: the model is stuck there.

A function that calls `Math.random`, directly or through its callees, takes the host's random stream `«#rand» : JS.Shallow.Rand` as its last argument and returns the final stream with its result, `r.2`; its link holds for every oracle the host provides ([the generator](../parse/README.md#generating-verified-models)). Its obligations quantify over `«#rand»` like over the other arguments, so its contracts hold for every random sequence without mentioning the stream; `result` and the final contents of written arrays are read from `r.1`.

### Obligations and their proofs

`verify_ts` elaborates each obligation's statement and tries its generated proof. An obligation it proves becomes a theorem by its name; one it does not is a residual obligation. A residual obligation is proved in the Lean file of the `verify_ts` command, after it, by its name alone: `theorem merge.ensures_2 := by …`, whose statement is the generated one with its binders introduced under their TypeScript names. An obligation that uses another obligation or theorem waits until it exists, and its generated proof is tried again then, so a callee's residual proof also closes its callers' obligations where the automation can. At the end of the file each obligation still open is an error at the `verify_ts` command, beginning with the TypeScript position of its contract and showing its statement; `#ts_obligations "file.ts"` lists the open ones with their statements, and `set_option ts.traceObligations true` before `verify_ts` reports why each generated proof fails. Names do not depend on line numbers: they are the function, the kind, and the tag's index in its function (`f.ensures_2`), the loop's index for loop obligations (`f.loop_1.preserved`), and the callee and the index of the call among the function's calls of it for preconditions (`f.«g_1».requires`).

A function's `_spec` theorem, which the generator states from its contract and proves from the obligations of the contract, can itself be proved by its name, with its generated statement: `theorem «MinHeap.sinkDown_spec» := by …`. The automation then proves the function's open `returns`, `ensures_k` and `invariant` obligations from it, with the call contract of the function in place of its model, so a proof that establishes the function's results once replaces one theorem per postcondition. `ts_summary lemma` does the same for any proved theorem in the shape of a `_spec` theorem, `∀ xs, hyps → ∃ r, f xs = some r ∧ post`, such as one step of a recursive function from its induction hypothesis (`QuickSort_step`). The obligations of the function's loops and calls keep their own proofs.

A call of a function with `@requires` tags obliges its caller to establish them, including calls inside annotated loops and nested blocks: `f.«g_k».requires` states the callee's preconditions, and the bounds of its array and integer arguments, for the arguments the model computes at the call, from the caller's computed state there (`f.at_g_k`, with the enclosing invariant, loop test and branch guards as hypotheses). Callers see a callee only through its `_spec` theorem, also a callee imported from another verified module: after its contract the models are `@[irreducible]`, except those of `@spec` functions; recursive models are well-founded definitions, irreducible already. An obligation of a recursive function has, for every function of its component, the hypothesis `ih_g`: `g`'s contract for arguments with a smaller measure. The generated `f_spec_lt` combines them by induction on the measure. A call in a loop without invariant tags has no such obligation: a proof that runs the loop, with the `Runs` rules of `JS.Verify.Lib`, establishes the callee's preconditions itself.

### The automation

The generated proof of an obligation unfolds its function's model once and the model's statements with the simp set `ts_model`, runs each loop before the obligation's position from its entry state with `ts_loop`, which replaces the loop's outcome by what `f.loop_k.exit` says of it, runs the rest with `ts_exec`, and closes each remaining goal with `ts_auto`. `ts_prepare` executes the prefix while keeping its state names. `ts_entry` normalizes copies of branch facts and replays the entry with arithmetic bounds, preserving the original arithmetic hypotheses and quantified contract witnesses.

`ts_exec [facts]` executes a model on a symbolic state: it introduces leading binders, simplifies with `ts_model`, decides tests from hypotheses or arithmetic, takes hypotheses apart, substitutes equations of variables, and splits executable tests and values. It abstracts nested proof terms when looking for executable branches. Call contracts are selected by their model's name before their side conditions are proved, including calls exposed as equations in computed arguments; `ts_side` uses permutation lengths and slice arithmetic to establish capacities. A call whose contract preconditions cannot be proved remains open. An unprocessed loop stops execution with a diagnostic requesting an invariant and `ts_loop`. Search has at most 64 steps on each path and 512 steps across all branches.

`ts_auto [facts] [eqs]` tries hypotheses, arithmetic, index steps, permutation lengths and structural permutation composition before simplifying with `ts_simp` and `ts_measure`. It canonicalizes index-based no-NaN and sortedness predicates, and finishes with arithmetic or bounded `grind` saturation (three generations and four splits). Index steps are the `ts_step` rules, which rewrite a counter's successor `(i + 1).toNat` to `i.toNat + 1`, the prefix `xs.slice(0, i + 1)` to the prefix up to `i` with `xs[i]` pushed, filters of a push, an integer index passed as a Number to the natural one and reads after writes, each under bounds that `omega` proves; after them, `ts_range` proves a quantified range `∀ k, lo ≤ k ∧ k < hi + 1 → P k` from a hypothesis over the range without its end point and `P` at the end point, as a loop that advances a counter extends its invariant. The structural permutation stage runs before simplification expands array slices into list operations. `ts_spec_equations` caches each specification model's unfolding equation and its specialization to empty array arguments once per function, so obligations can simplify literal empty-array calls without repeatedly unfolding the model.

The generated stages are model normalization, loop handling, execution and closing. Model normalization, loop handling and closing have budgets of 40,000 heartbeats; execution has 80,000, or 200,000 for a function with annotated loops; each budget is multiplied by one more than the number of loops the obligation runs, so an outer loop's preservation that runs two inner loops has three times the budget, and the closing stage's budget by the number of goals it closes. These limits are independent of heartbeat options in hand proofs. The entry theorem of an inner loop takes the enclosing loop's test before the model stage simplifies it. `ts.traceObligations` reports each stage's elapsed milliseconds and goal counts, the stage that fails, and total time for each automatic or residual obligation. Proof validation reports incomplete proof terms separately. Generated contract theorems are reported separately from obligations.

A residual execution exposes tests as `h_<test>`, call results as `r_<callee>_<k>` and their contracts as `h_<callee>_<k>`. An invariant's tags have the stable names `hinv_1`, `hinv_2`, and so on in source order; facts from a loop exit use `hexit_invariant_1`, `hexit_invariant_2`, and so on. Subfacts of a tag or contract retain their parent's name with a numeric suffix. Loop states are named `loop_state`.

A permutation postcondition contributes its length equality to the generated `_spec` theorem and recursive hypothesis. `ts_side` uses these equalities and slice lengths when proving allocation capacities at calls. A loop with breaking branches also has a `.break_test` predicate and a proved `.breaks` theorem; `ts_loop` attaches that predicate to the breaking exit.

A specification predicate can have a proved bridge to a canonical library predicate. Register it with `ts_spec_bridge lemma_name`, for example `ts_spec_bridge isSorted_sorted` for a theorem `isSorted xs = some true ↔ Sorted xs`. Registration adds the theorem to `ts_predicate` and retries waiting obligations. Class invariants can call specification predicates; the generator emits their dependencies before the invariant. `ts_exec` and `ts_auto` use this set to present library predicates in residual goals; the bridge itself is an ordinary kernel-checked theorem.

Loop entry replay uses explicit simplifier rewrite proofs (`implicitDefEqProofs := false`). This keeps the proof shallow when an entry state contains a length coerced to an integer, such as `↑weights.size`, and allocates nested arrays from that length. [`LoopEntry.lean`](../semantics/test/verify/LoopEntry.lean) checks this case through `ts_loop`.

### A worked example

[`generated/accumulators.ts`](generated/accumulators.ts) states its result with a postcondition and its loop with an invariant:

```ts
/** @ensures result === xs.length * 3 */
export function accumulators(xs: number[]): number {
  const left: number[] = [];
  const right: number[] = [];
  let i = 0;
  let count = 0;
  let total: number = 0;
  /** @invariant i <= xs.length && left.length === i && right.length === i && count === i */
  while (i < xs.length) {
    left.push(xs[i]);
    right.push(xs[i]);
    total += xs[i];
    count += 1;
    i += 1;
  }
  return left.length + right.length + count;
}
```

The generator emits `accumulators.loop_1.invariant s`, the conjunction `s.i ≤ s.xs.size ∧ s.left.size = s.i ∧ s.right.size = s.i ∧ s.count = s.i` over the state `s`, its frame `accumulators.loop_1.frame xs s₀ s` (`s.xs = xs`, the arrays' sizes at most `2^32 - 1`, the integers safe, `0 ≤ s.i` and `0 ≤ s.count`), and four obligations. `accumulators.loop_1.init` and `accumulators.loop_1.preserved` are proved by running the declarations and the loop body: the pushes stay within capacity since `s.left.size = s.i < s.xs.size`, and the counters stay safe. `accumulators.returns` and `accumulators.ensures_1` run the declarations, replace the loop by its exit (the invariant with `s.i = s.xs.size`), and compute the result `3 * xs.size`. `accumulators_spec` follows.

In [`sorting/mergeSort.ts`](sorting/mergeSort.ts) the automation proves `merge`'s termination and its permutation postcondition from the invariant, but the invariant's preservation is residual. `#ts_obligations` shows its statement:

```lean
theorem Sorting.Merge.merge.loop_1.preserved -- sorting/mergeSort.ts:42:3: loop invariant preservation
  ∀ (left right : Array JS.Number),
    left.length ≤ 4294967295 →
      right.length ≤ 4294967295 →
        left.length + right.length ≤ 4294967295 →
          ∀ (s₀ s : merge.State),
            merge.loop_1.frame left right s₀ s →
              merge.loop_1.invariant s →
                JS.Shallow.SM.LoopStep merge.loop_1.cond merge.loop_1.body merge.loop_1.measure
                  (fun s => merge.loop_1.frame left right s₀ s ∧ merge.loop_1.invariant s) s
```

[`Sorting/Merge.lean`](Sorting/Merge.lean) proves it as `theorem merge.loop_1.preserved := by …`: `ts_exec` runs the body in each branch of the comparison, leaving the frame, the permutation and the sortedness of the new state, which the library's `invariant_left` and `invariant_right` give, and the capacity of `push`, which follows from the permutation's length and `merge`'s precondition.

### Coverage on the examples

| Lean module | obligations | automatic (share) | from summaries | hand proofs |
| --- | ---: | ---: | ---: | ---: |
| `Generated` | 70 | 68 (97.1%) | 0 | 2 |
| `Sorting/Insert`, `Sorting/Insertion` | 7 | 5 (71.4%) | 0 | 2 |
| `Sorting/Merge` | 9 | 6 (66.7%) | 0 | 3 |
| `TheAlgorithms/LinearSearch` | 4 | 3 (75.0%) | 0 | 1 |
| `TheAlgorithms/MergeSort` | 9 | 6 (66.7%) | 0 | 3 |
| `TheAlgorithms/CalculateMean` | 2 | 2 (100.0%) | 0 | 0 |
| `TheAlgorithmsShallow/BinarySearch` | 8 | 3 (37.5%) | 0 | 5 |
| `TheAlgorithmsShallow/BubbleSort` | 8 | 7 (87.5%) | 0 | 1 |
| `TheAlgorithmsShallow/InsertionSort` | 8 | 4 (50.0%) | 0 | 4 |
| `TheAlgorithmsShallow/SelectionSort` | 8 | 6 (75.0%) | 0 | 2 |
| `EsToolkit/Sum` | 4 | 4 (100.0%) | 0 | 0 |
| `EsToolkit/Mean` | 2 | 1 (50.0%) | 0 | 1 |
| `EsToolkit/SortedIndex` | 6 | 5 (83.3%) | 0 | 1 |
| `EsToolkit/Partition` | 5 | 5 (100.0%) | 0 | 0 |
| `EsToolkit/Difference` | 5 | 4 (80.0%) | 0 | 1 |
| `EsToolkit/Intersection` | 4 | 4 (100.0%) | 0 | 0 |
| `EsToolkit/Compact` | 4 | 3 (75.0%) | 0 | 1 |
| `EsToolkit/Uniq` | 6 | 5 (83.3%) | 0 | 1 |
| `EsToolkit/TakeWhile` | 6 | 6 (100.0%) | 0 | 0 |
| `EsToolkit/DropWhile` | 4 | 2 (50.0%) | 0 | 2 |
| `EsToolkit/NaN` | 2 | 1 (50.0%) | 0 | 1 |
| `TheAlgorithms/Heap` | 25 | 6 (24.0%) | 14 | 5 |
| `TheAlgorithms/Stack` (`stack.ts`, `array_queue.ts`) | 14 | 13 (92.9%) | 0 | 1 |
| `TheAlgorithms/Knapsack` | 7 | 0 (0.0%) | 0 | 7 |
| `TheAlgorithms/QuickSort` | 21 | 4 (19.0%) | 11 | 6 |
| `TheAlgorithms/Dijkstra` | 45 | 9 (20.0%) | 27 | 9 |
| total | 293 | 182 (62.1%) | 52 | 59 |

The column *from summaries* counts the obligations that the automation derives from twelve proved summaries of functions: the `_spec` theorems of the heap's `bubbleUp`, `sinkDown`, `insert` and `extract`, of the six methods of Dijkstra's `PriorityQueue` and of quick sort's `partition`, and the one-step summary `QuickSort_step`.

Bubble sort, selection sort and iterative binary search carry their loop invariants as tags. Their loop inductions and semantic models are generated; hand proofs discharge preservation and the remaining entry or finishing obligations. Insertion sort states its held-value hole using loop-entry snapshots in nested-loop contracts. Recursive binary search's contract fixes the initial window, so its induction hypothesis does not apply to recursive subwindows; the hand proof strengthens the statement to arbitrary windows.

The hand proofs fall into the following groups. Names are relative to the namespace of the module.

| module | obligations | cause |
| --- | --- | --- |
| `generated/forOfCopy.ts` | `forOfCopy.loop_1.preserved` | Relate one push to the next consumed input prefix, preserving bitwise equality. |
| `generated/mutual.ts` | `evenLength.ensures_1` | Mutual induction on the array length; saturation does not invent the parity invariant. |
| `sorting/insert.ts` | `insert.ensures_2` | Propagate comparisons and no-NaN through insertion using the registered sortedness bridge. |
| `sorting/sort.ts` | `sort.ensures_2` | Propagate no-NaN through the recursive permutation and apply the callee's conditional sortedness contract. |
| `sorting/mergeSort.ts` | `merge.loop_1.preserved` | Maintain suffix bounds, sortedness and the accumulator permutation in both comparison branches. |
| `sorting/mergeSort.ts` | `merge.ensures_2` | Connect the `@spec` predicate and quantified suffix bounds to the merge invariant's finishing lemma. |
| `sorting/mergeSort.ts` | `mergeSort.ensures_2` | Propagate no-NaN through slices and recursive permutations, including the small-array case. |
| `thealgorithms/linear_search.ts` | `linearSearch.ensures_1` | Distinguish normal loop exit from a matching `break`, preserving the first-match property. |
| `thealgorithms/merge_sort.ts` | `merge.loop_1.preserved`, `merge.ensures_2` | Maintain and finish the merge invariant with the strict comparison, including no-NaN order reasoning. |
| `thealgorithms/merge_sort.ts` | `mergeSort.ensures_2` | No-NaN propagation through slices and recursive permutations. |
| `thealgorithms/shallow/bubble_sort.ts` | `bubbleSort.loop_1.preserved` | One-step swap/permutation and running-maximum reasoning. |
| `thealgorithms/shallow/insertion_sort.ts` | `insertionSort.loop_1.init`, `insertionSort.loop_1.preserved`, `insertionSort.loop_2.preserved`, `insertionSort.ensures_3` | Connect the loop-entry snapshot to the held-value hole, preserve it through a shift, insert the held value into the sorted prefix and finish prefix sortedness. |
| `thealgorithms/shallow/selection_sort.ts` | `selectionSort.loop_1.preserved`, `selectionSort.loop_2.preserved` | Maintain the running minimum and use the generated scan exit to extend the settled prefix after a swap. |
| `thealgorithms/shallow/binary_search.ts` | `binarySearchIterative.loop_1.init`, `binarySearchIterative.loop_1.preserved`, `binarySearchIterative.ensures_2` | Checked midpoint bounds and order transitivity for the excluded regions; replay the early range checks around the generated loop exit and combine the excluded regions to prove absence. |
| `thealgorithms/shallow/binary_search.ts` | `binarySearchRecursive.returns`, `binarySearchRecursive.ensures_1`, `binarySearchRecursive.ensures_2` | The contract fixes the initial window; its induction hypothesis therefore does not apply to recursive subwindows. The proof strengthens the contract to arbitrary windows. |
| `estoolkit/sortedIndex.ts` | `sortedIndex.loop_1.preserved` | Order transitivity extends the excluded prefix or suffix after each unsigned midpoint comparison. |
| `estoolkit/mean.ts` | `mean.ensures_1` | Connect the imported `sum` contract to the NaN result of `0 / 0`. |
| `thealgorithms/data_structures/heap.ts` | `MinHeap.bubbleUp.loop_1.preserved`, `MinHeap.sinkDown.loop_1.init`, `MinHeap.sinkDown.loop_1.preserved` | Preserve heap order and permutations through swaps, child selection and loop exits. Registered predicate bridges translate the quantified contracts to `HeapOrd`, `UpHole`, `DownHole` and `NoNaN`. |
| `thealgorithms/data_structures/heap.ts` | `MinHeap.insert.«MinHeap.bubbleUp_1».requires`, `MinHeap.extract.«MinHeap.sinkDown_1».requires` | Establish the helpers' preconditions after an append and after the root's removal. |
| `thealgorithms/data_structures/heap.ts` | proofs of `MinHeap.bubbleUp_spec`, `MinHeap.sinkDown_spec`, `MinHeap.insert_spec`, `MinHeap.extract_spec`, from which the automation derives the 14 remaining obligations of the four contracts | Run `sinkDown` to its loop's exit, and transfer heap order, no-NaN and multiset facts through append, root removal and the helper contracts. |
| `thealgorithms/data_structures/array_queue.ts` | `ArrayQueue.dequeue.ensures_1` | Relate the shifted element and remainder to the original queue. |
| `estoolkit/difference.ts` | `difference.ensures_4` | An element the second array does not include is a member of the filtered result. |
| `estoolkit/compact.ts` | `compact.loop_1.preserved` | Extend the prefix filter, identifying the test `if (item)` with the contract's `x !== 0 && !Number.isNaN(x)`. |
| `estoolkit/uniq.ts` | `uniq.loop_1.preserved` | Coverage, provenance and first occurrence after a push or a skip, with SameValueZero relating the key `0` to a signed zero. |
| `estoolkit/dropWhile.ts` | `dropWhile.ensures_2`, `dropWhile.ensures_3` | Case on `findIndexI_spec`: no rejected element, or a first one at the start of the suffix. |
| `estoolkit/stubNaN.ts` | `stubNaN.ensures_1` | Evaluate `Number.isNaN` of the model's `NaN` result by `rfl`. |
| `thealgorithms/dynamic_programming/knapsack.ts` | `knapsack.loop_1.init`, `knapsack.loop_1.preserved`, `knapsack.loop_2.init`, `knapsack.loop_2.preserved`, `knapsack.returns`, `knapsack.ensures_1`, `knapsack.ensures_2` | Evaluate the table's allocation, reads and writes at natural indices and unfold one step of the `best` model per cell; compose the outer iteration from the inner loop's entry and exit. The automation does not unfold `fill2`, `read2` and `upd2` or the recurrence's one-step equations. |
| `thealgorithms/quick_sort.ts` | `choosePivot.ensures_1` | Read the safe-integer bounds as naturals and bound `Math.floor(sample * (right - left + 1))` below the interval's length for every sample (`floor_mul_lt`). |
| `thealgorithms/quick_sort.ts` | `partition.choosePivot_1.requires`, `partition.loop_1.preserved`, `partition.loop_2.preserved`, `partition.loop_3.init`, `partition.loop_3.preserved` | Keep the scans in bounds with the pivot at `right`; compose the scans' generated entry and exit theorems for an outer iteration and evaluate its swap (`outer_step`). |
| `thealgorithms/quick_sort.ts` | proof of `partition_spec`, from which the automation derives `partition.returns` and `partition.ensures_1` to `partition.ensures_5` | Run the model to the outer loop's exit and place the pivot with the final swap (`partition_run`, `final_step`). |
| `thealgorithms/quick_sort.ts` | `ts_summary QuickSort_step`, from which the automation derives `QuickSort.returns` and `QuickSort.ensures_1` to `QuickSort.ensures_4` | Unfold one recursion step with the recursive calls' contracts; the sorted parts on both sides of the pivot make the interval sorted (`sorted_of_partition`). |
| `thealgorithms/graph/dijkstra.ts` | `PriorityQueue.bubbleUp.loop_1.preserved`, `PriorityQueue.sinkDown.loop_1.init`, `PriorityQueue.sinkDown.loop_1.preserved` | Preserve the heap order on priorities, the positions of the keys and the multiset through swaps, child selection and loop exits; the order goes through `HeapOrder` on the priorities, the positions through `KeyedHeap.Keyed.swap`. |
| `thealgorithms/graph/dijkstra.ts` | the four helper preconditions of `insert`, `extract` and `increasePriority`, and proofs of the `_spec` theorems of `PriorityQueue.constructor`, `bubbleUp`, `sinkDown`, `insert`, `extract` and `increasePriority`, from which the automation derives the 27 remaining obligations of the six contracts | Evaluate the models over the array of pairs with `simp (disch := omega)`, and `swap` and the constructor statement by statement with `rw` (`swap_eq`, `constructor_eq`); append, remove the root and replace an entry, keeping the positions (`Keyed.push`, `Keyed.popRoot`, `Keyed.setSame`) and the hole of the helper they call. |
| `thealgorithms/graph/dijkstra.ts` | `dijkstra.returns`, `dijkstra.«PriorityQueue.insert_1».requires` | Run the search with `Runs` (`dijkstra_runs`): the extracted vertex has a least distance in the queue, so a relaxation inserts a vertex without a distance or lowers a queued one; `dijkstra_model` gives the least costs of walks. |

The hand proofs supply invariants or strengthened induction hypotheses, connect recursive specification models to the library's order predicates, and prove the merge invariant's order properties. They use the same execution tactics and `JS.Verify.Lib` lemmas as the automatic stages.

[`generated/bag.ts`](generated/bag.ts) has a class with an invariant relating its two fields, a getter, a function that writes an instance parameter and a client that constructs an instance and passes it; [`generated/walker.ts`](generated/walker.ts) has a record field. The automation proves all of their obligations. `Bag`'s methods and getter are linked; its constructor, which runs field initializers, the function and the client, and `Walker`'s members, which read and write its record field, have models and contracts only. The `@spec` methods and getters that return an expression have an equation `C.m.eq` that the automation unfolds. [`generated/conditions.ts`](generated/conditions.ts), without classes, links calls and truthiness tests in conditions, `pop` as a statement and `throw`.

An obligation that is false is refuted by a proof of its negation, `ts_refute f.ensures_1 := …` after the `verify_ts` command: the theorem `f.ensures_1.refuted` records it, and the obligations and theorems that wait for it stay unproved without errors. The [heap bug](thealgorithms/HEAP_BUG.md) is refuted this way.

Nested loop and call contracts require an invariant on every enclosing loop. Their entry states execute the prefix inside the closest enclosing loop and retain branch guards. Calls in loop heads are unsupported. The iterator frontend assigns an enclosing mutable primitive variable, pins its traversed array and rejects nested iterators. In a `for-of` invariant, the reserved ghost `iteration` is the number of elements consumed; it starts at zero and advances on normal completion or `continue`. Iterator preservation also proves that the traversed array is unchanged. `old(argument)` in a loop invariant denotes the original function argument, while ordinary variable names denote the current loop state. The checked unsigned shift fragment is `>>> 1` on integers in `0..2^32-1`; wrapped and negative operands leave the model.

# Verification library

`import JS.Verify.Lib` supplies the shared facts for generated TypeScript models. `JS.Verify` imports it. Array, list, invariant and Boolean-comparison lemmas are in `JS.Verify.Lib`; raw Number facts are in `JS.Number`. All proofs use Lean's standard library.

```lean
import JS.Verify.Lib
open JS JS.Verify.Lib

example {a b c : Number} (hab : le a b) (hbc : le b c) : le a c := by grind
example (xs : Array Number) (i : Nat) : xs.extract 0 i ++ xs.extract i xs.size = xs := by simp
```

## Relations and sortedness

`le a b` abbreviates `JS.Number.lessThan b a = some false`. `Sorted xs` has exactly one definition: `xs.toList.Pairwise le`. `NoNaN xs` says every member has `isNaN = false`; it is separate from sortedness, which is vacuous on singleton arrays. Permutations compare Number encodings, so they preserve NaN payloads and both signed zeros separately. JavaScript equality identifies signed zeros and never identifies NaN with itself.

| JavaScript | Proposition in the generated models |
| --- | --- |
| `a < b` | `JS.Number.lessThan a b = some true` |
| `a <= b` | `le a b`, equivalently `JS.Number.lessThan b a = some false` |
| `a > b` | `JS.Number.lessThan b a = some true` |
| `a >= b` | `le b a`, equivalently `JS.Number.lessThan a b = some false` |
| `a === b` | `JS.Number.equal a b = true` |

The compositional models use the Boolean functions `JS.Shallow.lt`, `le`, `gt`, `ge` and `eq`; `lt_true`, `le_true`, `gt_true` and `ge_true` simplify their true tests to these propositions, and `eq` is definitionally `JS.Number.equal`.

## Number order

These names are in `JS.Number` unless prefixed otherwise. Hypotheses about non-NaN operands are required only where a comparison does not already establish them.

| Lemma | Statement |
| --- | --- |
| `nonNaN_cases` | A non-NaN Number is rational-valued, negative infinity, or positive infinity. |
| `bits_eq_iff` | Equality of bit fields is equality of Number values. |
| `negInf_ne_posInf` | Negative and positive infinity have distinct encodings. |
| `isNaN_of_lessThan` | A comparison returning `some b` excludes NaN in both operands. |
| `lessThan_defined` | Two non-NaN operands have a Boolean comparison result. |
| `lessThan_false_of_not_true` | Outside NaN, a comparison that is not `some true` is `some false`. |
| `le_of_lessThan` | `a < b` implies `a <= b`. |
| `not_lessThan_refl` | A non-NaN Number compares non-strictly with itself. |
| `not_lessThan_total` | Two non-NaN operands compare non-strictly in at least one direction. |
| `not_lessThan_trans` | Non-strict comparisons compose. |
| `lessThan_self` | `lessThan x x = some false` iff `x` is not NaN. |
| `lessThan_self_ne_true` | No Number is strictly below itself. |
| `lessThan_trans` | Two successful strict comparisons compose. |
| `lessThan_of_lt_of_le` | `a < b` and `b <= c` imply `a < c`. |
| `lessThan_of_le_of_lt` | `a <= b` and `b < c` imply `a < c`. |
| `lessThan_of_equal` | JavaScript-equal operands compare non-strictly both ways. |
| `not_equal_of_lt` | A strict comparison makes both directions of JavaScript equality false. |
| `lt_of_not_lt_of_not_equal` | Outside NaN, `!(a < b)` and `b !== a` imply `b < a`. |
| `equal_not_nan`, `equal_rat` | JavaScript equality excludes NaN and gives equal decoded rational values. |
| `equal_refl` | Every non-NaN Number is JavaScript-equal to itself. |
| `equal_symm` | JavaScript numeric equality is symmetric. |
| `equal_trans` | Successful JavaScript numeric equalities compose. |
| `equal_iff_le` | JavaScript equality is equivalent to non-strict order in both directions. |
| `trichotomy` | Non-NaN operands satisfy `<`, `===`, or reversed `<`. |
| `JS.Verify.Lib.le_refl`, `le_trans`, `le_total` | Reflexivity, transitivity and non-NaN totality in the canonical `le` vocabulary. |

## NaN, infinities and signed zero

| Lemma in `JS.Number` | Statement |
| --- | --- |
| `isNaN_nan`, `isNaN_posZero`, `isNaN_negZero` | NaN is NaN; both signed zeros are not NaN. |
| `isNaN_negInf`, `isNaN_posInf` | Neither infinity is NaN. |
| `toRat?_negInf`, `toRat?_posInf` | Infinities have no finite rational value. |
| `toRat?_negZero`, `toRat?_posZero` | Both signed zeros have rational value zero. |
| `lessThan_nan_left`, `lessThan_nan_right` | A comparison involving canonical NaN returns `none`. |
| `equal_nan_left`, `equal_nan_right` | Equality involving canonical NaN is false. |
| `lessThan_of_isNaN_left`, `lessThan_of_isNaN_right` | A comparison involving any NaN payload returns `none`. |
| `equal_of_isNaN_left`, `equal_of_isNaN_right` | Equality involving any NaN payload is false. |
| `lessThan_eq_none` | A comparison is undefined iff at least one operand is NaN. |
| `equal_signed_zero`, `equal_signed_zero_rev` | Opposite signed zeros are JavaScript-equal. |
| `lessThan_signed_zero`, `lessThan_signed_zero_rev` | Neither signed zero is strictly below the other. |
| `JS.Verify.Lib.lt_nan` | The compositional Boolean `<` test against NaN is false. |
| `isZero_of_toRat?_zero` | A Number with rational value zero is a signed zero. |
| `isNaN_div_zero` | `x / 0` is NaN for an `x` JavaScript-equal to `0`. |
| `ofNat_zero` | Natural zero and integer zero simplify to the same positive-zero encoding. |

## Safe integers and array capacity

These names are in `JS.Number`. Natural operands and exact results are bounded by `2^53`; integer bounds use `natAbs`. Multiplication on signed integers retains the Number library's negative-zero branch. Natural subtraction requires `b <= a`. The half-floor lemma requires `n < 2^53`. Array lengths are bounded by `2^32 - 1`, and valid array keys are strictly below that limit.

| Lemma | Statement |
| --- | --- |
| `ofNat_eq_ofInt`, `natAbs_le` | Natural encodings and their safety bounds agree with integer casts. |
| `toRat?_ofInt`, `toRat?_ofNat` | Safe integer encodings decode to their exact rational values. |
| `isNaN_ofInt`, `isNaN_ofNat` | Encoded integers are never NaN, including rounded large integers. |
| `isFinite_ofNat`, `isNegative_ofNat`, `isZero_ofNat` | Safe natural encodings are finite, nonnegative, and zero exactly at zero. |
| `add_ofInt`, `sub_ofInt`, `mul_ofInt` | Safe Number arithmetic agrees with integer arithmetic, with signed-zero multiplication explicit. |
| `add_ofNat`, `sub_ofNat`, `mul_ofNat` | Safe natural Number arithmetic agrees with natural arithmetic. |
| `lessThan_ofInt`, `lessThan_ofNat` | Safe Number comparisons return the corresponding integer or natural comparison. |
| `equal_ofInt`, `equal_ofNat` | Safe Number equality returns the corresponding integer or natural equality. |
| `ofInt_inj`, `ofNat_inj` | Safe encodings are injective. |
| `equal_ofNat_of_eq` | Equal naturals encode JavaScript-equal Numbers even beyond the safe-integer range. |
| `ofNat_ne_neg_one` | A safe natural encoding differs from the search sentinel `ofInt (-1)`. |
| `zero_sub_one` | Numeric zero minus one is exactly the search sentinel. |
| `floor_ofInt`, `floor_ofNat` | Floor fixes safe integer encodings. |
| `floor_div_ofNat_two` | `Math.floor(ofNat n / 2)` encodes `n / 2` exactly. |
| `toIntegerOrInfinity_ofNat`, `toUint32Nat_ofNat` | Integer conversion fixes safe naturals; uint32 conversion fixes naturals below `2^32`. |
| `array_length_safe`, `array_index_safe` | JavaScript array lengths and valid indices fit in the safe-integer range. |
| `array_index_lt_limit` | A valid index of a JavaScript-sized array is below `2^32 - 1`. |
| `JS.Verify.Lib.signedRightShift_one` | Number `>> 1` equals integer floor division by two within signed 32-bit bounds. |
| `JS.Verify.Lib.ihalf_of`, `isar1_of` | Checked shallow half and signed-shift operations return integer floor division under their exactness bounds. |
| `floor_mul_lt` | `Math.floor(x * c)` of a Number `x` in `[0, 1)` with positive sign, a `Math.random` sample, and a natural `1 <= c <= 2^53` is a natural below `c`. |

## Lists, arrays and permutation counts

The following names are in `JS.Verify.Lib`. Length, lookup, membership and count rules from Lean's `Array` and `List` libraries remain available by their standard names; the model-facing rules listed below are also registered in `ts_simp`.

| Lemma | Statement |
| --- | --- |
| `toList_head_tail`, `JS.head_append_tail` | A nonempty array is its first element followed by its slice from one. |
| `mem_tail`, `mem_of_mem_extract` | Membership in a tail or slice implies membership in the input. |
| `toList_extract_size` | A slice through the array's end is the corresponding list drop. |
| `extract_partition` | The slices before and after any index concatenate to the original array. |
| `perm_iff_count` | List permutation of arrays is equivalent to equality of every multiset count. |
| `perm_size` | Permutations have equal lengths. |
| `perm_push`, `perm_append` | Pushing the same value or concatenating permutations preserves permutation. |
| `perm_extract` | Permutations restrict to a slice when their entries outside the slice agree. |
| `swap_perm`, `swap_count`, `mem_swap` | An in-bounds swap preserves permutation, every count, and membership. |
| `set_set_eq_swap` | Writing two saved values with `setIfInBounds` implements an in-bounds swap. |
| `set_perm_iff` | A single in-bounds write preserves permutation iff it writes the existing value. |
| `sw`, `size_sw`, `getElem!_sw`, `sw_perm` | The compositional two-write swap has unchanged length, the expected reads, and preserves permutation in bounds. |
| `toList_set!` | Model `set!` writes correspond to list `set`. |
| `Array.size_set`, `size_setIfInBounds`, `size_swap`, `size_extract`, `size_push` | Length rules for the generated array operations. |
| `Array.getElem_set`, `getElem_setIfInBounds`, `getElem_swap`, `getElem_push` | Lookup rules for writes, swaps and pushes. |
| `Array.toList_set`, `toList_setIfInBounds`, `toList_extract`, `toList_append`, `toList_push` | Convert generated array operations to their list forms. |
| `Array.count_set`, `count_push`, `count_append` | Writes replace one count contribution; push and concatenation add contributions. |
| `Array.mem_push`, `mem_append` | Membership in pushes and concatenations is a disjunction. |

## Sortedness and no-NaN preservation

| Lemma in `JS.Verify.Lib` | Statement |
| --- | --- |
| `sorted_toArray` | Array sortedness is list `Pairwise le`. |
| `sorted_iff_getElem` | Sortedness is the all-earlier/all-later index formulation. |
| `sorted_iff_adjacent` | Sortedness is equivalent to comparing every adjacent pair. |
| `isSorted_iff` | Recursive generated `isSorted`/`isSortedFrom` tests decide canonical sortedness. |
| `sorted_getElem` | Ordered distinct indices of a sorted array compare non-strictly. |
| `sorted_le` | A sorted array without NaN compares non-strictly at indices `i <= j`. |
| `sorted_of_getElem!` | All ordered in-bounds `getElem!` comparisons establish sortedness. |
| `sorted_of_size_le_one` | Empty and singleton arrays are sorted. |
| `sorted_extract` | Every slice of a sorted array is sorted. |
| `sorted_push` | A push is sorted iff the input is sorted and all its elements are below the new value. |
| `sorted_append` | Concatenation is sorted iff both inputs are sorted and every left value is below every right value. |
| `sorted_set` | Replacing an entry preserves sortedness when the new value is above every earlier entry and below every later entry. |
| `noNaN_iff` | The generated index-quantified no-NaN condition equals membership-based `NoNaN`. |
| `noNaN_getElem`, `nan_at` | In-bounds reads of a no-NaN array are not NaN, with proof-based or checked lookup. |
| `noNaN_of_perm` | Permutation preserves the no-NaN property. |
| `noNaN_push`, `noNaN_append` | No-NaN pushes and concatenations decompose into conditions on their inputs. |
| `noNaN_extract`, `noNaN_swap` | Slices and in-bounds swaps preserve the no-NaN property. |
| `noNaN_set` | An in-bounds write of a non-NaN value preserves the no-NaN property. |
| `isSorted_some_iff` | The `Option`-valued models of recursive `isSorted`/`isSortedFrom` contract functions decide canonical sortedness. |
| `sorted_contract_iff` | The contracts' quantified sortedness with in-bounds reads and explicit range witnesses, is sortedness. |
| `noNaN_contract_iff` | The contracts' `forall(i, i < xs.length, !Number.isNaN(xs[i]))` with in-bounds reads is `NoNaN`. |

## Sorting invariants and termination

| Definition or lemma in `JS.Verify.Lib` | Statement |
| --- | --- |
| `Invariant` | A merge accumulator is sorted and below both unconsumed input suffixes. |
| `bounds_iff` | Generated index-quantified merge bounds equal the membership-based suffix bounds. |
| `sorted_drop_head`, `mem_drop_succ` | A sorted suffix's first value is below its remaining values; successor-drop membership implies drop membership. |
| `invariant_left`, `invariant_right` | Taking the lesser remaining head preserves the merge invariant. |
| `invariant_finish` | Appending the remainders to the accumulator is sorted when one input is exhausted. |
| `set_hole`, `take_pred`, `shift_hole` | List decomposition rules for the held-value hole in insertion sort. |
| `sorted_insert` | Inserting into a sorted prefix after values `<= t` and before values `> t` preserves sortedness. |
| `Prefix`, `prefix_full`, `prefix_sorted` | A settled prefix is below every later entry; a full prefix is sorted; its prefix slice is sorted. |
| `selection_step` | Swapping a minimum of the remaining suffix to its start extends a settled prefix by one. |
| `Top`, `top_full`, `sorted_of_top`, `suffix_sorted` | A settled suffix is above earlier entries and internally sorted; a full suffix is sorted. |
| `Pass`, `Pass.start`, `Pass.step`, `Pass.finish` | A bubble pass tracks the running maximum and grows the settled suffix by one. |
| `inversions`, `inversions_nil`, `inversions_cons` | List inversions count strictly inverted pairs, with recursive equations. |
| `inversions_adjacent` | Swapping an adjacent inverted list pair removes exactly one inversion, under any prefix and suffix. |
| `inversionCount` | The array measure is the inversion count of its list. |
| `inversionCount_swap_adjacent` | An adjacent inverted array swap removes exactly one inversion. |
| `inversionCount_swap_adjacent_lt` | The adjacent inverted swap strictly decreases the array measure. |
| `bounds_contract_iff` | The contracts' merge bound, with integer counters and in-bounds quantified reads, equals the membership-based suffix bound. |
| `sorted_suffix_contract_iff`, `sorted_prefix_contract_iff` | Quantified settled regions covering the whole array imply canonical sortedness. |

## Compositional model evaluation

| Lemma in `JS.Verify.Lib` | Statement |
| --- | --- |
| `lt_true`, `gt_true`, `le_true`, `ge_true` | Boolean relational tests agree with the raw Number propositions. |
| `lt_of_lt_of_le`, `lt_of_le_of_lt` | Mixed strict/non-strict transitivity for Boolean comparisons. |
| `equal_false_of_lt`, `equal_false_of_gt` | A strict Boolean comparison excludes equality. |
| `lt_of_not_lt_of_ne` | Outside NaN, a failed reversed strict test and inequality give a strict forward test. |
| `le_of_not_lt`, `le_of_not_gt` | Outside NaN, failed Boolean strict tests give the opposite non-strict relation. |
| `le_of_lt`, `le_of_gt`, `not_gt_of_le` | Successful strict tests imply non-strict order; non-strict order excludes the opposite strict test. |
| `lt_or_le` | A raw comparison between non-NaN operands returns either Boolean result. |
| `seq_ok`, `seq_ret`, `step_ok`, `lift_ok`, `ite_ok` | Evaluate sequence, return propagation, state updates, lifted expressions and conditionals from their premises. |
| `while_rule`, `for_rule` | A pure test, preserved invariant and decreasing measure establish normal loop completion and its exit predicate. |
| `forLoop_rule` | The loop rule for a state-monadic test that preserves the tested state. |
| `JS.Shallow.SM.LoopExit.normal` | A generated loop exit with no breaking or returning body yields a final state, its invariant and a false test. |
| `bind_some'`, `map_some'` | Rewrite successful Option operations without unfolding the applied computation during simplification. |
| `idx_of`, `idx_of_lt`, `idx_of_ge` | Nonnegative lookups are list optional lookups; in-bounds lookups succeed; lookups past the end return none. |
| `read_of`, `read_of_bound` | Reads at modeled array keys return optional array contents. |
| `read_nat`, `read_int`, `read_getElem` | In-bounds reads of JavaScript-sized arrays return the element in the model's nested Option type. |
| `upd_of`, `upd_nat`, `upd_int` | In-bounds writes return the corresponding immutable array update. |
| `iadd_of`, `isub_of`, `iadd_nat`, `iadd_int` | Checked integer arithmetic succeeds under its safe-result bounds. |
| `toNum_number`, `toNum_option`, `num_some` | Numeric coercions preserve Numbers and successful reads. |
| `JS.JSString.length_mk` | The length of a constructed JavaScript string is its number of UTF-16 code units. |
| `popA_of_pos`, `shiftA_of_pos`, `pop_append_last`, `first_append_shift` | `pop` and `shift` of a nonempty array return its last and first element and the rest, which reassemble the array. |
| `seq_seq_ok` | A sequence whose first statement is a sequence continues after the inner first statement. |
| `fill2_of`, `read2_of`, `upd2_of` | The table `new Array(n).fill(0).map(() => new Array(m).fill(w))`, `a[i][j]` and `a[i][j] = v` at in-bounds integer indices. |
| `getElem!_replicate`, `getElem!_set!_self`, `getElem!_set!_ne`, `size_set!` | Reads of replicated and updated arrays, and the size of an update. |
| `Runs`, `Runs.seq`, `Runs.step`, `Runs.skip`, `Runs.ret`, `Runs.ite`, `Runs.bindLift`, `Runs.mono` | `Runs m P Q R`: from every state of `P`, `m` completes in a state of `Q` or returns a value satisfying `R`; the rules compose a model's statements, with the pieces unified against the generated model. |
| `Runs.forLoop`, `Runs.whileLoop`, `Runs.forOf`, `Runs.forOf₀` | Runs of `for` and `while` loops from an invariant whose iterations decrease the measure, and of `for-of` loops from an invariant indexed by the next element. |

## Callbacks and array methods

`JS.Verify.Lib.Callback` connects the models of the array methods (`JS.Shallow.Callback`) to Lean's library and states the facts the contracts of higher-order code use.

| Lemma | Meaning |
| --- | --- |
| `filterI_eq`, `mapI_eq`, `someI_eq`, `everyI_eq`, `findIndexI_eq`, `reduceI_eq` | With a callback that ignores the index, the models are `Array.filter`, `Array.map`, `Array.any`, `Array.all`, `Array.findIdx?` and `Array.foldl` (`ts_simp`). |
| `filterI_empty`, `mapI_empty`, `filterI_extract_size` | Filters of the empty array and of the full prefix (`ts_simp`). |
| `filterI_extract`, `filterI_extract_succ`, `filter_extract_succ` | A filter of a prefix `xs.extract 0 i` is the prefix model `filterUpTo`, and extends by the next element when the callback selects it: the step of a loop invariant over prefixes. |
| `extract_zero_of_size_le` | A prefix as long as the array is the array, as at a loop's exit (`grind`). |
| `findIndexI_spec`, `findIndexI_ge`, `findIndexI_lt` | `findIndex` gives the first selected index or `-1`, within `-1 ≤ k < xs.size` (`grind`). |
| `includesA_number`, `includesA_of_mem`, `includesA_push`, `includesA_congr` | `includes` on numbers is `Array.any` with SameValueZero; an element is found; appending an element; SameValueZero-equal values are found alike. |
| `Number.sameValueZero_self`, `Number.sameValueZero_comm`, `Number.sameValueZero_trans` | SameValueZero is an equivalence relation, NaN included. |
| `Number.equal_posZero`, `truthyN_eq` | A Number that is not NaN equals `0` exactly when it is a signed zero; truthiness is `x !== 0 && !Number.isNaN(x)`. |
| `Number.ofInt_eq_ofNat_toNat` | A nonnegative integer index passed to a callback is the natural index the array methods pass. |

## Automation

`ts_simp` is a global named simp set declared by `JS.Verify.Lib.Simp`. Use `simp [ts_simp]` or `simp_all [ts_simp]`; generators can add model equations with `@[ts_simp]` and use the set without importing contract state. `ts_auto` from `JS.Verify` consumes the same set. Number arithmetic rules carry their exactness bounds, and the checked integer operations carry their success conditions.

The default simp set handles NaN, signed zeros, reflexive equality, Boolean comparison bridges, array shape facts and structural sortedness rules. `grind` receives comparison implications, transitivity, no-NaN propagation, permutation lengths, sorted slices, and the inversion decrease. Expanding the index characterization of sortedness and restricting permutations to arbitrary slices remain explicit rewrites, so automation does not enumerate unrelated indices or assume slice permutations without outside agreement.

Check the import and automation regression cases with `LEAN_NUM_THREADS=1 lake env lean -M15000 -j1 test/verify/Lib.lean` from `typescript/semantics`.

## Specification bridges

A kernel-checked theorem connecting a contract predicate to a library predicate can be registered with `ts_spec_bridge theorem_name`. For example, `isSorted_some_iff` proves the bridge `isSorted xs = some true ↔ Sorted xs` from the specification function's equations; `ts_spec_bridge isSorted_sorted` registers that instance. Registration adds it to the `ts_predicate` simplification set and retries waiting contract obligations. Both `ts_exec` and `ts_auto` use the registered rules. Bridge theorems may also target `NoNaN` or domain predicates such as heap order.

## Knapsack

`JS.Verify.Lib.Knapsack` states the 0-1 knapsack problem over integers: a selection of the first `n` items is a list of `n` Booleans, `selSum xs sel` the total of the selected entries, and `knap ws vs n c` the recurrence over the first `n` items at the capacity `c`.

| Lemma in `JS.Verify.Lib` | Statement |
| --- | --- |
| `knap_achieved` | For a nonnegative capacity, some selection of weight at most the capacity has the value `knap ws vs n c`. |
| `knap_optimal` | For nonnegative weights, no selection of weight at most the capacity has a larger value. |
| `knap_abs_le` | The recurrence is bounded by the total magnitude of the first `n` values. |
| `selSum_append`, `selSum_nonneg`, `take_succ_getElem!`, `sum_take_le` | Totals of extended selections, of nonnegative entries and of prefixes. |

## Graphs

`JS.Verify.Lib.Graph` states shortest distances in a weighted directed graph given by an edge relation `E u v w`. A walk is a list of edges `(u, v, w)` (`IsWalk E s t es`), its `cost` the sum of the weights; a path is a walk with distinct vertices (`IsPath`), a negative cycle a nonempty closed walk of negative cost reachable from the source (`NegCycle`). Distances are extended integers `D v : Option Int`, `none` for no known walk, encoded as Numbers by `encE`, `none` as `+∞`.

| Definition or lemma in `JS.Verify.Lib` | Statement |
| --- | --- |
| `IsWalk.append`, `IsWalk.split`, `IsWalk.snoc`, `IsWalk.snoc_cases`, `IsWalk.split_at` | Walks concatenate and split at their vertices; a nonempty walk ends with an edge. |
| `IsWalk.cycle_of_not_nodup`, `IsWalk.repeat` | A walk that repeats a vertex contains a cycle; a cycle repeats. |
| `exists_path_le` | Without reachable negative cycles, every walk shortens to a path that costs at most as much. |
| `exists_path_of_min` | A walk of least cost shortens to a path of the same cost. |
| `IsPath.length_lt`, `nodup_length_le` | A path on the vertices `0, …, n - 1` has fewer than `n` edges. |
| `Sound`, `UpTo`, `Relaxed` | Each known distance is a walk's cost; each distance is at most the cost of every walk of at most `k` edges; no edge lowers a distance. |
| `Relaxed.le_cost`, `shortest_of_relaxed` | Relaxed sound distances, at most `0` at the source, are the least costs of walks, `none` exactly at the unreachable vertices, and achieved by paths. |
| `Relaxed.not_negCycle` | Relaxed distances leave no reachable negative cycle. |
| `negCycle_of_violation` | Sound distances that relax every walk of fewer than `n` edges and an edge that still lowers one show a reachable negative cycle. |
| `relax`, `addE`, `ltE`, `Sound.relax`, `relax_mono`, `relax_edge` | One relaxation keeps the distances sound, raises none, and bounds the target by the source plus the weight. |
| `encE`, `add_encE`, `lessThan_encE`, `add_posInf_ofInt`, `lessThan_ofInt_posInf`, `lessThan_posInf_ofInt` | Binary64 addition and comparison of encoded distances are exact on safe integers. |

## Index steps

`JS.Verify.Lib.Step` holds the `ts_step` simp set, which `ts_auto` and `ts_range` apply with bounds that `omega` proves: the step of a loop invariant over a prefix or an index range by the element at the counter.

| Lemma in `JS.Verify.Lib` | Statement |
| --- | --- |
| `toNat_add_one`, `toNat_sub_one` | The successor and predecessor of a nonnegative integer counter as natural indices. |
| `extract_zero_succ` | The prefix up to `n + 1` is the prefix up to `n` with `xs[n]` pushed. |
| `filterI_push`, `filter_stop` | A filter of a push extends the filter of the array when the callback selects the element; a filter with the array's size as explicit bound is the filter of the array. |
| `getElem!_of_lt`, `getElem_setIfInBounds_eq` | An in-bounds `xs[k]!` is `xs[k]`; a read after a write is the written value at the written index and the old element elsewhere. |

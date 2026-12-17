import Generated
import Sorting.Merge
import JS.Verify.Lib

namespace DisplayDefaults

verify_ts "generated/isEmpty.ts"

open JS

/-- info: fun xs => xs.length : Array Number → Nat -/
#guard_msgs in
#check fun (xs : Array Number) => xs.size

end DisplayDefaults

open JS

set_option ts.pp true

/-- info: fun a b => a <= b : Number → Number → Prop -/
#guard_msgs in
#check fun (a b : Number) => Number.lessThan b a = some false

/-- info: fun a b => a < b : Number → Number → Prop -/
#guard_msgs in
#check fun (a b : Number) => Number.lessThan a b = some true

/-- info: fun a b => b <= a : Number → Number → Prop -/
#guard_msgs in
#check fun (a b : Number) => Number.lessThan a b = some false

/-- info: fun a b => a === b : Number → Number → Prop -/
#guard_msgs in
#check fun (a b : Number) => Number.equal a b = true

/-- info: fun a b => a !== b : Number → Number → Prop -/
#guard_msgs in
#check fun (a b : Number) => Number.equal a b = false

/-- info: fun xs => xs.slice(1) : Array Number → Array Number -/
#guard_msgs in
#check fun (xs : Array Number) => xs.extract 1 xs.size

/-- info: fun xs => xs.slice(1, 3) : Array Number → Array Number -/
#guard_msgs in
#check fun (xs : Array Number) => xs.extract 1 3

/-- info: fun xs x => [...xs, x] : Array Number → Number → Array Number -/
#guard_msgs in
#check fun (xs : Array Number) (x : Number) => xs.push x

/-- info: fun a b => a - (a - b) : Number → Number → Number -/
#guard_msgs in
#check fun (a b : Number) => Number.sub a (Number.sub a b)

/-- info: fun a b => (a + b) * a : Number → Number → Number -/
#guard_msgs in
#check fun (a b : Number) => Number.mul (Number.add a b) a

/-- info: fun left right => Sorting.Merge.merge(left, right) : Array Number → Array Number → Option (Array Number) -/
#guard_msgs in
#check fun (left right : Array Number) => Sorting.Merge.merge left right

/-- info: {x: 1, y: 2} : Generated.Point -/
#guard_msgs in
#check Generated.Point.mk (Number.ofNat 1) (Number.ofNat 2)

/-- info: 1.5 : Number -/
#guard_msgs in
#check Number.mk 0x3ff8000000000000

/-- info: (-0, NaN, Infinity) : Number × Number × Number -/
#guard_msgs in
#check (Number.negZero, Number.nan, Number.posInf)

/-- info: "\ud800A\udc00" : JSString -/
#guard_msgs in
#check JSString.mk [0xd800, 65, 0xdc00]

/-- info: fun n => n + 1 : Nat → Nat -/
#guard_msgs in
#check fun (n : Nat) => n + 1

/-- info: fun a b => a.add b : Number → Number → Number -/
#guard_msgs in
set_option ts.pp false in
#check fun (a b : Number) => Number.add a b

/--
trace: xs : Array Number
h : xs.length ≤ 1
⊢ Sorting.Merge.mergeSort(xs) = some xs
-/
#guard_msgs in
example (xs : Array Number) (h : xs.size ≤ 1) : Sorting.Merge.mergeSort xs = some xs := by
  trace_state
  unfold Sorting.Merge.mergeSort
  simp only [ts_model, Sorting.Merge.mergeSort.body]
  ts_exec []

/--
info: Counterexample (test 11/512):
left = [NaN]
right = [1]
-/
#guard_msgs in
#ts_check ∀ left right : Array Number,
  JS.Verify.Lib.Sorted left → JS.Verify.Lib.Sorted right → (Sorting.Merge.merge left right).all (decide <| JS.Verify.Lib.Sorted ·)

/--
info: Counterexample (test 4/512):
xs = [1, NaN, 0]
-/
#guard_msgs in
#ts_check ∀ xs : Array Number, (Sorting.Merge.mergeSort xs).all (decide <| JS.Verify.Lib.Sorted ·)

/-- info: No counterexample found in 512 tests (not a proof). -/
#guard_msgs in
#ts_check ∀ xs : Array Number, (Sorting.Merge.mergeSort xs).all (·.size = xs.size)

/-- info: No counterexample found in 512 tests (not a proof). -/
#guard_msgs in
#ts_check ∀ p : Generated.Point, (Generated.swapped p).bind Generated.swapped = some p

/-- info: No counterexample found in 512 tests (not a proof). -/
#guard_msgs in
#ts_check ∀ ss : Array JSString, Generated.stringCopy ss = some ss

/-- info: No counterexample found in 512 tests (not a proof). -/
#guard_msgs in
#ts_check ∀ a b : Number, Number.lessThan b a = some false → Number.lessThan b a = some false

/-- info: No counterexample found in 512 tests (not a proof). -/
#guard_msgs in
example (a b : Number) (h : Number.lessThan b a = some false) :
    Number.lessThan b a = some false := by
  ts_counterexample
  exact h

/--
info: Counterexample (test 11/512):
left = [NaN]
right = [1]
---
error: unsolved goals
left right : Array Number
hl : Verify.Lib.Sorted left
hr : Verify.Lib.Sorted right
⊢ Option.all (fun x => decide (Verify.Lib.Sorted x)) (Sorting.Merge.merge(left, right)) = true
-/
#guard_msgs in
example (left right : Array Number) (hl : JS.Verify.Lib.Sorted left) (hr : JS.Verify.Lib.Sorted right) :
    (Sorting.Merge.merge left right).all (decide <| JS.Verify.Lib.Sorted ·) := by
  ts_counterexample

/-- info: fun xs h => xs[0] : (xs : Array Number) → 0 < xs.length → Number -/
#guard_msgs in
#check fun (xs : Array Number) (h : 0 < xs.size) => xs[0]

/-- info: fun f x => f x : (Nat → Nat) → Nat → Nat -/
#guard_msgs in
#check fun (f : Nat → Nat) (x : Nat) => f x

/-- info: (Number.mk, JSString.mk, JSString.ofString) : (UInt64 → Number) × (List UInt16 → JSString) × (String → JSString) -/
#guard_msgs in
#check (Number.mk, JSString.mk, JSString.ofString)

/--
info: Counterexample (test 2/512):
p = {x: 1, y: 0}
-/
#guard_msgs in
#ts_check ∀ p : Generated.Point, p.x = p.y

/-- info: fun s => s.length : JSString → Nat -/
#guard_msgs in
#check fun (s : JSString) => s.length

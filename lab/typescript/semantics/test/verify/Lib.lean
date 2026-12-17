import JS.Verify

open JS JS.Verify.Lib

-- The public verification import supplies the library and its automation registrations.
example {a b c : Number} (hab : Number.lessThan a b = some true)
    (hbc : Number.lessThan b c = some true) : Number.lessThan a c = some true := by grind

example {a b c : Number} (hab : le a b) (hbc : le b c) : le a c := by grind

example {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : Number.lessThan a b ≠ some true) : Number.lessThan a b = some false := by grind

example {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false) : le a b ∨ le b a := by grind

example {a : Number} (h : a.isNaN = true) (b : Number) :
    Number.lessThan a b = none ∧ Number.equal b a = false := by simp [h]

example : Number.equal Number.posZero Number.negZero = true ∧
    Number.lessThan Number.posZero Number.negZero = some false := by simp

example {n : Nat} (hn : n ≤ 2^53) : Number.ofNat n ≠ Number.ofInt (-1) := by simp [ts_simp, hn]

example {n : Nat} (hn : n < 2^53) :
    Number.floor (Number.div (Number.ofNat n) (Number.ofNat 2)) = Number.ofNat (n / 2) := by
  simp [ts_simp, hn]

example {n : Int} (hlo : -2^31 ≤ n) (hhi : n < 2^31) :
    Shallow.isar1 n = some (n / 2) := by simp_all [ts_simp]

example {xs : Array Number} (hn : NoNaN xs) (hi : i < xs.size) (hj : j < xs.size) :
    NoNaN (xs.swap i j hi hj) := by grind

example (xs : Array Number) (hi : i < xs.size) (hj : j < xs.size) (x : Number) :
    (xs.swap i j hi hj).count x = xs.count x := by simp

example (xs : Array Number) (i : Nat) : xs.extract 0 i ++ xs.extract i xs.size = xs := by simp

example {xs : Array Number} (hs : Sorted xs) : Sorted (xs.extract i j) := by grind

example {xs : Array Number} (hi : i + 1 < xs.size)
    (h : Number.lessThan xs[i + 1] xs[i] = some true) :
    inversionCount (xs.swap i (i + 1) (by omega) hi) < inversionCount xs := by grind

example {xs : Array Number} (h : Top xs xs.size) : Sorted xs := by simp_all

example {n : Nat} (h : n ≤ 2^32 - 1) : n < 2^53 := by ts_auto [] []

-- Symbolic capacity uses permutation lengths before saturation.
example {xs ys : Array Number} (h : xs.toList.Perm ys.toList) (hsize : ys.size < 2^32 - 1) :
    xs.size + 1 ≤ 2^32 - 1 := by ts_auto [] []

-- Complementary recursive results compose without expanding the search or sort models.
example {xs left right out : Array Number} {i : Nat}
    (hl : left.toList.Perm (xs.extract 0 i).toList)
    (hr : right.toList.Perm (xs.extract i xs.size).toList)
    (hp : out.toList.Perm (left ++ right).toList) : out.toList.Perm xs.toList := by
  ts_auto [] []

example {xs : Array Number} (h : ∀ i (hi : i < xs.size), (!xs[i].isNaN) = true) :
    NoNaN (xs.extract i j) := by ts_auto [] []

example {xs out : Array Number} {x : Number} (hne : xs.size ≠ 0)
    (hp : out.toList.Perm (x :: (xs.extract 1 xs.size).toList)) :
    (xs[0]'(by omega) :: out.toList).Perm (x :: xs.toList) := by ts_auto [] []

example {xs : Array Number} {out mid : List Number} (hne : xs.size ≠ 0)
    (hp : out.Perm (xs[0]'(by omega) :: mid)) (ht : mid.Perm (xs.extract 1 xs.size).toList) :
    out.Perm xs.toList := by ts_auto [] []

example {xs out : Array Number} {x : Number} (hne : (xs.size : Int) ≠ 0)
    (hp : out.toList.Perm (#[x] ++ xs.extract 1 xs.size).toList) :
    (#[xs[0]'(by omega)] ++ out).toList.Perm (#[x] ++ xs).toList := by ts_auto [] []

namespace SpecCache

def nonnegative.body (i : Int) : Option Bool := some (decide (0 ≤ i))
def nonnegative (i : Int) : Option Bool := nonnegative.body i

ts_spec_equations nonnegative

example : nonnegative 3 = some true := by ts_auto [nonnegative] []

end SpecCache

namespace ComputedCall

def copy.body (xs : Array Number) : Option (Array Number) := some xs
@[irreducible] def copy (xs : Array Number) : Option (Array Number) := copy.body xs

example {xs out : Array Number}
    (contract : ∀ xs, ∃ r, copy xs = some r ∧ r.toList.Perm xs.toList)
    (result : copy xs = some out) (capacity : xs.size ≤ 2^32 - 1) :
    out.size ≤ 2^32 - 1 := by
  ts_exec [contract]
  all_goals ts_auto [] []

structure State where
  tail : Array Number

example (xs : Array Number) (capacity : xs.size ≤ 2^32 - 1)
    (contract : ∀ xs, xs.size ≤ 2^32 - 1 → ∃ r, copy xs = some r ∧ r.toList.Perm xs.toList)
    (s : State) (entry : ({ tail := xs.extract 1 xs.size } : State) = s) :
    ∀ out, copy s.tail = some out → out.size ≤ 2^32 - 1 := by
  ts_exec [contract]
  all_goals ts_auto [] []

end ComputedCall

-- Contract zero and an integer initializer share a comparison normal form.
example : Number.lessThan (Number.ofNat 0) (Number.ofInt 0) = some false ∧
    Number.equal (Number.ofInt 0) (Number.ofNat 0) = true := by ts_auto [] []

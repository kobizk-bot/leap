import JS.Verify.Lib.Array

namespace JS.Verify.Lib

/-- The number of strictly inverted pairs, using JavaScript's `<`. NaN creates no inversions. -/
def inversions : List JS.Number → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => JS.Number.lessThan y x == some true) + inversions xs

@[simp, ts_simp] theorem inversions_nil : inversions [] = 0 := rfl

@[simp, ts_simp] theorem inversions_cons (x : JS.Number) (xs : List JS.Number) :
    inversions (x :: xs) = xs.countP (fun y => JS.Number.lessThan y x == some true) + inversions xs := rfl

/-- Exchanging an adjacent inverted pair removes exactly one inversion. -/
theorem inversions_adjacent (pre post : List JS.Number) {a b : JS.Number}
    (h : JS.Number.lessThan b a = some true) :
    inversions (pre ++ b :: a :: post) + 1 = inversions (pre ++ a :: b :: post) := by
  have hr := JS.Number.le_of_lessThan h
  induction pre with
  | nil => simp [inversions, h, hr]; omega
  | cons x xs ih =>
    simp only [List.cons_append, inversions_cons] at *
    have hc : (xs ++ b :: a :: post).countP (fun y => JS.Number.lessThan y x == some true) =
        (xs ++ a :: b :: post).countP (fun y => JS.Number.lessThan y x == some true) :=
      ((List.Perm.swap a b post).append_left xs).countP_eq _
    omega

/-- A measure for in-place gnome and bubble sort models. -/
def inversionCount (xs : Array JS.Number) : Nat := inversions xs.toList

private theorem list_set_adjacent (pre post : List α) (a b : α) :
    ((pre ++ a :: b :: post).set pre.length b).set (pre.length + 1) a =
      pre ++ b :: a :: post := by
  induction pre with
  | nil => rfl
  | cons x xs ih => simp_all

private theorem list_adjacent_decompose {xs : List α} {i : Nat} (h : i + 1 < xs.length) :
    xs = xs.take i ++ xs[i] :: xs[i + 1] :: xs.drop (i + 2) := by
  calc
    xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
    _ = _ := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]

/-- Swapping adjacent inverted array entries decreases the measure by exactly one. -/
theorem inversionCount_swap_adjacent {xs : Array JS.Number} {i : Nat} (hi : i + 1 < xs.size)
    (h : JS.Number.lessThan xs[i + 1] xs[i] = some true) :
    inversionCount (xs.swap i (i + 1) (by omega) hi) + 1 = inversionCount xs := by
  unfold inversionCount
  have hd := list_adjacent_decompose (xs := xs.toList) (i := i) (by simpa using hi)
  simp only [Array.getElem_toList] at hd
  have hl : (xs.toList.take i).length = i := by simp; omega
  have he : (xs.swap i (i + 1) (by omega) hi).toList =
      xs.toList.take i ++ xs[i + 1] :: xs[i] :: xs.toList.drop (i + 2) := by
    rw [Array.toList_swap]
    calc
      _ = ((xs.toList.take i ++ xs[i] :: xs[i + 1] :: xs.toList.drop (i + 2)).set i xs[i + 1]).set
          (i + 1) xs[i] := congrArg (fun l => (l.set i xs[i + 1]).set (i + 1) xs[i]) hd
      _ = _ := by
        simpa only [hl] using list_set_adjacent (xs.toList.take i) (xs.toList.drop (i + 2)) xs[i] xs[i + 1]
  calc
    inversions (xs.swap i (i + 1) (by omega) hi).toList + 1 =
        inversions (xs.toList.take i ++ xs[i] :: xs[i + 1] :: xs.toList.drop (i + 2)) := by
      rw [he]
      exact inversions_adjacent _ _ h
    _ = inversions xs.toList := congrArg inversions hd.symm

@[grind →] theorem inversionCount_swap_adjacent_lt {xs : Array JS.Number} {i : Nat} (hi : i + 1 < xs.size)
    (h : JS.Number.lessThan xs[i + 1] xs[i] = some true) :
    inversionCount (xs.swap i (i + 1) (by omega) hi) < inversionCount xs := by
  have := inversionCount_swap_adjacent hi h
  omega

end JS.Verify.Lib

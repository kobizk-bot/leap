module

/-! `simp`'s unused arguments as stock's linter finds them. A `let` the simprocs' discrimination tree unfolds while it
matches a term is used, also in a branch `reduceIte` then drops; in Lean 4.37 a single-entry `.suffix` (`simp only
[↓reduceIte]`) skips wildcard reduction so `s` is unused there as well as in `untouched`. -/

public theorem let_in_dropped_branch (n : Nat) (hodd : ¬ n % 2 = 1) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if n % 2 = 1 then s n else n) = n := by simp [s, hodd]
  trivial

public theorem let_under_false (n : Nat) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if False then s n else n) = n := by simp [s]
  trivial

public theorem let_with_reduce_ite (n : Nat) (hodd : ¬ n % 2 = 1) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if n % 2 = 1 then s n else n) = n := by simp only [s, hodd, ↓reduceIte]
  trivial

public def f (n : Nat) : Nat := n

public theorem f_eq (n : Nat) (_ : 0 < n) : f n = n := by unfold f; rfl

public theorem discharger_simp (n : Nat) (h : 0 < n) : f n = n := by
  simp (disch := (first | (simp -failIfUnchanged only [Nat.add_zero] <;> omega) | fail)) only [f_eq]

public theorem untouched (n : Nat) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : n = n := by simp [s]
  trivial

/-- A permutation lemma is applied where `acLt` orders the term with the `let`'s value as the context holds it, with
its universe metavariables assigned but not instantiated, below its rewritten form: `Nat.add_comm` is used. -/
public theorem perm_over_let_value {F : Type u} [BEq F] (g : F → F) (data : List (F × F)) :
    data.foldl (fun c x => if g x.1 == x.2 then c + 1 else c) 0 = (data.filter fun x => g x.1 == x.2).length := by
  let pred : F × F → Bool := fun point ↦ g point.1 == point.2
  let step : Nat → F × F → Nat := fun count point ↦ if pred point then count + 1 else count
  have hfold : ∀ (xs : List (F × F)) acc, xs.foldl step acc = acc + (xs.filter pred).length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons point tail ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      by_cases h : pred point = true
      · simp [step, pred, h, Nat.add_assoc, Nat.add_comm]
      · have hfalse : pred point = false := by cases hp : pred point <;> simp_all
        simp [step, pred, hfalse, Nat.add_comm]
  simpa [pred, step] using hfold data 0

/-- Listing the same simproc twice forces its Lean 4.37 `DiscrTree` path out of `.suffix` into `.chain`/`.node`, so
`s` is reduced and marked used (unlike the single-listing `let_with_reduce_ite` above). -/
public theorem let_with_duplicate_reduce_ite (n : Nat) (hodd : ¬ n % 2 = 1) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if n % 2 = 1 then s n else n) = n := by simp only [s, hodd, ↓reduceIte, ↓reduceIte]
  trivial

/-- Table 0 (`↓reduceIte`) is a single-entry `.suffix` that returns `.visit` and drops `s n`, so table 1
(`simprocAttr`, multi-entry `ite`) is never matched and `s` stays unused. -/
public theorem let_with_reduce_ite_and_default_simprocs (n : Nat) (hodd : ¬ n % 2 = 1) : True := by
  let s : Nat → Nat := fun k => k + 1
  have : (if n % 2 = 1 then s n else n) = n := by simp only [s, hodd, ↓reduceIte, simprocAttr]
  trivial

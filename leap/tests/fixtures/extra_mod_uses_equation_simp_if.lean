import Lean.Meta.Tactic.SplitIf

/-! An equation lemma realized here (`rw` with a function by well-founded recursion over an `if`, as the kernel proof's
`Kernel.Model.BigUint` rewrites with `digits`): its proof's `simpIf?` applies SplitIf's simprocs inside the
realization, whose extra module uses stay there, so stock records no use of `Lean.Meta.Tactic.SplitIf`. -/

def fixtureDigits (n : Nat) : List Nat :=
  if h : n = 0 then [] else n % 10 :: fixtureDigits (n / 10)
termination_by n
decreasing_by omega

theorem fixtureDigits_zero : fixtureDigits 0 = [] := by
  rw [fixtureDigits]
  rfl

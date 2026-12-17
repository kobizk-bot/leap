module
public section

/-! `SizeOf` functions are built in the module's exported view for a public type with public constructors, where a
definition whose body is not exposed does not unfold: `AllPos l` is no function type there, so `pos` has a size (Strata's
`ValidSubstRelation`, whose `goodSubset : Subst.freeVars_subset_prop cs newS oldS` unfolds to a list inclusion). A private
type's are built in the command's view, where `AllPos l` unfolds to a `∀` and `pos` is skipped. -/

def AllPos (l : List Nat) : Prop := ∀ x ∈ l, 0 < x

structure Pos where
  l : List Nat
  pos : AllPos l

private structure PosP where
  l : List Nat
  pos : AllPos l

theorem pos_size (p : Pos) : sizeOf p = 1 + sizeOf p.l + sizeOf p.pos := by
  cases p; simp

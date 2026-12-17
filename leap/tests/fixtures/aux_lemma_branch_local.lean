import Lean.Elab.ElabRules
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Tactic.Simp.SimpTheorems

/-! Lean code making `Nat.le_refl`'s simp theorems (`SimpTheorems.addConst`, whose `mkAuxLemma` makes `_simp`
lemmas), as Aeneas's `mkSimpCtx` does: each theorem body makes its own auxiliary lemma, since `auxLemmasExt` is
`asyncMode := .local` (the kernel-aeneas axiom audit). -/

open Lean Meta Elab Tactic

elab "add_le_refl" : tactic => do
  let _ ← ({} : SimpTheorems).addConst ``Nat.le_refl

theorem t1 : True := by add_le_refl; trivial

theorem t2 : True := by add_le_refl; trivial

#check @t1._simp_1_1
#check @t2._simp_1_1

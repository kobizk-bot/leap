import Lean

open Lean Elab Term

example : True := by_elab { return mkConst ``True.intro }

example : 42 = 42 := by_elab
  let t ← elabTerm (← `(42 = 42)) none
  elabTerm (← `(rfl)) (some t)

#check by_elab fun (_ : Lean.Elab.Term.Context) => pure (mkNatLit 42)

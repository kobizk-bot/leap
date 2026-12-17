module

public meta import Lean.Elab.Tactic.BuiltinTactic

public meta section

open Lean Meta Elab Tactic in
/-- As Strata's `add_mem_size_lemmas`: for each `x ∈ xs` hypothesis, `have := List.sizeOf_lt_of_mem h`, elaborated
from Lean code through `evalTactic`. -/
elab "add_mem_size_fixture" : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← whnf (← instantiateMVars decl.type)
    if ty.isAppOfArity ``List.Mem 3 then
      let h ← Term.exprToSyntax (mkFVar decl.fvarId)
      try evalTactic (← `(tactic| have := $(mkIdent ``List.sizeOf_lt_of_mem) $h))
      catch _ => pure ()

macro "term_by_mem_fixture" : tactic =>
  `(tactic| solve | (add_mem_size_fixture; (try simp_all); (try omega)))

end

/-! A match whose second discriminant becomes a `wfParam` only once simp has visited it (`paramProj` of
`xs[wfParam k]?`) is pushed into twice by `paramMatcher`: its arm's variable is marked twice, and one mark stays after
`WF.preprocess`, in the recursive call's argument that the decreasing goal shows. -/

def fd (fuel : Nat) (m : Option Nat) (xs : List Nat) : Nat :=
  match m with
  | none => 0
  | some k =>
    match _hf : fuel, xs[k]? with
    | n + 1, some x => fd n m xs + x
    | _, _ => 0
termination_by (fuel, xs.length)
decreasing_by all_goals (subst _hf; apply Prod.Lex.left; simp only [wfParam]; omega)

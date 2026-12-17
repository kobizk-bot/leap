module


public section

/-! Mutual well-founded definitions over lists whose `decreasing_by` runs `simp_all` and `omega` behind `try`, and one
matching with `_h :` (Strata's `EliminateExceptions`): the module records the extra module uses of the simp lemmas
its termination proofs use, as stock does. -/

inductive MwStmt where
  | leaf : Nat → MwStmt
  | block : List MwStmt → MwStmt
  | branch : MwStmt → List MwStmt → Option MwStmt → MwStmt

structure MwNode where
  val : MwStmt
  tag : Nat

mutual

private def mwLowerAll (stmts : List MwStmt) : List Nat :=
  match stmts with
  | [] => []
  | s :: rest => mwLower s ++ mwLowerAll rest
  termination_by sizeOf stmts
  decreasing_by
    all_goals simp_wf
    all_goals first | omega | (simp_all; omega)

private def mwLower (stmt : MwStmt) : List Nat :=
  match stmt with
  | .leaf n => [n]
  | .block ss => mwLowerAll ss
  | .branch c ts e => mwLower c ++ mwLowerAll ts ++ (match e with | some x => mwLower x | none => [])
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals first | omega | (simp_all; omega)

end

private def mwUses (stmt : MwStmt) : Bool :=
  match _h : stmt with
  | .leaf n => n == 0
  | .block ss => ss.attach.any (fun ⟨s, _⟩ => mwUses s)
  | .branch c ts _ => mwUses c || ts.attach.any (fun ⟨x, _⟩ => mwUses x)
  termination_by sizeOf stmt
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp_all; omega)
      | (simp_all; omega)

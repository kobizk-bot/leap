import Lean

open Lean Elab Term Meta Command

/-! Recursive definitions that Lean code adds (`addPreDefinitions` on a pre-definition it builds, as derive handlers
do) have stock's equation lemmas: a structural one's one per constructor, a well-founded one's one per match
alternative, and `simp` rewrites with them. -/

inductive T where
  | leaf (n : Nat)
  | node (f : Fin 2 → T)

elab "derive_size" : command => liftTermElabM do
  let type ← Term.elabType (← `(T → Nat))
  withDeclName `T.size <| withAuxDecl `size type `T.size fun recur => do
    let stx ← `(fun t => match t with
      | .leaf n => n
      | .node f => $(mkIdent `size) (f 0) + $(mkIdent `size) (f 1))
    let body ← Term.elabTermEnsuringType stx type
    Term.synthesizeSyntheticMVarsNoPostponing
    let body := (← instantiateMVars body).replaceFVar recur (mkConst `T.size)
    let preDef : PreDefinition := {
      ref := ← getRef
      kind := .def
      binders := mkNullNode #[]
      levelParams := []
      modifiers := {}
      declName := `T.size
      type
      value := body
      termination := .none }
    addPreDefinitions (← getLCtx, ← getLocalInstances) #[preDef] {}

derive_size

#check @T.size.eq_1
#check @T.size.eq_2

theorem T.size_node (f : Fin 2 → T) : (T.node f).size = (f 0).size + (f 1).size := by
  simp [T.size]

elab "derive_log" : command => liftTermElabM do
  let type ← Term.elabType (← `(Nat → Nat))
  withDeclName `log2' <| withAuxDecl `log2' type `log2' fun recur => do
    let stx ← `(fun n => match n with
      | 0 => 0
      | 1 => 0
      | k + 2 => $(mkIdent `log2') ((k + 2) / 2) + 1)
    let body ← Term.elabTermEnsuringType stx type
    Term.synthesizeSyntheticMVarsNoPostponing
    let body := (← instantiateMVars body).replaceFVar recur (mkConst `log2')
    let preDef : PreDefinition := {
      ref := ← getRef
      kind := .def
      binders := mkNullNode #[]
      levelParams := []
      modifiers := {}
      declName := `log2'
      type
      value := body
      termination := .none }
    addPreDefinitions (← getLCtx, ← getLocalInstances) #[preDef] {}

derive_log

#check @log2'.eq_1
#check @log2'.eq_3

theorem log2'_succ_succ (k : Nat) : log2' (k + 2) = log2' ((k + 2) / 2) + 1 := by
  simp [log2']

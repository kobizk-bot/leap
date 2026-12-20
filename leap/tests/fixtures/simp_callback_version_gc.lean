import Lean.Elab.Tactic.Simp
import Lean.Elab.Command

open Lean Meta Elab Tactic

namespace SimpCallbackVersionGc

def cbTag {α : Type} (x : α) (_y : Nat) : α := x

theorem cbTag_eq {α : Type} (x : α) (y : Nat) (_h : y = 0) : cbTag x y = x := rfl

theorem cbTag_ground {α : Type} (x : α) (_h : (0 : Nat) = 0) : cbTag x 0 = x := rfl

/-- Custom discharger matching `Aeneas.Simp.tacticToDischargeAux`:
1. Allocates a fresh opaque metavariable on the callback's entry `MetavarContext` (dropping Lean's
   reference to the entry object while retaining only the derived `MetavarContext`).
2. Saves that derived `MetavarContext` via `Term.withoutModifyingElabMetaStateWithInfo`.
3. Crosses Leap's periodic `Sync::collect_versions()` threshold (4096 recorded versions) inside
   the saved scope via `mkFreshExprMVar` + `isDefEq`.
4. Exits `withoutModifyingElabMetaStateWithInfo` (restoring the derived `MetavarContext`) and
   returns the closed proof term. -/
def makeStressDischarger : TacticM Simp.Discharge := do
  let ref ← IO.mkRef (← getThe Term.State)
  let ctx ← readThe Term.Context
  return fun e => do
    let mvar ← mkFreshExprSyntheticOpaqueMVar e `simp.discharger
    let s ← ref.get
    let runTac? : TermElabM (Option Expr) :=
      try
        Term.withoutModifyingElabMetaStateWithInfo do
          let natTy := mkConst ``Nat
          let zero := mkNatLit 0
          for _ in [:2200] do
            let m ← mkFreshExprMVar (some natTy)
            let _ ← isDefEq m zero
          let ngoals ← Term.withSynthesize (postpone := .no) do
            Tactic.run mvar.mvarId! (evalTactic (← `(tactic| rfl)))
          if ngoals.isEmpty then
            let result ← instantiateMVars mvar
            if result.hasExprMVar then return none else return some result
          else
            return none
      catch _ =>
        return none
    let (result?, s) ← liftM (m := MetaM) <| Term.TermElabM.run runTac? ctx s
    ref.set s
    return result?

elab "simp_gc_disch" : tactic => do
  withMainContext do
    let disch ← makeStressDischarger
    let mut thms : SimpTheorems := {}
    thms ← thms.addConst ``cbTag_eq (post := false)
    let simpCtx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (result?, _) ← simpGoal (← getMainGoal) simpCtx (discharge? := some disch)
    match result? with
    | none => replaceMainGoal []
    | some (_, mvarId) => replaceMainGoal [mvarId]

/-- Non-empty outer `MetavarContext`: `α` and `x` in `cbTag_eq` are unprojected when discharging `y = 0`. -/
theorem non_empty_callback_survives_gc (a : Nat) : cbTag a 0 = a := by
  simp_gc_disch
  rfl

/-- Empty outer `MetavarContext` (`MetaM.run'` from an empty `MetavarContext`) with ground hypothesis `0 = 0`:
`α` and `x` in `cbTag_ground` are unprojected when discharging `0 = 0`. -/
def testEmptyMetaM : CoreM Unit := do
  let ((res, _), _) ← (do
    let disch : Simp.Discharge := fun e => do
      let mvar ← mkFreshExprSyntheticOpaqueMVar e `simp.discharger
      let saved ← Meta.saveState
      try
        let natTy := mkConst ``Nat
        let zero := mkNatLit 0
        for _ in [:2200] do
          let m ← mkFreshExprMVar (some natTy)
          let _ ← isDefEq m zero
        let eqProof := mkApp2 (mkConst ``Eq.refl [Level.one]) natTy zero
        mvar.mvarId!.assign eqProof
        let result ← instantiateMVars mvar
        return some result
      finally
        saved.restore
    let mut thms : SimpTheorems := {}
    thms ← thms.addConst ``cbTag_ground (post := false)
    let simpCtx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let lhs := mkApp3 (mkConst ``cbTag) (mkConst ``Nat) (mkNatLit 42) (mkNatLit 0)
    Lean.Meta.simp lhs simpCtx (discharge? := some disch)
  ).run {} {}
  unless res.expr == mkNatLit 42 do
    throwError "expected cbTag 42 0 to simplify to 42, got {res.expr}"

run_cmd Command.liftCoreM testEmptyMetaM

end SimpCallbackVersionGc

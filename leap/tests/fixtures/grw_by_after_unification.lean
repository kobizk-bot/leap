import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.GCongr
import Mathlib.Order.Basic
import Mathlib.Order.Nat

/-! A postponed `by` tactic block registered in `Term.State` inside `Term.withSynthesize` survives
`Meta.setMCtx` rollbacks (even after version collection drops earlier `MetavarContext` snapshots),
while `Term.SavedState.restore` rolls back the pending tactic block as expected. -/

def w (_n _x : ℕ) : ℕ := 0
def S (f : ℕ → ℕ) (l i : ℕ) : ℕ := f (l + i)

theorem key {l i : ℕ} (_hi : l + i ≤ 10) (g : ℕ) :
    S (fun s => w (l + i) (s * g)) l i ≤ 2 ^ i * w l g := Nat.le_refl _

example (l i g : ℕ) (h : l + i ≤ 9) :
    S (fun s => w (l + (i + 1)) (s * g)) l (i + 1) ≤ 2 ^ (i + 1) * w l g := by
  grw [key (by omega)]

open Lean Meta Elab Tactic in
elab "grw_setmctx_after_collect" e:term : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    Term.withSynthesize do
      let thm ← elabTerm e none true
      -- Create a fresh unsynced `MetavarContext`, save it, trigger version collection
      -- (>4096 native Meta calls), then restore the unsynced `MetavarContext` via `setMCtx`.
      let mUnsynced ← mkFreshExprMVar (mkConst ``Nat)
      let saved ← getMCtx
      for _ in [:4500] do
        let mv ← mkFreshExprMVar (mkConst ``Nat)
        let _ ← isDefEq mv (mkNatLit 0)
      setMCtx saved
      let _ ← isDefEq mUnsynced (mkNatLit 0)
      let _ ← isDefEq (← mvarId.getType) (← inferType thm)
      mvarId.assign thm

theorem key_le {n : ℕ} (_h : n ≤ 10) : n ≤ 20 := by omega

example (n : ℕ) (h : n ≤ 5) : n ≤ 20 := by
  grw_setmctx_after_collect key_le (by omega)

open Lean Meta Elab Tactic in
elab "term_restore_drops_pending" e:term : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    Term.withSynthesize do
      let s ← Term.saveState
      let _ ← elabTerm e none true
      s.restore
    mvarId.assign (mkConst ``True.intro)

theorem key_true (_h : False) : True := trivial

example : True := by
  term_restore_drops_pending key_true (by contradiction)

-- `SavedState.restore` (`restoreInfo := false`) allocates a fresh `Term.State` in `setInfoState`
-- after `set s.elab`: restoring must still reinstate pending synthetic metavariables popped after `saveState`.
open Lean Meta Elab Tactic in
elab "term_restore_reinstates_pending" e:term : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    Term.withSynthesize do
      let thm ← elabTerm e none true
      let s ← Term.saveState
      Term.synthesizeSyntheticMVarsNoPostponing
      s.restore
      let _ ← isDefEq (← mvarId.getType) (← inferType thm)
      mvarId.assign thm

example (n : ℕ) (h : n ≤ 5) : n ≤ 20 := by
  term_restore_reinstates_pending key_le (by omega)

-- Calling `Term.saveState` immediately after `withoutModifyingElabMetaStateWithInfo` (`set s`)
-- must sync to the restored `Term.State` rather than overwriting it with discarded pending mvars.
open Lean Meta Elab Tactic in
elab "term_save_after_set" e:term : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    Term.withSynthesize do
      Term.withoutModifyingElabMetaStateWithInfo do
        let _ ← Term.elabTerm e none true
      let _ ← Term.saveState
    mvarId.assign (mkConst ``True.intro)

example : True := by
  term_save_after_set key_true (by contradiction)

-- A custom `term_elab` calling `synthesizeSyntheticMVarsNoPostponing` can resolve an outer
-- pending tactic metavariable that was not exported in the `term_elab`'s `MetavarContext` roots:
-- `write_back` must record the updated engine state so returning from `runTerm` does not revert it.
open Lean Elab Term in
elab "synth_outer_pending_term" t:term : term <= expectedType => do
  let e ← elabTermEnsuringType t expectedType
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

def outerPendingPreserved (n : Nat) : Nat :=
  if (⟨0, by decide⟩ : Fin 10).val = n then
    synth_outer_pending_term (n + 1)
  else
    n

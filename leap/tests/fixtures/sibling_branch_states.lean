module
public meta import Lean.Elab.Tactic.ElabTerm
public section

open Lean Meta Elab Tactic

/-! Lean code applies each hypothesis to a goal from one saved state, keeping each application's state and restoring
the initial one in between, as Aesop's `applyHyps` does; a sibling goal read in each kept state has that state's
assignment of the shared witness. -/

meta def runIn (s : Meta.SavedState) (x : MetaM α) : MetaM α := do
  let current ← saveState
  s.restore
  try x finally current.restore

meta def applyEach (goal : MVarId) (hyps : Array FVarId) : MetaM (Array Meta.SavedState) := do
  let mut posts := #[]
  for h in hyps do
    let initial ← saveState
    try
      discard <| goal.apply (.fvar h)
      posts := posts.push (← saveState)
    catch _ => continue
    finally initial.restore
  return posts

elab "sibling_branches" : tactic => do
  let [g] ← getGoals | throwError "one goal"
  let [h, _] ← g.apply (← mkConstWithFreshMVarLevels ``Exists.intro) | throwError "intro"
  let [member, sibling] ← h.apply (← mkConstWithFreshMVarLevels ``And.intro) | throwError "and"
  let s ← (saveState : MetaM _)
  let lctx ← member.withContext getLCtx
  let hyps := lctx.foldl (init := #[]) fun hs d => if d.isImplementationDetail then hs else hs.push d.fvarId
  let posts ← runIn s (applyEach member hyps)
  let types ← posts.mapM fun p => runIn p do instantiateMVars (← sibling.getType)
  let some p := posts[1]? | throwError "two applications"
  p.restore
  for t in types do logInfo m!"{t}"
  setGoals [sibling]
  evalTactic (← `(tactic| exact Or.inr rfl))

/--
info: 1 = 1 ∨ 1 = 2
---
info: 2 = 1 ∨ 2 = 2
-/
#guard_msgs in
theorem siblingBranches (P : Nat → Prop) (_left : P 1) (right : P 2) : ∃ w, P w ∧ (w = 1 ∨ w = 2) := by
  sibling_branches

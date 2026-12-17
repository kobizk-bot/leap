import Lean.Elab.ElabRules
import Lean.Meta.Tactic.Simp.Main

/-! A `Simp.State` carries its cache from one `Simp.mainCore` to the next, as grind's simp calls hand theirs on: a run
on the state an earlier run returned finds the term it simplified cached, and takes no step for it. The methods are
`Simp.mkMethods`', as grind's are. -/

open Lean Meta Elab Term

elab "simpTwice%" : term => do
  let e ← elabTerm (← `(0 + (1 + 0) = (1 : Nat))) none
  let ctx ← Simp.mkContext {} #[← getSimpTheorems]
  let methods ← Simp.mkDefaultMethods
  let s₁ : Simp.State := (← Simp.mainCore e ctx {} methods).2
  let s₂ : Simp.State := (← Simp.mainCore e ctx s₁ methods).2
  let (n₁, n₂) := (s₁.numSteps, s₂.numSteps)
  unless 0 < n₁ do throwError "the first run took no step"
  unless n₂ == n₁ do throwError "the second run took {n₂ - n₁} steps"
  return mkConst ``True.intro

example : True := simpTwice%

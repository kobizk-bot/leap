import Lean

/-! `simp` on a projection simplifies the structure when the motive `fun s => e = s.i` type-checks, which `simpProj`
checks outside `withSimpMetaConfig`, in the caller's `zetaDelta`: a branch typed by a `let` variable's function type
(`c : C`, `C := ∀ i, S i → …`) type-checks, and the `dite` condition under `.1` is rewritten (grh-compact's
`HeckeCounts`, `(if h : _ then (c i ⟨j, h⟩).out else diagonal 1 i j).2` with `C` a `let`). -/

open Lean Elab Tactic Meta

/-- The `Subtype.val` applications of the goal as primitive projections. -/
elab "projify" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' := t.replace fun e => if e.isAppOfArity ``Subtype.val 3 then some (.proj ``Subtype 0 e.appArg!) else none
  replaceMainGoal [← g.replaceTargetDefEq t']

def S (i : Nat) := {j : Nat // i < j}
opaque P : Nat → Prop

example (h' : ∀ (c : ∀ i, S i → {n : Nat // n > 0}) (i j : Nat),
    P (if h : i < j then c i ⟨j, h⟩ else ⟨1, Nat.one_pos⟩).1) : True := by
  let C := ∀ i, S i → {n : Nat // n > 0}
  have (c : C) : ∀ i j : Nat, P (if h : ¬ j ≤ i then c i ⟨j, Nat.lt_of_not_le h⟩ else ⟨1, Nat.one_pos⟩).1 := by
    intro i j
    projify
    simp only [Nat.not_le]
    exact h' c i j
  trivial

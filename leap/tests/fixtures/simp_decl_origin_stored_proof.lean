import Lean.Elab.Tactic.Simp

open Lean Meta Elab Tactic

def Foo.bar (n : Nat) : Nat := n + 1

theorem Foo.bar_eq {n m : Nat} (h : n ≤ m) (h' : m ≤ n) : Foo.bar n = m + 1 := by
  unfold Foo.bar
  omega

elab "my_tac" : tactic => withMainContext do
  let some hle := (← getLCtx).findFromUserName? `hle | throwError "my_tac: no hle"
  let some hge := (← getLCtx).findFromUserName? `hge | throwError "my_tac: no hge"
  let proof ← mkAppM ``Foo.bar_eq #[hle.toExpr, hge.toExpr]
  let thms ← (← ({} : SimpTheorems).addConst ``eq_self).add (.decl ``Foo.bar_eq) #[] proof
  let ctx ← Simp.mkContext {} (simpTheorems := #[thms]) (← getSimpCongrTheorems)
  match (← simpGoal (← getMainGoal) ctx).1 with
  | none => replaceMainGoal []
  | some (_, g) => throwError "my_tac: could not close\n{g}"

example (a b : Nat) (hle : a ≤ b) (hge : b ≤ a) : Foo.bar a = b + 1 := by
  my_tac

structure Baz where
  f : Nat → Nat
  eq : ∀ a b, (hle : a ≤ b) → (hge : b ≤ a) → Foo.bar a = b + 1 := by
    intro a b hle hge
    my_tac

def baz : Baz := { f := id }

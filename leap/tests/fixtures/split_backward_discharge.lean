import Lean

open Lean Meta Elab Tactic

/-! `split` at a hypothesis under `backward.split` (its default) simplifies each branch with `SplitIf`'s discharger as
simp's, which Lean's `simpCore` marks not well behaved: simp starts a fresh cache under each binder. A hypothesis whose
copies of each level sit under binders of their own then takes simp past its step limit, and `split` fails, as in stock. -/

/-- `id (fun _ => t) 0 + id (fun _ => t.succ) 0`, `n` levels over `1`: each level's `t` sits under two different
binders. -/
def tower : Nat → Expr
  | 0 => mkNatLit 1
  | n + 1 =>
    let nat := mkConst ``Nat
    let t := tower n
    let under (b : Expr) := mkApp3 (mkConst ``id [1]) (.forallE `x nat nat .default) (.lam `x nat b .default) (mkNatLit 0)
    mkApp2 (mkConst ``Nat.add) (under t) (under (mkApp (mkConst ``Nat.succ) t))

/-- A hypothesis `h : (if m = 0 then tower n else 0) = 0`. -/
elab "tower_hyp " m:ident n:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some d := (← getLCtx).findFromUserName? m.getId | throwError "no {m.getId}"
    let ite ← mkAppM ``ite #[← mkEq d.toExpr (mkNatLit 0), tower n.getNat, mkNatLit 0]
    let ty ← mkEq ite (mkNatLit 0)
    let g ← g.assert `h ty (← mkSorry ty false)
    let (_, g) ← g.intro1P
    replaceMainGoal [g]

example (m : Nat) : m = m := by
  tower_hyp m 20
  fail_if_success split at h
  rfl

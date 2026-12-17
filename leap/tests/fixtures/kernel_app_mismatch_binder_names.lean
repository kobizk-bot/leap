import Lean

/-! The kernel's application type mismatch names the function type's binders as the declaration does: the kernel
keeps no binder names or kinds where it instantiates a declaration's type (`id`'s, at a universe), which `inferType`
of the function gives back (`∀ {α : Prop}, α → α`, not `∀ (_x_20 : Prop), _x_20 → _x_20`). -/

open Lean Elab Tactic Meta

/-- `h : t` changed to `h : @id.{0} Prop t`, whose `id` is at the wrong universe for the kernel. -/
elab "change_id_ill " h:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let fv ← getFVarId h
    let t ← fv.getType
    replaceMainGoal [← g.replaceLocalDeclDefEq fv (mkApp2 (mkConst ``id [Level.zero]) (mkSort Level.zero) t)]

opaque Q : Nat → Prop

theorem kernelAppMismatch (n : Nat) (hq : Q n) : Q n := by
  change_id_ill hq
  revert hq
  exact id

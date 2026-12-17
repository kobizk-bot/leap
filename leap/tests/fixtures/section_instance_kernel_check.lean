module
public meta import Lean.Elab.ElabRules
public meta import Lean.Elab.Tactic.BuiltinTactic
public section

open Lean Elab

/-! A section variable's instance of a universe-polymorphic class, its universe solved when the variables are
elaborated, is closed in the local context Lean code hands to `Kernel.check`, as grind's `FieldNormNum` checks
`IsCharP α 0`: also for an auto-bound type, whose local's type is a metavariable assigned when the universe became a
parameter (`levelMVarToParam`). -/

/-- `Kernel.check` of `IsCharP α 0` for the field instance in the local context, as `FieldNormNum.run?` builds it. -/
elab "kernel_check_char_zero" : tactic => Tactic.withMainContext do
  let some inst := (← getLCtx).findDecl? fun d => if d.type.isAppOf ``Lean.Grind.Field then some d else none
    | throwError "no field instance"
  let type := inst.type.appArg!
  let some u ← Meta.getDecLevel? type | throwError "no universe level"
  let some field ← Meta.synthInstance? (mkApp (mkConst ``Lean.Grind.Field [u]) type) | throwError "no field"
  let commRing := mkApp2 (mkConst ``Lean.Grind.Field.toCommRing [u]) type field
  let ring := mkApp2 (mkConst ``Lean.Grind.CommRing.toRing [u]) type commRing
  let semiring := mkApp2 (mkConst ``Lean.Grind.Ring.toSemiring [u]) type ring
  Meta.checkWithKernel (mkApp3 (mkConst ``Lean.Grind.IsCharP [u]) type semiring (mkNatLit 0))

section
variable {α : Type} [Lean.Grind.Field α]

theorem fixedUniverse (a : α) : a = a := by
  kernel_check_char_zero
  rfl
end

section
set_option autoImplicit true
variable [Lean.Grind.Field α]

theorem autoBoundType (a : α) : a = a := by
  kernel_check_char_zero
  rfl
end

section
set_option autoImplicit true
variable [LE α] [LT α] [Std.LawfulOrderLT α] [Lean.Grind.Field α] [OfScientific α] [Lean.Grind.LawfulOfScientific α]
  [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]

theorem grindNormalizesScientific : (2 / 3 : α) ≤ (0.67 : α) := by grind
end

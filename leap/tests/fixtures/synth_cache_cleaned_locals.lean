import Lean

set_option warn.classDefReducibility false

class B (α : Type) where b : Nat
class A (α : Type) extends B α
def useI {ι : Type} (X : ι → Type) [h : ∀ j, B (X j)] : ∀ j, B (X j) := h
-- The body's context strips `X`'s `optParam`, keeping each FVarId: the header's answer is cached for the body.
variable {ι : Type} (X : ι → Type := fun _ => Nat) [∀ i, A (X i)]
def f (_ : (inferInstance : ∀ k, B (X k)) = (inferInstance : ∀ k, B (X k))) : ∀ j, B (X j) := useI X
/--
info: fun {ι} X [inst : (i : ι) → A (X i)] x => @useI ι X fun k => @A.toB (X k) (inst k)
-/
#guard_msgs in
set_option pp.explicit true in
#eval show Lean.MetaM Unit from do
  let some v := (← Lean.getEnv).find? `f |>.bind (·.value?) | throwError "no value"
  Lean.logInfo v

import Lean

inductive Width where | small | large

@[implicit_reducible] def Width.bits : Width → Nat
  | .small => 32
  | .large => 64

structure Word (ty : Width) where
  bv : BitVec ty.bits

@[implicit_reducible] def Word.val {ty} (x : Word ty) := x.bv.toNat

def widen (a : Word .large) := a.val
theorem word_cast_eq {a : Word .large} {b : Word .small} (h : a.val = b.val) :
    widen a = b.val := h

set_option maxHeartbeats 20000
example : widen ⟨1⟩ = (⟨1⟩ : Word .small).val := by
  rw [word_cast_eq (b := ⟨1⟩) rfl]

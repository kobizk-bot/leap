module
public import Aesop

theorem aesopProbe (p q : Prop) (hp : p) (hq : q) : (p ∧ True) ∧ (q ∨ False) := by
  aesop

module

public import Mathlib.Data.ENat.Basic

@[expose] public section
namespace LeapInductionUsingRegress

@[elab_as_elim] def natInd (tag : Nat) {motive : Nat → Prop}
    (zero : motive 0) (succ : ∀ n, motive n → motive (n + 1)) (n : Nat) : motive n :=
  Nat.rec zero succ n

theorem applied (n : Nat) : n = n := by
  induction n using natInd 7 with
  | zero => rfl
  | succ k ih => rfl

theorem named (n : Nat) : n = n := by
  induction n using natInd (tag := 5) with
  | zero => rfl
  | succ k ih => rfl

theorem localElim
    (elim : ∀ (motive : Nat → Prop), (zero : motive 0) →
      (succ : ∀ n, motive n → motive (n + 1)) → (n : Nat) → motive n)
    (n : Nat) : n = n := by
  induction n using elim with
  | zero => rfl
  | succ k ih => rfl

theorem lambda (n : Nat) : n = n := by
  induction n using (fun (_ : Unit) => @natInd 4) () with
  | zero => rfl
  | succ k ih => rfl

theorem eta (n : Nat) : n = n := by
  induction n using (fun (motive : Nat → Prop) (zero : motive 0)
    (succ : ∀ k, motive k → motive (k + 1)) (k : Nat) => @natInd 9 motive zero succ k) with
  | zero => rfl
  | succ k ih => rfl

theorem boolCases (b : Bool) : b = b := by
  cases b using (Bool.casesOn) <;> rfl

theorem recovered (n : Nat) : n = n := by
  first
  | induction n using (missingEliminator 0)
  | exact Nat.rec rfl (fun k _ => rfl) n

end LeapInductionUsingRegress
end

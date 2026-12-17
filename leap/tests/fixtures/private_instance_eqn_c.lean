module

public import CompPoly.Data.Bytes.Bias
import CompPoly.Data.Classes.LawfulBEq

public section

@[expose] def cf (x : E ⟨Meta1⟩) (c : Option Nat) : Option Nat :=
  if x = .empty then
    match c with
    | some n => some (n + 1)
    | _ => none
  else none

theorem cf_some (x : E ⟨Meta1⟩) (n : Nat) (h : cf x (some n) = some 0) : False := by
  simp only [cf] at h
  split at h <;> simp at h

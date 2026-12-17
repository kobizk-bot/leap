module
public import Mathlib.Tactic.ApplyFun
public section

/-! A local notation naming a section variable, elaborated by Lean tactic code (`apply_fun`), captures the declaration's
section variable, also one whose type `instantiateLCtxMVars` instantiated (`Term.Context.sectionFVars`;
`Mathlib.RingTheory.Valuation.Discrete.Basic`'s `K₀`, `Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc`'s `Z₁`). -/

section
variable (n m : Nat)

local notation "N" => n

def secNotDef : Nat := n + m

theorem secNot (h : n = m) : n = m := by
  apply_fun (fun x : Nat => x + N) using fun a b e => Nat.add_right_cancel e
  rw [h]

local notation "S" => {x : Nat // x = n}

theorem secNot2 (a b : S) (h : a.1 = b.1) : a = b := by
  apply_fun ((↑) : S → Nat) using Subtype.val_injective
  exact h

end

section
variable {α : Type*} (a : Option α)

local notation "S" => {x : Option α // x = a}

theorem secNot3 (b c : S) (h : b.1 = c.1) : b = c := by
  apply_fun ((↑) : S → Option α) using Subtype.val_injective
  exact h

end

module
public import Mathlib.Data.ENat.Basic
@[expose] public section
namespace LeapCongrDecFunctions

def predicate (keep : Nat → Prop) [DecidablePred keep] (x : Nat) : Bool := decide (keep x)

theorem predicate_eq (p q : Nat → Prop) [DecidablePred p] [DecidablePred q]
    (h : p = q) (x : Nat) : predicate p x = predicate q x := by
  simp only [h]

def relation (keep : Nat → Nat → Prop) [DecidableRel keep] (x y : Nat) : Bool := decide (keep x y)

theorem relation_eq (p q : Nat → Nat → Prop) [DecidableRel p] [DecidableRel q]
    (h : p = q) (x y : Nat) : relation p x y = relation q x y := by
  simp only [h]

def proposition (p : Prop) [Decidable p] (x : Nat) : Nat := if p then x else 0

theorem proposition_eq (p q : Prop) [Decidable p] [Decidable q]
    (h : p = q) (x : Nat) : proposition p x = proposition q x := by
  simp only [h]

end LeapCongrDecFunctions
end

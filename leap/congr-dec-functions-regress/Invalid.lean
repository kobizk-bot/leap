module
public import Mathlib.Data.ENat.Basic
@[expose] public section

def predicate (keep : Nat → Prop) [DecidablePred keep] (x : Nat) : Bool := decide (keep x)

theorem reject (p q : Nat → Prop) [DecidablePred p] [DecidablePred q]
    (h : p = q) (x : Nat) : predicate p x = predicate q x := by
  exact True.intro

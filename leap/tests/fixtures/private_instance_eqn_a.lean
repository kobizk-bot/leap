module

public section

structure P where
  a : Type

inductive E (p : P) where
  | leaf (x : p.a)
  | empty

instance instDecidableEqE {p : P} [DecidableEq p.a] : DecidableEq (E p)
  | .leaf x, .leaf y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .leaf _, .empty => isFalse (by intro e; cases e)
  | .empty, .leaf _ => isFalse (by intro e; cases e)
  | .empty, .empty => isTrue rfl

abbrev Meta1 : Type := Nat

instance : DecidableEq Meta1 :=
  show DecidableEq Nat from inferInstance

module
public import Mathlib.Data.ENat.Basic
@[expose] public section

def invalid {α : Type} (xs : Array α) (limit i : Nat) (h : i < limit) : α :=
  xs[i]'h
end

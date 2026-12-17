module

/-! An alternative an earlier one overlaps: `go`'s third equation assumes the second does not match, an equation
between the head and a constructor (from `injection` on the first discriminant) and one for the second discriminant,
in `simpH`'s local-context order: the second discriminant's first. -/

public inductive Op where
  | const (n : Nat)
  | other

public def go : List Op → List (Nat × Nat) → Nat
  | [], _ => 0
  | .const _ :: rest, (_, _) :: cs => go rest cs + 1
  | _ :: rest, cs => go rest cs

public theorem go_cons_other (rest : List Op) (cs : List (Nat × Nat)) : go (.other :: rest) cs = go rest cs := by
  simp [go]

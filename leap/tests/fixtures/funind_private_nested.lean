module

public section

structure Md (α : Type) where
  val : α
  md : Nat

inductive S where
  | block : List (Md S) → Option String → S
  | leaf : Nat → S

private def bodyS (b : Md S) : List (Md S) :=
  match b with
  | ⟨.block [single] l, _⟩ => if l.all (· == "r") then bodyS single else [b]
  | ⟨.block stmts l, _⟩ => if l.all (· == "r") then stmts else [b]
  | _ => [b]

private theorem bodyS_le (b : Md S) : (bodyS b).length ≤ (bodyS b).length + 1 := by
  fun_induction bodyS b <;> simp

def bodyP (b : Md S) : List (Md S) :=
  match b with
  | ⟨.block [single] l, _⟩ => if l.all (· == "r") then bodyP single else [b]
  | ⟨.block stmts l, _⟩ => if l.all (· == "r") then stmts else [b]
  | _ => [b]

theorem bodyP_le (b : Md S) : (bodyP b).length ≤ (bodyP b).length + 1 := by
  fun_induction bodyP b <;> simp

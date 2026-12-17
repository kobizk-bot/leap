/-! A mutual structural recursion whose names another module of the environment also declares (`Tree`, as Mathlib's
`Mathlib.Data.Tree` does): the kernel declares this module's under copies, and the `_unsafe_rec` clique, one mutual
block, names its members by their display names, which resolve to the copies. -/

inductive Tree (α : Type u) : Type u where
  | node : α → (Bool → List (Tree α)) → Tree α

mutual
def Tree.size : Tree α → Nat
  | .node _ tsf => 1 + size_aux (tsf true) + size_aux (tsf false)
termination_by structural t => t
def Tree.size_aux : List (Tree α) → Nat
  | [] => 0
  | t :: ts => size t + size_aux ts
end

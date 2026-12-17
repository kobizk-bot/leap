/-! A linear `BEq` instance's specification unfolds the `match_on_same_ctor` matcher the deriving handler made and
compiled through Lean's `compileDecl`: its splitter compiles in that matcher's realization environment. -/

set_option deriving.beq.linear_construction_threshold 0

inductive LinearBEqList (α : Type u) : Type u
  | nil  : LinearBEqList α
  | cons : α → LinearBEqList α → LinearBEqList α
  deriving BEq

#check @instBEqLinearBEqList.beq_spec

example : ((LinearBEqList.nil : LinearBEqList Nat) == .nil) = true := rfl
example : ((LinearBEqList.cons 1 .nil : LinearBEqList Nat) == .nil) = false := rfl

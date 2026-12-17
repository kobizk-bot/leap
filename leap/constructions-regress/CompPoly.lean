module

public import Mathlib.Data.ENat.Basic

@[expose] public section

universe u v
namespace LeapBRecRegress

inductive Tree (α : Type u) where
  | leaf (value : α)
  | node (left right : Tree α)

def treeSize {α : Type u} (t : Tree α) : Nat :=
  Tree.brecOn t fun t below =>
    match t with
    | .leaf _ => 1
    | .node _ _ => below.1.1 + below.2.1 + 1

theorem treeSize_node {α : Type u} (l r : Tree α) :
    treeSize (.node l r) = treeSize l + treeSize r + 1 := rfl

theorem treeSize_leaf {α : Type u} (a : α) : treeSize (.leaf a) = 1 := rfl

theorem treeEquation {α : Type u} {motive : Tree α → Sort v} (t : Tree α)
    (f : (t : Tree α) → Tree.below (motive := motive) t → motive t) :
    Tree.brecOn t f = f t (Tree.brecOn.go t f).2 := Tree.brecOn.eq t f

inductive Branch (α : Type u) where
  | leaf
  | node (children : α → Branch α)

inductive EmptyRec : Type where
  | intro (next : EmptyRec)

end LeapBRecRegress

end

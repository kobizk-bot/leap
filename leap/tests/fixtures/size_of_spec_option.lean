module

public section

set_option genSizeOfSpec false in
inductive SizeTree (α : Type) where
  | leaf : α → SizeTree α
  | node : SizeTree α → SizeTree α → SizeTree α

inductive SizeList (α : Type) where
  | nil : SizeList α
  | cons : α → SizeList α → SizeList α

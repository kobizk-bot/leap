module

public section

private structure SizeOfState where
  count : Nat

structure SizeOfBox where private mk ::
  private state : SizeOfState
  size : Nat

inductive SizeOfFlavors (α : Type) where
  | private one (x : α)
  | private two (s : SizeOfState)

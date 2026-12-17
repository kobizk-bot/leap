namespace LazyValueIdentity

structure Tag where
  val : Nat

abbrev TagAlias := Tag

structure Wrapped (α : Type) where
  item : α
  code : Nat

def appVal : Nat := Nat.succ 0

theorem trivialProof : True := True.intro

end LazyValueIdentity

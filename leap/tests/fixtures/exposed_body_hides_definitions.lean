module

public section

def hiddenBound : Nat := 5

-- An exposed instance's body is elaborated in the public scope, where `hiddenBound` does not unfold: the first
-- alternative fails, and the value is `2`.
instance choice : Inhabited Nat := ⟨by first | exact (rfl : hiddenBound = 5) ▸ 1 | exact 2⟩

example : (default : Nat) = 2 := rfl

-- A definition's body is elaborated outside the public scope.
def privateUse : PLift (hiddenBound = 5) := ⟨(rfl : hiddenBound = 5)⟩

structure Defaults where
  n : Nat := hiddenBound
  m : Nat := 1

-- A private term inside an exposed body leaves the public scope: the default values' auxiliary definitions unfold.
instance : Inhabited Defaults where
  default := private {}

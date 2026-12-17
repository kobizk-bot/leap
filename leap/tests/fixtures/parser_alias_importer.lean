import CompPoly.Data.Bytes.Bias

local macro "readConst " fixtureConst : term => `(11)
local macro "readUnary " fixtureUnary("inner" num) : term => `(22)
local macro "readBinary " fixtureBinary(num, ident) : term => `(33)
local macro "readCaptured " fixtureCaptured : term => `(44)

theorem importedAliasParsers :
    (readConst alias-token : Nat) = 11 ∧
    (readUnary (inner 2) : Nat) = 22 ∧
    (readBinary 3+x : Nat) = 33 ∧
    (readCaptured captured-token : Nat) = 44 :=
  ⟨rfl, rfl, rfl, rfl⟩

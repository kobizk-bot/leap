module

public import Mathlib.Data.ENat.Basic

@[expose] public section
namespace LeapSyntaxRegress
open Lean

meta def sizeSyntax (xs : List Nat) : MacroM Term :=
  pure (Syntax.mkNumLit (toString xs.length))

macro "emptyListSize%" : term => sizeSyntax []
macro "shortListSize%" : term => sizeSyntax [1, 2, 3,]
macro "longListSize%" : term => sizeSyntax [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
macro "quotedList%" : term => `([4, 5, 6])

theorem emptyListSize_ok : ([] : List Nat).length = 0 := rfl
theorem shortListSize_ok : [1, 2, 3,].length = 3 := rfl
theorem longListSize_ok : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39] : List Nat).length = 40 := rfl

end LeapSyntaxRegress
end

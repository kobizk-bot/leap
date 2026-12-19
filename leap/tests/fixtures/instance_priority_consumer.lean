module
public import CompPoly.Bivariate.Bytes

example : Ranked.value = 2 := rfl

run_meta do
  unless (← Lean.Meta.getInstancePriority? `computedRank) == some (2 ^ 60 + 1) do
    throwError "incorrect computed priority"
  unless (← Lean.Meta.getInstancePriority? `largestRank) == some (2 ^ 64) do
    throwError "incorrect numeral priority"

abbrev localRank : Ranked := ⟨4⟩

section
attribute [local instance 18446744073709551617] localRank
example : Ranked.value = 4 := rfl
end

example : Ranked.value = 2 := rfl

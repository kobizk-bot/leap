module
public meta import Lean.Elab.Command
public meta import Lean.Meta.Instances

@[expose] public section

class Ranked where
  value : Nat

instance (priority := 4294967295) ordinaryRank : Ranked := ⟨0⟩

abbrev computedRank : Ranked := ⟨1⟩

run_meta do
  Lean.Meta.addInstance `computedRank .global (2 ^ 60 + 1)

example : Ranked.value = 1 := rfl

instance (priority := 18446744073709551616) largestRank : Ranked := ⟨2⟩
instance (priority := 18446744073709551615) smallerRank : Ranked := ⟨3⟩

example : Ranked.value = 2 := rfl

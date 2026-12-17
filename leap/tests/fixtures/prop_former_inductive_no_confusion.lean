module

@[expose] public section

def Pre (_n : Nat) := Nat → Prop

-- An inductive predicate whose type is a definition unfolding to a proposition-valued function gets no
-- `noConfusionType`, as Lean's `isPropFormerType` sees through the definition.
inductive sing (n : Nat) : Pre n
  | mk : sing n n

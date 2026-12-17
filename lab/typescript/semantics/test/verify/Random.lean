import JS.Builtins.Math

open JS

-- Every host oracle consumes its next sample and advances exactly once.
example (s : State) (oracle : RandomOracle) (cursor : Nat) :
    Builtins.Math.random { s with host := { s.host with randomOracle := oracle, randomCursor := cursor } } =
      (.ok (.number (oracle cursor).value),
        { s with host := { s.host with randomOracle := oracle, randomCursor := cursor + 1 } }) := rfl

-- The range holds at arbitrary positions in the stream.
example (oracle : RandomOracle) (cursor : Nat) :
    Number.lessThan (oracle cursor).value Number.posZero = some false ∧
      Number.lessThan (oracle cursor).value (Number.ofNat 1) = some true :=
  ⟨(oracle cursor).nonnegative, (oracle cursor).belowOne⟩

-- Successive calls consume distinct positions in the supplied sequence.
example (s : State) :
    (do
      let first ← Builtins.Math.random
      let second ← Builtins.Math.random
      pure (first, second) : M (Value × Value)) s =
      (.ok (.number (s.host.randomOracle s.host.randomCursor).value,
        .number (s.host.randomOracle (s.host.randomCursor + 1)).value),
        { s with host := { s.host with randomCursor := s.host.randomCursor + 1 + 1 } }) := rfl

module

@[noinline] private def compilerFixtureDependency (x : Nat) : Nat := x + 4

@[noinline] public def compilerFixtureProducer (x : Nat) : Nat := compilerFixtureDependency x * 2

@[noinline] public def compilerFixtureUnused (x : Nat) : Nat := x - 1

@[noinline] public def compilerFixtureDirect (x : Nat) : Nat := compilerFixtureDependency x + 1

@[noinline] private def chooseOffset (flag : Bool) : Nat → Nat :=
  if flag then compilerFixtureDependency else (· - 1)

@[noinline] public def compilerFixtureChoice (flag : Bool) (x : Nat) : Nat :=
  chooseOffset flag x

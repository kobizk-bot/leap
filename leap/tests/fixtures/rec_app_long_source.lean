/-! A clique of recursive functions in a module with a long source text (the test pads it): each recursive call's
syntax, in its `_recApp` annotation, spans that text. -/

mutual
def f0 (n : Nat) : Option Nat :=
  if n = 0 then some 0 else do
    let a ← f1 (n - 1)
    let b ← f2 (n - 1)
    f3 (a + b)
partial_fixpoint
def f1 (n : Nat) : Option Nat :=
  if n = 0 then some 1 else do
    let a ← f2 (n - 1)
    let b ← f3 (n - 1)
    f4 (a + b)
partial_fixpoint
def f2 (n : Nat) : Option Nat :=
  if n = 0 then some 2 else do
    let a ← f3 (n - 1)
    let b ← f4 (n - 1)
    f5 (a + b)
partial_fixpoint
def f3 (n : Nat) : Option Nat :=
  if n = 0 then some 3 else do
    let a ← f4 (n - 1)
    let b ← f5 (n - 1)
    f6 (a + b)
partial_fixpoint
def f4 (n : Nat) : Option Nat :=
  if n = 0 then some 4 else do
    let a ← f5 (n - 1)
    let b ← f6 (n - 1)
    f7 (a + b)
partial_fixpoint
def f5 (n : Nat) : Option Nat :=
  if n = 0 then some 5 else do
    let a ← f6 (n - 1)
    let b ← f7 (n - 1)
    f8 (a + b)
partial_fixpoint
def f6 (n : Nat) : Option Nat :=
  if n = 0 then some 6 else do
    let a ← f7 (n - 1)
    let b ← f8 (n - 1)
    f9 (a + b)
partial_fixpoint
def f7 (n : Nat) : Option Nat :=
  if n = 0 then some 7 else do
    let a ← f8 (n - 1)
    let b ← f9 (n - 1)
    f10 (a + b)
partial_fixpoint
def f8 (n : Nat) : Option Nat :=
  if n = 0 then some 8 else do
    let a ← f9 (n - 1)
    let b ← f10 (n - 1)
    f11 (a + b)
partial_fixpoint
def f9 (n : Nat) : Option Nat :=
  if n = 0 then some 9 else do
    let a ← f10 (n - 1)
    let b ← f11 (n - 1)
    f0 (a + b)
partial_fixpoint
def f10 (n : Nat) : Option Nat :=
  if n = 0 then some 10 else do
    let a ← f11 (n - 1)
    let b ← f0 (n - 1)
    f1 (a + b)
partial_fixpoint
def f11 (n : Nat) : Option Nat :=
  if n = 0 then some 11 else do
    let a ← f0 (n - 1)
    let b ← f1 (n - 1)
    f2 (a + b)
partial_fixpoint
end

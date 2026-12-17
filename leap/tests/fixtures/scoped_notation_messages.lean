import Lean.Elab.Command

/-! A message is formatted in the environment it was logged in: the scoped notation an `open … in` activates prints
the message logged under it, after its scope has ended. The warning an overload's failed alternative logs is dropped
with it; the messages of a tactic `first` and `try` backtrack over are kept. -/

namespace Foo
def f (x y : Nat) := x + y + x
scoped infix:65 " +++ " => f
end Foo

open Foo in
#check fun (x : Nat) => x +++ x

#check fun (x : Nat) => Foo.f x x

#check open Foo in fun (x : Nat) => x +++ x

open Foo in
#check fun (x : Nat) => Foo.f x x

namespace A
@[deprecated "use B.k" (since := "2026-01-01")] def k (s : String) : String := s
end A

namespace B
def k (n : Nat) : Nat := n
end B

open A B Foo in
#check k 1 +++ k 2

open Foo in
example : True := by
  first
    | trace "first's failed branch"; fail "fails"
    | trace "first's branch"
  try (trace "try's failed branch"; fail "fails")
  trivial

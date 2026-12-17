import Lean.Elab.Command

/-! `#check` of an equation lemma realizes it in an environment the command goes back from: its message, reported
after the command, prints the lemma that environment saw, and an `open … in`'s scoped notation in it. -/

def g (i j : Nat) : Nat :=
  if i < 5 then 0 else
  match j with
  | Nat.zero => 1
  | Nat.succ j => g i j

#check g.eq_1
#check g.eq_2
#check g.eq_def

namespace Foo
def f (x y : Nat) := x + y + x
scoped infix:65 " +++ " => f
end Foo

def k : Nat → Nat
  | 0 => 0
  | n + 1 => Foo.f (k n) 1

open Foo in
#check k.eq_2

#check k.eq_2

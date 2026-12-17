import Lean

namespace RwTryThis

opaque A : Type
@[instance] axiom inst : Inhabited A
opaque Foo (a a' : A) : Prop
noncomputable opaque a : A
axiom eq (a' : A) : a = a'

/--
info: Try this:
  [apply] (expose_names; rw [eq a'])
  -- Foo a' a'
-/
#guard_msgs (info) in
example : (a' : A) → Foo a a' := by
  intro
  rw?
  all_goals admit

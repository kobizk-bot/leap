/-! Lean's `tests/elab_fail/tcloop.lean`: a typeclass loop whose goals nest a type deeper at each step. The search stops at
`synthInstance.maxHeartbeats` with Lean's error, within a bounded memory. -/

class A (α : Type u) where
  a : Unit

class B (α : Type u) where
  a : Unit

instance [s : B (Array α)] : A α  where
  a := ()

instance [s : A (Array α)] : B α where
  a := ()

set_option warn.classDefReducibility false in
def f : B Nat :=
  inferInstance

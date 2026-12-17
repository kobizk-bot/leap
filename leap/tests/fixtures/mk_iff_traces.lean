/-! The existential form of a coinductive predicate's functor (`mkSumOfProducts`) is traced under
`trace.Meta.MkIffOfInductiveProp`. -/

set_option trace.Meta.MkIffOfInductiveProp true

namespace test1
/--
trace: [Meta.MkIffOfInductiveProp] Generating existential form of test1.Foo._functor
[Meta.MkIffOfInductiveProp] Existential form is: fun test1.Foo._functor.call {n} a => (∃ m, n = m + 1) ∨ n = 1
[Meta.MkIffOfInductiveProp] The type of proof of equivalence: ∀ (test1.Foo._functor.call : {n : Nat} → Fin n → Prop)
      {n : Nat} (a : Fin n), Foo._functor test1.Foo._functor.call a ↔ (∃ m, n = m + 1) ∨ n = 1
-/
#guard_msgs in
coinductive Foo : {n : Nat} → Fin n → Prop
| succ {m : Nat} (x : Fin (m + 1)) : Foo x
| one (x : Fin 1) : Foo x
end test1

namespace test2
/--
trace: [Meta.MkIffOfInductiveProp] Generating existential form of test2.Foo._functor
[Meta.MkIffOfInductiveProp] Existential form is: fun test2.Foo._functor.call n a => (∃ m, n = m + 1) ∨ n = 1
[Meta.MkIffOfInductiveProp] The type of proof of equivalence: ∀ (test2.Foo._functor.call : (n : Nat) → Fin n → Prop)
      (n : Nat) (a : Fin n), Foo._functor test2.Foo._functor.call n a ↔ (∃ m, n = m + 1) ∨ n = 1
-/
#guard_msgs in
coinductive Foo : (n : Nat) → Fin n → Prop
| succ {m : Nat} (x : Fin (m + 1)) : Foo (m+1) x
| one (x : Fin 1) : Foo 1 x
end test2

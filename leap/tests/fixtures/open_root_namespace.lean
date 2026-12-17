module
@[expose] public section

/-! `open _root_.A in` opens the root namespace `A`, its scoped syntax included (`Mathlib.RingTheory.QuasiFinite.Weakly`'s
`open _root_.TensorProduct in` before `⊗[R]`). -/

namespace Foo
def bar : Nat := 1
scoped notation "⊞" => (1 : Nat)
end Foo

namespace Baz
namespace Foo
def qux : Nat := 2
end Foo

open _root_.Foo in
theorem t : bar = _root_.Foo.bar := rfl

open _root_.Foo in
theorem u : (⊞ : Nat) = 1 := rfl
end Baz

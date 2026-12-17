-- A theorem added to `simp` forward, and backward in a namespace's scope: Lean's scoped entry, with its
-- `eraseFwdIfBwd` of the forward lemma, is in force only where the namespace is open.
def scopedSimpF (n : Nat) : Nat := n + 1

@[simp] theorem scopedSimpF_eq (n : Nat) : scopedSimpF n = n + 1 := rfl

namespace ScopedSimpBackward
attribute [scoped simp ←] scopedSimpF_eq
end ScopedSimpBackward

module

@[expose] public section

/-! A syntax command elaborates under its scope's options: the `set_option backward.privateInPublic true in` of the
command before does not make the `local notation`'s private syntax kind public
(`Mathlib.NumberTheory.ModularForms.SlashActions`). -/

namespace Foo

set_option backward.privateInPublic true in
private def priv (n : Nat) : Nat := n

local notation "⟪" n "⟫" => Foo.priv n

set_option backward.privateInPublic true in
private theorem priv_eq (n : Nat) : ⟪n⟫ = n := rfl

end Foo

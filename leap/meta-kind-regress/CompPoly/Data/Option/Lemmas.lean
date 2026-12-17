module

public import Mathlib.Data.Option.Basic

@[expose] public section
namespace OriginalKindFixture

def twice (n : Nat) : Nat := n + n

theorem twice_eq (n : Nat) : twice n = n + n := by rfl

end OriginalKindFixture
end

module

public section

namespace ScopedRedTest

@[expose, irreducible] def f : Nat := 1

namespace Unfold
set_option allowUnsafeReducibility true in
attribute [scoped semireducible] f
end Unfold

end ScopedRedTest

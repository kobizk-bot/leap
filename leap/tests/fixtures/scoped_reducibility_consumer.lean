module

public import CompPoly.Bivariate.Bytes

open ScopedRedTest.Unfold in
example : ScopedRedTest.f = 1 := rfl

example : ScopedRedTest.f = 1 :=
  open scoped ScopedRedTest.Unfold in id (α := ScopedRedTest.f = 1) rfl

example : ScopedRedTest.f = 1 := by
  open ScopedRedTest.Unfold in exact rfl

example : ScopedRedTest.f = 1 := by
  fail_if_success exact rfl
  unfold ScopedRedTest.f
  rfl

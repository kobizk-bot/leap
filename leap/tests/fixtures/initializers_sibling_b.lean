/-! Built after its sibling `CompPoly.Bivariate.Bytes` in the same lane, this module, which does not import it, sees
neither its option nor what its imports register: the `superscript` parser alias, Mathlib's `linter.style.longLine`
option and its `parity_simps` simp set. -/

/-- error: Unknown option `fixture.initializers.flag` -/
#guard_msgs in
set_option fixture.initializers.flag true in
theorem b : True := trivial

/-- error: parser `superscript` was not found -/
#guard_msgs in
syntax "fixture_sup" superscript(term) : term

/-- error: Unknown option `linter.style.longLine` -/
#guard_msgs in
set_option linter.style.longLine false in
theorem b' : True := trivial

/-- error: Unknown attribute `[parity_simps]` -/
#guard_msgs in
@[parity_simps] theorem b'' : True := trivial

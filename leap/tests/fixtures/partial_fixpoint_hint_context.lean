/-! A `partial_fixpoint` monotonicity term is elaborated outside the definition's parameters: an unsolved placeholder
reports the goal alone (`tests/elab/partial_fixpoint_explicit.lean`). -/

set_option pp.mvars.anonymous false in
/--
error: don't know how to synthesize placeholder for argument `a`
context:
⊢ Lean.Order.monotone fun f x => f (x + 1)
-/
#guard_msgs in
def nullarya (x : Nat) : Option Unit := nullarya (x + 1)
partial_fixpoint monotonicity id _

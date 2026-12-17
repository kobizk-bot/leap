/-!
`obtain pat := e₁, e₂` (`rcases`) elaborates every target in the goal's context before it generalizes any: the
tactic block in `e₂` sees neither `h` nor a type taken from the generalized goal, and its goal is a metavariable.
-/

example : True := by
  obtain ⟨h, t⟩ := (rfl : 1 = 1), by trace_state; simpa using (rfl : 2 = 2)
  trivial

example : True := by
  obtain ⟨h, t, u⟩ := (rfl : 1 = 1), by trace_state; simpa using (rfl : 2 = 2), (rfl : 3 = 3)
  trivial

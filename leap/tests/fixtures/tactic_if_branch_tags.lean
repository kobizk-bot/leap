/-! The tactic `if` tags its goals as its expansion's `refine` does (`expandIfThenElse`): a `_` branch is `?pos` or
`?neg`, a `?x` branch keeps its hole's name, and an untagged `?_` takes the main goal's tag. -/

example : True := by
  if 1 + 1 = 2 then _ else ?_
  case pos => trivial
  fail_if_success case neg => contradiction
  · contradiction

example (p : Prop) : True := by
  if p then ?foo else trivial
  case foo => trivial

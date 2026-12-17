module

public import Lean
meta import Lean.Elab.Tactic

syntax (name := fixtureTactic) "fixtureTactic" : tactic

/-- error: `fixtureTerm` is not a tactic -/
#guard_msgs in
@[tactic_alt fixtureTactic]
syntax (name := fixtureTerm) "fixtureToken" : term

/-- error: `fixtureTerm` is not a tactic (it is in the category `term`) -/
#guard_msgs in
attribute [tactic_alt fixtureTactic] fixtureTerm

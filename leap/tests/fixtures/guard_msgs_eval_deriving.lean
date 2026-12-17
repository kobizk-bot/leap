import Lean.Elab.Command

set_option eval.type true

inductive Baz
  | a | b

/-- info: Baz.a : Baz -/
#guard_msgs in #eval Baz.a

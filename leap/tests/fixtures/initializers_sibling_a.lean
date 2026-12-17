import Mathlib.Util.Superscript
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Attr.Register

/-! A build module that registers an option and imports the dependency modules that register a parser alias, an option and
a simp set: its siblings do not see them. -/
register_option fixture.initializers.flag : Bool := {
  defValue := false
  descr := "an option a fixture module registers"
}

syntax:arg (name := fixtureSuperscript) term:max superscript(term) : term
macro_rules (kind := fixtureSuperscript) | `($a:term $b:superscript) => `($a ^ $b)

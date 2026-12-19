import Lean

open Lean Elab Tactic

-- A goal tag with a component appended raw after macro scopes (`Name.mkStr` rather than `Name.append`):
-- Lean's `hasMacroScopes` / `eraseMacroScopes` only recognize scopes at a name's end, so `case isFalse`
-- keeps the tag intact and matches the trailing `isFalse` component as a suffix.
elab "tag_after_hyg" : tactic => do
  let g ← getMainGoal
  let n ← MonadQuotation.addMacroScope `base
  g.setTag (.str n "isFalse")

example : True := by
  tag_after_hyg
  case isFalse => trivial

import Lean.Elab.ElabRules
import Lean.Elab.Tactic.ElabTerm

/-! Tactics another module uses, as the kernel proof's `Proof.Fixpoint`, `Proof.Reader.FastCursor` and
`Proof.Reader.FastPaths` define them: a tactic elaborator that fails unless the hypothesis is an equation whose left
side applies the given function (`guard_cursor_call`), and macros that try it before falling back to `dsimp!` and
`split` (`cursor_step`, `fast_cursor_step`). -/

open Lean Elab Tactic Meta in
elab "fixture_guard" h:ident fn:ident : tactic => withMainContext do
  let ht ← instantiateMVars (← inferType (mkFVar (← getFVarId h)))
  let args := ht.getAppArgs
  unless ht.getAppFn.isConstOf ``Eq && args.size == 3 do throwError "expected an equality"
  unless args[1]!.getAppFn.isConstOf (← realizeGlobalConstNoOverloadWithInfo fn) do
    throwError "different call"

macro "fixture_cursor_step " h:ident : tactic => `(tactic|
  first
  | dsimp! (config := {zeta := true, iota := true, proj := true}) only at $h:ident
  | (fixture_guard $h Nat.succ
     exact absurd $h (by simp))
  | split at $h:ident)

macro "fixture_fast_step " h:ident : tactic => `(tactic|
  first
  | (fixture_guard $h Nat.pred
     exact absurd $h (by simp))
  | (fixture_guard $h Nat.add
     exact absurd $h (by simp))
  | fixture_cursor_step $h)

import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.PrettyPrinter
import Lean.Elab.Command

open Lean Compiler LCNF

def compilerFixtureMatch (n : Option Nat) : Nat := match n with | some k => k | none => 0

run_meta withoutModifyingEnv do
  -- A matcher Lean code makes and registers (as `to_dual` translates one), then a definition calling it compiled in
  -- the same run: lowering inlines the matcher, as Lean's `ToLCNF.inlineMatcher` finds it with `getMatcherInfo?`.
  let src := ``compilerFixtureMatch.match_1
  let tgt := `compilerFixtureCopy.match_1
  let m ← getConstInfoDefn src
  addDecl (.defnDecl { m with name := tgt })
  let some info ← Meta.getMatcherInfo? src | throwError "expected a matcher"
  Meta.Match.addMatcherInfo tgt info
  let d ← getConstInfoDefn ``compilerFixtureMatch
  let value := d.value.replace fun e => if e.isConstOf src then some (mkConst tgt e.constLevels!) else none
  addDecl (.defnDecl { d with name := `compilerFixtureCopy, value })
  compileDecl (.defnDecl { d with name := `compilerFixtureCopy, value })
  let some decl ← getDeclAt? `compilerFixtureCopy .base | throwError "expected compiled code"
  let shown := toString (← ppDecl' decl .base)
  if (shown.splitOn "match_1").length > 1 then
    throwError "the matcher Lean code registered was not inlined:\n{shown}"

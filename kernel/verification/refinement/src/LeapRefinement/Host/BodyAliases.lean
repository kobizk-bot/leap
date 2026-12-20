module

public import LeapRefinement.Host.DeriveBodies
public meta import Lean

/-!
# Stable names for specialized cores

`DeriveBodies.ensureCore` names a specialized core by its function and a hash of its closed application.
`host_body_aliases I` and `host_recovers_aliases I` give the core, its equation and its recovery a readable
name based on its static arguments.
-/

public meta section

open Lean Meta Elab Command
namespace Leap.Host.DeriveBodies

/-- The readable part of a specialization's name: for each constant in its static arguments, in order of first
appearance, its last component, a dictionary named by the type it is an instance for (`T.Insts.…` gives `T`), and a
closure by the function it closes over (`f.closure` gives `f_closure`). -/
def staticSuffix (static : Array Expr) : Name := Id.run do
  let mut parts : Array String := #[]
  for e in static do
    for c in e.getUsedConstants do
      let owner := match c.components.findIdx? (· == `Insts) with
        | some i => c.components.take i
        | none => c.components
      let names := owner.map (·.toString)
      let closure := names.findIdx? (·.startsWith "closure")
      let part := match closure with
        | some i => "_".intercalate (names.drop (i - 1))
        | none => names.getLast?.getD ""
      unless part.isEmpty || parts.contains part do parts := parts.push part
  return .mkSimple ("_".intercalate parts.toList)

/-- Each specialized core of the instance `inst` (a generic function at static arguments, named by a hash) under a
stable name `Body.<f>.<static suffix>`, with its one-layer equation. -/
def specializations (inst : Name) : MetaM (Array (Name × Name)) := do
  let mut out := #[]
  for ((i, key), core) in (coreExt.getState (← getEnv)).toList do
    unless i == inst && key.getAppNumArgs > 0 do continue
    let some f := key.getAppFn.constName? | continue
    out := out.push (bodyNs inst ++ f ++ staticSuffix key.getAppArgs, core)
  return out.qsort (·.1.lt ·.1)

end Leap.Host.DeriveBodies

open Leap.Host.DeriveBodies in
/-- Stable names for the specialized cores of `I`: `Body.<f>.<static suffix>`, defined as the hashed core, with
`eq_body`. -/
elab "host_body_aliases " inst:ident : command => liftTermElabM do
  let mut seen : NameSet := {}
  for (stable, core) in ← specializations inst.getId do
    if seen.contains stable then throwError "two specializations share the name {stable}, the second {core}"
    seen := seen.insert stable
    let info ← getConstInfo core
    declare stable info.type (mkConst core)
    let eqInfo ← getConstInfo (core ++ `eq_body)
    let type := eqInfo.type.replace fun e => if e.isConstOf core then some (mkConst stable) else none
    declareTheorem (stable ++ `eq_body) type (mkConst (core ++ `eq_body))
  logInfo m!"{seen.size} specialized cores of {inst.getId} named"

open Leap.Host.DeriveBodies in
/-- The recoveries of `I`'s specialized cores under their stable names. -/
elab "host_recovers_aliases " inst:ident : command => liftTermElabM do
  for (stable, core) in ← specializations inst.getId do
    let info ← getConstInfo (core ++ `recovers)
    let type := info.type.replace fun e => if e.isConstOf core then some (mkConst stable) else none
    declareTheorem (stable ++ `recovers) type (mkConst (core ++ `recovers))

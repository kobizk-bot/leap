import Lean
import ReleaseAudit.Semantics

open Lean Meta Elab Command

namespace ReleaseAudit

/-- The declaration kind a reader sees: `abbrev` for a reducible definition, `instance` for an instance. -/
private def kindOf (name : Name) (ci : ConstantInfo) : MetaM String := do
  let base := match ci with
    | .defnInfo _ => "def"
    | .thmInfo _ => "theorem"
    | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quot"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  if (← getEnv).isProjectionFn name then return "field"
  if ← isInstance name then return "instance"
  if base == "def" && (← getReducibilityStatus name) == .reducible then return "abbrev"
  return base

/-- Declarations Lean derives from an inductive type: recursors, `casesOn`/`recOn`, `noConfusion` and the
constructor eliminators. -/
private def isDerived (env : Environment) (name : Name) (ci : ConstantInfo) : Bool :=
  ci matches .recInfo _ || isAuxRecursor env name || isNoConfusion env name ||
    (["elim", "ctorElim", "ctorElimType", "noConfusionType", "ctorIdx", "toCtorIdx"].contains
        (match name with | .str _ s => s | _ => "") &&
      (env.find? name.getPrefix).any (fun c => c matches .inductInfo _ | .ctorInfo _))

/-- The source range a declaration was elaborated from, if it has one. -/
private def rangeOf (name : Name) : MetaM (Option DeclarationRange) :=
  return (← findDeclarationRanges? name).map (·.range)

/-- One row per import of `mod` (its name only) and per declaration of `mod` that has a source range: module, kind,
full name, and `private` or `public`. A declaration whose name is internal (`_x`, `match_1`, `proof_1`, `eq_1`) or
derived from an inductive type (recursors, `casesOn`/`recOn`, `noConfusion`, constructor eliminators) is left out only
when it has no range of its own: none, or the range of the declaration it is named under. Structure fields are listed
as `field`. -/
def statementRows (mod : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? mod | throwError "statement module {mod} is not imported"
  let mut rows := #[]
  for imp in env.header.moduleData[idx.toNat]!.imports do
    let row := s!"{mod}\timport\t{imp.module}\t-"
    unless rows.contains row do rows := rows.push row
  for (name, ci) in env.constants.map₁.toList do
    unless env.getModuleIdxFor? name == some idx do continue
    let user := (privateToUserName? name).getD name
    let some range ← rangeOf name | continue
    if user.isInternalDetail || isDerived env name ci then
      if (← rangeOf name.getPrefix) == some range then continue
    let visibility := if isPrivateName name then "private" else "public"
    rows := rows.push s!"{mod}\t{← kindOf name ci}\t{user}\t{visibility}"
  return rows

/-- A statement theorem and the proof it forwards to. -/
syntax auditForwarding := ident " := " ident

/-- Project library roots whose reached declarations are emitted by `#audit_reached_declarations`. -/
private def projectRoots : Array Name :=
  #[`KernelModel, `Kernel, `SessionTheory, `Model,
    `ModuleTheory, `LeapRefinement, `TransferProofs, `Layered, `Metalean, `ReleaseAudit]

/-- External dependency roots intentionally excluded from the project declaration table.
Any reached constant whose module root is in neither `projectRoots` nor `externalRoots` fails closed. -/
private def externalRoots : Array Name :=
  #[`Init, `Std, `Lean, `Mathlib, `Batteries, `Qq, `Aesop,
    `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Aeneas]

/-- Compare the declarations and imports of the listed statement modules together with every
project-root declaration reached by the registered `#audit_export` statements (sharing
`contractReachable` with `ReleaseAudit.Semantics`) against the reviewed table at `path`.
Requires each listed forwarding pair `thm := prf` to be a theorem whose eta-reduced proof is
`prf`, and requires the set of listed theorem roots to equal the file's registered `#audit_export`
roots with no duplicates, omissions, or extras. Fails closed on missing constants, missing
module indices (except built-in `Quot` primitives), and unrecognized library roots; never omits
a non-internal, non-derived project declaration for lacking source ranges. A mismatch leaves
the current table beside the build artifacts. -/
elab "#audit_reached_declarations " path:str fwds:auditForwarding,+ mods:ident* : command => do
  let (rows, thms) ← liftTermElabM do
    let env ← getEnv
    let mut thms : Array Name := #[]
    let mut seenThms : NameSet := {}
    for fwd in fwds.getElems do
      let `(auditForwarding| $thmId:ident := $prfId:ident) := fwd | throwUnsupportedSyntax
      let thm ← realizeGlobalConstNoOverloadWithInfo thmId
      let prf ← realizeGlobalConstNoOverloadWithInfo prfId
      let ci ← getConstInfo thm
      unless ci.isTheorem do throwErrorAt thmId "expected a theorem: {thm}"
      if seenThms.contains thm then
        throwErrorAt thmId "duplicate audited root: {thm}"
      let some value := ci.value? (allowOpaque := true) | throwErrorAt thmId "no value for {thm}"
      unless value.eta.isConstOf prf do
        throwErrorAt prfId "{thm} is not the forwarding proof {prf}: {value}"
      seenThms := seenThms.insert thm
      thms := thms.push thm
    let exported := claimRoots.getState env
    let mut exportSet : NameSet := {}
    for name in exported do
      if exportSet.contains name then
        throwError "duplicate #audit_export registration: {name}"
      exportSet := exportSet.insert name
    let missingRoots := exported.filter (!seenThms.contains ·)
    unless missingRoots.isEmpty do
      throwError "registered exports missing from reached-declarations roots: {missingRoots.qsort Name.lt}"
    let extraRoots := thms.filter (!exportSet.contains ·)
    unless extraRoots.isEmpty do
      throwError "reached-declarations roots not registered by #audit_export: {extraRoots.qsort Name.lt}"
    let mut modSet : NameSet := {}
    let mut rows := #[]
    for m in mods do
      modSet := modSet.insert m.getId
      rows := rows ++ (← statementRows m.getId)
    let (reached, missing) := contractReachable env thms
    unless missing.isEmpty do
      throwError "reached statement constants missing from environment: {missing.qsort Name.lt}"
    for name in reached.qsort Name.lt do
      let some dci := env.find? name
        | throwError "reached statement constant missing from environment: {name}"
      let some idx := env.getModuleIdxFor? name
        | if dci matches .quotInfo _ then continue
          throwError "reached statement constant has no imported module index: {name}"
      let mod := env.header.moduleNames[idx.toNat]!
      let root := mod.getRoot
      if !modSet.contains mod then
        if externalRoots.contains root then continue
        unless projectRoots.contains root do
          throwError "reached statement constant {name} belongs to unclassified library root {root} (module {mod})"
      let user := (privateToUserName? name).getD name
      let range? ← rangeOf name
      if user.isInternalDetail || isDerived env name dci then
        match range? with
        | none => continue
        | some range =>
          if (← rangeOf name.getPrefix) == some range then continue
      let visibility := if isPrivateName name then "private" else "public"
      let row := s!"{mod}\t{← kindOf name dci}\t{user}\t{visibility}"
      unless rows.contains row do rows := rows.push row
    return (rows, thms)
  let text := String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n"
  let expected : System.FilePath := path.getString
  let output := System.FilePath.mk ".lake/build/release-audit" / expected.fileName.get!
  IO.FS.createDirAll output.parent.get!
  IO.FS.writeFile output text
  unless (← IO.FS.readFile expected) == text do
    throwError "statement declarations changed; compare {expected} and {output}"
  modifyEnv (reachedRoots.setState · (some thms))
  logInfo m!"Checked {rows.size} imports and reached declarations for {thms.size} registered exports across {mods.size} statement modules."

end ReleaseAudit

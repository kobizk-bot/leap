import Lean.Elab.BuiltinCommand
import Lean.Elab.Declaration
import Lean.Elab.ElabRules

open Lean Elab Command

private partial def collectInfo (tree : InfoTree) : Array Info :=
  match tree with
  | .context _ t => collectInfo t
  | .node i children => #[i] ++ children.toArray.flatMap collectInfo
  | .hole _ => #[]

-- Inspect the partial trees directly, before any asynchronous proof is joined.
elab "guard_values " "[" ids:ident,* "]" proof:("proof")? cmd:command : command => do
  elabCommand cmd
  let infos := (← getInfoState).trees.toArray.flatMap collectInfo
  let values := infos.filterMap fun i => do
    let .ofCustomInfo i := i | none
    let d ← i.value.get? Term.DeclValueInfo
    return (d, i.stx)
  let locals := infos.filterMap fun i => do
    let .ofTermInfo i := i | none
    guard (i.isBinder && i.stx.isOfKind ``Parser.Command.declId && i.expr.isFVar)
    return (i.lctx.find? i.expr.fvarId!).map (·.userName)
  let cmds := if cmd.raw.isOfKind ``Parser.Command.mutual then cmd.raw[1].getArgs else #[cmd.raw]
  unless values.size == cmds.size && values.size == ids.getElems.size do
    throwError "expected one value per declaration"
  for (d, value) in values, c in cmds, id in ids.getElems do
    let decl := c[1]
    let isExample := decl.isOfKind ``Parser.Command.example
    let isInstance := decl.isOfKind ``Parser.Command.instance
    let n := if isExample then 2 else if isInstance then 5 else 3
    let header := mkNullNode decl.getArgs[*...n]
    unless d.headerRef == header && d.headerRef.getTailPos? true == header.getTailPos? true do
      throwError "unexpected header for {d.declName}"
    unless d.declName == id.getId && d.isProof == proof.isSome do
      throwError "unexpected name or proof flag for {d.declName}"
    let body := if decl.isOfKind ``Parser.Command.«opaque» then decl[n].getOptional? else some decl[n]
    if let some body := body then
      unless value == body && value.getTailPos? true == body.getTailPos? true do
        throwError "unexpected value for {d.declName}"
    else
      unless value.isOfKind ``Parser.Command.declValSimple && value[1].isOfKind ``Parser.Term.defaultOrOfNonempty &&
          value.getPos? == cmd.raw.getPos? && value.getTailPos? == cmd.raw.getTailPos? && (value.getTailPos? true).isNone &&
          value[2].getPos? == cmd.raw.getPos? && value[3].getTailPos? == cmd.raw.getTailPos? do
        throwError "expected a synthetic default"
  let deferred := cmds.size == 1 && cmds[0]![1].isOfKind ``Parser.Command.theorem && Elab.async.get (← getOptions)
  let expected := if deferred then #[] else ids.getElems.map fun id => some id.getId
  unless locals == expected do
    throwError "unexpected declaration locals"

set_option Elab.async true
guard_values [proofTarget] proof theorem proofTarget (h : True) : True := by exact h
guard_values [_example] proof example : True := trivial
guard_values [_example] example : Nat := 5
guard_values [testOpaque] unsafe opaque testOpaque : Nat
guard_values [testInstance] instance testInstance : Inhabited Nat where default := 1
inductive ValueSample where | sample
guard_values [instInhabitedValueSample] instance : Inhabited ValueSample := ⟨.sample⟩
guard_values [dataTarget, implicitType, explicitValue] mutual
  opaque dataTarget : Nat
  def implicitType := dataTarget
  opaque explicitValue : Nat := implicitType
end

set_option Elab.async false
guard_values [proofNow] proof theorem proofNow (h : True) : True := h
guard_values [firstProof, nextProof] proof mutual
  theorem firstProof : True := trivial
  theorem nextProof : True := firstProof
end

section
variable (P : _)
guard_values [_example] proof example (h : True ∧ P) : P := h.2
end

section
variable (Q : Sort _) (h : True ∧ Q)
guard_values [_example] proof example : Q := h.2
end

-- Force the body's info tree too. Its binder may see section variables that
-- were unavailable in the proof itself.
elab "guard_scope " sectionVar:ident cmd:command : command => do
  elabCommand cmd
  let infos := (← getInfoState).substituteLazy.get.trees.toArray.flatMap collectInfo
  let some (.ofTermInfo i) := infos.find? fun i =>
    if let .ofTermInfo t := i then t.isBinder && t.stx.isOfKind ``Parser.Command.declId else false
    | throwError "expected an auxiliary local"
  unless (i.lctx.findFromUserName? sectionVar.getId).isSome do
    throwError "missing section variable {sectionVar}"

section
variable (unused : Nat)
guard_scope unused theorem proofScope : True := trivial
set_option Elab.async true
guard_scope unused theorem asyncProofScope : True := trivial
end

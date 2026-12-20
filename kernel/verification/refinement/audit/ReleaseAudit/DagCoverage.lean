import Layered.Stateful.DagSim
import ReleaseAudit.Coverage

namespace ReleaseAudit
open Aeneas Aeneas.Std Leap.EndStatement Leap.Statement Layered.Stateful Layered.Host

/-- Every `AbiEntry` permitted by `MultiProcess.ConsumerCallsCovered`: the session entries, the sixteen M6-only
entries, and the stateless exempt entry `.snapshotPath`. -/
def modeledEntriesM6 : List AbiEntry :=
  .snapshotPath ::
    (modeledEntries ++
      [.inputNewRoot, .nameNativeModule, .enterRootView,
       .beginModuleArtifact, .commitModuleArtifact, .rollbackModuleArtifact,
       .importModuleArtifact, .snapshotWriteBootstrap,
       .snapshotLoadBootstrapMapped, .snapshotLoadBootstrapMappedRoot,
       .snapshotFreeze, .snapshotThaw,
       .checkerPool, .checkersClone, .bindCheckers, .registerUnexposedDefs])

private theorem callM6_entry_mem (c : MultiProcess.Call) : c.entry ∈ modeledEntriesM6 := by
  cases c with
  | session s =>
    simp only [MultiProcess.Call.entry, modeledEntriesM6, List.mem_cons, List.mem_append]
    right; left
    cases s with
    | inspect _ op => cases op <;> simp only [Call.entry] <;> decide
    | viewOp _ op => cases op <;> simp only [Call.entry] <;> decide
    | _ => simp only [Call.entry]; decide
  | _ =>
    simp only [MultiProcess.Call.entry, modeledEntriesM6, List.mem_cons, List.mem_append]
    right; right
    decide

/-- Decidable check spanning both complete consumer inventories against `MultiProcess.ConsumerCallsCovered`,
using actual `MultiProcess.Call` constructors as witnesses plus the explicit `.snapshotPath` exemption.
Note: `MultiProcess.ConsumerCallsCovered` (`MultiProcessAPI.lean`) is an applicability check beside `Leap.Statement.MultiProcess.kernel_sound`. -/
theorem inventoryModeledM6_iff (b : BuildIdentity) :
    MultiProcess.ConsumerCallsCovered b ↔
      (b.elaborator.inventory ++ b.cli.inventory).all (modeledEntriesM6.contains ·) = true := by
  simp only [MultiProcess.ConsumerCallsCovered, List.all_eq_true, List.mem_append, List.contains_iff_mem]
  constructor
  · intro h e he
    rcases h e he with rfl | ⟨c, rfl⟩
    · exact List.mem_cons_self ..
    · exact callM6_entry_mem c
  · intro h e he
    have hmem := h e he
    simp only [modeledEntriesM6, List.mem_cons, List.mem_append] at hmem
    rcases hmem with rfl | hmem | hmem
    · exact Or.inl rfl
    · right
      have hses : ∃ c : Call, c.entry = e := by
        have hiff := (inventoryModeled_iff
          { kernel := b.kernel
            elaborator := { b.elaborator with inventory := [e] }
            cli := { b.cli with inventory := [] } }).mpr (by
              simp [hmem])
        exact hiff e (Or.inl (List.mem_singleton_self e))
      obtain ⟨c, rfl⟩ := hses
      exact ⟨.session c, rfl⟩
    · right
      cases e <;> simp at hmem
      · exact ⟨.newRoot (.mkUsize ⟨1#usize, by decide⟩), rfl⟩
      · exact ⟨.nameNativeModule 0 0#u32 "", rfl⟩
      · exact ⟨.enterRootView 0 0#u32 "" List.nil List.nil true List.nil, rfl⟩
      · exact ⟨.beginModuleArtifact 0
          { index := 0#u32, «name» := "", toolchain := Vector.replicate 32 0, imports := [], partialAxioms := [], exposeAll := true, exposePrivateOf := [] }, rfl⟩
      · exact ⟨.commitModuleArtifact 0 0
          { index := 0#u32, «name» := "", toolchain := Vector.replicate 32 0, imports := [], partialAxioms := [], exposeAll := true, exposePrivateOf := [] } .source, rfl⟩
      · exact ⟨.rollbackModuleArtifact 0 0, rfl⟩
      · exact ⟨.importModuleArtifact 0
          { index := 0#u32, «name» := "", toolchain := Vector.replicate 32 0, imports := [], partialAxioms := [], exposeAll := true, exposePrivateOf := [] }
          ([]) (Vector.replicate 32 0), rfl⟩
      · exact ⟨.writeBootstrap 0 "" ([]) (Vector.replicate 32 0), rfl⟩
      · exact ⟨.loadBootstrapMapped ([]) ([]) (Vector.replicate 32 0) (.mkUsize ⟨1#usize, by decide⟩), rfl⟩
      · exact ⟨.loadBootstrapMappedRoot ([]) ([]) (Vector.replicate 32 0) (.mkUsize ⟨1#usize, by decide⟩), rfl⟩
      · exact ⟨.freeze 0, rfl⟩
      · exact ⟨.thaw 0 (.mkUsize ⟨1#usize, by decide⟩), rfl⟩
      · exact ⟨.checkerPool "", rfl⟩
      · exact ⟨.cloneCheckers 0, rfl⟩
      · exact ⟨.bindCheckers 0 0, rfl⟩
      · exact ⟨.registerUnexposedDefs 0 0#u32 List.nil, rfl⟩

/-- Negative check: `Input::count` (`.count`) is explicitly rejected by `MultiProcess.ConsumerCallsCovered`. -/
theorem modeledEntriesM6_rejects_count : modeledEntriesM6.contains .count = false := by
  decide

/-- Negative check: any build whose elaborator or CLI inventory contains `.count` fails
`MultiProcess.ConsumerCallsCovered`. -/
theorem not_inventoryModeledM6_of_count (b : BuildIdentity)
    (hc : AbiEntry.count ∈ b.elaborator.inventory ∨ AbiEntry.count ∈ b.cli.inventory) :
    ¬ MultiProcess.ConsumerCallsCovered b := by
  intro h
  have hall := (inventoryModeledM6_iff b).mp h
  rw [List.all_eq_true] at hall
  have hmem : AbiEntry.count ∈ b.elaborator.inventory ++ b.cli.inventory :=
    List.mem_append.mpr hc
  have htrue := hall .count hmem
  rw [modeledEntriesM6_rejects_count] at htrue
  cases htrue

open Lean Elab Command Meta in
/-- Unfold `m6SourceCall` (and `sessionSourceCall` for `.session`) on a symbolic `CallM6`
constructor term whose parameters are bound as free variables (never concrete dummy values),
then collect every constant in the resulting branch living in `Kernel.Funs` or `Kernel.FunsExternal`.
Fails closed unless strictly one such extracted `Kernel.*` entry constant appears, so any
parameter-dependent dispatch between two kernel functions triggers an ambiguity error. -/
private partial def extractKernelDecl (e : Expr) : MetaM Name := do
  let env ← getEnv
  let e' ← Meta.whnfCore e
  let fn := e'.getAppFn
  if let .const n _ := fn then
    let mod := modNameOf env n
    if n == ``Layered.Host.m6SourceCall || n == ``Leap.Statement.sessionSourceCall then
      let unfolded ← unfoldDefinition e'
      return ← extractKernelDecl unfolded
    if let some cinfo := env.find? n then
      if cinfo.isDefinition && mod != `Kernel.Funs && mod != `Kernel.FunsExternal then
        if n.toString.endsWith "match_1" || n.toString.endsWith "match_2" then
          let unfolded ← unfoldDefinition e'
          return ← extractKernelDecl unfolded
  let mut found : Lean.NameSet := {}
  for c in e'.getUsedConstants do
    let mod := modNameOf env c
    if mod == `Kernel.Funs || mod == `Kernel.FunsExternal then
      found := found.insert c
  let list := found.toList
  match list with
  | [single] => return single
  | [] => throwError "no Kernel.Funs/FunsExternal declaration found in elaborated call {e'}"
  | many => throwError "ambiguous Kernel declarations {many} found in elaborated call {e'}"

open Lean Elab Command Meta in
/-- Enumerate every leaf constructor of `indName` with fresh free variables for every non-alphabet
parameter, recursively expanding only the call-alphabet inductives (`Call`, `InspectOp`, `ViewCallOp`).
No concrete dummy argument values are ever supplied. -/
private partial def withSymbolicCtors {α : Type} (indName : Name) (k : Expr → MetaM α) : MetaM (List α) := do
  let env ← getEnv
  let some (.inductInfo info) := env.find? indName
    | throwError "inductive {indName} not found"
  let mut out : List α := []
  for ctor in info.ctors do
    let ctorTy ← inferType (mkConst ctor)
    let res ← forallTelescope ctorTy fun fvars _ => do
      let rec expand (idx : Nat) (args : Array Expr) : MetaM (List α) := do
        if h : idx < fvars.size then
          let fv := fvars[idx]
          let fvTy ← inferType fv
          match fvTy.getAppFn.constName? with
          | some sub =>
            if sub == ``Leap.Statement.Call ||
               sub == ``Leap.Statement.InspectOp ||
               sub == ``Leap.Statement.ViewCallOp then
              let nested ← withSymbolicCtors sub fun subExpr =>
                expand (idx + 1) (args.push subExpr)
              return nested.flatten
            else
              expand (idx + 1) (args.push fv)
          | none =>
            expand (idx + 1) (args.push fv)
        else
          return [← k (mkAppN (mkConst ctor) args)]
      expand 0 #[]
    out := out ++ res
  return out

open Lean Elab Command Meta in
/-- Emit and verify the elaborated `(AbiEntry, KernelDecl, status)` table for all `AbiEntry`
constructors directly from Lean using free-variable symbolic constructors of `CallM6`/`Call`/
`InspectOp`/`ViewCallOp` (never dummy values), plus `snapshot.path` and
`Kernel.parse.Input.impl.count`. -/
elab "#audit_abi_mapping " path:str : command => do
  let rows ← liftTermElabM do
    let env ← getEnv
    let some (.inductInfo abiInfo) := env.find? ``Leap.Statement.AbiEntry
      | throwError "AbiEntry inductive not found"
    let callRows ← withSymbolicCtors ``Leap.Statement.MultiProcess.Call fun cExpr => do
      let entryVal ← whnf (mkApp (mkConst ``Leap.Statement.MultiProcess.Call.entry) cExpr)
      let .const abiCtor _ := entryVal.getAppFn
        | throwError "expected AbiEntry constructor, got {entryVal}"
      let argsTy := mkApp (mkConst ``Layered.Host.SimpleArgsM6) cExpr
      let kDecl ← withLocalDeclD `args argsTy fun argsFVar => do
        let callApp := mkApp2 (mkConst ``Layered.Host.m6SourceCall) cExpr argsFVar
        extractKernelDecl callApp
      return (abiCtor, kDecl)
    let mut rows : Array String := #[]
    let mut seenAbi : Lean.NameSet := {}
    for (abiCtor, kDecl) in callRows do
      if seenAbi.contains abiCtor then
        throwError "duplicate AbiEntry constructor {abiCtor} in symbolic CallM6 expansion"
      let abiShort := abiCtor.eraseMacroScopes.getString!
      let kShort := (kDecl.replacePrefix `Kernel .anonymous).toString
      seenAbi := seenAbi.insert abiCtor
      rows := rows.push s!"{abiShort}\t{kShort}\tmodeled"
    -- Verify the two non-CallM6 AbiEntry constants exist in the extracted Kernel environment.
    for (abiCtor, kDecl, status) in
        #[(``Leap.Statement.AbiEntry.snapshotPath, ``snapshot.path, "exempt"),
          (``Leap.Statement.AbiEntry.count, ``Kernel.parse.Input.impl.count, "rejected")] do
      unless env.contains kDecl do
        throwError "extracted constant {kDecl} not found in environment"
      let abiShort := abiCtor.eraseMacroScopes.getString!
      let kShort := (kDecl.replacePrefix `Kernel .anonymous).toString
      seenAbi := seenAbi.insert abiCtor
      rows := rows.push s!"{abiShort}\t{kShort}\t{status}"
    -- Verify complete 1-to-1 coverage of every constructor of `AbiEntry`.
    for ctor in abiInfo.ctors do
      unless seenAbi.contains ctor do
        throwError "AbiEntry constructor {ctor} missing from emitted mapping"
    if rows.size != abiInfo.ctors.length then
      throwError "expected {abiInfo.ctors.length} mapping rows, got {rows.size}"
    return rows
  let text := "abi_entry\tkernel_decl\tstatus\n" ++
    String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n"
  let expected : System.FilePath := path.getString
  let output := System.FilePath.mk ".lake/build/release-audit" / expected.fileName.get!
  IO.FS.createDirAll output.parent.get!
  IO.FS.writeFile output text
  unless (← IO.FS.readFile expected) == text do
    throwError "ABI mapping changed; compare {expected} and {output}"
  logInfo m!"Checked elaborated ABI mapping for {rows.size} AbiEntry constructors."

-- Negative controls: verify at compile time that both (1) top-level parameter-dependent dispatch
-- (`if flag then Kernel.g else Kernel.h`) and (2) a Kernel head taking another Kernel call in an
-- argument (`Kernel.f (if flag then Kernel.g else Kernel.h)`) trigger the ambiguity error.
open Lean Elab Command Meta in
run_cmd liftTermElabM do
  withLocalDeclD `flag (mkConst ``Bool) fun flagFVar =>
    withLocalDeclD `inp (mkConst ``Kernel.parse.Input) fun inpFVar => do
      let call1 := mkApp (mkConst ``Kernel.parse.Input.name_count) inpFVar
      let call2 := mkApp (mkConst ``Kernel.parse.Input.impl.count) inpFVar
      let branch ← mkAppM ``ite #[← mkAppM ``Eq #[flagFVar, mkConst ``Bool.true], call1, call2]
      let nestedHead := mkApp2 (mkConst ``Kernel.parse.Input.name_key) inpFVar branch
      for (label, expr) in [("top-level ite", branch), ("kernel head with nested kernel arg", nestedHead)] do
        let failed ← try
          let _ ← extractKernelDecl expr
          pure false
        catch e =>
          let msg ← e.toMessageData.toString
          if (msg.splitOn "ambiguous Kernel declarations").length > 1 then pure true
          else throwError "unexpected error in {label} ambiguity negative control: {msg}"
        unless failed do
          throwError "ambiguous Kernel dispatch ({label}) was NOT rejected!"

#audit_abi_mapping "audit/contracts/abi-m6-mapping.tsv"

open Lean Elab Command in
run_cmd do
  liftCoreM (checkTheoremAxioms `ReleaseAudit.inventoryModeledM6_iff)
  liftCoreM (checkTheoremAxioms `ReleaseAudit.modeledEntriesM6_rejects_count)
  liftCoreM (checkTheoremAxioms `ReleaseAudit.not_inventoryModeledM6_of_count)

end ReleaseAudit

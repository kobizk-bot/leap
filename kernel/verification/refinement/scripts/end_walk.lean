import KernelModel
import Kernel
import SessionTheory
import Model
import ModuleTheory
import LeapRefinement
import TransferProofs
import Layered
import ReleaseAudit
import Metalean

/-!
The end theorems' dependency walk: every declaration the single-session roots (`Layered.Stateful.kernel_sound_assembled`, `Leap.Statement.kernel_consistent`) and the multi-process roots (`Leap.Statement.MultiProcess.kernel_sound`, `Leap.Statement.MultiProcess.kernel_consistent`) reach through
types, values (theorem proofs included), inductive constructors and recursor rules, the axioms among them, and the
sorried frontier: reached declarations whose own type, value or recursor rules contain `sorryAx`. Also counts the
sorried declarations across all project libraries (`defaultTargets` and `Metalean`) that no root reaches.

Output (TSV on stdout): `ASSEMBLED_VISITED n SORRIES k`, `DAG_VISITED n SORRIES k`, then `AXIOM which module name`,
`SORRY which module name` (`which` is `assembled`, `dag` or `both`), `FRONTIER module count` per module of the reached
sorried declarations, and `UNREACHED_SORRIES n`.

Run: `lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean > walk.tsv`.
-/

open Lean

def assembledRoots : Array Name := #[`Layered.Stateful.kernel_sound_assembled, `Leap.Statement.kernel_consistent]

def dagRoots : Array Name := #[`Leap.Statement.MultiProcess.kernel_sound, `Leap.Statement.MultiProcess.kernel_consistent]

def projectRoots : List Name :=
  [`KernelModel, `Kernel, `SessionTheory, `Model, `ModuleTheory,
   `LeapRefinement, `TransferProofs, `Layered, `Metalean, `ReleaseAudit]

def ownConstants (ci : ConstantInfo) : Array Name :=
  let v := (ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]
  let extra := match ci with
    | .inductInfo iv => (iv.all ++ iv.ctors).toArray
    | .recInfo rv => rv.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) #[]
    | _ => #[]
  ci.type.getUsedConstants ++ v ++ extra

def directSorry (ci : ConstantInfo) : Bool :=
  (ownConstants ci).contains ``sorryAx

def walk (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ownConstants ci do
        if !seen.contains m then todo := todo.push m
  return seen

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.allImportedModuleNames[idx.toNat]!
  | none => `_

#eval! show CoreM Unit from do
  let env ← getEnv
  let a := walk env assembledRoots
  let d := walk env dagRoots
  let sorried (s : NameSet) := s.toList.filter fun n => (env.find? n).any directSorry
  let sa := sorried a
  let sd := sorried d
  IO.println s!"ASSEMBLED_VISITED\t{a.size}\tSORRIES\t{sa.length}"
  IO.println s!"DAG_VISITED\t{d.size}\tSORRIES\t{sd.length}"
  let both := a.toList ++ d.toList.filter (!a.contains ·)
  let which (n : Name) := if a.contains n && d.contains n then "both" else if a.contains n then "assembled" else "dag"
  for n in both do
    if let some (.axiomInfo _) := env.find? n then
      IO.println s!"AXIOM\t{which n}\t{moduleOf env n}\t{n}"
  let frontier := both.filter fun n => (env.find? n).any directSorry
  for n in frontier do
    IO.println s!"SORRY\t{which n}\t{moduleOf env n}\t{n}"
  let mut perModule : Std.HashMap Name Nat := {}
  for n in frontier do
    perModule := perModule.insert (moduleOf env n) (perModule.getD (moduleOf env n) 0 + 1)
  for (m, c) in perModule.toList do
    IO.println s!"FRONTIER\t{m}\t{c}"
  let mut notReached := 0
  for (n, ci) in env.constants.toList do
    if projectRoots.contains (moduleOf env n).getRoot && directSorry ci && !a.contains n && !d.contains n then
      notReached := notReached + 1
  IO.println s!"UNREACHED_SORRIES\t{notReached}"

import Lean
import LeapRefinement.Host.DerivePagesRel

open Lean Elab Command
open Leap.Host.DerivePagesRel

private def coreRoots : Array Name := #[
  `Leap.Host.Twin.Body.Kernel.parse.recheck_run,
  `Leap.Host.Twin.Body.PureSource.workerRunCursor,
  `Leap.Host.Twin.Body.PureSource.workerRunShared,
  `Leap.Host.Twin.Body.Kernel.parse.Work.run
]

private def relRoots : Array Name := #[
  `Leap.Host.Twin.Body.Kernel.parse.Input.new,
  `Leap.Host.Twin.Body.Kernel.parse.Input.str_name,
  `Leap.Host.Twin.Body.Kernel.parse.Input.num_name,
  `Leap.Host.Twin.Body.Kernel.parse.Input.level,
  `Leap.Host.Twin.Body.Kernel.parse.Input.node,
  `Leap.Host.Twin.Body.Kernel.declaration.Input.declare,
  `Leap.Host.Twin.Body.Kernel.parse.Input.flush,
  `Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint,
  `Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint,
  `Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback,
  `Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under,
  `Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under,
  `Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under,
  `Leap.Host.Twin.Body.Kernel.parse.Input.get_decl,
  `Leap.Host.Twin.Body.Kernel.parse.Input.name_key,
  `Leap.Host.Twin.Body.Kernel.parse.Input.name_text,
  `Leap.Host.Twin.Body.Kernel.parse.Input.get_level,
  `Leap.Host.Twin.Body.Kernel.parse.Input.get_node,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.declared,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name,
  `Leap.Host.Twin.Body.Kernel.parse.Input.release_checking_memory,
  `Leap.Host.Twin.Body.Kernel.parse.Input.new_root,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.register_unexposed_defs,
  `Leap.Host.Twin.Body.Kernel.parse.views.Input.enter_root_view,
  `Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact,
  `Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact,
  `Leap.Host.Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact,
  `Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact,
  `Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap,
  `Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped,
  `Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root,
  `Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze,
  `Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw',
  `Leap.Host.Twin.Body.Kernel.parse.checkers.pool
]

private def taskCommand : RelTask → String
  | .body c => s!"derive_pages_rel_body {c}"
  | .memberFam c => s!"derive_pages_rel_member_setup {c}"
  | .memberArm c k _ => s!"derive_pages_rel_member_arm {c} {k}"
  | .members c => s!"derive_pages_rel_members {c}"

private def taskDeclNames : RelTask → Array Name
  | .body c => #[bodyRelName c]
  | .memberFam c => #[memberInOKName c, memberOutOKName c]
  | .memberArm c k _ => #[memberArmRelName c k]
  | .members c => #[membersRelName c]

private def genModule (path : String) (roots : Array Name) (derived : NameSet) : MetaM NameSet := do
  let env ← getEnv
  let old ← IO.FS.readFile path
  let lines := old.splitOn "\n"
  let beginLine := "-- BEGIN GENERATED PAGES REL COMMANDS"
  let endLine := "-- END GENERATED PAGES REL COMMANDS"
  let some beginIdx := lines.findIdx? (· == beginLine)
    | throwError "gen_pages_rel: {path}: missing begin marker line"
  let some endIdx := lines.findIdx? (· == endLine)
    | throwError "gen_pages_rel: {path}: missing end marker line"
  unless beginIdx < endIdx do
    throwError "gen_pages_rel: {path}: begin/end marker order"
  let mut derived := derived
  let mut body : Array String := #[]
  for root in roots do
    if derived.contains (bodyRelName root) then
      continue
    let (tasks, _) ← collectPendingTasksWith env derived root
    if tasks.isEmpty then
      throwError "gen_pages_rel: no pending tasks for root {root}"
    let some last := tasks.back?
      | throwError "gen_pages_rel: no root task for {root}"
    match last with
    | .body c =>
      unless c == root do
        throwError "gen_pages_rel: expected root task {bodyRelName root} last, found {last.declName}"
    | _ =>
      throwError "gen_pages_rel: expected root task {bodyRelName root} last, found {last.declName}"
    let deps := tasks.pop
    for t in deps do
      body := body.push (taskCommand t)
      for n in taskDeclNames t do
        derived := derived.insert n
    body := body.push s!"derive_pages_rel {root}"
    derived := derived.insert (bodyRelName root)
    body := body.push ""
  if body.back? == some "" then
    body := body.pop
  for root in roots do
    unless derived.contains (bodyRelName root) || env.contains (bodyRelName root) do
      throwError "gen_pages_rel: root {bodyRelName root} was not emitted"
  let mut checkLine := "check_pages_rel_roots"
  for root in roots do
    checkLine := checkLine ++ " " ++ root.toString
  body := body.push checkLine
  let pre := lines.take (beginIdx + 1)
  let post := lines.drop endIdx
  let outLines := pre ++ body.toList ++ [""] ++ post
  let out := "\n".intercalate outLines
  IO.FS.writeFile path out
  return derived

elab "gen_pages_rel" : command => liftTermElabM do
  let derived ← genModule "src/LeapRefinement/Host/TwinPagesRelCore.lean" coreRoots {}
  let _ ← genModule "src/LeapRefinement/Host/TwinPagesRel.lean" relRoots derived
  IO.println "generated TwinPagesRelCore.lean and TwinPagesRel.lean"

gen_pages_rel

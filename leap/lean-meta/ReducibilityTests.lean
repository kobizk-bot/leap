import LeapMeta
open Lean

namespace LeapReducibilityDecoder

def target : Nat := 37

unsafe def check : CoreM Unit := do
  let env ← getEnv
  let imported := `Nat.add
  let source := `LeapReducibilityDecoder.target
  let recordOf (n : Name) (status : String) (scope : Json) :=
    Leap.record [("reducibility", Leap.nameToJson n), ("status", Json.str status), ("scope", scope)]
  unless (env.getModuleIdxFor? source).isNone do throwError "test declaration has an image module"
  for (text, status) in [("reducible", ReducibilityStatus.reducible), ("semireducible", .semireducible),
      ("irreducible", .irreducible), ("implicitReducible", .implicitReducible), ("instanceReducible", .instanceReducible)] do
    let es ← Leap.recordEntriesUnsafe env reducibilityCoreExt.name true #[recordOf source text Json.null]
    let entries : Array (Name × ReducibilityStatus) := unsafeCast es
    unless entries.size == 1 do throwError "source reducibility status was not decoded"
    let env := entries.foldl (fun env e => reducibilityCoreExt.addEntry (asyncDecl := e.1) env e) env
    unless getReducibilityStatusCore env source == status do throwError "source reducibility status was not applied"
    withEnv env do
      unless (← isReducible source) == (status == .reducible) do throwError "source isReducible mismatch"
  let es ← Leap.recordEntriesUnsafe env reducibilityExtraExt.ext.name true #[recordOf imported "irreducible" Json.null]
  let entries : Array (ScopedEnvExtension.Entry (Name × ReducibilityStatus)) := unsafeCast es
  unless entries.size == 1 do throwError "imported reducibility override was not decoded"
  let env := entries.foldl (fun env e => reducibilityExtraExt.ext.addEntry env e) env
  unless getReducibilityStatusCore env imported == .irreducible do throwError "imported reducibility override was not applied"
  let es ← Leap.recordEntriesUnsafe env reducibilityCoreExt.name true #[recordOf imported "reducible" Json.null]
  unless es.isEmpty do throwError "an imported declaration was decoded into source core state"
  let ns := `LeapReducibilityScoped
  let es ← Leap.recordEntriesUnsafe env reducibilityExtraExt.ext.name true
    #[recordOf source "irreducible" (Leap.nameToJson ns)]
  let entries : Array (ScopedEnvExtension.Entry (Name × ReducibilityStatus)) := unsafeCast es
  unless entries.size == 1 do throwError "scoped reducibility override was not decoded"
  let env := entries.foldl (fun env e => reducibilityExtraExt.ext.addEntry env e) env
  unless getReducibilityStatusCore env source == .semireducible do throwError "inactive scoped override was applied"
  let env := reducibilityExtraExt.activateScoped env ns
  unless getReducibilityStatusCore env source == .irreducible do throwError "active scoped override was not applied"
  let bad ← (Leap.recordEntriesUnsafe env reducibilityExtraExt.ext.name true #[recordOf imported "invalid" Json.null]).toBaseIO
  unless bad matches .error _ do throwError "invalid reducibility accepted"

#eval check
end LeapReducibilityDecoder

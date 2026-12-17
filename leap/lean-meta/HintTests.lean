import LeapMeta

open Lean Meta Elab Meta.Tactic.TryThis

run_meta do
  let source := "🙂{ }"
  let whole := Syntax.ofRange ⟨⟨4⟩, ⟨7⟩⟩
  let replacement : TSyntax `tactic ← `(tactic| simp)
  let insert := Leap.nativeHintSuggestion (.string " x := 0") (some (5, 5)) none (some "Add missing fields") none false none
  let tactic := Leap.nativeHintSuggestion (.tsyntax replacement) none none none none true none
  withTheReader Core.Context (fun ctx => { ctx with fileMap := FileMap.ofString source, ref := whole }) do
    modifyInfoState fun s => { s with enabled := true, trees := {} }
    let base : MetaM Unit := throw <| .error whole (.tagged `testBase "missing fields")
    let msg ← tryCatchRuntimeEx (Leap.throwWithHint base whole "Add missing fields:" #[insert, tactic] *> pure MessageData.nil)
      fun ex => do
        let .error ref msg := ex | throw ex
        unless ref.getRange? == whole.getRange? do throwError "lost diagnostic range"
        return msg
    unless msg.hasTag (· == `testBase) && msg.hasTag (· == `hint) do throwError "lost diagnostic tags"
    let printed ← (← addMessageContext msg).toString
    unless printed.contains "Hint: Add missing fields:" && printed.contains "[apply] simp" do
      throwError "unexpected message: {printed}"
    let trees := (← getInfoState).trees.toArray
    unless trees.size == 2 do throwError "expected two code actions, got {trees.size}"
    for tree in trees, (title, text, start, stop) in
        [("Add missing fields", " x := 0", 3, 3), ("Try this: simp", "simp", 2, 5)] do
      let .node (.ofCustomInfo ci) _ := tree | throwError "expected a custom info leaf"
      let some action := ci.value.get? TryThisInfo | throwError "missing TryThisInfo"
      unless ci.stx.getRange? == whole.getRange? && action.codeActionTitle == title &&
          action.edit.newText == text && action.edit.range.start == ⟨0, start⟩ &&
          action.edit.range.end == ⟨0, stop⟩ do
        throwError "unexpected action '{action.codeActionTitle}': {toJson action.edit}"

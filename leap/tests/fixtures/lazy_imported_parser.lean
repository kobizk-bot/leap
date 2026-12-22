import Lean
open Lean Parser

#eval show CoreM Unit from do
  let env ← getEnv
  let st := parserExtension.getState env
  let stxTerm ← match runParserCategory env `term "if h : True then 1 else 2" "<test>" with
    | .ok stx =>
      if stx.isMissing then throwError "parsed missing dite term"
      pure stx
    | .error e => throwError s!"term parse failed: {e}"
  let stxTac ← match runParserCategory env `tactic "constructor" "<test>" with
    | .ok stx =>
      if stx.isMissing then throwError "parsed missing tactic"
      pure stx
    | .error e => throwError s!"tactic parse failed: {e}"
  let stxCmd ← match runParserCategory env `command "def foo (n : Nat) : Nat := n + 1" "<test>" with
    | .ok stx =>
      if stx.isMissing then throwError "parsed missing cmd"
      pure stx
    | .error e => throwError s!"cmd parse failed: {e}"
  let some termCat := st.categories.find? `term | throwError "missing term category"
  let mut checked := 0
  let mut tokensSum := 0
  for (_, ps) in termCat.tables.leadingTable do
    for (p, _) in ps do
      let tks := p.info.collectTokens []
      let ks := p.info.collectKinds {}
      if ks.isEmpty || !ks.isEmpty then
        checked := checked + 1
        tokensSum := tokensSum + tks.length
      if checked >= 20 then break
    if checked >= 20 then break
  if checked < 20 then throwError s!"only checked {checked} parsers"
  IO.println s!"{stxTerm.getKind} {stxTac.getKind} {stxCmd.getKind} checked={checked} tokens={tokensSum}"

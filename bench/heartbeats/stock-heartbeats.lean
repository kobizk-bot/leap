import Lean
open Lean Elab Frontend

/-!
`lake env lean --run stock-heartbeats.lean FILE MODULE [OPTION=VALUE...]`: stock's side of the per-command heartbeat
comparison (lab/ideas/heartbeats.md). It elaborates FILE as MODULE command by command, synchronously (`Elab.async false`, so
a theorem's proof and the linters run inside the command), with the options given (the package's `leanOptions`). For
each command it prints a JSON line: `k`, its index in the module; `line`, the line of its first token; `kind`;
`heartbeats`, the `IO.getNumHeartbeats` delta across `elabCommandTopLevel` (the parse not included); and `end`, how it
ended (`ok`, `tc-timeout` for a typeclass search's timeout reported as a failure to synthesize, `timeout` for another
heartbeat budget's, `error`). Leap's `LEAP_PROFILE_BUILD` command profile lines are the other side, keyed by module,
line and the same index.
-/

/-- How a command ended, from the texts of the errors it logged. -/
def commandEnd (errors : List String) : String :=
  if errors.any (·.contains "(deterministic) timeout at `typeclass`") then "tc-timeout"
  else if errors.any fun e => e.contains "(deterministic) timeout at" && e.contains "maximum number of heartbeats" then
    "timeout"
  else if errors.isEmpty then "ok"
  else "error"

partial def commands (fileMap : FileMap) (k : Nat) : FrontendM Unit := do
  -- `processCommand`, with the heartbeats of `elabCommandTopLevel` alone.
  updateCmdPos
  let cmdState ← getCommandState
  let scope := cmdState.scopes.head!
  let pmctx := { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace,
                 openDecls := scope.openDecls }
  let (cmd, ps, messages) := Parser.parseCommand (← getInputContext) pmctx (← getParserState) cmdState.messages
  modify fun s => { s with commands := s.commands.push cmd }
  setParserState ps
  setMessages messages
  let h0 ← IO.getNumHeartbeats
  elabCommandAtFrontend cmd
  let h1 ← IO.getNumHeartbeats
  unless Parser.isTerminalCommand cmd do
    -- `elabCommandTopLevel` starts each command with an empty message log.
    let errors ← (← getCommandState).messages.toList.filter (·.severity == .error) |>.mapM (·.toString)
    let line := (cmd.getPos?.map fun p => (fileMap.toPosition p).line).getD 0
    IO.println s!"\{\"k\":{k},\"line\":{line},\"kind\":\"{cmd.getKind}\",\"heartbeats\":{h1 - h0},\"end\":\"{commandEnd errors}\"}"
    commands fileMap (k + 1)

unsafe def main (args : List String) : IO Unit := do
  let file :: modName :: opts := args | throw <| IO.userError "usage: stock-heartbeats FILE MODULE [OPTION=VALUE...]"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut o : Options := Options.empty |>.setBool `Elab.async false
  for kv in opts do
    let [k, v] := kv.splitOn "=" | throw <| IO.userError s!"option {kv}: OPTION=VALUE expected"
    o := match v, v.toNat? with
      | "true", _ => o.setBool k.toName true
      | "false", _ => o.setBool k.toName false
      | _, some n => o.set k.toName n
      | _, none => o.set k.toName v
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header o messages inputCtx
  let env := env.setMainModule modName.toName
  let s : State := { commandState := Command.mkState env messages o, parserState, cmdPos := parserState.pos }
  discard <| (commands inputCtx.fileMap 0 { inputCtx }).run s

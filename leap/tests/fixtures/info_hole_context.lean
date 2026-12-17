import Lean

open Lean Elab Tactic

initialize savedContext : IO.Ref MetavarContext ← IO.mkRef {}

elab "rememberContext " t:tacticSeq : tactic => do
  evalTactic t
  savedContext.set (← getMCtx)

elab "resumeContext" : tactic => do
  setMCtx (← savedContext.get)
  evalTactic (← `(tactic| skip))

import Lean

open Lean Elab Command

-- Deliberately bypass elaboration's term checks to exercise the kernel boundary.
elab "injectInvalid" : command => do
  liftCoreM <| addDecl <| .thmDecl {
    name := `invalidProof
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }

injectInvalid

-- This can only be accepted if the invalid declaration entered the environment.
theorem consequence : False := invalidProof

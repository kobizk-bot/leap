import Lean.Elab.Command
import Lean.AddDecl

open Lean Meta Elab Command

-- The kernel retained the replacement axiom while elaboration kept a preliminary theorem.
-- A sibling environment uses the same name for a valid theorem.
run_meta do
  let before ← getEnv
  withOptions (Elab.async.set · false) do
    try
      addDecl (.thmDecl { name := `checkedFallback, levelParams := [], type := mkConst `NoSuchProposition, value := mkConst ``True.intro })
    catch _ => pure ()
  let first ← getEnv
  let c := mkConst `checkedFallback
  let checkFallback (env : Environment) (recovered : Bool) : MetaM Unit := do
    let .ok ty := Kernel.check env {} c | throwError "bare check failed"
    let some ci := env.toKernelEnv.find? `checkedFallback | throwError "missing checked axiom"
    unless ty == ci.type && ty.isAppOf ``sorryAx == recovered do throwError "wrong checked type {ty}"
    let .ok fty := Kernel.check env {} (mkLambda `u .default (mkConst ``True) c) | throwError "lambda check failed"
    unless fty.bindingBody! == ty do throwError "wrong lambda type {fty}"
  checkFallback first true
  setEnv before
  withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name := `checkedFallback, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
  let second ← getEnv
  checkFallback first true
  checkFallback second false
  setEnv first
  checkFallback first true
  checkFallback second false

-- Explicit environment arguments also select the bodies used by reduction and conversion.
run_meta do
  let before ← getEnv
  let define (ty val : Name) : MetaM Unit := withOptions (Elab.async.set · false) do
    addDecl (.defnDecl {name := `queryChoice, levelParams := [], type := mkConst ty, value := mkConst val, hints := .abbrev, safety := .safe})
  define ``Nat ``Nat.zero
  let first ← getEnv
  setEnv before
  define ``Bool ``Bool.true
  let second ← getEnv
  let c := mkConst `queryChoice
  for (env, type, val) in [(first, ``Nat, ``Nat.zero), (second, ``Bool, ``Bool.true), (first, ``Nat, ``Nat.zero)] do
    let .ok ty := Kernel.check env {} c | throwError "check failed"
    let .ok v := Kernel.whnf env {} c | throwError "whnf failed"
    let .ok eq := Kernel.isDefEq env {} c (mkConst val) | throwError "defeq failed"
    unless ty == mkConst type && v == mkConst val && eq do throwError "wrong branch: {ty}, {v}, {eq}"

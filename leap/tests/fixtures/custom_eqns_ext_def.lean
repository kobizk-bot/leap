module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Eqns
public import Lean.EnvExtension

public meta section

open Lean Meta Elab Command

/-- A user extension reusing the bare name `eqnsAttribute` with an unrelated entry type (`String`).
The toolchain must treat it generically without assuming any external library's layout. -/
initialize eqnsAttribute : SimplePersistentEnvExtension String (Array String) ←
  registerSimplePersistentEnvExtension {
    name := `eqnsAttribute
    addEntryFn := fun s v => s.push v
    addImportedFn := fun ess => ess.foldl (· ++ ·) #[]
  }

/-- A user-defined equation-override extension registered via `Meta.registerGetEqnsFn`. -/
initialize customEqnsExt : SimplePersistentEnvExtension (Name × Array Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, eqs) => m.insert n eqs
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl (fun m (n, eqs) => m.insert n eqs) m) {}
  }

initialize
  Meta.registerGetEqnsFn fun declName => do
    return customEqnsExt.getState (← getEnv) |>.find? declName

elab "add_eqns_tag " s:str : command => do
  modifyEnv fun env => eqnsAttribute.addEntry env s.getString

elab "register_custom_eqn " d:ident eq:ident : command => do
  let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let eqName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo eq
  modifyEnv fun env => customEqnsExt.addEntry env (declName, #[eqName])

elab "check_eqns_tags" : command => do
  let tags := eqnsAttribute.getState (← getEnv)
  unless tags.contains "user-string-entry" && tags.contains "downstream-string-entry" do
    throwError "missing custom eqnsAttribute tags: {tags}"

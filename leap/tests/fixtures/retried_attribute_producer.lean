module
public import Lean.Elab.Command
public section

/-! An attribute whose handler adds a declaration the kernel refuses under `Elab.async := false`, which must throw at
once, and then a corrected declaration of the same name, as `to_dual` retries a translation with casts. -/

opaque retriedAttrProp : Prop
axiom retriedAttrHolds : retriedAttrProp
axiom retriedAttrOther : True

end

public meta section

open Lean Elab

def addRetriedSync (name : Name) : CoreM Unit := withOptions (Elab.async.set · false) do
  let env ← getEnv
  let refused ← try
      addDecl (.thmDecl { name, levelParams := [], type := mkConst ``retriedAttrProp, value := mkConst ``retriedAttrOther })
      pure false
    catch _ => pure true
  unless refused do throwError "the kernel did not refuse {name} at its addDecl"
  setEnv env
  addDecl (.thmDecl { name, levelParams := [], type := mkConst ``retriedAttrProp, value := mkConst ``retriedAttrHolds })

syntax (name := retried_sync) "retried_sync" : attr

initialize registerBuiltinAttribute {
  name := `retried_sync
  descr := "adds a declaration beside the tagged one, retried after the kernel refuses it"
  add := fun decl _ _ => addRetriedSync (decl.str "retried")
}

module

public meta import Lean.Elab.Command
public section

/-! `show T from e` is `have this : T := e; this` elaborated against the expected type: a coercion to it applies to the
body, inside the `have`. -/

structure ShowWrap (α : Type) where
  val : α

instance {α : Type} : Coe α (ShowWrap α) := ⟨ShowWrap.mk⟩

def showCoerced : ShowWrap Nat := show Nat from 0

open Lean in
run_meta do
  let some (.defnInfo d) := (← getEnv).find? ``showCoerced | throwError "no definition"
  unless d.value.isLet do throwError m!"the value {d.value} is not a `have`"

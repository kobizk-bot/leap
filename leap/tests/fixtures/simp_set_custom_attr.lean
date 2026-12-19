module

public meta import Lean.Meta.Tactic.Simp.Attr

public meta section

open Lean Meta

syntax (name := Parser.Attr.expand_rule) "expand_rule" (" ←")?
  (" (" &"cost" " := " num ")")? (ppSpace &"unfold")? : attr

initialize expandRules : SimpExtension ← mkSimpExt

initialize
  registerBuiltinAttribute {
    name := `expand_rule
    descr := "rules for expansion"
    applicationTime := .afterCompilation
    add := fun decl stx kind => discard <| (do
      let inv := !stx[1].isNone
      let priority := if stx[2].isNone then 1000 else stx[2][3].toNat
      if stx[3].isNone then
        addSimpTheorem expandRules decl true inv kind priority
      else
        discard <| addDeclToUnfold expandRules decl true inv priority kind
    ).run {} {}
  }
  simpExtensionMapRef.modify fun m => m.insert `expand_rule expandRules

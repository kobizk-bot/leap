/-! A term macro's expansion is elaborated under a term node of the macro (`withTermInfoContext' decl stx <|
withMacroExpansion stx stxNew`), and an elaborator that does not take the syntax leaves no node. -/

/--
info: 1 + 2 : Nat
---
info: • [Command] @ ⟨21, 0⟩-⟨21, 12⟩ @ Lean.Elab.Command.elabCheck
  • [Term] 1 + 2 : Nat @ ⟨21, 7⟩-⟨21, 12⟩ @ «_aux_Init_Notation___macroRules_term_+__2»
    • [MacroExpansion]
      1 + 2
      ===>
      binop% HAdd.hAdd✝ 1 2
      • [Term] 1 + 2 : Nat @ ⟨21, 7⟩†-⟨21, 12⟩† @ Lean.Elab.Term.Op.elabBinOp
        • [Term] 1 + 2 : Nat @ ⟨21, 7⟩†-⟨21, 12⟩†
          • [Completion-Id] HAdd.hAdd✝ : none @ ⟨21, 7⟩†-⟨21, 12⟩†
          • [Term] 1 : Nat @ ⟨21, 7⟩-⟨21, 8⟩ @ Lean.Elab.Term.elabNumLit
          • [Term] 2 : Nat @ ⟨21, 11⟩-⟨21, 12⟩ @ Lean.Elab.Term.elabNumLit
-/
#guard_msgs in
#info_trees in
#check 1 + 2

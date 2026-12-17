module

@[expose] public section

/-! `eval_prio low` in a public signature: `eval_prio` is a macro whose code expands `low` through `expandMacro?`, and
`liftMacroM` records both macros, publicly here. -/

def nestedMacroPrio (priority : Nat := eval_prio low) : Nat := priority

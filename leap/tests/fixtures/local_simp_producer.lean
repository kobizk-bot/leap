module
public meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Elab.Command
public section

opaque localSimpFn : Nat → Nat
axiom localSimpRule (n : Nat) : localSimpFn n = n
attribute [local simp] localSimpRule

example (n : Nat) : localSimpFn n = n := by simp

run_meta do
  unless (← Lean.Meta.getSimpTheorems).isLemma (.decl ``localSimpRule) do
    throwError "local simp rule missing from its declaring scope"

opaque localSimpProp : Nat → Prop
axiom localSimpPropRule (n : Nat) : localSimpProp n

section
attribute [local simp] localSimpPropRule

example (n : Nat) : localSimpProp n := by simp
run_meta do
  unless (← Lean.Meta.getSimpTheorems).isLemma (.decl ``localSimpPropRule) do
    throwError "local proposition missing from its declaring section"
end

run_meta do
  if (← Lean.Meta.getSimpTheorems).isLemma (.decl ``localSimpPropRule) then
    throwError "local proposition escaped its section"

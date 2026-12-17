import Mathlib.Tactic.SuppressCompilation

/-! `suppress_compilation` gives the module a local command elaborator of declarations, a dependency's, which makes
each `def` it elaborates `noncomputable`. It gets a declaration named `A.b` as Lean's `expandNamespacedDeclaration`
gives it, `b` inside `namespace A`, where `A`'s names resolve unqualified; the local attributes Lean's
`elabDeclaration` gives stay in force, past the namespace's end too. -/

suppress_compilation

namespace SuppressedDecls
def base : Nat := 1
end SuppressedDecls

def SuppressedDecls.Inner.derived : Nat := base + 1

theorem SuppressedDecls.derived_eq : Inner.derived = 2 := rfl

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'SuppressedDecls.base', which is 'noncomputable'
-/
#guard_msgs in
unsuppress_compilation in
def usesBase : Nat := SuppressedDecls.base + 1

@[local simp] def twoPlain : Nat := SuppressedDecls.base + 1

example : twoPlain = 2 := by simp [SuppressedDecls.base]

@[local simp] def SuppressedDecls.two : Nat := base + 1

example : SuppressedDecls.two = 2 := by simp [SuppressedDecls.base]

open scoped Classical in
def ofPropPlain (p : Prop) : Nat := if p then 1 else 0

open scoped Classical in
def SuppressedDecls.ofProp (p : Prop) : Nat := if p then 1 else 0

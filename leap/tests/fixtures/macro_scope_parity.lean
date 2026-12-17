import Lean
open Lean

/-! Hygienic names as stock Lean makes them: each `instImpl` below is named by the scope its handler's
`withFreshMacroScope` takes, after every scope the elaboration before it took. -/

-- An inductive type without a type, of several constructors (each with its `sizeOf_spec`), derived `Inhabited`
-- (whose instance name elaborates its binders and type) before `TypeName`.
inductive Msg where
  | text (s : String)
  | node (n : Nat) (m : Msg)
  | leaf
  deriving Inhabited, TypeName

-- A structure without a type.
structure Point where
  x : Nat
  y : String
  deriving Inhabited, TypeName

inductive Shape where
  | circle | square

-- Definitions compiled in their declaration's context, an anonymous instance named without taking scopes, then a
-- handler in the command's context.
macro "shape_support" : command => `(
  def Shape.sides (s : Shape) (n : Nat) : Nat := match s, n with
    | .circle, 0 => 0
    | .circle, _ + 1 => 1
    | .square, _ => 4
  instance : Inhabited Shape := ⟨.circle⟩
  deriving instance TypeName for Shape)

-- `c₁ in c₂` takes the scopes of its expansion before the macro's.
set_option pp.all false in
shape_support

-- An enumeration's `DecidableEq` compiles its `ofNat` in a snapshot task (`Elab.async`), and an indexed family's
-- names a second side only for the fields its type does not determine; then a handler in the command's context.
inductive Color where
  | red | green | blue

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons (a : α) (v : Vec α n) : Vec α (n + 1)

macro "color_support" : command => `(
  deriving instance DecidableEq for Color
  deriving instance DecidableEq for Vec
  deriving instance TypeName for Color)

color_support

-- A simp set's registration as a macro makes it, a parser of a namespaced name between its two initializers.
macro "register_simp_set" ext:ident extProc:ident id:ident : command => do
  let idParser := mkIdentFrom id (`Parser.Attr ++ id.getId)
  `(initialize $ext : Meta.SimpExtension ← Meta.registerSimpAttr $(quote id.getId) "simp set" $(quote id.getId)
    syntax (name := $idParser:ident) $(quote id.getId.toString):str (Parser.Tactic.simpPre <|> Parser.Tactic.simpPost)? patternIgnore("← " <|> "<- ")? (prio)? : attr
    initialize $extProc : Meta.Simp.SimprocExtension ← Meta.Simp.registerSimprocAttr `parity_procs "simprocs" none `parity_procs)

register_simp_set paritySimpExt paritySimprocExt parity_simp

-- Rules commands elaborate their definitions in their own quotation contexts, after the commands Lean elaborates for
-- them; a parser's definition takes the section variables' scopes; an unnamed initializer quotes `IO Unit`; then a
-- handler in the same expansion.
inductive Shade where
  | light | dark

section
variable (n : Nat)
macro "rules_support" : command => `(
  syntax "parity_sq " term:max : term
  notation "parity⟪" x "⟫" => Nat.succ x
  infixl:65 " +⁺ " => Nat.add
  macro "parity_twice " x:term:max : term => `($$x + $$x)
  initialize pure ()
  deriving instance TypeName for Shade)
rules_support
end

-- A structure whose field's type depends on two earlier fields: its injectivity proof substitutes each of them by
-- `introSubstEq`'s fallback.
structure Window where
  lo : Nat
  len : Nat
  pos : Fin (lo + len)
  deriving TypeName

open Lean in
#eval show CoreM Unit from do
  let names := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (·.hasMacroScopes)
  IO.println s!"hygienic: {names.toArray.qsort (·.toString < ·.toString)}"

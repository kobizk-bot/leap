module

public section

def hidden : Nat := 5

-- Each probe's type is elaborated where `hidden` either unfolds (the first alternative, `Fin 1`) or does not (the
-- second, `Fin 2`), as stock elaborates that part of a public declaration with exporting on or off.

def headerProbe : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2) := 0

inductive IndProbe where
  | mk : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2) → IndProbe

structure StructProbe where
  x : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2)

structure DefaultProbe where
  n : Nat := by first | (have : hidden = 5 := rfl; exact 1) | exact 2

axiom axProbe : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2)

opaque opProbe : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2)

theorem thmProbe : (0 : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2)) = 0 := rfl

class ClassProbe (n : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2)) where

instance instProbe : Inhabited (Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2)) := ⟨0⟩

abbrev abbrevProbe : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2) := 0

-- Controls, elaborated with exporting off, where `hidden` unfolds: a private declaration's header and constructor, and
-- a definition's body.

private def privateHeaderProbe : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2) := 0

private inductive PrivateIndProbe where
  | mk : Fin (by first | (have : hidden = 5 := rfl; exact 1) | exact 2) → PrivateIndProbe

def bodyProbe : Nat := by first | (have : hidden = 5 := rfl; exact 1) | exact 2

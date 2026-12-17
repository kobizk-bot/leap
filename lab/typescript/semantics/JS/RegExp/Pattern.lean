import JS.String

/-!
# Regular expression patterns

The parse of a pattern (§22.2.1), as the semantics of §22.2.2 reads it. Characters are character
values: code points when the pattern is parsed with either Unicode flag, code units otherwise.
-/

namespace JS.RegExp

/-- The property of a UnicodePropertyValueExpression (§22.2.1): a General_Category value or a
Script value, by its short name, the latter of Script or Script_Extensions, a binary property by
its canonical name, or a binary property of strings, which is not modelled. -/
inductive UnicodeProperty where
  | generalCategory (value : String)
  | script (value : String) (extensions : Bool)
  | binary (name : String)
  | strings (name : String)
  deriving Inhabited, BEq

/-- A CharacterClassEscape (§22.2.1): `\d`, `\D`, `\s`, `\S`, `\w`, `\W`, `\p{…}` and `\P{…}`. -/
inductive ClassEscape where
  | digit | notDigit | space | notSpace | word | notWord
  | property (p : UnicodeProperty) (negated : Bool)
  deriving Inhabited, BEq

/-- A ClassAtom of a class without the `v` flag: a character or a class escape. -/
inductive ClassAtom where
  | char (c : Nat)
  | escape (e : ClassEscape)
  deriving Inhabited

/-- An element of the ClassContents of a class without the `v` flag: an atom, or a range
`ClassAtom - ClassAtom`, whose atoms can be class escapes only by Annex B (B.1.2). -/
inductive ClassRange where
  | atom (a : ClassAtom)
  | range (a b : ClassAtom)
  deriving Inhabited

/-- A ClassSetExpression (§22.2.1) of a class with the `v` flag, and its operands: a
ClassSetCharacter, a ClassSetRange, a class escape, a ClassStringDisjunction `\q{…}` by its
strings, and a NestedClass, negated or not. A ClassUnion, ClassIntersection or ClassSubtraction
lists its operands in order. -/
inductive ClassSet where
  | char (c : Nat)
  | range (lo hi : Nat)
  | escape (e : ClassEscape)
  | strings (s : List (List Nat))
  | nested (negated : Bool) (contents : ClassSet)
  | union (operands : List ClassSet)
  | intersection (operands : List ClassSet)
  | subtraction (operands : List ClassSet)
  deriving Inhabited

/-- The flags a modifier group `(?ims-ims:…)` adds and removes. -/
structure Modifiers where
  ignoreCase : Bool := false
  multiline : Bool := false
  dotAll : Bool := false
  deriving Inhabited

/-- A Disjunction, Alternative, Term or Atom of a pattern.

- `disjunction` lists the alternatives of `a | b | …`, `alternative` the terms of an Alternative.
- `lineStart`, `lineEnd`, `wordBoundary` and `lookaround` are Assertions; a lookaround looks ahead
  or behind, and is negative or not.
- `quantified` is a Term `Atom Quantifier` with its QuantifierPrefix's minimum and maximum (`none`
  for ∞), whether it is greedy, and its parenIndex and parenCount: the capturing groups before the
  Term and within the Atom.
- `char` is a PatternCharacter or a CharacterEscape, `dot` is `.`, `classRanges` a CharacterClass
  without the `v` flag and `classSet` one with it, each negated or not, `classEscape` an
  AtomEscape `\d`, …
- `backreference n` is a DecimalEscape, `namedReference` a `\k<name>`.
- `group` is a group, capturing with its group number or not, and `modified` a group with
  modifiers. -/
inductive Node where
  | disjunction (alternatives : List Node)
  | alternative (terms : List Node)
  | lineStart
  | lineEnd
  | wordBoundary (negated : Bool)
  | lookaround (ahead negated : Bool) (body : Node)
  | quantified (atom : Node) (min : Nat) (max : Option Nat) (greedy : Bool) (parenIndex parenCount : Nat)
  | char (c : Nat)
  | dot
  | classRanges (negated : Bool) (ranges : List ClassRange)
  | classSet (negated : Bool) (contents : ClassSet)
  | classEscape (e : ClassEscape)
  | backreference (n : Nat)
  | namedReference (name : JSString)
  | group (index : Option Nat) (body : Node)
  | modified (add remove : Modifiers) (body : Node)
  deriving Inhabited

/-- A parsed pattern: its Disjunction and, for each capturing group in order, its GroupName if it
has one. -/
structure Pattern where
  body : Node
  groupNames : List (Option JSString)
  deriving Inhabited

/-- A property of strings, which the semantics does not model, in a parsed pattern. -/
def ClassEscape.hasStrings : ClassEscape → Bool
  | .property (.strings _) _ => true
  | _ => false

/-- CountLeftCapturingParensWithin of the pattern. -/
def Pattern.groupCount (p : Pattern) : Nat := p.groupNames.length

end JS.RegExp

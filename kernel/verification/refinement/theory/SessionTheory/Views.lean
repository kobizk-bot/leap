module

public import Metalean.Export.Flags

/-!
# Pure cell views and placements

Finite cell views (`LevelView`, `NodeView`, `KindView`, `IdentityView`, `KeyView`) and row placements (`Placement`).
-/

@[expose] public section

namespace Leap.SessionTheory

inductive LevelView (H : Type) where
  | zero
  | param (name : H)
  | succ (u : H)
  | max (u v : H)
  | imax (u v : H)

inductive NodeView (H : Type) where
  | bound (index : Nat)
  | free (id : H)
  | sort (level : H)
  | const (name : H) (levels : List H)
  | app (fn arg : H)
  | lam (domain body : H)
  | pi (domain body : H)
  | letE (type value body : H)
  | proj (owner : H) (field : Nat) (subject : H)
  | natLit (value : Nat)
  | strLit (text : String)

inductive KeyView (H : Type) where
  | root
  | str (parent : H) (component : String)
  | num (parent : H) (component : Nat)

structure SignatureView (H : Type) where
  name : H
  params : List H
  ty : H

structure RuleView (H : Type) where
  ctor : H
  nfields : Nat
  rhs : H

inductive IdentityView (H : Type) where
  | body (v : H) (theoremTag : Bool)
  | theoremHash (fingerprint : Nat)
  | former (params indices : Nat) (ctors all : List H) (nested : Nat)
      (recursive reflexive unsafeFlag : Bool)
  | ctor (parent : H) (params fields : Nat) (unsafeFlag : Bool)

inductive KindView (H : Type) where
  | axiomRow
  | definition (value : H) (hints : Metalean.Export.Hints)
  | opaqueRow
  | former (params indices : Nat) (ctors : List H) (recursive reflexive : Bool)
      (nested : Nat) (all : List H) (resultLevel indexLevel : H)
  | ctor (parent : H) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List (RuleView H))
      (k : Bool) (parent : H)
  | quotient (tag : String)

structure RowView (H : Type) extends SignatureView H where
  kind : KindView H
  unsafeFlag : Bool
  partialFlag : Bool
  identity : Option (IdentityView H)

structure Placement where
  epoch : Nat
  eventIdx : Nat
  rowInBlock : Nat
  deriving DecidableEq

end Leap.SessionTheory

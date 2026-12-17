module

@[expose] public section

/-! A structural definition's equations are first asked for by `simp` under `backward.isDefEq.respectTransparency
false`: `mkEqns` makes their statements inside `realizeValue` under the definition's options (`respectTransparency`
true), so the caller's option does not change how `toSubtype`'s second equation splits. -/

universe u v

inductive Fin2 : Nat → Type
  | fz {n} : Fin2 (n + 1)
  | fs {n} : Fin2 n → Fin2 (n + 1)

def Fin2.elim0 {C : Fin2 0 → Sort u} : ∀ i : Fin2 0, C i := nofun

def TypeVec (n : Nat) :=
  Fin2 n → Type u

namespace TypeVec

variable {n : Nat}

def Arrow (α : TypeVec.{u} n) (β : TypeVec.{v} n) :=
  ∀ i : Fin2 n, α i → β i

infixl:40 " ⟹ " => TypeVec.Arrow

def append1 (α : TypeVec.{u} n) (β : Type u) : TypeVec (n + 1)
  | Fin2.fs i => α i
  | Fin2.fz => β

def drop (α : TypeVec.{u} (n + 1)) : TypeVec n := fun i => α i.fs

def dropFun {α : TypeVec.{u} (n + 1)} {β : TypeVec.{v} (n + 1)} (f : α ⟹ β) : drop α ⟹ drop β := fun i => f i.fs

open Nat

def «repeat» : ∀ (n : Nat), Type u → TypeVec n
  | 0, _ => Fin2.elim0
  | Nat.succ i, t => append1 («repeat» i t) t

def ofRepeat {α : Sort _} : ∀ {n i}, «repeat» n α i → α
  | _, Fin2.fz => fun (a : α) => a
  | _, Fin2.fs i => @ofRepeat _ _ i

def Subtype_ : ∀ {n} {α : TypeVec.{u} n}, (α ⟹ «repeat» n Prop) → TypeVec n
  | _, _, p, Fin2.fz => Subtype fun x => p Fin2.fz x
  | _, _, p, Fin2.fs i => Subtype_ (dropFun p) i

def toSubtype :
    ∀ {n} {α : TypeVec.{u} n} (p : α ⟹ «repeat» n Prop),
      (fun i : Fin2 n => { x // ofRepeat <| p i x }) ⟹ Subtype_ p
  | succ _, _, p, Fin2.fs i, x => toSubtype (dropFun p) i x
  | succ _, _, _, Fin2.fz, x => x

end TypeVec

set_option backward.isDefEq.respectTransparency false in
theorem toSubtype_fz_probe {n : Nat} {α : TypeVec.{u} (n + 1)} (p : α ⟹ TypeVec.«repeat» (n + 1) Prop)
    (x : { x // TypeVec.ofRepeat (p Fin2.fz x) }) : (TypeVec.toSubtype p Fin2.fz x).val = x.val := by
  simp only [TypeVec.toSubtype]

/--
info: TypeVec.toSubtype.eq_2 : ∀ (n : Nat) (x_5 : TypeVec n.succ) (x_6 : x_5 ⟹ TypeVec.repeat n.succ Prop)
  (x_7 : { x // TypeVec.ofRepeat (x_6 Fin2.fz x) }),
  TypeVec.toSubtype x_6 Fin2.fz x_7 =
    match n.succ, x_5, x_6, Fin2.fz, x_7 with
    | n.succ, x, p, i.fs, x_1 => TypeVec.toSubtype (TypeVec.dropFun p) i x_1
    | n.succ, x, x_1, Fin2.fz, x_2 => x_2
-/
#guard_msgs in
#check @TypeVec.toSubtype.eq_2

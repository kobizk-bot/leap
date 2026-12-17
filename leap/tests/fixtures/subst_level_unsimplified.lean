module

/-! `h ▸ e` takes the level of the equation's type from its constant's type with the universe metavariables as the
application wrote them: `max (u+1) (?v+1)`, the metavariable instantiated afterwards without simplification. -/

universe u v

structure SubstLevelVM (α : Type u) (M : Type v) where
  f : α → M

class SubstLevelNZ (G : Type u) where
  z : G
  neg : G → G
  ax : neg z = z

instance {α : Type u} : SubstLevelNZ (SubstLevelVM α Nat) := ⟨⟨fun _ => 0⟩, id, rfl⟩

theorem substLevelT {α : Type u} (P : SubstLevelVM α Nat → Prop) (h : P (SubstLevelNZ.neg SubstLevelNZ.z)) :
    P SubstLevelNZ.z :=
  @SubstLevelNZ.ax (SubstLevelVM α Nat) _ ▸ h

/--
info: private theorem substLevelT.{u} : ∀ {α : Type u} (P : SubstLevelVM.{u, 0} α Nat → Prop),
  P (SubstLevelNZ.neg.{u} SubstLevelNZ.z.{u}) → P SubstLevelNZ.z.{u} :=
fun {α} P h => Eq.rec.{0, max (u + 1) 1} h SubstLevelNZ.ax.{u}
-/
#guard_msgs in
set_option pp.universes true in
#print substLevelT

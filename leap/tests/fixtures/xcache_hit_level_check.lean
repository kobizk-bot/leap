universe u

class Loop (α : Type u) (n : Type v → Type w) : Type where
class Each (m : Type v → Type w) (ρ : Type u) where
instance instEach {α : Type u} {n : Type v → Type w} [Loop α n] : Each n α := ⟨⟩
class Pure' (ρ : Type u) [Each (Id : Type u → Type u) ρ] : Prop where

-- The binder's `Id` takes the universe of the `Each Id α` instance found through it, in the header's elaboration
-- that names the instance and in its own.
instance {α : Type u} [Loop α Id] : Pure' α := ⟨⟩

/-- info: @instPure'.{u_1} : ∀ {α : Type u_1} [inst : Loop.{u_1, u_1, u_1} α Id.{u_1}], Pure'.{u_1} α -/
#guard_msgs in
set_option pp.universes true in
#check @instPure'

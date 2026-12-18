import Layered.Nbe.Judgments

/-!
# Derivations under a different `known` table

`Derives` reads `World.known` only in its literal, string and native-result rules. Every other rule holds
unchanged when the table is replaced; the helper predicates it uses read the nodes, source levels and rows only.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

theorem Avoids.of_node {W₁ W₂ : World} (h : W₂.node = W₁.node) {e : Std.U32} {i : Nat}
    (a : Avoids W₁ e i) : Avoids W₂ e i := by
  have hn : ∀ x, W₂.node x = W₁.node x := fun x => congrFun h x
  induction a with
  | bound h1 h2 => exact .bound ((hn _).trans h1) h2
  | free h1 => exact .free ((hn _).trans h1)
  | sort h1 => exact .sort ((hn _).trans h1)
  | const h1 => exact .const ((hn _).trans h1)
  | nat h1 => exact .nat ((hn _).trans h1)
  | str h1 => exact .str ((hn _).trans h1)
  | app h1 _ _ ih1 ih2 => exact .app ((hn _).trans h1) ih1 ih2
  | lam h1 _ _ ih1 ih2 => exact .lam ((hn _).trans h1) ih1 ih2
  | pi h1 _ _ ih1 ih2 => exact .pi ((hn _).trans h1) ih1 ih2
  | letE h1 _ _ _ ih1 ih2 ih3 => exact .letE ((hn _).trans h1) ih1 ih2 ih3
  | proj h1 _ ih => exact .proj ((hn _).trans h1) ih

theorem LamsTo.of_node {W₁ W₂ : World} (h : W₂.node = W₁.node) {e : Std.U32} {k : Nat} {r : Std.U32}
    (a : LamsTo W₁ e k r) : LamsTo W₂ e k r := by
  induction a with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ ((congrFun h _).trans h1) ih

theorem PisTo.of_node {W₁ W₂ : World} (h : W₂.node = W₁.node) {e : Std.U32} {k : Nat} {r : Std.U32}
    (a : PisTo W₁ e k r) : PisTo W₂ e k r := by
  induction a with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ ((congrFun h _).trans h1) ih

theorem World.LevelUsesOnly.of_srcLevel {W₁ W₂ : World} (h : W₂.srcLevel = W₁.srcLevel) {l : Std.U32}
    {ps : List Std.U32} (a : W₁.LevelUsesOnly l ps) : W₂.LevelUsesOnly l ps := by
  have hs : ∀ x, W₂.srcLevel x = W₁.srcLevel x := fun x => congrFun h x
  induction a with
  | zero h1 => exact .zero ((hs _).trans h1)
  | param h1 hp => exact .param ((hs _).trans h1) hp
  | succ h1 _ ih => exact .succ ((hs _).trans h1) ih
  | max h1 _ _ ih1 ih2 => exact .max ((hs _).trans h1) ih1 ih2
  | imax h1 _ _ ih1 ih2 => exact .imax ((hs _).trans h1) ih1 ih2

section Known
variable {W : World} {k' : nbe.Known}

theorem Avoids.known {e : Std.U32} {i : Nat} (h : Avoids W e i) : Avoids { W with known := k' } e i :=
  Avoids.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl h

theorem Avoids.unknown {e : Std.U32} {i : Nat} (h : Avoids { W with known := k' } e i) : Avoids W e i :=
  Avoids.of_node (W₁ := { W with known := k' }) (W₂ := W) rfl h

theorem LamsTo.known {e : Std.U32} {k : Nat} {r : Std.U32} (h : LamsTo W e k r) :
    LamsTo { W with known := k' } e k r :=
  LamsTo.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl h

theorem PisTo.known {e : Std.U32} {k : Nat} {r : Std.U32} (h : PisTo W e k r) :
    PisTo { W with known := k' } e k r :=
  PisTo.of_node (W₁ := W) (W₂ := { W with known := k' }) rfl h

theorem Agree.known {e : Std.U32} {σ σ' : CEnv} (h : Agree W e σ σ') : Agree { W with known := k' } e σ σ' :=
  ⟨h.1, fun i hi => h.2 i fun ha => hi ha.known⟩

theorem PiAvoids.known {v : CVal} (h : PiAvoids W v) : PiAvoids { W with known := k' } v := by
  cases v <;> simp only [PiAvoids] at h ⊢ <;> exact h.known

theorem AbsentArg.known {n : Std.U32} {i : Nat} (h : AbsentArg W n i) : AbsentArg { W with known := k' } n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨d, value, hints, k, body, t, dom, rest, h1, h2, h3, h4.known, h5, h6.known, h7.known, h8, h9.known⟩

theorem SameClosure.known {x y : CVal} (h : SameClosure W x y) : SameClosure { W with known := k' } x y := by
  cases x <;> cases y <;> simp only [SameClosure] at h ⊢
  all_goals
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, fun i hi => h3 i fun ha => hi ha.known, fun i hi => h4 i fun ha => hi ha.known, h5⟩

theorem World.LevelUsesOnly.known {l : Std.U32} {ps : List Std.U32} (h : W.LevelUsesOnly l ps) :
    World.LevelUsesOnly { W with known := k' } l ps :=
  World.LevelUsesOnly.of_srcLevel (W₁ := W) (W₂ := { W with known := k' }) rfl h

/-- The neutral-application guard holds at any known table. -/
theorem NeutralApplication.known {h : CHead}
    {args : List CVal} {a : CVal} (hn : NeutralApplication W h args a) :
    NeutralApplication { W with known := k' } h args a :=
  hn

end Known

end Layered.Nbe

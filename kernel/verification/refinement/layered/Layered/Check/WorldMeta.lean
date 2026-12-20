import Layered.Terms.Meta
import Layered.Nbe.Physical.Inv

/-!
# Worlds over the Term Arena: Metadata Fields

For a world whose nodes are the engine's term arena, the packed-node fields of `WorldMatches` follow
from the exact metadata of the term store (`TermStoreOK`): loose indices give `Avoids`, the free
bound gives `HasFree`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {W : World} {nodes : Nat → Option expr_ast.Node}

theorem node_of_world
    (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x)
    {e : U32} {raw : RawTerm} {n : expr_ast.Node} (hr : RawTermDenotes nodes e raw)
    (hc : W.node e = some n) : nodes e.val = some n := by
  obtain ⟨n0, h0⟩ : ∃ n0, nodes e.val = some n0 := by cases hr <;> exact ⟨_, ‹_›⟩
  rw [hW _ _ h0] at hc
  cases hc
  exact h0

theorem avoids_of_raw (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → ∀ i, ¬ raw.Occurs i → Avoids W e i := by
  intro e raw h
  induction h with
  | bound hc => intro i hi; exact .bound (hW _ _ hc) (fun h => hi h)
  | free hc => intro i _; exact .free (hW _ _ hc)
  | sort hc => intro i _; exact .sort (hW _ _ hc)
  | const hc => intro i _; exact .const (hW _ _ hc)
  | app hc _ _ ihf iha =>
    intro i hi
    exact .app (hW _ _ hc) (ihf i (fun h => hi (.inl h))) (iha i (fun h => hi (.inr h)))
  | lam hc _ _ iht ihb =>
    intro i hi
    exact .lam (hW _ _ hc) (iht i (fun h => hi (.inl h))) (ihb (i + 1) (fun h => hi (.inr h)))
  | pi hc _ _ iht ihb =>
    intro i hi
    exact .pi (hW _ _ hc) (iht i (fun h => hi (.inl h))) (ihb (i + 1) (fun h => hi (.inr h)))
  | letE hc _ _ _ iht ihv ihb =>
    intro i hi
    exact .letE (hW _ _ hc) (iht i (fun h => hi (.inl h)))
      (ihv i (fun h => hi (.inr (.inl h)))) (ihb (i + 1) (fun h => hi (.inr (.inr h))))
  | proj hc _ ihs => intro i hi; exact .proj (hW _ _ hc) (ihs i hi)
  | natLit hc => intro i _; exact .nat (hW _ _ hc)
  | strLit hc => intro i _; exact .str (hW _ _ hc)

theorem not_occurs_of_avoids (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32} {i : Nat}, Avoids W e i → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      ¬ raw.Occurs i := by
  intro e i h
  induction h with
  | bound hc hne =>
    intro raw hr
    replace hc := node_of_world hW hr hc
    have := raw_inv hc hr; simp only [RawOfNode] at this; subst this
    exact hne
  | free hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | sort hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | const hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | nat hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | str hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | app hc _ _ ihf iha =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    rintro (h | h)
    · exact ihf hf h
    · exact iha ha h
  | lam hc _ _ iht ihb =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    rintro (h | h)
    · exact iht ht h
    · exact ihb hb h
  | pi hc _ _ iht ihb =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    rintro (h | h)
    · exact iht ht h
    · exact ihb hb h
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    rintro (h | h | h)
    · exact iht ht h
    · exact ihv hv h
    · exact ihb hb h
  | proj hc _ ihs =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact fun h => ihs hs h

theorem hasFree_raw (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32}, HasFree W e → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw → 0 < raw.freeBound := by
  intro e h
  induction h with
  | free hc =>
    intro raw hr; replace hc := node_of_world hW hr hc
    have := raw_inv hc hr; simp only [RawOfNode] at this; subst this
    simp [RawTerm.freeBound]
  | appL hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rf, ra, rfl, hf, _⟩ := raw_inv hc hr
    have := ih hf; simp only [RawTerm.freeBound]; omega
  | appR hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rf, ra, rfl, _, ha⟩ := raw_inv hc hr
    have := ih ha; simp only [RawTerm.freeBound]; omega
  | lamD hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | lamB hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | piD hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | piB hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | letT hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, ht, _, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | letV hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, hv, _⟩ := raw_inv hc hr
    have := ih hv; simp only [RawTerm.freeBound]; omega
  | letB hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | proj hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact ih (raw := rs) hs

theorem hasFree_of_raw (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → 0 < raw.freeBound → HasFree W e := by
  intro e raw h
  induction h with
  | free hc => intro _; exact .free (hW _ _ hc)
  | @app _ _ _ rf _ hc _ _ ihf iha =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rf.freeBound
    · exact .appL (hW _ _ hc) (ihf h0)
    · exact .appR (hW _ _ hc) (iha (by omega))
  | @lam _ _ _ rt _ hc _ _ iht ihb =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rt.freeBound
    · exact .lamD (hW _ _ hc) (iht h0)
    · exact .lamB (hW _ _ hc) (ihb (by omega))
  | @pi _ _ _ rt _ hc _ _ iht ihb =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rt.freeBound
    · exact .piD (hW _ _ hc) (iht h0)
    · exact .piB (hW _ _ hc) (ihb (by omega))
  | @letE _ _ _ _ rt rv _ hc _ _ _ iht ihv ihb =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rt.freeBound
    · exact .letT (hW _ _ hc) (iht h0)
    · by_cases h1 : 0 < rv.freeBound
      · exact .letV (hW _ _ hc) (ihv h1)
      · exact .letB (hW _ _ hc) (ihb (by omega))
  | proj hc _ ihs => intro hp; exact .proj (hW _ _ hc) (ihs hp)
  | _ => intro hp; simp [RawTerm.freeBound] at hp

/-- The engine's frozen packed overlay agrees with its term arena. -/
def PackedOverlayOK (en : nbe.Engine) : Prop :=
  ∀ k x, en.packed.val[k]? = some x → arenaCell en.t.scope.packed k = some x

private theorem slice_get_eq_wm {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = Result.ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

/-- A packed read through the engine's view is the arena cell, and the cell's handle decodes. -/
theorem view_packed_cell {en : nbe.Engine} (hok : TermStoreOK en.t.u.levels en.t.scope)
    (hpo : PackedOverlayOK en) {vw : nbe.View} {e : U32} {p : scope_backend.PackedNode}
    (hvw : nbe.Engine.view en = Result.ok vw) (hp : nbe.View.impl.packed vw e = Result.ok p) :
    arenaCell en.t.scope.packed e.val = some p ∧ ∃ raw, RawTermDenotes (termCell en.t.scope) e raw := by
  unfold nbe.Engine.view at hvw
  cases Result.ok_injective hvw
  unfold nbe.View.impl.packed at hp
  simp only [lift, bind_ok] at hp
  obtain ⟨o, ho, hp⟩ := bind_eq_ok hp
  have hcell : arenaCell en.t.scope.packed e.val = some p := by
    cases o with
    | some p' =>
      cases Result.ok_injective hp
      have hg := slice_get_eq_wm ho
      rw [cast_usize_val] at hg
      exact hpo _ _ hg.symm
    | none =>
      unfold scope_backend.Storage.packed_ref at hp
      simp only [lift, bind_ok] at hp
      have hc := hok.store.packed.arenaCell_of_packed_uncached hp
      rwa [cast_usize_val] at hc
  exact ⟨hcell, hok.decodes e (hok.store.packed.some_lt hcell)⟩

variable {en : nbe.Engine}

private theorem packed_meta (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en)
    {vw : nbe.View} {e : U32} {p : scope_backend.PackedNode}
    (hvw : nbe.Engine.view en = Result.ok vw) (hp : nbe.View.impl.packed vw e = Result.ok p) :
    ∃ raw, arenaCell en.t.scope.packed e.val = some p ∧ RawTermDenotes (termCell en.t.scope) e raw ∧
      CellMetaOK en.t.u.levels en.t.scope e p raw := by
  obtain ⟨hc, raw, hr⟩ := view_packed_cell hok hpo hvw hp
  exact ⟨raw, hc, hr, hok.cells e p raw hc hr⟩

/-- `Storage::mask_from_packed` reads an exact mask from a cell whose fields encode it. -/
private theorem maskP_of_packed {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} {bits : U64}
    (hwm : ArenaWF s.wide_masks)
    (hm : CellMetaOK L s e p raw) (h : scope_backend.Storage.mask_from_packed s p = Result.ok bits) :
    MaskP bits raw.Occurs := by
  unfold scope_backend.Storage.mask_from_packed at h
  obtain ⟨mt, hmt, h⟩ := bind_eq_ok h
  unfold scope_backend.PackedNode.decode_meta_tag at hmt
  simp only [wide_bit_eq, lift, bind_ok, not_wide_mask] at hmt
  split at hmt
  · cases Result.ok_injective hmt; simp only at h; cases Result.ok_injective h; exact MaskP.all _
  · rename_i hmax
    split at hmt
    · cases Result.ok_injective hmt; simp only at h; cases Result.ok_injective h; exact MaskP.all _
    · rename_i hall
      split at hmt
      · rename_i hz
        cases Result.ok_injective hmt
        simp only at h
        cases Result.ok_injective h
        rcases hm.mask hmax with hu | ⟨-, hmk⟩ | ⟨hnz, -⟩
        · exact absurd hu hall
        · exact hmk
        · exact absurd hz hnz
      · rename_i hz
        cases Result.ok_injective hmt
        simp only at h
        have hcw := hwm.arenaCell_of_wide_masks_uncached h
        rw [cast_usize_val] at hcw
        rcases hm.mask hmax with hu | ⟨hz', -⟩ | ⟨-, -, w0, hw0, -, -, hmk⟩
        · exact absurd hu hall
        · exact absurd hz' hz
        · rw [hw0] at hcw; cases hcw; exact hmk

private theorem occurs_iff_not_avoids
    (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    {e : U32} {raw : RawTerm} (hr : RawTermDenotes (termCell en.t.scope) e raw) (i : Nat) :
    raw.Occurs i ↔ ¬ Avoids W e i :=
  ⟨fun ho ha => not_occurs_of_avoids hW ha hr ho,
   fun hna => Classical.byContradiction fun hno => hna (avoids_of_raw hW hr i hno)⟩

theorem world_packedShortBoundZero (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
      nbe.Engine.view en = Result.ok vw → nbe.View.impl.packed vw e = Result.ok p →
      scope_backend.PackedNode.short_bound p = Result.ok 0#u16 → ∀ i, Avoids W e i := by
  intro vw e p hvw hp hsb i
  obtain ⟨raw, -, hr, hm⟩ := packed_meta hok hpo hvw hp
  have hrng : p.rng = 0#u16 := Result.ok_injective hsb
  have hne : p.rng ≠ core.num.U16.MAX := by rw [hrng]; decide
  have hl : raw.looseBound = 0 := by rw [← hm.short hne, hrng]; rfl
  exact avoids_of_raw hW hr i (fun ho => by have := RawTerm.occurs_lt _ _ ho; omega)

theorem world_packedMask (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode) (bits : U64),
      nbe.Engine.view en = Result.ok vw → nbe.View.impl.packed vw e = Result.ok p →
      scope_backend.Storage.mask_from_packed en.t.scope p = Result.ok bits →
      bits ≠ scope_backend.ALL_VARIABLES →
      ∀ i, (i < 64 ∧ bits.val.testBit i = true) ↔ ¬ Avoids W e i := by
  intro vw e p bits hvw hp hmask hne i
  obtain ⟨raw, -, hr, hm⟩ := packed_meta hok hpo hvw hp
  rw [maskP_of_packed hok.store.wide_masks hm hmask hne i]
  exact occurs_iff_not_avoids hW hr i

theorem world_viewMask (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (bits : U64),
      nbe.Engine.view en = Result.ok vw → nbe.View.mask vw e = Result.ok bits → bits ≠ scope_backend.ALL_VARIABLES →
      ∀ i, (i < 64 ∧ bits.val.testBit i = true) ↔ ¬ Avoids W e i := by
  intro vw e bits hvw hmask hne i
  unfold nbe.View.mask at hmask
  obtain ⟨p, hp, hmask⟩ := bind_eq_ok hmask
  obtain ⟨raw, hc, hr, hm⟩ := packed_meta hok hpo hvw hp
  obtain ⟨o, ho, hmask⟩ := bind_eq_ok hmask
  unfold scope_backend.PackedNode.inline_mask at ho
  simp only [wide_bit_eq, lift, bind_ok] at ho
  have hmp : MaskP bits raw.Occurs := by
    split at ho
    · rename_i hz
      cases Result.ok_injective ho
      simp only at hmask
      cases Result.ok_injective hmask
      have hmax : p.rng ≠ core.num.U16.MAX := fun hmax => (hm.wideBound hmax).1 hz
      rcases hm.mask hmax with hu | ⟨-, hmk⟩ | ⟨hnz, -⟩
      · rw [hu] at hz; exact absurd hz u_all_wide
      · exact hmk
      · exact absurd hz hnz
    · cases Result.ok_injective ho
      simp only at hmask
      unfold scope_backend.PackedNode.is_all_short at hmask
      simp only [bind_ok] at hmask
      split at hmask
      · cases Result.ok_injective hmask; exact MaskP.all _
      · unfold nbe.mask_slow scope_backend.Storage.mask_at at hmask
        simp only [lift, bind_ok] at hmask
        obtain ⟨pn, hpn, hmask⟩ := bind_eq_ok hmask
        have hvt : vw.t = en.t := by
          unfold nbe.Engine.view at hvw; cases Result.ok_injective hvw; rfl
        rw [hvt] at hpn hmask
        have hcn := hok.store.packed.arenaCell_of_packed_uncached hpn
        rw [cast_usize_val, hc] at hcn
        cases hcn
        exact maskP_of_packed hok.store.wide_masks hm hmask
  rw [hmp hne i]
  exact occurs_iff_not_avoids hW hr i

theorem world_packedShortBoundLe (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode) (sb : U16),
      nbe.Engine.view en = Result.ok vw → nbe.View.impl.packed vw e = Result.ok p →
      scope_backend.PackedNode.short_bound p = Result.ok sb → sb ≤ 64#u16 →
      ∀ i, ¬ Avoids W e i → i < 64 := by
  intro vw e p sb hvw hp hsb hle i hna
  obtain ⟨raw, -, hr, hm⟩ := packed_meta hok hpo hvw hp
  have hrng : p.rng = sb := Result.ok_injective hsb
  have hsbv : sb.val ≤ 64 := hle
  have hne : p.rng ≠ core.num.U16.MAX := by
    intro hmax
    rw [hrng] at hmax
    subst hmax
    exact absurd hsbv (by decide)
  have hl := hm.short hne
  rw [hrng] at hl
  have := RawTerm.occurs_lt _ _ ((occurs_iff_not_avoids hW hr i).mpr hna)
  omega

theorem world_packedHasFreeFalse (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
      nbe.Engine.view en = Result.ok vw → nbe.View.impl.packed vw e = Result.ok p →
      scope_backend.PackedNode.has_free p = Result.ok false → ¬ HasFree W e := by
  intro vw e p hvw hp hf hhf
  obtain ⟨raw, -, hr, hm⟩ := packed_meta hok hpo hvw hp
  unfold scope_backend.PackedNode.has_free at hf
  simp only [lift, bind_ok] at hf
  have hz : inlineFree p = 0#u8 := by simpa [inlineFree] using Result.ok_injective hf
  have hlt : inlineFree p < scope_backend.FREE_SAT := by rw [hz, free_sat_val]; decide
  have hfb := hm.freeInline hlt
  rw [hz] at hfb
  have := hasFree_raw hW hhf hr
  simp at hfb
  omega

theorem world_packedHasFreeTrue (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
      nbe.Engine.view en = Result.ok vw → nbe.View.impl.packed vw e = Result.ok p →
      scope_backend.PackedNode.has_free p = Result.ok true → HasFree W e := by
  intro vw e p hvw hp hf
  obtain ⟨raw, -, hr, hm⟩ := packed_meta hok hpo hvw hp
  unfold scope_backend.PackedNode.has_free at hf
  simp only [lift, bind_ok] at hf
  have hnz : inlineFree p ≠ 0#u8 := by simpa [inlineFree] using Result.ok_injective hf
  apply hasFree_of_raw hW hr
  by_cases hlt : inlineFree p < scope_backend.FREE_SAT
  · rw [← hm.freeInline hlt]
    have : (inlineFree p).val ≠ 0 := fun h0 => hnz (UScalar.eq_of_val_eq (by simpa using h0))
    omega
  · obtain ⟨f, -, hfv, h127⟩ := hm.freeSat hlt
    omega

theorem closed_eval {levels : Nat → Option level_ast.Univ} :
    ∀ {l : U32}, LevelClosedA levels l → ∃ u, LvlEval levels l u ∧ Lvl.AllowedIn ([] : List _) u := by
  intro l h
  induction h with
  | zero hc => exact ⟨_, .zero hc, fun _ _ _ => rfl⟩
  | succ hc _ ih =>
    obtain ⟨u, hu, ha⟩ := ih
    exact ⟨_, .succ hc hu, fun φ₁ φ₂ hag => by simp [Lvl.succ, ha φ₁ φ₂ hag]⟩
  | max hc _ _ iha ihb =>
    obtain ⟨u, hu, hau⟩ := iha
    obtain ⟨v, hv, hav⟩ := ihb
    exact ⟨_, .max hc hu hv, fun φ₁ φ₂ hag => by simp [Lvl.max, hau φ₁ φ₂ hag, hav φ₁ φ₂ hag]⟩
  | imax hc _ _ iha ihb =>
    obtain ⟨u, hu, hau⟩ := iha
    obtain ⟨v, hv, hav⟩ := ihb
    exact ⟨_, .imax hc hu hv, fun φ₁ φ₂ hag => by simp [Lvl.imax, hau φ₁ φ₂ hag, hav φ₁ φ₂ hag]⟩

theorem closed_usesOnly {levels : Nat → Option level_ast.Univ}
    (hsrc : ∀ (l : U32) x, levels l.val = some x → W.srcLevel l = some x) :
    ∀ {l : U32}, LevelClosedA levels l → W.LevelUsesOnly l ([] : List _) := by
  intro l h
  induction h with
  | zero hc => exact .zero (hsrc _ _ hc)
  | succ hc _ ih => exact .succ (hsrc _ _ hc) ih
  | max hc _ _ iha ihb => exact .max (hsrc _ _ hc) iha ihb
  | imax hc _ _ iha ihb => exact .imax (hsrc _ _ hc) iha ihb

private theorem level_of_closed {levels : Nat → Option level_ast.Univ}
    (hlv : ∀ l u, LvlEval levels l u → W.level l = some u) {l : U32} (h : LevelClosedA levels l) :
    ∃ u, W.level l = some u ∧ Lvl.AllowedIn ([] : List _) u := by
  obtain ⟨u, hu, ha⟩ := closed_eval h
  exact ⟨u, hlv l u hu, ha⟩

private theorem mapM_closed {levels : Nat → Option level_ast.Univ}
    (hlv : ∀ l u, LvlEval levels l u → W.level l = some u) :
    ∀ (xs : List U32), (∀ l ∈ xs, LevelClosedA levels l) →
      ∃ ls, xs.mapM W.level = some ls ∧ ∀ u ∈ ls, Lvl.AllowedIn ([] : List _) u
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨u, hu, ha⟩ := level_of_closed hlv (h x (.head _))
    obtain ⟨ls, hls, hall⟩ := mapM_closed hlv xs (fun l hl => h l (.tail _ hl))
    refine ⟨u :: ls, by simp [List.mapM_cons, hu, hls], fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact hall v hv

theorem mono_of_raw {levels : Nat → Option level_ast.Univ}
    (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x)
    (hlv : ∀ l u, LvlEval levels l u → W.level l = some u)
    (hsrc : ∀ (l : U32) x, levels l.val = some x → W.srcLevel l = some x) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw →
      raw.LevelsOK (LevelClosedA levels) → raw.freeBound = 0 → TermMonomorphic W e := by
  intro e raw h
  induction h with
  | bound hc => intro _ _; exact .bound (hW _ _ hc)
  | free hc => intro _ hf; simp [RawTerm.freeBound] at hf
  | sort hc =>
    intro hl _
    obtain ⟨u, hu, ha⟩ := level_of_closed hlv hl
    exact .sort (hW _ _ hc) hu ha (closed_usesOnly hsrc hl)
  | @const e nm us hc =>
    intro hl _
    obtain ⟨ls, hls, hall⟩ := mapM_closed hlv _ hl
    exact .const (hW _ _ hc) hls hall (fun j hj => closed_usesOnly hsrc (hl j hj))
  | app hc _ _ ihf iha =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .app (hW _ _ hc) (ihf hl.1 (by omega)) (iha hl.2 (by omega))
  | lam hc _ _ iht ihb =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .lam (hW _ _ hc) (iht hl.1 (by omega)) (ihb hl.2 (by omega))
  | pi hc _ _ iht ihb =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .pi (hW _ _ hc) (iht hl.1 (by omega)) (ihb hl.2 (by omega))
  | letE hc _ _ _ iht ihv ihb =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .letE (hW _ _ hc) (iht hl.1 (by omega)) (ihv hl.2.1 (by omega))
      (ihb hl.2.2 (by omega))
  | proj hc _ ihs => intro hl hf; exact .proj (hW _ _ hc) (ihs hl hf)
  | natLit hc => intro _ _; exact .nat (hW _ _ hc)
  | strLit hc => intro _ _; exact .str (hW _ _ hc)

theorem world_packedPolymorphic (hW : ∀ (e : U32) x, termCell en.t.scope e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hpo : PackedOverlayOK en)
    (hlv : ∀ l u, LvlEval (arenaCell en.t.u.levels) l u → W.level l = some u)
    (hsrc : ∀ (l : U32) x, arenaCell en.t.u.levels l.val = some x → W.srcLevel l = some x) :
    ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
      nbe.Engine.view en = Result.ok vw → nbe.View.impl.packed vw e = Result.ok p →
      scope_backend.PackedNode.polymorphic p = Result.ok false → ¬ HasFree W e → TermMonomorphic W e := by
  intro vw e p hvw hp hpoly hnf
  obtain ⟨raw, -, hr, hm⟩ := packed_meta hok hpo hvw hp
  rw [polymorphic_eq] at hpoly
  have hz : (p.flags &&& 1#u8) = 0#u8 := by simpa using Result.ok_injective hpoly
  have hfb : raw.freeBound = 0 := by
    by_contra hpos
    exact hnf (hasFree_of_raw hW hr (by omega))
  exact mono_of_raw hW hlv hsrc hr (hm.poly hz) hfb

end Layered.Check

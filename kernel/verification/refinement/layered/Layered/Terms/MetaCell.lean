import Layered.Terms.Poly
import Layered.Terms.Builders

/-!
# Packed Term Metadata (`scope_backend.rs`: `PackedNode`, `Storage::meta_at`)

A packed cell stores its term's metadata in its own fields: the loose bound in `rng` (`u16::MAX`
when it does not fit, the bound then living in `wide_masks`), the loose-index mask in `u` (inline
below `WIDE_BIT`, `U_ALL` for every index, otherwise a `wide_masks` slot), and the free bound and
polymorphism flag in `flags` (a saturated free bound living in the free-bound tail or base).
`CellMetaOK` states that these fields encode exact metadata for the term the cell decodes to;
`Storage::meta_at` then reads exact metadata (`CellMetaOK.meta_at`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-! ### Default and leaf metadata -/

theorem meta_default_spec {m : scope_backend.Meta}
    (h : scope_backend.Meta.Insts.CoreDefaultDefault.default = ok m) :
    m.support_or_bound.val = 0 ∧ m.short_bound = 0#u16 ∧ m.key_support = .Closed ∧ m.free.val = 0 := by
  unfold scope_backend.Meta.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, hks, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.KeySupport.Insts.CoreDefaultDefault.default at hks
  cases Result.ok_injective hks
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Default metadata with free bound `fv` is exact for a closed term without loose indices. -/
theorem exact_of_default {m : scope_backend.Meta} {raw : RawTerm}
    (hd : scope_backend.Meta.Insts.CoreDefaultDefault.default = ok m)
    (hl : raw.looseBound = 0) (ho : ∀ i, ¬ raw.Occurs i) (fv : U32) (hf : fv.val = raw.freeBound) :
    MetaExact { m with free := fv } raw := by
  obtain ⟨hsob, hsb, hks, _⟩ := meta_default_spec hd
  have hne : (0#u16 : U16) ≠ core.num.U16.MAX := fun he => by
    have := congrArg UScalar.val he
    rw [u16max_val] at this
    cases this
  refine ⟨hf, fun _ => ?_, fun he => absurd (hsb ▸ he) hne, fun he => absurd (hsb ▸ he) hne, fun _ => fun _ i => ?_, ?_, ?_⟩
  · change m.short_bound.val = _; rw [hsb, hl]; rfl
  · change (i < 64 ∧ m.support_or_bound.val.testBit i = true) ↔ _
    rw [hsob, Nat.zero_testBit]
    exact ⟨fun h => (by cases h.2), fun h => absurd h (ho i)⟩
  · change m.key_support = .Closed ↔ m.short_bound = 0#u16
    exact ⟨fun _ => hsb, fun _ => hks⟩
  · change m.key_support = .Masked → _
    rw [hks]; intro h; cases h

theorem MetaExact.withPoly {m : scope_backend.Meta} {raw : RawTerm} (h : MetaExact m raw) (p : Bool) :
    MetaExact { m with polymorphic := p } raw :=
  ⟨h.free, h.sbound, h.lbound, h.lboundGe, h.mask, h.closed, h.masked⟩

theorem max_free_val {a b c : U32} (h : verified_metadata.max_free a b = ok c) :
    c.val = max a.val b.val := by
  unfold verified_metadata.max_free at h
  split at h
  · rename_i hab
    cases Result.ok_injective h
    have : b.val ≤ a.val := hab
    exact (Nat.max_eq_left this).symm
  · rename_i hab
    cases Result.ok_injective h
    have : ¬ b.val ≤ a.val := hab
    exact (Nat.max_eq_right (by omega)).symm

theorem meta_new_poly {l mk : U64} {f : U32} {p : Bool} {m : scope_backend.Meta}
    (h : scope_backend.Meta.new l mk f p = ok m) : m.polymorphic = p := by
  unfold scope_backend.Meta.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem meta_combine_poly {a b : scope_backend.Meta} {binder : Bool} {f : U32}
    {m : scope_backend.Meta} (h : scope_backend.Meta.combine a b binder f = ok m) :
    m.polymorphic = (a.polymorphic || b.polymorphic) := by
  unfold scope_backend.Meta.combine at h
  obtain ⟨sm, hs, h⟩ := bind_eq_ok h
  cases sm with
  | inl _ =>
    cases binder <;>
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact meta_new_poly h
  | inr m' =>
    cases Result.ok_injective h
    split at hs
    · split at hs
      · split at hs
        · iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs; rfl
        · iterate 5 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs; rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs

/-! ### Scalars of the packed encoding -/

theorem free_sat_val : scope_backend.FREE_SAT = 127#u8 := by unfold scope_backend.FREE_SAT; rfl

theorem free_shift_val : scope_backend.FREE_SHIFT = 1#u8 := by unfold scope_backend.FREE_SHIFT; rfl

theorem flag_poly_eq : scope_backend.FLAG_POLY = ok 1#u8 := by unfold scope_backend.FLAG_POLY; rfl

theorem u_all_val : scope_backend.U_ALL.val = 2 ^ 32 - 1 := by
  unfold scope_backend.U_ALL; simp [core.num.U32.MAX, U32.rMax]

theorem u_all_wide : (scope_backend.U_ALL &&& 2147483648#u32) ≠ 0#u32 := by
  intro h
  have := congrArg UScalar.val h
  rw [UScalar.val_and, u_all_val] at this
  simp at this

theorem not_wide_mask : (~~~ 2147483648#u32 : U32) = 2147483647#u32 := by decide

/-- The free bound a packed cell stores inline (`PackedNode::inline_free`), saturating at
`FREE_SAT`. -/
def inlineFree (p : scope_backend.PackedNode) : U8 :=
  UScalar.wrapping_shr_UScalar p.flags scope_backend.FREE_SHIFT

theorem inline_free_eq (p : scope_backend.PackedNode) :
    scope_backend.PackedNode.inline_free p = ok (inlineFree p) := rfl

theorem polymorphic_eq (p : scope_backend.PackedNode) :
    scope_backend.PackedNode.polymorphic p = ok ((p.flags &&& 1#u8) != 0#u8) := by
  unfold scope_backend.PackedNode.polymorphic
  simp only [flag_poly_eq, lift, bind_ok]

theorem tryGet_of_arenaCell {α : Type} [ArenaRecord α] {a : verified_arena.Arena α} {i : Usize}
    {v : α} (h : arenaCell a i.val = some v) :
    verified_arena.Arena.try_get ArenaRecord.record a i = ok (some v) := by
  by_cases hex : ∃ o, verified_arena.Arena.try_get ArenaRecord.record a i = ok o
  · obtain ⟨o, ho⟩ := hex
    rw [ho, ← h, arenaCell_of_try_get ho]
  · unfold arenaCell at h
    have hi : i.val ≤ Usize.max := by scalar_tac
    simp only [hi, ↓reduceDIte] at h
    generalize_proofs p at h
    have hidx : Usize.ofNatCore i.val p = i := UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq p)
    simp [hidx, hex] at h

/-! ### Exact packed metadata -/

/-- The mask field `u` of a cell with a short loose bound: `U_ALL`, an exact inline mask below
`WIDE_BIT`, or a reference to a wide-mask slot holding an exact mask other than
`ALL_VARIABLES`. -/
def MaskEnc (s : scope_backend.Storage) (u : U32) (raw : RawTerm) : Prop :=
  u = scope_backend.U_ALL ∨
    ((u &&& 2147483648#u32) = 0#u32 ∧ MaskP (core.convert.num.FromU64U32.from u) raw.Occurs) ∨
    ((u &&& 2147483648#u32) ≠ 0#u32 ∧ u ≠ scope_backend.U_ALL ∧
      ∃ w : U64, arenaCell s.wide_masks (u &&& 2147483647#u32).val = some w ∧
        2 ^ 31 ≤ w.val ∧ w ≠ scope_backend.ALL_VARIABLES ∧ MaskP w raw.Occurs)

theorem MaskEnc.mono {s s' : scope_backend.Storage} {u : U32} {raw : RawTerm} (h : MaskEnc s u raw)
    (hw : ArenaExtends s.wide_masks s'.wide_masks) : MaskEnc s' u raw :=
  h.imp id (Or.imp id fun ⟨a, b, w, c, d, e, f⟩ => ⟨a, b, w, hw _ _ c, d, e, f⟩)

/-- The metadata fields of cell `e`, holding `p`, encode exact metadata for `raw`, and a cell not
marked polymorphic mentions only levels closed in `L`. Also carries the packed-record wire-format
invariants (`decodePacked`): wide loose bounds are `≥ u16::MAX`, wide masks are `≥ 2^31`,
unary kinds (`Bound`, `Free`, `Sort`, `Nat`, `Str`) leave `p.b = 0`, and empty-argument constants
(`raw = .const n []`) leave `p.b = 0`. -/
structure CellMetaOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) (e : U32)
    (p : scope_backend.PackedNode) (raw : RawTerm) : Prop where
  freeInline : inlineFree p < scope_backend.FREE_SAT → (inlineFree p).val = raw.freeBound
  freeSat : ¬ inlineFree p < scope_backend.FREE_SAT →
    ∃ f : U32, scope_backend.Storage.free_slow s e = ok f ∧ f.val = raw.freeBound ∧ 127 ≤ f.val
  short : p.rng ≠ core.num.U16.MAX → p.rng.val = raw.looseBound
  wideBound : p.rng = core.num.U16.MAX → (p.u &&& 2147483648#u32) ≠ 0#u32 ∧
    ∃ w : U64, arenaCell s.wide_masks (p.u &&& 2147483647#u32).val = some w ∧
      w.val = raw.looseBound ∧ core.num.U16.MAX.val ≤ w.val
  mask : p.rng ≠ core.num.U16.MAX → MaskEnc s p.u raw
  poly : (p.flags &&& 1#u8) = 0#u8 → raw.LevelsOK (LevelClosedA (arenaCell L))
  unaryB : (p.kind = .Bound ∨ p.kind = .Free ∨ p.kind = .Sort ∨ p.kind = .Nat ∨ p.kind = .Str) →
    p.b = 0#u32
  constEmpty : ∀ n, raw = .const n [] → p.b = 0#u32

/-- The saturated free-bound read of `Storage::meta_slow` is `Storage::free_slow`. -/
theorem free_bound_lookup_expect {s : scope_backend.Storage} {e : U32} {p : scope_backend.PackedNode}
    (hpwf : ArenaWF s.packed)
    (hc : arenaCell s.packed e.val = some p)
    (hsat : ¬ inlineFree p < scope_backend.FREE_SAT) :
    (do
      let o ← scope_backend.Storage.free_bound_lookup s e
      core.option.Option.expect o (toStr "missing saturated free bound")) =
      scope_backend.Storage.free_slow s e := by
  unfold scope_backend.Storage.free_bound_lookup scope_backend.Storage.free_slow
  simp only [lift, bind_ok]
  rw [hpwf.try_packed_uncached_eq (UScalar.cast .Usize e), cast_usize_val, hc]
  simp only [bind_ok, inline_free_eq, hsat, ↓reduceIte]
  split
  · rfl
  · simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok]
    split
    · rfl
    · split
      · rename_i hget _
        rw [Slice.getElem?_Usize_eq] at hget
        simp [core.option.Option.expect, hget]
      · rfl

/-- `Storage::meta_slow` reads exact metadata from a cell whose fields encode it. -/
theorem meta_slow_exact {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} {m : scope_backend.Meta}
    (hpwf : ArenaWF s.packed) (hwwf : ArenaWF s.wide_masks)
    (hc : arenaCell s.packed e.val = some p)
    (hm : CellMetaOK L s e p raw) (h : scope_backend.Storage.meta_slow s e p = ok m) :
    MetaExact m raw ∧ (m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))) := by
  unfold scope_backend.Storage.meta_slow at h
  simp only [inline_free_eq, bind_ok] at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  have hfv : f.val = raw.freeBound := by
    split at hf
    · rename_i hlt
      cases Result.ok_injective hf
      rw [core.convert.num.FromU32U8.from_val_eq]
      exact hm.freeInline hlt
    · rename_i hsat
      rw [free_bound_lookup_expect hpwf hc hsat] at hf
      obtain ⟨f', hf', hv, -⟩ := hm.freeSat hsat
      rw [hf'] at hf
      cases Result.ok_injective hf
      exact hv
  simp only [polymorphic_eq, bind_ok] at h
  have hpoly : ∀ (b : Bool) (m' : scope_backend.Meta), m'.polymorphic = ((p.flags &&& 1#u8) != 0#u8) →
      (m'.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))) := by
    intro _ m' hp hf0
    rw [hp] at hf0
    exact hm.poly (by simpa using hf0)
  obtain ⟨mt, hmt, h⟩ := bind_eq_ok h
  unfold scope_backend.PackedNode.decode_meta_tag at hmt
  simp only [wide_bit_eq, lift, bind_ok, not_wide_mask] at hmt
  split at hmt
  · rename_i hmax
    cases Result.ok_injective hmt
    simp only at h
    obtain ⟨w, hw', h⟩ := bind_eq_ok h
    obtain ⟨-, w0, hw0, hwv, -⟩ := hm.wideBound hmax
    have hcw := hwwf.arenaCell_of_wide_masks_uncached hw'
    rw [cast_usize_val, hw0] at hcw
    cases hcw
    exact ⟨meta_new_exact h hwv (MaskP.all _) hfv, hpoly true m (meta_new_poly h)⟩
  · rename_i hmax
    split at hmt
    · rename_i hall
      cases Result.ok_injective hmt
      simp only [lift, bind_ok] at h
      refine ⟨meta_new_exact h ?_ (MaskP.all _) hfv, hpoly true m (meta_new_poly h)⟩
      rw [u16_to_u64_val]; exact hm.short hmax
    · rename_i hall
      split at hmt
      · rename_i hz
        cases Result.ok_injective hmt
        simp only [lift, bind_ok] at h
        refine ⟨meta_new_exact h ?_ ?_ hfv, hpoly true m (meta_new_poly h)⟩
        · rw [u16_to_u64_val]; exact hm.short hmax
        · rcases hm.mask hmax with hu | ⟨-, hmk⟩ | ⟨hnz, -⟩
          · exact absurd hu hall
          · exact hmk
          · exact absurd hz hnz
      · rename_i hz
        cases Result.ok_injective hmt
        simp only [lift, bind_ok] at h
        obtain ⟨w, hw', h⟩ := bind_eq_ok h
        have hcw := hwwf.arenaCell_of_wide_masks_uncached hw'
        rw [cast_usize_val] at hcw
        refine ⟨meta_new_exact h ?_ ?_ hfv, hpoly true m (meta_new_poly h)⟩
        · rw [u16_to_u64_val]; exact hm.short hmax
        · rcases hm.mask hmax with hu | ⟨hz', -⟩ | ⟨-, -, w0, hw0, -, -, hmk⟩
          · exact absurd hu hall
          · exact absurd hz' hz
          · rw [hw0] at hcw; cases hcw; exact hmk

/-- `Storage::meta_at` reads exact metadata from a cell whose fields encode it. -/
theorem CellMetaOK.meta_at {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} {m : scope_backend.Meta}
    (hm : CellMetaOK L s e p raw)
    (hpwf : ArenaWF s.packed) (hwwf : ArenaWF s.wide_masks)
    (hc : arenaCell s.packed e.val = some p) (h : scope_backend.Storage.meta_at s e = ok m) :
    MetaExact m raw ∧ (m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))) := by
  unfold scope_backend.Storage.meta_at at h
  simp only [lift, bind_ok] at h
  obtain ⟨p', hp', h⟩ := bind_eq_ok h
  have hc' := hpwf.arenaCell_of_packed_uncached hp'
  rw [cast_usize_val, hc] at hc'
  cases hc'
  unfold scope_backend.Storage.meta_from_packed at h
  simp only [inline_free_eq, wide_bit_eq, lift, bind_ok] at h
  split at h
  · rename_i hz
    split at h
    · rename_i hlt
      obtain ⟨ks, hks, h⟩ := bind_eq_ok h
      simp only [polymorphic_eq, bind_ok] at h
      cases Result.ok_injective h
      obtain ⟨hcl, hmk⟩ := classify_spec hks
      have hnmax : p.rng ≠ core.num.U16.MAX := fun hmax => (hm.wideBound hmax).1 hz
      refine ⟨⟨?_, fun _ => hm.short hnmax, fun hmax => absurd hmax hnmax, fun hmax => absurd hmax hnmax, fun _ => ?_, hcl,
        fun hk => ⟨hnmax, hmk hk⟩⟩, fun hf0 => hm.poly (by simpa using hf0)⟩
      · rw [core.convert.num.FromU32U8.from_val_eq]; exact hm.freeInline hlt
      · rcases hm.mask hnmax with hu | ⟨-, hmk'⟩ | ⟨hnz, -⟩
        · rw [hu] at hz; exact absurd hz u_all_wide
        · exact hmk'
        · exact absurd hz hnz
    · exact meta_slow_exact hpwf hwwf hc hm h
  · exact meta_slow_exact hpwf hwwf hc hm h


/-! ### The saturated free-bound tail -/

/-- The nonzero entry for cell `e` in the dense free-bound tail, which `Storage::free_slow` reads
before falling back to the sorted base table. -/
def tailBound (s : scope_backend.Storage) (e : Nat) : Option U32 :=
  if s.free_tail_base.val ≤ e then
    match s.free_tail.val[e - s.free_tail_base.val]? with
    | some b => if b = 0#u32 then none else some b
    | none => none
  else none

theorem free_slow_eq (s : scope_backend.Storage) (e : U32) :
    scope_backend.Storage.free_slow s e =
      match tailBound s e.val with
      | some b => ok b
      | none => (do
          let o ← scope_backend.Storage.free_bound_lookup_base s e
          core.option.Option.expect o (toStr "missing saturated free bound")) := by
  unfold scope_backend.Storage.free_slow tailBound
  simp only [lift, bind_ok]
  have hcs := Usize.checked_sub_bv_spec (UScalar.cast .Usize e) s.free_tail_base
  cases hsub : Usize.checked_sub (UScalar.cast .Usize e) s.free_tail_base with
  | none =>
    rw [hsub, cast_usize_val] at hcs
    simp only [show ¬ s.free_tail_base.val ≤ e.val by omega, ↓reduceIte]
  | some off =>
    rw [hsub] at hcs
    obtain ⟨hle, hoff, -⟩ := hcs
    rw [cast_usize_val] at hle hoff
    simp only [hle, ↓reduceIte, core.slice.Slice.get, core.slice.index.Usize.get, bind_ok,
      Slice.getElem?_Usize_eq, alloc.vec.Vec.deref, Slice.from_val, hoff]
    cases hget : s.free_tail.val[e.val - s.free_tail_base.val]? with
    | none => rfl
    | some b => by_cases hb : b = 0#u32 <;> simp [hb]

/-- `free_bound_lookup_base_loop` on a second storage, named apart from the loop under fixpoint
induction. -/
noncomputable def lookupLoopOn (s : scope_backend.Storage) (e : U32) (lo len : Usize) :
    Result (_root_.Sum U32 Unit) :=
  scope_backend.Storage.free_bound_lookup_base_loop s e lo len

theorem lookup_base_loop_mono {s s' : scope_backend.Storage} (hb : s'.free_bounds = s.free_bounds)
    (e : U32) :
    ∀ (lo len : Usize) (r : _root_.Sum U32 Unit),
      scope_backend.Storage.free_bound_lookup_base_loop s e lo len = ok r →
        lookupLoopOn s' e lo len = ok r := by
  partial_induct scope_backend.Storage.free_bound_lookup_base_loop
  intro loop ih lo len r h
  unfold lookupLoopOn
  rw [scope_backend.Storage.free_bound_lookup_base_loop, hb]
  dsimp only at h
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    rw [hi1, bind_ok]
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    rw [ha, bind_ok]
    obtain ⟨id, hid, h⟩ := bind_eq_ok h
    rw [hid, bind_ok]
    obtain ⟨bd, hbd, h⟩ := bind_eq_ok h
    rw [hbd, bind_ok]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ih _ _ _ h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      split at h
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        exact ih _ _ _ h
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        exact h
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    exact h

theorem lookup_base_mono {s s' : scope_backend.Storage} (hb : s'.free_bounds = s.free_bounds)
    {e : U32} {o : Option U32} (h : scope_backend.Storage.free_bound_lookup_base s e = ok o) :
    scope_backend.Storage.free_bound_lookup_base s' e = ok o := by
  unfold scope_backend.Storage.free_bound_lookup_base at h ⊢
  rw [hb]
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  rw [hlen, bind_ok]
  split at h
  · rename_i h0
    simp only [h0, ↓reduceIte]
    exact h
  · rename_i h0
    simp only [h0, ↓reduceIte]
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    have hr' := lookup_base_loop_mono hb e _ _ _ hr
    unfold lookupLoopOn at hr'
    rw [hr', bind_ok]
    exact h

/-- `Storage::free_slow` keeps its answer while the base table and the cell's tail entry stay. -/
theorem free_slow_mono {s s' : scope_backend.Storage} {e f : U32}
    (hb : s'.free_bounds = s.free_bounds) (ht : tailBound s' e.val = tailBound s e.val)
    (h : scope_backend.Storage.free_slow s e = ok f) : scope_backend.Storage.free_slow s' e = ok f := by
  rw [free_slow_eq] at h ⊢
  rw [ht]
  cases htb : tailBound s e.val with
  | some b => rw [htb] at h; exact h
  | none =>
    rw [htb] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    rw [lookup_base_mono hb ho, bind_ok]
    exact h

private theorem tail_push_val {v w : alloc.vec.Vec U32} {x : U32} (h : v.push x = ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · exact (vis_not_ok h).elim

private theorem tail_set_val {v : alloc.vec.Vec U32} {off : Usize} {x : U32}
    {r : U32 × (U32 → alloc.vec.Vec U32)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v off = ok r) :
    off.val < v.val.length ∧ (r.2 x).val = v.val.set off.val x := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold alloc.vec.Vec.index_usize at hy
  split at hy
  · exact (vis_not_ok hy).elim
  · rename_i z hz
    have hz' : v.val[off.val]? = some z := hz
    exact ⟨(List.getElem?_eq_some_iff.mp hz').1, by simp [alloc.vec.Vec.set_val_eq]⟩

private theorem usize_wrapping_sub_le (i n : Usize) (hi : n.val ≤ i.val) :
    (Usize.wrapping_sub i n).val = i.val - n.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hb : i.val ≤ Usize.max := by scalar_tac
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [show i.val + (UScalar.size .Usize - n.val) =
      (i.val - n.val) + UScalar.size .Usize by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- `Storage::record_free_bound` writes the saturated bound of the new cell `index` into the tail,
leaving every other storage field and the tail entries of the cells before `index` as they were. -/
theorem record_free_bound_spec {s s' : scope_backend.Storage} {index free : U32}
    (h : scope_backend.Storage.record_free_bound s index free = ok s')
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ index.val) (hnz : free ≠ 0#u32)
    (hmax : index.val < U32.max) :
    (∃ t b, s' = { s with free_tail := t, free_tail_base := b }) ∧
      (∀ e, e < index.val → tailBound s' e = tailBound s e) ∧
      tailBound s' index.val = some free ∧ s'.free_tail_base.val ≤ index.val ∧
      (s'.free_tail.val ≠ [] → (s.free_tail.val ≠ [] ∧ s'.free_tail_base = s.free_tail_base) ∨ s'.free_tail_base.val = index.val) ∧
      ((s.free_tail.val ≠ [] → s.free_tail_base.val + s.free_tail.val.length ≤ index.val) → s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ index.val + 1) := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold scope_backend.Storage.record_free_bound at h
  simp only [lift, bind_ok] at h
  have hcs := Usize.checked_sub_bv_spec (UScalar.cast .Usize index) s.free_tail_base
  -- the empty-tail branch of `record_free_bound_grow`
  have grow_empty : ∀ s1 : scope_backend.Storage, s1 = s → s.free_tail.val = [] →
      scope_backend.Storage.record_free_bound_grow s1 (UScalar.cast .Usize index) free = ok s' →
      (∃ t b, s' = { s with free_tail := t, free_tail_base := b }) ∧
        (∀ e, e < index.val → tailBound s' e = tailBound s e) ∧
        tailBound s' index.val = some free ∧ s'.free_tail_base.val ≤ index.val ∧
        (s'.free_tail.val ≠ [] → (s.free_tail.val ≠ [] ∧ s'.free_tail_base = s.free_tail_base) ∨ s'.free_tail_base.val = index.val) ∧
        ((s.free_tail.val ≠ [] → s.free_tail_base.val + s.free_tail.val.length ≤ index.val) → s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ index.val + 1) := by
    intro s1 hs1 hemp hg
    subst hs1
    unfold scope_backend.Storage.record_free_bound_grow at hg
    simp only [alloc.vec.Vec.is_empty, hemp, List.isEmpty_nil, ↓reduceIte, bind_ok] at hg
    obtain ⟨v, hv, hg⟩ := bind_eq_ok hg
    cases Result.ok_injective hg
    have hvv := tail_push_val hv
    rw [hemp, List.nil_append] at hvv
    refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, by simp,
      fun _ => .inr (by simp), fun _ _ => by simp [hvv]⟩
    · unfold tailBound
      simp only [cast_usize_val, show ¬ index.val ≤ e by omega, ↓reduceIte, hemp]
      split <;> simp
    · unfold tailBound
      simp only [cast_usize_val, le_refl, ↓reduceIte, Nat.sub_self, hvv, List.getElem?_cons_zero, hnz]
  cases hsub : Usize.checked_sub (UScalar.cast .Usize index) s.free_tail_base with
  | none =>
    rw [hsub, cast_usize_val] at hcs
    rw [hsub] at h
    have hemp : s.free_tail.val = [] := by
      by_contra hne; have := hbase hne; omega
    exact grow_empty s rfl hemp h
  | some off =>
    rw [hsub] at hcs
    obtain ⟨hle, hoff, -⟩ := hcs
    rw [cast_usize_val] at hle hoff
    rw [hsub] at h
    simp only at h
    split at h
    · rename_i hlen
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      have hvv := tail_push_val hv
      have hlv : off.val = s.free_tail.val.length := by
        have := congrArg UScalar.val hlen; simpa using this
      refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, hle, fun _ => ?_, fun _ _ => ?_⟩
      rotate_left 2
      · by_cases hne : s.free_tail.val = []
        · right
          simp only
          rw [hne] at hlv
          simp at hlv
          omega
        · exact .inl ⟨hne, rfl⟩
      · simp only [hvv, List.length_append, List.length_singleton]
        omega
      · unfold tailBound
        simp only
        split
        · rw [hvv, List.getElem?_append_left (by omega)]
        · rfl
      · unfold tailBound
        simp only [hle, ↓reduceIte, hvv]
        rw [List.getElem?_append_right (by omega), show index.val - s.free_tail_base.val -
          s.free_tail.val.length = 0 by omega, List.getElem?_cons_zero]
        simp [hnz]
    · rename_i hlen
      split at h
      · rename_i hlt
        obtain ⟨r, hr, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        obtain ⟨hoffl, hset⟩ := tail_set_val (x := free) hr
        refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, hle,
          fun _ => .inl ⟨fun h0 => by simp [h0] at hoffl, rfl⟩, fun hpre _ => ?_⟩
        rotate_left 2
        · have := hpre (fun h0 => by simp [h0] at hoffl)
          simp only [hset, List.length_set]
          omega
        · unfold tailBound
          simp only
          split
          · rw [hset, List.getElem?_set_ne (by omega)]
          · rfl
        · unfold tailBound
          simp only [hle, ↓reduceIte, hset, ← hoff, List.getElem?_set_self hoffl]
          simp [hnz]
      · rename_i hlt
        unfold scope_backend.Storage.record_free_bound_grow at h
        simp only [alloc.vec.Vec.is_empty] at h
        by_cases hemp : s.free_tail.val = []
        · exact grow_empty s rfl hemp (by
            unfold scope_backend.Storage.record_free_bound_grow
            simpa [alloc.vec.Vec.is_empty] using h)
        · simp only [List.isEmpty_eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte, lift,
            bind_ok] at h
          have hlenv : s.free_tail.val.length < off.val := by
            have h1 : ¬ off.val = s.free_tail.val.length := fun he =>
              hlen (UScalar.eq_of_val_eq (by simpa using he))
            have h2 : ¬ off.val < s.free_tail.val.length := fun hl => hlt (by simpa using hl)
            omega
          have hws : (Usize.wrapping_sub (UScalar.cast .Usize index) s.free_tail_base).val = off.val := by
            rw [usize_wrapping_sub_le _ _ (by rw [cast_usize_val]; exact hle), cast_usize_val, hoff]
          have hwa : (Usize.wrapping_add (Usize.wrapping_sub (UScalar.cast .Usize index)
              s.free_tail_base) 1#usize).val = off.val + 1 :=
            by rw [usize_wrapping_add_val _ _ (by rw [hws]; simp; omega), hws]; rfl
          obtain ⟨v, hv, h⟩ := bind_eq_ok h
          have hvv : v.val = s.free_tail.val.resize (off.val + 1) 0#u32 := by
            have hsp := alloc.vec.Vec.resize_spec core.clone.CloneU32 s.free_tail
              (Usize.wrapping_add (Usize.wrapping_sub (UScalar.cast .Usize index) s.free_tail_base)
                1#usize) 0#u32 rfl
            rw [hv, WP.spec_ok] at hsp
            rw [hsp, hwa]
          obtain ⟨r, hr, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          obtain ⟨hoffl, hset⟩ := tail_set_val (x := free) hr
          rw [hws] at hoffl hset
          have hres : ∀ j, (s.free_tail.val.resize (off.val + 1) 0#u32)[j]? =
              if j < s.free_tail.val.length then s.free_tail.val[j]?
              else if j ≤ off.val then some 0#u32 else none := by
            intro j
            simp only [List.resize, ge_iff_le, Nat.zero_le, ↓reduceIte,
              List.take_of_length_le (show s.free_tail.val.length ≤ off.val + 1 by omega)]
            split
            · rw [List.getElem?_append_left (by omega)]
            · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
              split <;> split <;> first | rfl | omega
          have hlen' : (s.free_tail.val.resize (off.val + 1) 0#u32).length = off.val + 1 := by
            simp only [List.resize, ge_iff_le, Nat.zero_le, ↓reduceIte,
              List.take_of_length_le (show s.free_tail.val.length ≤ off.val + 1 by omega),
              List.length_append, List.length_replicate]
            omega
          refine ⟨⟨_, _, rfl⟩, fun e he => ?_, ?_, hle, fun _ => .inl ⟨hemp, rfl⟩,
            fun _ _ => by simp only [hset, List.length_set, hvv, hlen']; omega⟩
          · unfold tailBound
            simp only
            by_cases hbe : s.free_tail_base.val ≤ e
            · simp only [hbe, ↓reduceIte]
              rw [hset, List.getElem?_set_ne (by omega), hvv, hres]
              by_cases hj : e - s.free_tail_base.val < s.free_tail.val.length
              · simp only [hj, ↓reduceIte]
              · simp only [hj, ↓reduceIte, show e - s.free_tail_base.val ≤ off.val by omega,
                  List.getElem?_eq_none (show s.free_tail.val.length ≤ e - s.free_tail_base.val by omega)]
            · simp only [hbe, ↓reduceIte]
          · unfold tailBound
            simp only [hle, ↓reduceIte, hset, ← hoff, List.getElem?_set_self hoffl]
            simp [hnz]


/-! ### Keeping and writing cell metadata -/

/-- A cell's encoding stays exact while the wide masks only grow and its saturated free bound
reads the same. -/
theorem CellMetaOK.mono {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} (h : CellMetaOK L s e p raw)
    (hw : ArenaExtends s.wide_masks s'.wide_masks)
    (hf : ∀ f, scope_backend.Storage.free_slow s e = ok f → scope_backend.Storage.free_slow s' e = ok f) :
    CellMetaOK L s' e p raw where
  freeInline := h.freeInline
  freeSat hs := let ⟨f, hf1, hf2, hf3⟩ := h.freeSat hs; ⟨f, hf _ hf1, hf2, hf3⟩
  short := h.short
  wideBound hm := let ⟨hz, w, hw1, hw2, hw3⟩ := h.wideBound hm; ⟨hz, w, hw _ _ hw1, hw2, hw3⟩
  mask hm := (h.mask hm).mono hw
  poly := h.poly
  unaryB := h.unaryB
  constEmpty := h.constEmpty

private theorem u8_ext {x y : U8} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; cases h; rfl

/-- A flags byte packs a free bound below 128 above a one-bit flag. -/
theorem pack_toNat (x c : BitVec 8) (hx : x.toNat < 128) (hc : c.toNat < 2) :
    ((x.shiftLeft 1) ||| c).toNat = 2 * x.toNat + c.toNat := by
  change ((x <<< 1) ||| c).toNat = _
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (show x.toNat <<< 1 < 2 ^ 8 by rw [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 1) (show c.toNat < 2 ^ 1 by omega), Nat.shiftLeft_eq]
  omega

theorem pack_shr (x c : BitVec 8) (hx : x.toNat < 128) (hc : c.toNat < 2) :
    ((x.shiftLeft 1) ||| c).ushiftRight 1 = x := by
  apply BitVec.eq_of_toNat_eq
  change (((x.shiftLeft 1) ||| c) >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight, pack_toNat x c hx hc, Nat.shiftRight_eq_div_pow]
  omega

theorem pack_low (x c : BitVec 8) (hx : x.toNat < 128) (hc : c.toNat < 2) :
    (((x.shiftLeft 1) ||| c) &&& 1#8 = 0#8) ↔ c = 0#8 := by
  have h1 : (1#8 : BitVec 8).toNat = 1 := rfl
  have h0 : (0#8 : BitVec 8).toNat = 0 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, pack_toNat x c hx hc, h1, h0, Nat.and_one_is_mod] at this
    exact BitVec.eq_of_toNat_eq (by rw [h0]; omega)
  · intro h
    subst h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, pack_toNat x 0#8 hx (by rw [h0]; omega), h1, h0, Nat.and_one_is_mod]
    omega

private theorem flag_bits (x c : BitVec 8) (hx : x < 127) (hc : c = 0#8 ∨ c = 1#8) :
    ((x.shiftLeft 1) ||| c).ushiftRight 1 = x ∧ ((((x.shiftLeft 1) ||| c) &&& 1#8 = 0#8) ↔ c = 0#8) := by
  have hx' : x.toNat < 128 := by rw [BitVec.lt_def] at hx; simp at hx; omega
  have hc' : c.toNat < 2 := by rcases hc with rfl | rfl <;> decide
  exact ⟨pack_shr x c hx' hc', pack_low x c hx' hc'⟩

/-- `PackedNode::pack_flags`: the inline free bound is the free bound below `FREE_SAT` and
saturates at or above it; the low bit is the polymorphism flag. -/
theorem pack_flags_spec {poly : Bool} {free : U32} {fl : U8}
    (h : scope_backend.PackedNode.pack_flags poly free = ok fl) :
    (free.val < 127 → UScalar.wrapping_shr_UScalar fl scope_backend.FREE_SHIFT < scope_backend.FREE_SAT ∧
      (UScalar.wrapping_shr_UScalar fl scope_backend.FREE_SHIFT).val = free.val) ∧
    (127 ≤ free.val → ¬ UScalar.wrapping_shr_UScalar fl scope_backend.FREE_SHIFT < scope_backend.FREE_SAT) ∧
    ((fl &&& 1#u8) = 0#u8 ↔ poly = false) := by
  unfold scope_backend.PackedNode.pack_flags at h
  simp only [lift, bind_ok, free_sat_val, free_shift_val] at h
  simp only [free_sat_val, free_shift_val]
  have h127 : (core.convert.num.FromU32U8.from 127#u8).val = 127 := by
    rw [core.convert.num.FromU32U8.from_val_eq]; rfl
  split at h
  · rename_i hge
    have hge' : 127 ≤ free.val := by
      have := (UScalar.le_equiv _ _).mp hge
      omega
    cases Result.ok_injective h
    refine ⟨fun hlt => absurd hge' (by omega), fun _ => ?_, ?_⟩
    · cases poly <;> decide
    · cases poly <;> decide
  · rename_i hlt
    have hlt' : free.val < 127 := by
      have : ¬ (core.convert.num.FromU32U8.from 127#u8).val ≤ free.val := fun hle =>
        hlt ((UScalar.le_equiv _ _).mpr hle)
      omega
    cases Result.ok_injective h
    have h1 : (1#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 1 := by decide
    have hxv : (UScalar.cast .U8 free).val = free.val := by
      change (BitVec.setWidth 8 free.bv).toNat = free.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change free.val < _; omega)
    have hx : (UScalar.cast .U8 free).bv < 127#8 := by
      rw [BitVec.lt_def]
      change (UScalar.cast .U8 free).val < 127
      omega
    have hc : (core.convert.num.FromU8Bool.from poly).bv = 0#8 ∨
        (core.convert.num.FromU8Bool.from poly).bv = 1#8 := by
      cases poly
      · exact .inl rfl
      · exact .inr rfl
    obtain ⟨hshr, hlow⟩ := flag_bits _ _ hx hc
    have hfree : UScalar.wrapping_shr_UScalar
        (UScalar.wrapping_shl_UScalar (UScalar.cast .U8 free) 1#u8 ||| core.convert.num.FromU8Bool.from poly)
        1#u8 = UScalar.cast .U8 free := by
      apply u8_ext
      simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h1]
      exact hshr
    refine ⟨fun _ => ⟨?_, by rw [hfree, hxv]⟩, fun hge => absurd hge (by omega), ?_⟩
    · rw [hfree, UScalar.lt_equiv, hxv]; exact hlt'
    · have hand : ∀ y : U8, (y &&& 1#u8 = 0#u8 ↔ (y &&& 1#u8).bv = 0#8) := fun y =>
        ⟨fun h => by rw [h]; rfl, fun h => u8_ext (h.trans rfl)⟩
      rw [hand]
      simp only [UScalar.bv_and, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, h1]
      rw [show (1#u8 : U8).bv = 1#8 from rfl, hlow]
      cases poly <;> decide

/-- A mask below `WIDE_BIT` is stored inline: the `u32` cast keeps it and clears the wide bit. -/
theorem mask_inline {m : U64} (h : m.val < 2 ^ 31) :
    core.convert.num.FromU64U32.from (UScalar.cast .U32 m) = m ∧
      (UScalar.cast .U32 m &&& 2147483648#u32) = 0#u32 := by
  have hv : (UScalar.cast .U32 m).val = m.val := by
    change (BitVec.setWidth 32 m.bv).toNat = m.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by change m.val < _; omega)
  refine ⟨UScalar.eq_of_val_eq (by rw [core.convert.num.FromU64U32.from_val_eq, hv]), ?_⟩
  exact and_wide_zero (by rw [hv]; exact h)

/-- A wide slot reference `WIDE_BIT | idx` with `idx` below `WIDE_BIT - 1` is not `U_ALL`. -/
theorem wide_ref_spec {v : U32} (h : v.val < 2 ^ 31 - 1) :
    ((2147483648#u32 ||| v) &&& 2147483648#u32) ≠ 0#u32 ∧
      ((2147483648#u32 ||| v) &&& 2147483647#u32) = v ∧ (2147483648#u32 ||| v) ≠ scope_backend.U_ALL := by
  obtain ⟨hw, hl⟩ := wide_or_low (l := v) (by omega)
  refine ⟨hw, hl, fun he => ?_⟩
  have h2 : ((2147483648#u32 ||| v) &&& 2147483647#u32).val =
      (scope_backend.U_ALL &&& 2147483647#u32).val := by rw [he]
  rw [hl, UScalar.val_and, u_all_val] at h2
  simp at h2
  omega

/-! ### The term store invariant -/

/-- The handle a free-bound table entry `[handle, bound]` is for. -/
def boundId (a : Array U32 2#usize) : Nat := (a.val.getD 0 0#u32).val

/-- The free-bound tables `Storage` keeps for saturated cells: the base table `free_bounds` is sorted
strictly by handle and holds handles of the store, all below the dense tail's base while the tail is
in use; the dense tail `free_tail` ends within the store and has a nonzero entry for every saturated
cell at or above its base; and the shared prefix `base_len` lies within the store and below the tail. -/
structure FreeBoundsOK (s : scope_backend.Storage) : Prop where
  sorted : ∀ (i j : Nat) (a b : Array U32 2#usize), i < j → arenaCell s.free_bounds i = some a →
    arenaCell s.free_bounds j = some b → boundId a < boundId b
  inStore : ∀ (i : Nat) (a : Array U32 2#usize), arenaCell s.free_bounds i = some a → boundId a < termLen s
  belowTail : s.free_tail.val ≠ [] → ∀ (i : Nat) (a : Array U32 2#usize), arenaCell s.free_bounds i = some a →
    boundId a < s.free_tail_base.val
  tailEnd : s.free_tail.val ≠ [] → s.free_tail_base.val + s.free_tail.val.length ≤ termLen s
  tailSat : s.free_tail.val ≠ [] → ∀ (e : U32) (p : scope_backend.PackedNode),
    arenaCell s.packed e.val = some p → ¬ inlineFree p < scope_backend.FREE_SAT →
    s.free_tail_base.val ≤ e.val → ∃ b, tailBound s e.val = some b
  baseLen : s.base_len.val ≤ termLen s
  baseBelowTail : s.free_tail.val ≠ [] → s.base_len.val ≤ s.free_tail_base.val

/-- The term store over the level arena `L`: every handle below `termLen` decodes, every cell's
packed fields encode exact metadata for its decoding (`CellMetaOK`), every node mentions only levels
of `L`, the free-bound tail starts at a handle of the store, and the free-bound tables are well formed
(`FreeBoundsOK`). -/
structure TermStoreOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) : Prop where
  levelsWF : ArenaWF L
  store : TermStoreWF s
  decodes : ∀ e : U32, e.val < termLen s → ∃ raw, RawTermDenotes (termCell s) e raw
  cells : ∀ (e : U32) (p : scope_backend.PackedNode) (raw : RawTerm), arenaCell s.packed e.val = some p →
    RawTermDenotes (termCell s) e raw → CellMetaOK L s e p raw
  levelsIn : ∀ (e : Nat) (n : expr_ast.Node), termCell s e = some n →
    NodeLevelsOK (fun l => l.val < arenaLen L) n
  tailBase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s
  freeBounds : FreeBoundsOK s

theorem termCell_packed {s : scope_backend.Storage} {e : Nat} {x : expr_ast.Node}
    (h : termCell s e = some x) : ∃ p, arenaCell s.packed e = some p := by
  rw [termCell_eq] at h
  cases hp : arenaCell s.packed e with
  | none => rw [hp] at h; cases h
  | some p => exact ⟨p, rfl⟩

/-- `Storage::meta_at` reads exact metadata, and a cell it reads as not polymorphic mentions only
closed levels. -/
theorem TermStoreOK.meta {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (h : TermStoreOK L s) {e : U32} {m : scope_backend.Meta} {raw : RawTerm}
    (hm : scope_backend.Storage.meta_at s e = ok m) (hr : RawTermDenotes (termCell s) e raw) :
    MetaExact m raw ∧ (m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))) := by
  obtain ⟨x, hx⟩ := rawTermDenotes_cell hr
  obtain ⟨p, hp⟩ := termCell_packed hx
  exact (h.cells e p raw hp hr).meta_at h.store.packed h.store.wide_masks hp hm

theorem TermStoreOK.exact {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (h : TermStoreOK L s) {e : U32} {m : scope_backend.Meta} {raw : RawTerm}
    (hm : scope_backend.Storage.meta_at s e = ok m) (hr : RawTermDenotes (termCell s) e raw) :
    MetaExact m raw :=
  (h.meta hm hr).1

theorem TermStoreOK.poly {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (h : TermStoreOK L s) {e : U32} {m : scope_backend.Meta} {raw : RawTerm}
    (hm : scope_backend.Storage.meta_at s e = ok m) (hr : RawTermDenotes (termCell s) e raw) :
    m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)) :=
  (h.meta hm hr).2

theorem TermStoreOK.free {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (h : TermStoreOK L s) {e : U32} {m : scope_backend.Meta} {raw : RawTerm}
    (hm : scope_backend.Storage.meta_at s e = ok m) (hr : RawTermDenotes (termCell s) e raw) :
    m.free.val = raw.freeBound :=
  (h.exact hm hr).free

theorem RawOfNode.of_nodeSame {f : Nat → Option expr_ast.Node} {old node : expr_ast.Node}
    {raw : RawTerm} (hs : NodeSame old node) (h : RawOfNode f old raw) : RawOfNode f node raw := by
  cases old <;> cases node <;> simp only [NodeSame] at hs <;> simp only [RawOfNode] at h ⊢
  all_goals first
    | (subst hs; exact h)
    | (obtain ⟨rfl, rfl⟩ := hs; exact h)
    | (obtain ⟨rfl, rfl, rfl⟩ := hs; exact h)
    | (obtain ⟨rfl, hus⟩ := hs; rw [← hus]; exact h)
    | (rw [← hs]; exact h)

theorem NodeLevelsOK.of_nodeSame {P : U32 → Prop} {old node : expr_ast.Node} (hs : NodeSame old node)
    (h : NodeLevelsOK P node) : NodeLevelsOK P old := by
  cases old <;> cases node <;> simp only [NodeSame] at hs <;> simp only [NodeLevelsOK] at h ⊢
  all_goals first
    | (subst hs; exact h)
    | (obtain ⟨rfl, hus⟩ := hs; rw [hus]; exact h)

theorem rawOfNode_exists {nodes : Nat → Option expr_ast.Node} {node : expr_ast.Node} {len : Nat}
    (hcb : NodeChildrenBefore node len)
    (hdec : ∀ e : U32, e.val < len → ∃ raw, RawTermDenotes nodes e raw) :
    ∃ raw, RawOfNode nodes node raw := by
  cases node <;> simp only [NodeChildrenBefore] at hcb <;> simp only [RawOfNode]
  all_goals first
    | exact ⟨_, rfl⟩
    | (obtain ⟨ra, ha⟩ := hdec _ hcb.1
       obtain ⟨rb, hb⟩ := hdec _ hcb.2
       exact ⟨_, ra, rb, rfl, ha, hb⟩)
    | (obtain ⟨ra, ha⟩ := hdec _ hcb.1
       obtain ⟨rv, hv⟩ := hdec _ hcb.2.1
       obtain ⟨rb, hb⟩ := hdec _ hcb.2.2
       exact ⟨_, ra, rv, rb, rfl, ha, hv, hb⟩)
    | (obtain ⟨ra, ha⟩ := hdec _ hcb
       exact ⟨_, ra, rfl, ha⟩)

theorem rawOfNode_back {f g : Nat → Option expr_ast.Node} {node : expr_ast.Node} {len : Nat}
    {raw : RawTerm} (hx : ∀ i x, f i = some x → g i = some x) (hcb : NodeChildrenBefore node len)
    (hdec : ∀ e : U32, e.val < len → ∃ raw, RawTermDenotes f e raw)
    (h : RawOfNode g node raw) : RawOfNode f node raw := by
  have back : ∀ (e : U32) (r : RawTerm), e.val < len → RawTermDenotes g e r →
      RawTermDenotes f e r := fun e r he hr => by
    obtain ⟨r0, h0⟩ := hdec e he
    rw [hr.functional (h0.mono hx)]; exact h0
  cases node <;> simp only [NodeChildrenBefore] at hcb <;> simp only [RawOfNode] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨ra, rb, rfl, ha, hb⟩ := h
       exact ⟨ra, rb, rfl, back _ _ hcb.1 ha, back _ _ hcb.2 hb⟩)
    | (obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := h
       exact ⟨ra, rv, rb, rfl, back _ _ hcb.1 ha, back _ _ hcb.2.1 hv, back _ _ hcb.2.2 hb⟩)
    | (obtain ⟨ra, rfl, ha⟩ := h
       exact ⟨ra, rfl, back _ _ hcb ha⟩)

/-- A base free-bound lookup that answers names a table entry for the cell. -/
theorem lookup_loop_found {s : scope_backend.Storage} (e : U32) :
    ∀ (lo len : Usize) (r : _root_.Sum U32 Unit),
      scope_backend.Storage.free_bound_lookup_base_loop s e lo len = ok r →
        ∀ b, r = .inl b → ∃ i a, arenaCell s.free_bounds i = some a ∧ boundId a = e.val := by
  partial_induct scope_backend.Storage.free_bound_lookup_base_loop
  intro loop ih lo len r h b hb
  dsimp only at h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨id, hid, h⟩ := bind_eq_ok h
    obtain ⟨bd, _, h⟩ := bind_eq_ok h
    split at h
    · exact ih _ _ _ h b hb
    · split at h
      · exact ih _ _ _ h b hb
      · rename_i hlt hgt
        cases Result.ok_injective h
        refine ⟨_, a, arenaCell_of_index ha, ?_⟩
        have hv := array_index_usize_getElem? hid
        have hv' : a.val[0]? = some id := by simpa using hv
        have h0 : a.val.getD 0 0#u32 = id := by
          rw [List.getD_eq_getElem?_getD, hv']; rfl
        unfold boundId
        rw [h0]
        have h1 : ¬ id.val < e.val := fun hl => hlt ((UScalar.lt_equiv _ _).mpr hl)
        have h2 : ¬ e.val < id.val := fun hl => hgt ((UScalar.lt_equiv _ _).mpr hl)
        omega
  · cases Result.ok_injective h
    cases hb

/-- Reading a cell through `Index::index` answers the cell's value. -/
theorem arena_index_of_cell {α : Type} [ArenaRecord α]
    {a : verified_arena.Arena α} {i : Usize} {x : α}
    (h : arenaCell a i.val = some x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record a i = ok x := by
  have ht := tryGet_of_arenaCell h
  unfold verified_arena.Arena.try_get at ht
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [lift, bind_ok, alloc.sync.Arc.deref] at ht ⊢
  rw [ht]
  simp [core.option.Option.expect]

private theorem pair_index {a : Std.Array U32 2#usize} {i : Usize} (hi : i.val < 2) :
    Std.Array.index_usize a i = ok (a.val.getD i.val 0#u32) := by
  have hl : a.val.length = 2 := a.property
  unfold Std.Array.index_usize
  have hx : a[i]? = some (a.val[i.val]'(by omega)) := by
    change a.val[i.val]? = _
    exact List.getElem?_eq_getElem (by omega)
  rw [hx]
  simp [List.getD, List.getElem?_eq_getElem (show i.val < a.val.length by omega)]

/-- With the base table sorted by handle, the base lookup for a handle the table holds answers
that entry's bound. -/
theorem lookup_loop_complete {s : scope_backend.Storage} (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) (a b : Array U32 2#usize), i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b)
    {e : U32} {k : Nat} {a : Array U32 2#usize} (hk : arenaCell s.free_bounds k = some a)
    (hid : boundId a = e.val) :
    ∀ (n : Nat) (lo len : Usize), len.val - lo.val ≤ n → lo.val ≤ k → k < len.val →
      len.val ≤ arenaLen s.free_bounds →
      scope_backend.Storage.free_bound_lookup_base_loop s e lo len = ok (.inl (a.val.getD 1 0#u32)) := by
  have hmaxlen := hw.bounded
  intro n
  induction n with
  | zero => intro lo len hn hlo hkl _; omega
  | succ n ih =>
    intro lo len hn hlo hkl hlen
    rw [scope_backend.Storage.free_bound_lookup_base_loop]
    have hlt : lo < len := by
      have : lo.val < len.val := by omega
      exact (UScalar.lt_equiv _ _).mpr this
    simp only [hlt, ↓reduceIte, lift, bind_ok]
    have hsub : (Usize.wrapping_sub len lo).val = len.val - lo.val :=
      usize_wrapping_sub_le len lo (by omega)
    obtain ⟨q, hq, hqv, -⟩ := UScalar.div_bv_spec (Usize.wrapping_sub len lo) (y := 2#usize) (by simp)
    rw [hq, bind_ok]
    have hq2 : q.val = (len.val - lo.val) / 2 := by rw [hqv, hsub]; rfl
    have hmid : (Usize.wrapping_add lo q).val = lo.val + (len.val - lo.val) / 2 := by
      rw [usize_wrapping_add_val _ _ (by have := len.hBounds; scalar_tac), hq2]
    have hmidlt : lo.val + (len.val - lo.val) / 2 < arenaLen s.free_bounds := by omega
    obtain ⟨b, hb⟩ := hw.cells _ hmidlt
    erw [arena_index_of_cell (show arenaCell s.free_bounds (Usize.wrapping_add lo q).val = some b by
      rw [hmid]; exact hb), bind_ok]
    rw [pair_index (show (0#usize : Usize).val < 2 by decide), bind_ok,
      pair_index (show (1#usize : Usize).val < 2 by decide), bind_ok]
    have hbid : boundId b = (b.val.getD 0 0#u32).val := rfl
    by_cases hc : b.val.getD (0#usize : Usize).val 0#u32 < e
    · rw [ite_eq_left hc]
      have hcv : (b.val.getD 0 0#u32).val < e.val := (UScalar.lt_equiv _ _).mp hc
      have hmk : lo.val + (len.val - lo.val) / 2 < k := by
        by_contra hge
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt2 | heq
        · have := hsorted _ _ _ _ hlt2 hk hb; omega
        · subst heq; rw [hk] at hb; cases hb; omega
      have hval1 : (Usize.wrapping_add (Usize.wrapping_add lo q) 1#usize).val =
          lo.val + (len.val - lo.val) / 2 + 1 := by
        rw [usize_wrapping_add_val _ _ (by rw [hmid]; simp; omega), hmid]; rfl
      exact ih _ _ (by rw [hval1]; omega) (by rw [hval1]; omega) hkl hlen
    · rw [ite_eq_right hc]
      by_cases hc2 : b.val.getD (0#usize : Usize).val 0#u32 > e
      · rw [ite_eq_left hc2]
        have hcv : e.val < (b.val.getD 0 0#u32).val := (UScalar.lt_equiv _ _).mp hc2
        have hkm : k < lo.val + (len.val - lo.val) / 2 := by
          by_contra hge
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt2 | heq
          · have := hsorted _ _ _ _ hlt2 hb hk; omega
          · rw [← heq] at hk; rw [hk] at hb; cases hb; omega
        exact ih _ _ (by rw [hmid]; omega) hlo (by rw [hmid]; exact hkm) (by rw [hmid]; omega)
      · rw [ite_eq_right hc2]
        have h1 : ¬ (b.val.getD 0 0#u32).val < e.val := fun h => hc ((UScalar.lt_equiv _ _).mpr h)
        have h2 : ¬ e.val < (b.val.getD 0 0#u32).val := fun h => hc2 ((UScalar.lt_equiv _ _).mpr h)
        have hkeq : k = lo.val + (len.val - lo.val) / 2 := by
          rcases Nat.lt_trichotomy k (lo.val + (len.val - lo.val) / 2) with hlt2 | heq | hgt
          · have := hsorted _ _ _ _ hlt2 hk hb; omega
          · exact heq
          · have := hsorted _ _ _ _ hgt hb hk; omega
        subst hkeq
        rw [hk] at hb
        cases hb
        rfl

theorem lookup_base_found {s : scope_backend.Storage} {e f : U32}
    (h : scope_backend.Storage.free_bound_lookup_base s e = ok (some f)) :
    ∃ i a, arenaCell s.free_bounds i = some a ∧ boundId a = e.val := by
  unfold scope_backend.Storage.free_bound_lookup_base at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h
  · obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | inl b => exact lookup_loop_found e _ _ _ hr b rfl
    | inr _ => cases Result.ok_injective h

/-- Writing one fresh cell for `node`, whose children precede it, keeps `TermStoreOK` once the new
cell's fields encode exact metadata for the term the node decodes to. -/
theorem TermStoreOK.push_cell {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {i : U32} (hok : TermStoreOK L s) (hwf' : TermStoreWF s')
    (hx : TermArenasExtend s s') (hlen : termLen s' = termLen s + 1) (hi : i.val = termLen s)
    (hf : Found s' node i) (hcb : NodeChildrenBefore node (termLen s))
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node)
    (hfb : s'.free_bounds = s.free_bounds)
    (htail : ∀ e, e < termLen s → tailBound s' e = tailBound s e)
    (hbase : s'.free_tail.val ≠ [] → s'.free_tail_base.val ≤ termLen s')
    (hshape : s'.free_tail.val ≠ [] →
      (s.free_tail.val ≠ [] ∧ s'.free_tail_base = s.free_tail_base) ∨ s'.free_tail_base.val = termLen s)
    (hend : s'.free_tail.val ≠ [] → s'.free_tail_base.val + s'.free_tail.val.length ≤ termLen s + 1)
    (hbl : s'.base_len = s.base_len)
    (hnew : ∀ p raw, arenaCell s'.packed i.val = some p → RawOfNode (termCell s) node raw →
      CellMetaOK L s' i p raw) :
    TermStoreOK L s' := by
  have hcx := hx.cells
  obtain ⟨old, hold, hsame⟩ := hf
  have hdec0 := hok.decodes
  have hi_eq : ∀ e : U32, e.val = termLen s → e = i := fun e he =>
    UScalar.eq_of_val_eq (by rw [he, hi])
  refine ⟨hok.levelsWF, hwf', fun e he => ?_, fun e p raw hc hraw => ?_, fun e n hn => ?_, hbase, ?_⟩
  · by_cases heq : e.val = termLen s
    · obtain ⟨raw, hraw⟩ := rawOfNode_exists hcb hdec0
      have := hi_eq e heq
      subst this
      exact ⟨raw, found_raw ⟨old, hold, hsame⟩ (hraw.mono hcx)⟩
    · obtain ⟨raw, hraw⟩ := hdec0 e (by omega)
      exact ⟨raw, hraw.mono hcx⟩
  · by_cases heq : e.val = termLen s
    · have := hi_eq e heq
      subst this
      have hr := raw_inv hold hraw
      exact hnew p raw hc (rawOfNode_back hcx hcb hdec0 (RawOfNode.of_nodeSame hsame hr))
    · have hlt : e.val < termLen s := by
        have := ArenaWF.some_lt hwf'.packed hc
        simp only [termLen] at hlen heq ⊢
        omega
      obtain ⟨r0, h0⟩ := hdec0 e hlt
      rw [hraw.functional (h0.mono hcx)]
      obtain ⟨x, hx0⟩ := rawTermDenotes_cell h0
      obtain ⟨p0, hp0⟩ := termCell_packed hx0
      have := hx.packed _ _ hp0
      rw [hc] at this
      cases this
      exact (hok.cells e p r0 hp0 h0).mono hx.wide_masks
        (fun f hf => free_slow_mono hfb (htail e.val hlt) hf)
  · by_cases heq : e = termLen s
    · rw [heq, ← hi, hold] at hn
      cases hn
      exact NodeLevelsOK.of_nodeSame hsame hin
    · have hlt : e < termLen s := by
        have := termCell_some_lt hwf'.packed hn
        omega
      have hlt32 : e ≤ UScalar.cMax UScalarTy.U32 := by
        have := hok.store.packedBound
        have hU : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
        have hcm : UScalar.cMax UScalarTy.U32 = 4294967295 := by rfl
        simp only [termLen] at hlt this; omega
      have hv : (U32.ofNat e hlt32).val = e := by simp
      obtain ⟨r0, h0⟩ := hdec0 (U32.ofNat e hlt32) (by rw [hv]; exact hlt)
      obtain ⟨x, hx0⟩ := rawTermDenotes_cell h0
      rw [hv] at hx0
      have := hcx _ _ hx0
      rw [hn] at this
      cases this
      exact hok.levelsIn e _ hx0
  · obtain ⟨hsorted, hin, hbelow, -, hsat, hbl0, hbbt⟩ := hok.freeBounds
    refine ⟨fun i j a b hij ha hb => hsorted i j a b hij (hfb ▸ ha) (hfb ▸ hb),
      fun i a ha => by have := hin i a (hfb ▸ ha); omega,
      fun hne i a ha => ?_, fun hne => by have := hend hne; omega, fun hne e p hp hns hle => ?_,
      by rw [hbl]; omega, fun hne => ?_⟩
    · rcases hshape hne with ⟨h1, h2⟩ | h2
      · rw [h2]; exact hbelow h1 i a (hfb ▸ ha)
      · rw [h2]; exact hin i a (hfb ▸ ha)
    · by_cases heq : e.val = termLen s
      · have hie := hi_eq e heq
        subst hie
        obtain ⟨raw, hraw⟩ := rawOfNode_exists hcb hdec0
        obtain ⟨f, hf, -, -⟩ := (hnew p raw hp hraw).freeSat hns
        rw [free_slow_eq] at hf
        cases htb : tailBound s' e.val with
        | some b => exact ⟨b, rfl⟩
        | none =>
          rw [htb] at hf
          obtain ⟨o, ho, hf⟩ := bind_eq_ok hf
          cases o with
          | none => simp [core.option.Option.expect] at hf
          | some f' =>
            obtain ⟨i', a, ha, hid⟩ := lookup_base_found ho
            have := hin i' a (hfb ▸ ha)
            omega
      · have hlt : e.val < termLen s := by
          have := ArenaWF.some_lt hwf'.packed hp
          simp only [termLen] at hlen heq ⊢
          omega
        obtain ⟨r0, h0⟩ := hdec0 e hlt
        obtain ⟨x, hx0⟩ := rawTermDenotes_cell h0
        obtain ⟨p0, hp0⟩ := termCell_packed hx0
        have hpp := hx.packed _ _ hp0
        rw [hp] at hpp
        cases hpp
        rw [htail e.val hlt]
        rcases hshape hne with ⟨h1, h2⟩ | h2
        · exact hsat h1 e _ hp0 hns (by rw [← h2]; exact hle)
        · rw [h2] at hle; omega
    · rcases hshape hne with ⟨h1, h2⟩ | h2
      · rw [hbl, h2]; exact hbbt h1
      · rw [hbl, h2]; exact hbl0

/-- The term store invariant reads only the term arenas, the free-bound tables and the shared prefix length. -/
theorem TermStoreOK.congr {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    (hok : TermStoreOK L s) (hp : s'.packed = s.packed) (he : s'.extra = s.extra)
    (hl : s'.level_args = s.level_args) (hw : s'.wide_masks = s.wide_masks) (hn : s'.nats = s.nats)
    (hs : s'.strs = s.strs) (hfb : s'.free_bounds = s.free_bounds) (ht : s'.free_tail = s.free_tail)
    (hb : s'.free_tail_base = s.free_tail_base) (hbl : s'.base_len = s.base_len) : TermStoreOK L s' := by
  have hpt : packedTerm s' = packedTerm s := by
    funext q
    unfold packedTerm constLevels
    rw [he, hl, hn, hs]
  have hcell : termCell s' = termCell s := by
    funext i
    rw [termCell_eq, termCell_eq, hp, hpt]
  have hlen : termLen s' = termLen s := by simp only [termLen, hp]
  have hwf : TermStoreWF s' := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hok.store
    exact ⟨hp ▸ a1, he ▸ a2, hl ▸ a3, hw ▸ a4, hn ▸ a5, hs ▸ a6, hfb ▸ a7, hp ▸ a8,
      he ▸ hp ▸ a9, hn ▸ hp ▸ a10, hs ▸ hp ▸ a11, hl ▸ a12, hw ▸ a13⟩
  have htail : ∀ e, tailBound s' e = tailBound s e := fun e => by
    simp only [tailBound, ht, hb]
  refine ⟨hok.levelsWF, hwf, fun e he' => ?_, fun e p raw hc hraw => ?_, fun e n hn' => ?_,
    fun hne => ?_, ?_⟩
  · rw [hcell]; exact hok.decodes e (hlen ▸ he')
  · rw [hcell] at hraw
    rw [hp] at hc
    exact (hok.cells e p raw hc hraw).mono (hw ▸ ArenaExtends.refl _)
      (fun f hf => free_slow_mono hfb (htail _) hf)
  · rw [hcell] at hn'; exact hok.levelsIn e n hn'
  · rw [hb, hlen]; exact hok.tailBase (ht ▸ hne)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hok.freeBounds
    refine ⟨fun i j a b hij ha hb' => h1 i j a b hij (hfb ▸ ha) (hfb ▸ hb'),
      fun i a ha => hlen ▸ h2 i a (hfb ▸ ha), fun hne i a ha => hb ▸ h3 (ht ▸ hne) i a (hfb ▸ ha),
      fun hne => ?_, fun hne e p hp' hsat hge => ?_, by rw [hbl, hlen]; exact h6,
      fun hne => by rw [hbl, hb]; exact h7 (ht ▸ hne)⟩
    · rw [hb, ht, hlen]; exact h4 (ht ▸ hne)
    · rw [htail]; exact h5 (ht ▸ hne) e p (hp ▸ hp') hsat (hb ▸ hge)

end Layered.Terms

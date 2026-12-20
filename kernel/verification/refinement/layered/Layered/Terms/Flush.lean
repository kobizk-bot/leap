import Layered.Terms.MetaCell
import Layered.Nbe.TableHas

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

theorem inlineFree_le (p : scope_backend.PackedNode) : (inlineFree p).val ≤ 127 := by
  unfold inlineFree
  rw [free_shift_val]
  have key : ∀ b : BitVec 8, (b.ushiftRight 1).toNat ≤ 127 := by decide
  have hv : (UScalar.wrapping_shr_UScalar p.flags 1#u8).val =
      (p.flags.bv.ushiftRight ((1#u8).bv.toNat % 8)).toNat := by
    rw [UScalar.val, UScalar.wrapping_shr_UScalar_bv_eq]; rfl
  rw [hv]
  exact key _

theorem inlineFree_sat {p : scope_backend.PackedNode} :
    ¬ inlineFree p < scope_backend.FREE_SAT ↔ inlineFree p = scope_backend.FREE_SAT := by
  have h := inlineFree_le p
  rw [free_sat_val]
  constructor
  · intro hn
    apply UScalar.eq_of_val_eq
    have : ¬ (inlineFree p).val < 127 := fun hl => hn ((UScalar.lt_equiv _ _).mpr (by simpa using hl))
    simp; omega
  · intro he hl
    rw [he] at hl
    exact absurd hl (by decide)

theorem cast_u32_val {j : Usize} (h : j.val ≤ U32.max) : (UScalar.cast .U32 j).val = j.val := by
  have hU : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  rw [UScalar.cast_val_eq]
  have : j.val < 2 ^ UScalarTy.U32.numBits := by simp [UScalarTy.numBits]; omega
  exact Nat.mod_eq_of_lt this

private theorem usize_sub_val (i n : Usize) (hi : n.val ≤ i.val) :
    (Usize.wrapping_sub i n).val = i.val - n.val := by
  rw [Usize.wrapping_sub_val_eq]
  have hm : UScalar.size .Usize = Usize.max + 1 := by
    simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
    have hpos : 0 < 2 ^ Usize.numBits := by positivity
    omega
  have hb : i.val ≤ Usize.max := by scalar_tac
  have hn : n.val ≤ Usize.max := by scalar_tac
  rw [show i.val + (UScalar.size .Usize - n.val) = (i.val - n.val) + UScalar.size .Usize by omega]
  simp only [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cell_of_lt {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    (hw : ArenaWF a) {i : Nat} (hi : i < arenaLen a) : ∃ x, arenaCell a i = some x :=
  hw.cells i hi

/-- Entries sorted strictly by handle, all below `B`, number at most `B`. -/
theorem bounds_len_le {s : scope_backend.Storage} (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b)
    {B : Nat} (hB : ∀ i a, arenaCell s.free_bounds i = some a → boundId a < B) :
    arenaLen s.free_bounds ≤ B := by
  have hge : ∀ (i : Nat) a, arenaCell s.free_bounds i = some a → i ≤ boundId a := by
    intro i
    induction i with
    | zero => intro _ _; omega
    | succ i ih =>
      intro a ha
      have hlt := ArenaWF.some_lt hw ha
      obtain ⟨b, hb⟩ := cell_of_lt hw (show i < arenaLen s.free_bounds by omega)
      have h1 := hsorted i (i + 1) b a (by omega) hb ha
      have h2 := ih b hb
      omega
  by_contra hlt
  obtain ⟨a, ha⟩ := cell_of_lt hw (show B < arenaLen s.free_bounds by omega)
  have h1 := hge B a ha
  have h2 := hB B a ha
  omega

/-- The loop of `Storage::flush_free_tail`: from handle `j` up to `stop`, every saturated cell's tail
bound is appended to the base table as `[handle, bound]`, in increasing handle order. -/
theorem flush_loop_spec (start stop : Usize) :
    ∀ (s : scope_backend.Storage) (j : Usize) (s' : scope_backend.Storage),
      scope_backend.Storage.flush_free_tail_loop s start stop j = ok s' →
      ArenaWF s.free_bounds → ArenaWF s.packed → start.val ≤ j.val → stop.val ≤ U32.max →
      arenaLen s.free_bounds ≤ j.val →
      (∃ fb, s' = { s with free_bounds := fb }) ∧ ArenaWF s'.free_bounds ∧
      ArenaExtends s.free_bounds s'.free_bounds ∧
      (∀ (i : Nat) a, arenaLen s.free_bounds ≤ i → arenaCell s'.free_bounds i = some a →
        j.val ≤ boundId a ∧ boundId a < stop.val ∧
        s.free_tail.val[boundId a - start.val]? = some (a.val.getD 1 0#u32) ∧
        ∃ p, arenaCell s.packed (boundId a) = some p ∧ inlineFree p = scope_backend.FREE_SAT) ∧
      (∀ (i i' : Nat) a b, arenaLen s.free_bounds ≤ i → i < i' →
        arenaCell s'.free_bounds i = some a → arenaCell s'.free_bounds i' = some b → boundId a < boundId b) ∧
      (∀ (k : Nat) (p : scope_backend.PackedNode), j.val ≤ k → k < stop.val → arenaCell s.packed k = some p →
        inlineFree p = scope_backend.FREE_SAT →
          ∃ i a, arenaCell s'.free_bounds i = some a ∧ boundId a = k) := by
  have hU : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  have hUU := u32_max_le_usize_max
  partial_induct scope_backend.Storage.flush_free_tail_loop
  intro loop ih s j s' h hw hwp hj hstop hlen
  dsimp only at h
  split at h
  · rename_i hlt
    have hltv : j.val < stop.val := (UScalar.lt_equiv _ _).mp hlt
    obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
    have hcellj : arenaCell s.packed j.val = some pn := hwp.arenaCell_of_packed_uncached hpn
    obtain ⟨fi, hfi, h⟩ := bind_eq_ok h
    have hfi' : fi = inlineFree pn := Result.ok_injective (hfi.symm.trans (inline_free_eq pn))
    subst hfi'
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = j.val + 1 := by
      simp only [lift] at hi1
      rw [← Result.ok_injective hi1]
      exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by simp; omega)
    -- the step: either nothing, or the entry for `j` at the end of the table
    have hstep : (a = s.free_bounds ∧ inlineFree pn ≠ scope_backend.FREE_SAT) ∨
        (inlineFree pn = scope_backend.FREE_SAT ∧ ArenaWF a ∧ ArenaExtends s.free_bounds a ∧
          arenaLen a = arenaLen s.free_bounds + 1 ∧
          ∃ e, arenaCell a (arenaLen s.free_bounds) = some e ∧ boundId e = j.val ∧
            s.free_tail.val[j.val - start.val]? = some (e.val.getD 1 0#u32)) := by
      split at ha
      · rename_i hsat
        right
        obtain ⟨o1, ho1, ha⟩ := bind_eq_ok ha
        obtain ⟨bd, hbd, ha⟩ := bind_eq_ok ha
        obtain ⟨i2, hi2, ha⟩ := bind_eq_ok ha
        simp only [lift] at ho1 hi2
        have ho1v : o1.val = j.val - start.val := by
          rw [← Result.ok_injective ho1]; exact usize_sub_val _ _ hj
        have hi2v : i2.val = j.val := by
          rw [← Result.ok_injective hi2]; exact cast_u32_val (by omega)
        have hbdv := Layered.Nbe.vec_index hbd
        have hroom : arenaLen s.free_bounds < Usize.max := by omega
        obtain ⟨hw', hx, hlen', hnew, -⟩ := arena_push_wf hw hroom ha
        refine ⟨hsat, hw', hx, hlen', _, hnew, ?_, ?_⟩
        · simp [boundId, Std.Array.make, hi2v]
        · rw [← ho1v]; simpa [Std.Array.make] using hbdv
      · rename_i hsat
        cases Result.ok_injective ha
        exact .inl ⟨rfl, hsat⟩
    have hwa : ArenaWF a := by
      rcases hstep with ⟨rfl, -⟩ | ⟨-, hw', -⟩ <;> assumption
    have hlena : arenaLen a ≤ j.val + 1 := by
      rcases hstep with ⟨rfl, -⟩ | ⟨-, -, -, hl, -⟩ <;> omega
    obtain ⟨⟨fb, hfb⟩, hw2, hx2, hnew2, hsort2, hcomp2⟩ :=
      ih { s with free_bounds := a } i1 s' h hwa hwp (by rw [hi1v]; omega) hstop (by rw [hi1v]; exact hlena)
    simp only at hnew2 hsort2 hcomp2 hx2
    refine ⟨⟨fb, by rw [hfb]⟩, hw2, ?_, fun i e hi he => ?_, fun i i' e b hi hii he hb => ?_,
      fun k p hk hks hp hsat => ?_⟩
    · rcases hstep with ⟨rfl, -⟩ | ⟨-, -, hx, -⟩
      · exact hx2
      · exact hx.trans hx2
    · rcases hstep with ⟨rfl, -⟩ | ⟨sat, -, hx, hl, e0, he0, hid0, htail0⟩
      · obtain ⟨h1, h2, h3⟩ := hnew2 i e hi he
        exact ⟨by omega, h2, h3⟩
      · by_cases hia : i < arenaLen a
        · have hi0 : i = arenaLen s.free_bounds := by omega
          subst hi0
          rw [hx2 _ _ he0] at he
          cases he
          exact ⟨by omega, by omega, by rw [hid0]; exact htail0, pn, by rw [hid0]; exact hcellj, sat⟩
        · obtain ⟨h1, h2, h3⟩ := hnew2 i e (by omega) he
          exact ⟨by omega, h2, h3⟩
    · rcases hstep with ⟨rfl, -⟩ | ⟨-, -, hx, hl, e0, he0, hid0, -⟩
      · exact hsort2 i i' e b hi hii he hb
      · by_cases hia : i < arenaLen a
        · have hi0 : i = arenaLen s.free_bounds := by omega
          subst hi0
          rw [hx2 _ _ he0] at he
          cases he
          have := (hnew2 i' b (by omega) hb).1
          omega
        · exact hsort2 i i' e b (by omega) hii he hb
    · by_cases hkj : k = j.val
      · subst hkj
        rw [hcellj] at hp
        cases hp
        rcases hstep with ⟨-, hns⟩ | ⟨-, -, -, -, e0, he0, hid0, -⟩
        · exact absurd hsat hns
        · exact ⟨_, e0, hx2 _ _ he0, hid0⟩
      · exact hcomp2 k p (by omega) hks hp hsat
  · rename_i hge
    cases Result.ok_injective h
    have hgev : stop.val ≤ j.val := by
      have := (UScalar.lt_equiv j stop).not.mp hge
      omega
    refine ⟨⟨s.free_bounds, rfl⟩, hw, fun _ _ h => h, fun i e hi he => ?_, fun i i' e b hi _ he _ => ?_,
      fun k p hk hks _ _ => by omega⟩
    · have := ArenaWF.some_lt hw he; omega
    · have := ArenaWF.some_lt hw he; omega

private theorem usize_min_val_fl (x y : Usize) :
    (core.cmp.impls.OrdUsize.min x y).val = min x.val y.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases hlt : y < x
  · simp only [hlt, ↓reduceIte]
    have : y.val < x.val := hlt
    omega
  · simp only [hlt, ↓reduceIte]
    have : x.val ≤ y.val := Nat.le_of_not_lt hlt
    omega

/-- With the base table sorted by handle, the base lookup for a handle the table holds answers that
entry's bound. -/
theorem lookup_base_complete {s : scope_backend.Storage} (hw : ArenaWF s.free_bounds)
    (hsorted : ∀ (i j : Nat) a b, i < j → arenaCell s.free_bounds i = some a →
      arenaCell s.free_bounds j = some b → boundId a < boundId b)
    {e : U32} {k : Nat} {a} (hk : arenaCell s.free_bounds k = some a) (hid : boundId a = e.val) :
    scope_backend.Storage.free_bound_lookup_base s e = ok (some (a.val.getD 1 0#u32)) := by
  unfold scope_backend.Storage.free_bound_lookup_base
  have hkl := ArenaWF.some_lt hw hk
  obtain ⟨len, hlen⟩ : ∃ len, verified_arena.Arena.len s.free_bounds = ok len := by
    unfold verified_arena.Arena.len
    simp [alloc.sync.Arc.deref, lift, storage.Base.impl.len]
  have hlv := arena_len_of_bounded hw.bounded hlen
  rw [hlen, bind_ok]
  have hne : ¬ len = 0#usize := by
    intro h0
    subst h0
    simp at hlv
    omega
  simp only [hne, ↓reduceIte]
  rw [lookup_loop_complete hw hsorted hk hid len.val 0#usize len (by simp) (by simp) (by omega) (by omega),
    bind_ok]

private theorem tailBound_some {s : scope_backend.Storage} {e : Nat} {b : U32} (h : tailBound s e = some b) :
    s.free_tail_base.val ≤ e ∧ s.free_tail.val[e - s.free_tail_base.val]? = some b := by
  unfold tailBound at h
  split at h
  · rename_i hle
    refine ⟨hle, ?_⟩
    split at h
    · rename_i b' hb'
      split at h
      · cases h
      · cases h; exact hb'
    · cases h
  · cases h

/-- `Storage::flush_free_tail` moves every saturated cell's tail bound into the sorted base table and
empties the tail, keeping `TermStoreOK`; it touches only the free-bound fields. -/
theorem flush_free_tail_spec {L : verified_arena.Arena level_ast.Univ} {s s1 : scope_backend.Storage}
    (hok : TermStoreOK L s) (h : scope_backend.Storage.flush_free_tail s = ok s1) :
    (∃ fb ft ftb, s1 = { s with free_bounds := fb, free_tail := ft, free_tail_base := ftb }) ∧
    s1.free_tail.val = [] ∧ TermStoreOK L s1 := by
  unfold scope_backend.Storage.flush_free_tail at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hbEq : b = s.free_tail.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hb
    exact (Result.ok_injective hb).symm
  subst hbEq
  by_cases he : s.free_tail.val.isEmpty = true
  · simp only [he, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ⟨⟨_, _, _, rfl⟩, List.isEmpty_iff.mp he, hok⟩
  have heFalse : s.free_tail.val.isEmpty = false := Bool.eq_false_iff.mpr he
  simp only [heFalse, Bool.false_eq_true, ↓reduceIte] at h
  have hne : s.free_tail.val ≠ [] := fun h0 => he (by rw [h0]; rfl)
  have hwf := hok.store
  have hfb := hok.freeBounds
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  have hiv : i.val = termLen s := arena_len_of_bounded hwf.packed.bounded hi
  simp only [lift, bind_ok] at h
  obtain ⟨s', hs', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hte := hfb.tailEnd hne
  have hlenmax : termLen s ≤ Usize.max := hwf.packed.bounded
  have hl : (alloc.vec.Vec.len s.free_tail).val = s.free_tail.val.length := by simp [alloc.vec.Vec.len]
  have hstopv : (core.cmp.impls.OrdUsize.min i
      (Usize.wrapping_add s.free_tail_base (alloc.vec.Vec.len s.free_tail))).val =
      s.free_tail_base.val + s.free_tail.val.length := by
    rw [usize_min_val_fl, Leap.Refinement.Models.usize_wrapping_add_val _ _ (by omega), hiv, hl]
    omega
  have hpb : termLen s ≤ U32.max := hwf.packedBound
  have hfl := bounds_len_le hwf.free_bounds hfb.sorted (fun i a ha => hfb.belowTail hne i a ha)
  obtain ⟨⟨fb, rfl⟩, hfw, hfx, hnew, hnsort, hcomp⟩ :=
    flush_loop_spec _ _ s _ s' hs' hwf.free_bounds hwf.packed (le_refl _) (by rw [hstopv]; omega) hfl
  dsimp only at hfw hfx hnew hnsort hcomp
  rw [hstopv] at hnew hcomp
  have hold : ∀ i a, i < arenaLen s.free_bounds → arenaCell fb i = some a →
      arenaCell s.free_bounds i = some a := by
    intro i a hi ha
    obtain ⟨a0, ha0⟩ := cell_of_lt hwf.free_bounds hi
    rw [hfx _ _ ha0] at ha
    rw [ha0, ha]
  have hsorted' : ∀ (i j : Nat) a b, i < j → arenaCell fb i = some a → arenaCell fb j = some b →
      boundId a < boundId b := by
    intro i j a b hij ha hb
    by_cases hj : j < arenaLen s.free_bounds
    · exact hfb.sorted i j a b hij (hold i a (by omega) ha) (hold j b hj hb)
    · by_cases hi : i < arenaLen s.free_bounds
      · have h1 := hfb.belowTail hne i a (hold i a hi ha)
        have h2 := (hnew j b (by omega) hb).1
        omega
      · exact hnsort i j a b (by omega) hij ha hb
  refine ⟨⟨fb, _, _, rfl⟩, rfl, ⟨hok.levelsWF,
    ⟨hwf.packed, hwf.extra, hwf.level_args, hwf.wide_masks, hwf.nats, hwf.strs, hfw, hwf.packedBound,
      hwf.extraLe, hwf.natsLe, hwf.strsLe, hwf.levelArgsBound, hwf.wideMasksBound⟩,
    hok.decodes, fun e p raw hc hraw => ?_, hok.levelsIn, fun h0 => (h0 rfl).elim,
    ⟨hsorted', fun i a ha => ?_, fun h0 => (h0 rfl).elim, fun h0 => (h0 rfl).elim,
      fun h0 => (h0 rfl).elim, hfb.baseLen, fun h0 => (h0 rfl).elim⟩⟩⟩
  · have hm := hok.cells e p raw hc hraw
    refine ⟨hm.freeInline, fun hs => ?_, hm.short, hm.wideBound, hm.mask, hm.poly, hm.unaryB, hm.constEmpty⟩
    obtain ⟨f, hf, hf2, hf3⟩ := hm.freeSat hs
    refine ⟨f, ?_, hf2, hf3⟩
    rw [free_slow_eq] at hf ⊢
    have htb1 : tailBound { s with free_bounds := fb, free_tail := alloc.vec.Vec.new U32, free_tail_base := core.num.Usize.MAX } e.val = none := by
      simp [tailBound, alloc.vec.Vec.new]
    rw [htb1]
    suffices hlk : scope_backend.Storage.free_bound_lookup_base { s with free_bounds := fb, free_tail := alloc.vec.Vec.new U32, free_tail_base := core.num.Usize.MAX } e = ok (some f) by
      rw [hlk, bind_ok]
      rfl
    cases htb : tailBound s e.val with
    | some bd =>
      rw [htb] at hf
      cases Result.ok_injective hf
      obtain ⟨hle, hget⟩ := tailBound_some htb
      have hlt : e.val - s.free_tail_base.val < s.free_tail.val.length :=
        (List.getElem?_eq_some_iff.mp hget).1
      obtain ⟨k, a, hka, hida⟩ := hcomp e.val p hle (by omega) hc (inlineFree_sat.mp hs)
      have hkge : arenaLen s.free_bounds ≤ k := by
        by_contra hlt2
        have := hfb.belowTail hne k a (hold k a (by omega) hka)
        omega
      obtain ⟨-, -, htail, -⟩ := hnew k a hkge hka
      rw [hida, hget] at htail
      cases htail
      exact lookup_base_complete hfw hsorted' hka hida
    | none =>
      rw [htb] at hf
      obtain ⟨o, ho, hf⟩ := bind_eq_ok hf
      obtain ⟨k, a, hka, hida⟩ : ∃ k a, arenaCell s.free_bounds k = some a ∧ boundId a = e.val := by
        cases o with
        | none => simp [core.option.Option.expect] at hf
        | some f' => exact lookup_base_found ho
      rw [lookup_base_complete hwf.free_bounds hfb.sorted hka hida] at ho
      cases Result.ok_injective ho
      simp only [core.option.Option.expect] at hf
      cases Result.ok_injective hf
      exact lookup_base_complete hfw hsorted' (hfx _ _ hka) hida
  · by_cases hi : i < arenaLen s.free_bounds
    · exact hfb.inStore i a (hold i a hi ha)
    · have h1 := (hnew i a (by omega) ha).2.1
      change boundId a < termLen s
      omega

/-- Flushing keeps materialized rows and only appends rows for saturated packed nodes. -/
theorem flush_free_tail_columns {L : verified_arena.Arena level_ast.Univ}
    {s out : scope_backend.Storage} (store : TermStoreOK L s)
    (call : scope_backend.Storage.flush_free_tail s = .ok out) :
    ArenaExtends s.free_bounds out.free_bounds ∧
    ∀ i row, arenaLen s.free_bounds ≤ i → arenaCell out.free_bounds i = some row →
      ∃ p, arenaCell s.packed (boundId row) = some p ∧ inlineFree p = scope_backend.FREE_SAT := by
  unfold scope_backend.Storage.flush_free_tail at call
  simp only [alloc.vec.Vec.is_empty, bind_ok] at call
  split at call
  · cases Result.ok_injective call
    exact ⟨fun _ _ h => h, fun i row past h => (Nat.not_lt_of_ge past (store.store.free_bounds.some_lt h)).elim⟩
  · rename_i nonempty
    have nonempty : s.free_tail.val ≠ [] := by
      intro nil
      exact nonempty (by rw [nil]; rfl)
    obtain ⟨len, measured, call⟩ := bind_eq_ok call
    simp only [lift, bind_ok] at call
    obtain ⟨flushed, loop, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have size := arena_len_of_bounded store.store.packed.bounded measured
    have within := bounds_len_le store.store.free_bounds store.freeBounds.sorted
      (store.freeBounds.belowTail nonempty)
    have cap : (core.cmp.impls.OrdUsize.min len
        (Usize.wrapping_add s.free_tail_base (alloc.vec.Vec.len s.free_tail))).val ≤ U32.max := by
      rw [usize_min_val_fl, size]
      exact (Nat.min_le_left _ _).trans store.store.packedBound
    obtain ⟨_, _, extends_, new, _, _⟩ :=
      flush_loop_spec _ _ _ _ _ loop store.store.free_bounds store.store.packed (Nat.le_refl _) cap within
    exact ⟨extends_, fun i row past read => (new i row past read).2.2.2⟩

private theorem freeBoundsRowEq {a b : Array U32 2#usize} (key : boundId a = boundId b)
    (value : a.val.getD 1 0#u32 = b.val.getD 1 0#u32) : a = b := by
  apply Std.Array.ext
  have al : a.val.length = 2 := a.property
  have bl : b.val.length = 2 := b.property
  apply List.ext_getElem (al.trans bl.symm)
  intro i hi hj
  have indices : i = 0 ∨ i = 1 := by omega
  rcases indices with rfl | rfl
  · unfold boundId at key
    apply UScalar.eq_of_val_eq
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using key
  · simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some] using value

private theorem freeBoundsRowOfSaturated {L : verified_arena.Arena level_ast.Univ}
    {s : scope_backend.Storage} (store : TermStoreOK L s) (empty : s.free_tail.val = [])
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm}
    (read : arenaCell s.packed e.val = some p) (sat : inlineFree p = scope_backend.FREE_SAT)
    (denotes : RawTermDenotes (termCell s) e raw) :
    ∃ i row, arenaCell s.free_bounds i = some row ∧ boundId row = e.val ∧
      (row.val.getD 1 0#u32).val = raw.freeBound := by
  obtain ⟨v, lookup, val, _⟩ := (store.cells e p raw read denotes).freeSat (inlineFree_sat.mpr sat)
  rw [free_slow_eq] at lookup
  have absent : tailBound s e.val = none := by simp [tailBound, empty]
  rw [absent] at lookup
  obtain ⟨o, base, lookup⟩ := bind_eq_ok lookup
  cases o with
  | none => simp [core.option.Option.expect] at lookup
  | some value =>
    obtain ⟨i, row, cell, id⟩ := lookup_base_found base
    have known := lookup_base_complete store.store.free_bounds store.freeBounds.sorted cell id
    rw [known] at base
    cases Result.ok_injective base
    simp only [core.option.Option.expect] at lookup
    cases Result.ok_injective lookup
    exact ⟨i, row, cell, id, val⟩

private theorem eqOfStrictOrderAndMem {α : Type} (key : α → Nat) {a b : List α}
    (ha : a.Pairwise (fun x y => key x < key y)) (hb : b.Pairwise (fun x y => key x < key y))
    (hm : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact False.elim (List.not_mem_nil ((hm y).mpr (List.mem_cons_self ..)))
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim (List.not_mem_nil ((hm x).mp (List.mem_cons_self ..)))
    | cons y ys =>
      obtain ⟨firstX, tailX⟩ := List.pairwise_cons.mp ha
      obtain ⟨firstY, tailY⟩ := List.pairwise_cons.mp hb
      have head : x = y := by
        by_contra diff
        have hx := (List.mem_cons.mp ((hm x).mp (List.mem_cons_self ..))).resolve_left diff
        have hy := (List.mem_cons.mp ((hm y).mpr (List.mem_cons_self ..))).resolve_left (Ne.symm diff)
        exact (Nat.lt_asymm (firstX y hy) (firstY x hx))
      subst y
      congr 1
      apply ih tailX tailY
      intro z
      constructor
      · intro hz
        exact (List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem _ hz))).resolve_left
          (fun eq => (Nat.lt_irrefl _ (eq ▸ firstX z hz)))
      · intro hz
        exact (List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem _ hz))).resolve_left
          (fun eq => (Nat.lt_irrefl _ (eq ▸ firstY z hz)))

/-- The order and contents of the materialized rows are determined by the old materialized
rows and the metadata of the saturated nodes. -/
theorem flush_free_tail_values_eq {L L' : verified_arena.Arena level_ast.Univ}
    {s t out out' : scope_backend.Storage}
    (hs : TermStoreOK L s) (ht : TermStoreOK L' t)
    (packed : ∀ i, arenaCell t.packed i = arenaCell s.packed i)
    (cells : termCell t = termCell s) (bounds : t.free_bounds = s.free_bounds)
    (flushS : scope_backend.Storage.flush_free_tail s = .ok out)
    (flushT : scope_backend.Storage.flush_free_tail t = .ok out') :
    arenaVals out'.free_bounds = arenaVals out.free_bounds := by
  have transfer {A B : verified_arena.Arena level_ast.Univ} {x y x' y' : scope_backend.Storage}
      (hx : TermStoreOK A x) (hy : TermStoreOK B y)
      (hp : ∀ i, arenaCell y.packed i = arenaCell x.packed i) (hc : termCell y = termCell x)
      (hb : y.free_bounds = x.free_bounds)
      (fx : scope_backend.Storage.flush_free_tail x = .ok x')
      (fy : scope_backend.Storage.flush_free_tail y = .ok y') :
      ∀ i row, arenaCell x'.free_bounds i = some row → ∃ j, arenaCell y'.free_bounds j = some row := by
    obtain ⟨⟨_, _, _, shapeX⟩, emptyX, okX⟩ := flush_free_tail_spec hx fx
    obtain ⟨⟨_, _, _, shapeY⟩, emptyY, okY⟩ := flush_free_tail_spec hy fy
    obtain ⟨extendsX, newX⟩ := flush_free_tail_columns hx fx
    have extendsY := (flush_free_tail_columns hy fy).1
    intro i row read
    by_cases old : i < arenaLen x.free_bounds
    · obtain ⟨prior, found⟩ := hx.store.free_bounds.cells i old
      have same := Option.some.inj ((extendsX _ _ found).symm.trans read)
      subst row
      exact ⟨i, extendsY _ _ (hb.symm ▸ found)⟩
    · obtain ⟨node, p, sat⟩ := newX i row (Nat.le_of_not_gt old) read
      have fits := okX.freeBounds.inStore _ _ read
      have cap := okX.store.packedBound
      have max : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits, UScalarTy.numBits]
      let e := U32.ofNatCore (boundId row) ((Nat.lt_of_lt_of_le fits cap).trans max)
      have ev : e.val = boundId row := UScalar.ofNatCore_val_eq _
      obtain ⟨raw, denotes⟩ := okX.decodes e (ev.symm ▸ fits)
      have readX : arenaCell x'.packed e.val = some node := by rw [ev, shapeX]; exact p
      have readY : arenaCell y'.packed e.val = some node := by rw [ev, shapeY, hp]; exact p
      have sameCells : termCell y' = termCell x' := by
        rw [shapeY, shapeX]
        exact hc
      obtain ⟨j, other, readOther, idOther, valOther⟩ :=
        freeBoundsRowOfSaturated okY emptyY readY sat (sameCells.symm ▸ denotes)
      have id : boundId other = boundId row := idOther.trans ev
      obtain ⟨v, lookup, val, _⟩ :=
        (okX.cells e node raw readX denotes).freeSat (inlineFree_sat.mpr sat)
      have absent : tailBound x' e.val = none := by simp [tailBound, emptyX]
      rw [free_slow_eq, absent, lookup_base_complete okX.store.free_bounds okX.freeBounds.sorted read ev.symm,
        bind_ok] at lookup
      simp only [core.option.Option.expect] at lookup
      cases Result.ok_injective lookup
      have value : other.val.getD 1 0#u32 = row.val.getD 1 0#u32 :=
        UScalar.eq_of_val_eq (valOther.trans val.symm)
      exact ⟨j, (freeBoundsRowEq id value) ▸ readOther⟩
  have okX := (flush_free_tail_spec hs flushS).2.2
  have okY := (flush_free_tail_spec ht flushT).2.2
  have sorted {A : verified_arena.Arena level_ast.Univ} {x : scope_backend.Storage}
      (ok : TermStoreOK A x) : (arenaVals x.free_bounds).Pairwise (fun a b => boundId a < boundId b) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    exact ok.freeBounds.sorted i j _ _ lt
      (by rw [arenaCell_eq_vals ok.store.free_bounds, List.getElem?_eq_getElem hi])
      (by rw [arenaCell_eq_vals ok.store.free_bounds, List.getElem?_eq_getElem hj])
  apply eqOfStrictOrderAndMem boundId (sorted okY) (sorted okX)
  intro row
  have reads {x : scope_backend.Storage} (wf : ArenaWF x.free_bounds) :
      row ∈ arenaVals x.free_bounds ↔ ∃ i, arenaCell x.free_bounds i = some row := by
    simp only [arenaCell_eq_vals wf, List.mem_iff_getElem?]
  rw [reads okY.store.free_bounds, reads okX.store.free_bounds]
  exact ⟨fun ⟨i, found⟩ => transfer ht hs (fun j => (packed j).symm) cells.symm bounds.symm flushT flushS i row found,
    fun ⟨i, found⟩ => transfer hs ht packed cells bounds flushS flushT i row found⟩

section

open Leap.Refinement.Models

private theorem arenaPushReturns {T : Type} [ArenaRecord T] {a : verified_arena.Arena T}
    (room : arenaLen a < Usize.max) (x : T) : ∃ a', verified_arena.Arena.push a x = .ok a' := by
  have roomTail : a.tail.val.length + 1 ≤ Usize.max := by change a.base.len.val + _ < _ at room; omega
  unfold verified_arena.Arena.push alloc.vec.Vec.push
  simp only [roomTail, decide_true, Bool.or_true, ↓reduceDIte, bind_ok]
  exact ⟨_, rfl⟩

private theorem freezeFlushLoopReturns (s : scope_backend.Storage) (first stop i : Usize)
    (packed : ArenaWF s.packed) (bounds : ArenaWF s.free_bounds)
    (lo : first.val ≤ i.val) (hiPacked : stop.val ≤ termLen s)
    (hiTail : stop.val ≤ first.val + s.free_tail.val.length)
    (hiWord : stop.val ≤ U32.max) (size : arenaLen s.free_bounds ≤ i.val) :
    ∃ out, scope_backend.Storage.flush_free_tail_loop s first stop i = .ok out := by
  by_cases before : i < stop
  · have before' : i.val < stop.val := before
    obtain ⟨p, found⟩ := packed.cells i.val (by change stop.val ≤ arenaLen s.packed at hiPacked; omega)
    have read : scope_backend.Storage.packed_uncached s i = .ok p :=
      packed.packed_uncached_of_arenaCell found
    rw [scope_backend.Storage.flush_free_tail_loop.eq_def, ite_eq_left before, read]
    simp only [bind_ok, inline_free_eq]
    let next := Usize.wrapping_add i 1#usize
    have cap := u32_max_le_usize_max
    have hv : next.val = i.val + 1 := by
      exact usize_wrapping_add_val _ _ (by change i.val + 1 ≤ Usize.max; omega)
    by_cases sat : inlineFree p = scope_backend.FREE_SAT
    · let n := Usize.wrapping_sub i first
      have nv : n.val = i.val - first.val := Leap.Refinement.Models.uscalar_wrapping_sub_val i first lo
      have hn : n.val < s.free_tail.val.length := by omega
      have idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.free_tail (Usize.wrapping_sub i first) =
          .ok s.free_tail.val[n.val] := by
        change s.free_tail.slice.index_usize n = _
        unfold Slice.index_usize
        rw [Slice.getElem?_Usize_eq]
        rw [show (s.free_tail.slice.val)[n.val]? = some s.free_tail.val[n.val] from
          List.getElem?_eq_getElem hn]
      let pair := Array.make 2#usize [UScalar.cast .U32 i, s.free_tail.val[n.val]]
      have room : arenaLen s.free_bounds < Usize.max := by omega
      obtain ⟨a, pushed⟩ := arenaPushReturns room pair
      obtain ⟨wf, _, len, _, _⟩ := arena_push_wf bounds room pushed
      simp only [sat, ↓reduceIte, lift, bind_ok, idx]
      have wrote : verified_arena.Arena.push s.free_bounds
          (Array.make 2#usize [UScalar.cast .U32 i, s.free_tail.val[n.val]]) = .ok a := pushed
      simp only [wrote, bind_ok]
      exact freezeFlushLoopReturns {s with free_bounds := a} first stop next packed wf
        (by omega) hiPacked hiTail hiWord (by change arenaLen a ≤ next.val; omega)
    · simp only [sat, ↓reduceIte, lift, bind_ok]
      exact freezeFlushLoopReturns s first stop next packed bounds (by omega) hiPacked hiTail hiWord (by omega)
  · rw [scope_backend.Storage.flush_free_tail_loop.eq_def, ite_eq_right before]
    exact ⟨s, rfl⟩
termination_by stop.val - i.val
decreasing_by
  all_goals dsimp [next] at hv; omega

theorem flush_free_tail_returns {L : verified_arena.Arena level_ast.Univ}
    {s : scope_backend.Storage} (store : TermStoreOK L s) :
    ∃ out, scope_backend.Storage.flush_free_tail s = .ok out := by
  unfold scope_backend.Storage.flush_free_tail
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  by_cases empty : s.free_tail.val.isEmpty = true
  · simp only [empty, ↓reduceIte]
    exact ⟨s, rfl⟩
  · have notNil : s.free_tail.val ≠ [] := fun nil => empty (by rw [nil]; rfl)
    rw [ite_eq_right empty]
    let len := Usize.wrapping_add s.packed.base.len (alloc.vec.Vec.len s.packed.tail)
    have packedBound : termLen s ≤ Usize.max := store.store.packed.bounded
    have hlen : verified_arena.Arena.len s.packed = .ok len := by
      simp [verified_arena.Arena.len, storage.Base.impl.len, alloc.sync.Arc.deref, lift, bind_ok, len]
    have lenVal : len.val = termLen s := arena_len_of_bounded packedBound hlen
    rw [hlen, bind_ok]
    let edge := Usize.wrapping_add s.free_tail_base (alloc.vec.Vec.len s.free_tail)
    let stop := core.cmp.impls.OrdUsize.min len edge
    have edgeBound := store.freeBounds.tailEnd notNil
    have edgeVal : edge.val = s.free_tail_base.val + s.free_tail.val.length := by
      exact usize_wrapping_add_val _ _ (by change s.free_tail_base.val + s.free_tail.val.length ≤ _; omega)
    have stopVal : stop.val = edge.val := by
      simp only [stop, core.cmp.impls.OrdUsize.min]
      split <;> first | rfl | rename_i hl; change ¬ edge.val < len.val at hl; omega
    have boundsLen := bounds_len_le store.store.free_bounds store.freeBounds.sorted
      (fun i a found => store.freeBounds.belowTail notNil i a found)
    have word : termLen s ≤ U32.max := store.store.packedBound
    obtain ⟨flushed, call⟩ := freezeFlushLoopReturns s s.free_tail_base stop s.free_tail_base
      store.store.packed store.store.free_bounds (Nat.le_refl _) (by omega) (by omega) (by omega) boundsLen
    simp only [lift, bind_ok]
    change (∃ o, Std.bind
      (scope_backend.Storage.flush_free_tail_loop s s.free_tail_base stop s.free_tail_base)
      (fun f => Result.ok { f with free_tail := alloc.vec.Vec.new U32, free_tail_base := core.num.Usize.MAX }) =
        Result.ok o)
    rw [call, Std.bind_ok]
    exact ⟨_, rfl⟩

end

end Layered.Terms

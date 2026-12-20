import Layered.Check.VerifierRewind
import Layered.Check.VerifierStart
import Layered.Stateful.DeclareRewindP

/-! Generated-run frames for level interning, `Terms.succ`, and `Terms.rewind` without requiring
`LevelMapBaseOK`: the level interner map is treated as an untrusted hint whose lookups are checked
against the well-formed level arena, and whose mutations keep `map.base.flat` and `map.leases`. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors Leap.Statement

namespace Layered.Check

private abbrev LevelMap := storage.Map level_ast.Univ U32
private abbrev LevelInterner := verified_interner.Interner level_ast.Univ U32

/-- `storage.Map.insert` on the level interner map preserves `.flat` without `FlatBaseOK`. -/
theorem levelMap_insert_flatP {m m' : LevelMap} {key : level_ast.Univ} {value : U32}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.storage.Map.insert.Univ_U32_PairUnivU32 m key value).eval
      (Twin.Body.Kernel.storage.Map.insert.Univ_U32_PairUnivU32 m key value).entry q =
        .ok (m', rest)) :
    m'.flat = m.flat := by
  rw [Twin.Body.Kernel.storage.Map.insert.Univ_U32_PairUnivU32.eq_body] at run
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  cases s with
  | inl _ =>
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨fin, _⟩ := body_lift_ok run
    dsimp only at fin
    obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
    split at fin
    · obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin; rfl
    · obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin; rfl
  | inr m2 =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    dsimp only at hs
    split at hs
    · split at hs
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        cases Sum.inr.inj (Result.ok_injective hs); rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs

/-- `storage.Map.remove` on the level interner map preserves `.flat` without `FlatBaseOK`. -/
theorem levelMap_remove_flatP {m m' : LevelMap} {key : level_ast.Univ} {removed : Bool}
    {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_10 m key).eval
      (Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_10 m key).entry q =
        .ok ((removed, m'), rest)) :
    m'.flat = m.flat := by
  rw [Twin.Body.Kernel.storage.Map.remove.i3869475355.LeapRefinement.Host.Twin.Bodies.L000_10.eq_body] at run
  obtain ⟨step, choose, run⟩ := body_bind_lift_ok run
  cases step with
  | inr out =>
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    dsimp only at choose
    split at choose
    · split at choose
      · obtain ⟨⟨_, _⟩, _, choose⟩ := bind_eq_ok choose
        cases Sum.inr.inj (Result.ok_injective choose); rfl
      · cases Result.ok_injective choose
    · cases Result.ok_injective choose
  | inl _ =>
    obtain ⟨hit, _, _, run⟩ := body_bind_ok run
    by_cases found : hit = true
    · replace run := (body_dite_pos found).symm.trans run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, _, run⟩ := body_bind_ok run
      obtain ⟨fin, _⟩ := body_lift_ok run
      dsimp only at fin
      obtain ⟨⟨_, _⟩, _, fin⟩ := bind_eq_ok fin
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      split at fin
      · cases Result.ok_injective fin; rfl
      · obtain ⟨_, _, fin⟩ := bind_eq_ok fin
        obtain ⟨_, _, fin⟩ := bind_eq_ok fin
        cases Result.ok_injective fin; rfl
    · replace run := (body_dite_neg found).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      cases Result.ok_injective fin
      rfl

private theorem arc_exclusive_mut_base_eq {T : Type} {x : alloc.sync.Arc T}
    {m : T} {back : T → alloc.sync.Arc T}
    (call : verified_exclusive.arc_exclusive_mut x = .ok (m, back)) :
    m = alloc.sync.Arc.deref x ∧ ∀ y, alloc.sync.Arc.deref (back y) = y := by
  unfold verified_exclusive.arc_exclusive_mut at call
  rw [alloc.sync.Arc.get_mut.eq_source] at call
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0,
    core.option.Option.unwrapMut0T0] at call
  obtain ⟨rfl, rfl⟩ := call
  exact ⟨rfl, fun _ => rfl⟩

/-- `verified_interner.Interner.insert` on the level map preserves `.base.flat`, `.leases`, and `.private`
without requiring `LevelMapBaseOK`. -/
theorem levelInterner_insert_frameP {self out : LevelInterner} {key : level_ast.Univ} {value : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10
        self key value).eval
      (Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10
        self key value).entry q = .ok (out, rest)) :
    out.base.flat = self.base.flat ∧ out.leases = self.leases ∧ out.private = self.private := by
  unfold Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10 at run
  by_cases hp : self.private = true
  · replace run := (body_dite_pos hp).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨_, _, fin⟩ := bind_eq_ok fin
    cases Result.ok_injective fin
    exact ⟨rfl, rfl, rfl⟩
  · replace run := (body_dite_neg hp).symm.trans run
    obtain ⟨e, _, run⟩ := body_bind_lift_ok run
    by_cases hb : e = true
    · replace run := (body_dite_pos hb).symm.trans run
      by_cases hl : self.leases > 0#usize
      · replace run := (body_dite_pos hl).symm.trans run
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨_, _, fin⟩ := bind_eq_ok fin
        cases Result.ok_injective fin
        exact ⟨rfl, rfl, rfl⟩
      · replace run := (body_dite_neg hl).symm.trans run
        obtain ⟨⟨m, back⟩, _, hex, run⟩ := body_bind_ok run
        have hexSrc := arc_exclusive_mut_transfer .levelInterner legal hex
        obtain ⟨hm, hback⟩ := arc_exclusive_mut_base_eq hexSrc
        obtain ⟨m', _, hins, run⟩ := body_bind_ok run
        have hflat := levelMap_insert_flatP hins
        obtain ⟨fin, _⟩ := body_lift_ok run
        cases Result.ok_injective fin
        refine ⟨?_, rfl, ?_⟩
        · change (alloc.sync.Arc.deref (back m')).flat = self.base.flat
          rw [hback m', hflat, hm]
          rfl
        · cases h : self.private <;> simp_all
    · replace run := (body_dite_neg hb).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨_, _, fin⟩ := bind_eq_ok fin
      cases Result.ok_injective fin
      exact ⟨rfl, rfl, rfl⟩

/-- `verified_interner.Interner.remove` on the level map preserves `.base.flat`, `.leases`, and `.private`
without requiring `LevelMapBaseOK`. -/
theorem levelInterner_remove_frameP {self out : LevelInterner} {key : level_ast.Univ} {removed : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_10
        self key).eval
      (Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_10
        self key).entry q = .ok ((removed, out), rest)) :
    out.base.flat = self.base.flat ∧ out.leases = self.leases ∧ out.private = self.private := by
  rw [Twin.Body.Kernel.verified_interner.Interner.remove.i704839353.LeapRefinement.Host.Twin.Bodies.L000_10.eq_body] at run
  obtain ⟨⟨old, _⟩, _, run⟩ := body_bind_lift_ok run
  by_cases wasLocal : core.option.Option.is_some old = true
  · replace run := (body_dite_pos wasLocal).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases Result.ok_injective fin
    exact ⟨rfl, rfl, rfl⟩
  · replace run := (body_dite_neg wasLocal).symm.trans run
    by_cases hp : self.private = true
    · replace run := (body_dite_pos hp).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      cases Result.ok_injective fin
      exact ⟨rfl, rfl, rfl⟩
    · replace run := (body_dite_neg hp).symm.trans run
      by_cases hl : self.leases > 0#usize
      · replace run := (body_dite_pos hl).symm.trans run
        obtain ⟨fin, _⟩ := body_lift_ok run
        cases Result.ok_injective fin
        exact ⟨rfl, rfl, rfl⟩
      · replace run := (body_dite_neg hl).symm.trans run
        obtain ⟨⟨m, back⟩, _, hex, run⟩ := body_bind_ok run
        have hexSrc := arc_exclusive_mut_transfer .levelInterner legal hex
        obtain ⟨hm, hback⟩ := arc_exclusive_mut_base_eq hexSrc
        obtain ⟨⟨_, m'⟩, _, hrem, run⟩ := body_bind_ok run
        have hflat := levelMap_remove_flatP hrem
        obtain ⟨fin, _⟩ := body_lift_ok run
        cases Result.ok_injective fin
        refine ⟨?_, rfl, ?_⟩
        · change (alloc.sync.Arc.deref (back m')).flat = self.base.flat
          rw [hback m', hflat, hm]
          rfl
        · cases h : self.private <;> simp_all

private theorem arena_push_fork_keep {α : Type} {a b : verified_arena.Arena α} {x : α}
    (h : verified_arena.Arena.push a x = .ok b) :
    ArenaForkKeep a b ∧ b.leases = a.leases ∧ b.base.flat = a.base.flat := by
  unfold verified_arena.Arena.push at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

private theorem arenaCell_some_lt_wf {α : Type} [ArenaRecord α] {a : verified_arena.Arena α}
    {i : Nat} {x : α} (hw : ArenaWF a) (h : arenaCell a i = some x) : i < arenaLen a := by
  rw [arenaCell_eq_vals hw] at h
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  rwa [arenaVals_length hw] at hlt

/-- Level interning validates any cached hint against the well-formed level arena, so a returning run
preserves `LevelArenaWF` and `map.base.flat` without requiring `LevelMapBaseOK`. -/
theorem verified_level_store_intern_frameP {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : LevelInterner} {node : level_ast.Univ} {idx : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF source)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_level_store.intern source hints node).eval
      (Twin.Body.Kernel.verified_level_store.intern source hints node).entry q =
        .ok ((some idx, source', hints'), rest)) :
    LevelArenaWF source' ∧ ArenaExtends source source' ∧ ArenaForkKeep source source' ∧
      arenaCell source' idx.val = some node ∧ idx.val < arenaLen source' ∧
      (∀ i u, arenaCell source' i = some u →
        (i = arenaLen source ∧ u = node) ∨ arenaCell source i = some u) ∧
      hints'.base.flat = hints.base.flat ∧ hints'.leases = hints.leases ∧
      hints'.private = hints.private ∧
      source'.leases = source.leases ∧ source'.base.flat = source.base.flat := by
  rw [Twin.Body.Kernel.verified_level_store.intern.eq_body] at run
  obtain ⟨len, hlen, run⟩ := body_bind_lift_ok run
  obtain ⟨okFits, hfits, run⟩ := body_bind_lift_ok run
  by_cases hc : okFits = true
  · replace run := (body_dite_pos hc).symm.trans run
    have hLenEq : len.val = arenaLen source := arena_len_of_bounded hw.mem.bounded hlen
    have hEarlier : UnivNodeEarlier node (arenaLen source) := hLenEq ▸ fits_spec (hc ▸ hfits)
    let pushBody : Body pureSignature (Option U32 × verified_arena.Arena level_ast.Univ × LevelInterner) :=
      if len = core.num.Usize.MAX then Body.lift (Result.ok (none, source, hints))
      else Body.bind (Body.lift (lift (UScalar.cast UScalarTy.Usize core.num.U32.MAX))) fun a_4 =>
        if len > a_4 then Body.lift (Result.ok (none, source, hints))
        else Body.bind (Body.lift (lift (UScalar.cast UScalarTy.U32 len))) fun a_5 =>
          Body.bind (Body.lift (verified_arena.Arena.push source node)) fun a_6 =>
            Body.bind (Twin.Body.Kernel.verified_interner.Interner.insert.i1971364621.LeapRefinement.Host.Twin.Bodies.L000_10
              hints node a_5) fun a_7 =>
              Body.lift (Result.ok (some a_5, a_6, a_7))
    have pushBranch : ∀ {q₁ : Cursor pureSignature}
        (hq₁ : AllReplies (LegalReply pureClosures o) q₁)
        (hk : pushBody.eval pushBody.entry q₁ = .ok ((some idx, source', hints'), rest)),
        LevelArenaWF source' ∧ ArenaExtends source source' ∧ ArenaForkKeep source source' ∧
          arenaCell source' idx.val = some node ∧ idx.val < arenaLen source' ∧
          (∀ i u, arenaCell source' i = some u →
            (i = arenaLen source ∧ u = node) ∨ arenaCell source i = some u) ∧
          hints'.base.flat = hints.base.flat ∧ hints'.leases = hints.leases ∧
          hints'.private = hints.private ∧
          source'.leases = source.leases ∧ source'.base.flat = source.base.flat := by
      intro q₁ hq₁ hk
      dsimp only [pushBody] at hk
      by_cases hm : len = core.num.Usize.MAX
      · replace hk := (body_dite_pos hm).symm.trans hk
        obtain ⟨fin, _⟩ := body_lift_ok hk
        cases (Prod.mk.inj (Result.ok_injective fin)).1
      · replace hk := (body_dite_neg hm).symm.trans hk
        obtain ⟨u32max, hu32max, hk⟩ := body_bind_lift_ok hk
        by_cases hgt : len > u32max
        · replace hk := (body_dite_pos hgt).symm.trans hk
          obtain ⟨fin, _⟩ := body_lift_ok hk
          cases (Prod.mk.inj (Result.ok_injective fin)).1
        · replace hk := (body_dite_neg hgt).symm.trans hk
          obtain ⟨idx', hidx', hk⟩ := body_bind_lift_ok hk
          obtain ⟨src', hpush, hk⟩ := body_bind_lift_ok hk
          obtain ⟨hts', _, hins, hk⟩ := body_bind_ok hk
          obtain ⟨fin, _⟩ := body_lift_ok hk
          have eq := Result.ok_injective fin
          obtain ⟨hi, hrest⟩ := Prod.mk.inj eq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
          have hIdxEq : idx' = idx := Option.some.inj hi
          subst hIdxEq
          have hbound : arenaLen source < Usize.max := by
            rw [← hLenEq]
            have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
            have hle : len.val ≤ Usize.max := by scalar_tac
            have hne : len.val ≠ Usize.max := fun heq =>
              hm (UScalar.eq_of_val_eq (heq.trans hmax.symm))
            omega
          obtain ⟨hw', hext, hnew, hother⟩ := level_arena_push_spec hw.mem hbound hpush
          obtain ⟨hfk, hleases, hflat⟩ := arena_push_fork_keep hpush
          obtain ⟨hmFlat, hmLeases, hmPriv⟩ := levelInterner_insert_frameP hq₁ hins
          have hIdxVal : idx'.val = arenaLen source := by
            have hu32 : u32max.val = U32.max := by
              simp only [lift, Result.ok.injEq] at hu32max
              subst hu32max
              rw [U32.cast_Usize_val_eq]
              simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
            have hle : len.val ≤ U32.max := by
              have : ¬ (u32max.val < len.val) := hgt
              omega
            simp only [lift, Result.ok.injEq] at hidx'
            subst hidx'
            rw [UScalar.cast_val_eq]
            have hlt : len.val < 2 ^ UScalarTy.U32.numBits := by
              simp [U32.max, U32.numBits] at hle; simp [UScalarTy.numBits]; omega
            rw [Nat.mod_eq_of_lt hlt, hLenEq]
          have hLenLt : idx'.val < arenaLen src' := by
            rw [hIdxVal]
            exact arenaCell_some_lt_wf hw' hnew
          have hZero : arenaCell src' 0 = some .Zero := hext 0 .Zero hw.zeroAt0
          have hEarlier' : LevelArenaEarlier src' := by
            intro i u hu
            rcases hother i u hu with ⟨rfl, rfl⟩ | hold
            · exact hEarlier
            · exact hw.earlier i u hold
          exact ⟨⟨hw', hEarlier', hZero⟩, hext, hfk, hIdxVal ▸ hnew, hLenLt, hother,
            hmFlat, hmLeases, hmPriv, hleases, hflat⟩
    obtain ⟨found, mid, hg, run⟩ := body_bind_ok run
    obtain ⟨_, cut⟩ := body_prefix _ _ hg
    have hq1 := allReplies_suffix (cut ▸ legal)
    cases found with
    | none =>
      dsimp only at run
      obtain ⟨u, hu, run⟩ := body_bind_lift_ok run
      cases Result.ok_injective hu
      exact pushBranch hq1 run
    | some val =>
      dsimp only at run
      obtain ⟨x1, midA, hx1, run⟩ := body_bind_ok run
      obtain ⟨a3, ha3, hx1⟩ := body_bind_lift_ok hx1
      obtain ⟨a4, mid2, ht, hx1⟩ := body_bind_ok hx1
      obtain ⟨_, cut2⟩ := body_prefix _ _ ht
      have hq2 := allReplies_suffix (cut2 ▸ hq1)
      have htSrc := arena_try_get_transfer .Univ hw.mem.base hq1 ht
      obtain ⟨hv, hrest⟩ := body_lift_ok hx1
      subst hrest
      cases x1 with
      | inl _ => exact pushBranch hq2 run
      | inr ret =>
        obtain ⟨fin, _⟩ := body_lift_ok run
        have eq := Result.ok_injective fin
        subst ret
        cases a4 with
        | none =>
          simp only [bind_ok] at hv
          cases Result.ok_injective hv
        | some old =>
          simp only [Aeneas.Std.bind_assoc] at hv
          obtain ⟨same, hsame, hv⟩ := bind_eq_ok hv
          cases same with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hv
            cases Result.ok_injective hv
          | true =>
            simp only [↓reduceIte, bind_ok] at hv
            have retEq := Sum.inr.inj (Result.ok_injective hv)
            obtain ⟨hi, hrest⟩ := Prod.mk.inj retEq
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
            have hValEq : val = idx := Option.some.inj hi
            subst hValEq
            have ha3Val : a3.val = val.val := by
              simp only [lift, Result.ok.injEq] at ha3
              subst ha3; simp
            have hOld : arenaCell source val.val = some old := by
              rw [← ha3Val]
              exact arenaCell_of_try_get htSrc
            have hSameEq : old = node := same_spec hsame
            subst old
            exact ⟨hw, .refl _, ⟨rfl, rfl⟩, hOld, arenaCell_some_lt_wf hw.mem hOld,
              fun _ _ h => .inr h, rfl, rfl, rfl, rfl, rfl⟩
  · replace run := (body_dite_neg hc).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    cases (Prod.mk.inj (Result.ok_injective fin)).1

/-- `term.Universes.level` preserves `LevelArenaWF` and `map.base.flat` without `LevelMapBaseOK`. -/
theorem term_universes_level_frameP {self out : term.Universes} {node : level_ast.Univ} {idx : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF self.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Universes.level self node).eval
      (Twin.Body.Kernel.term.Universes.level self node).entry q = .ok ((idx, out), rest)) :
    LevelArenaWF out.levels ∧ ArenaExtends self.levels out.levels ∧ ArenaForkKeep self.levels out.levels ∧
      arenaCell out.levels idx.val = some node ∧ idx.val < arenaLen out.levels ∧
      out.map.base.flat = self.map.base.flat ∧ out.map.leases = self.map.leases ∧
      out.map.private = self.map.private ∧
      out.levels.leases = self.levels.leases ∧ out.levels.base.flat = self.levels.base.flat := by
  rw [Twin.Body.Kernel.term.Universes.level.eq_body] at run
  obtain ⟨⟨m, src', hts'⟩, _, hintern, run⟩ := body_bind_ok run
  obtain ⟨fin, _⟩ := body_lift_ok run
  simp only [Aeneas.Std.uncurry_apply_pair] at fin
  cases m with
  | none =>
    simp [core.option.Option.expect, ofOption, bind_fail] at fin
  | some j =>
    simp only [core.option.Option.expect, ofOption, bind_ok] at fin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    obtain ⟨hw', hext, hfk, hcell, hlt, _, hmFlat, hmLeases, hmPriv, hleases, hflat⟩ :=
      verified_level_store_intern_frameP hw legal hintern
    exact ⟨hw', hext, hfk, hcell, hlt, hmFlat, hmLeases, hmPriv, hleases, hflat⟩

private theorem instOK_mono_levels {t : term.Terms} {u' : term.Universes}
    (inst : InstOK t) (hext : ArenaExtends t.u.levels u'.levels) :
    InstOK { t with u := u' } := by
  obtain ⟨vals, hfv, hci⟩ := inst
  exact ⟨vals, hfv.imp (fun _ _ h => h.mono hext),
    CacheInst.mono hci (.refl _) hext⟩

/-- `term.Terms.level` preserves `TermsPrivExt` and `map.base.flat` without `LevelMapBaseOK`. -/
theorem term_level_frameP {t out : term.Terms} {node : level_ast.Univ} {idx : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.level t node).eval
      (Twin.Body.Kernel.term.Terms.level t node).entry q = .ok ((idx, out), rest)) :
    TermsPrivExt t out ∧ out.scope = t.scope ∧
      arenaCell out.u.levels idx.val = some node ∧ idx.val < arenaLen out.u.levels ∧
      out.u.map.base.flat = t.u.map.base.flat ∧ out.u.map.leases = t.u.map.leases ∧
      out.u.levels.leases = t.u.levels.leases ∧ out.u.levels.base.flat = t.u.levels.base.flat := by
  unfold Twin.Body.Kernel.term.Terms.level at run
  obtain ⟨⟨i, u'⟩, _, hlev, run⟩ := body_bind_ok run
  obtain ⟨fin, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨hw', hext, hfk, hcell, hlt, hmFlat, hmLeases, _, hleases, hflat⟩ :=
    term_universes_level_frameP levels legal hlev
  have store' : StoreOK u'.levels t.scope := store.mono_levels hext hw'.mem
  have ext : TermsPrivExt t { t with u := u' } :=
    ⟨store', hw', instOK_mono_levels inst hext,
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      hfk, .refl _, hext, rfl⟩
  exact ⟨ext, rfl, hcell, hlt, hmFlat, hmLeases, hleases, hflat⟩

/-- `term.Terms.succ` preserves `TermsPrivExt` and `map.base.flat` without `LevelMapBaseOK`. -/
theorem term_succ_frameP {t out : term.Terms} {a idx : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.succ t a).eval
      (Twin.Body.Kernel.term.Terms.succ t a).entry q = .ok ((idx, out), rest)) :
    TermsPrivExt t out ∧ out.scope = t.scope ∧
      arenaCell out.u.levels idx.val = some (.Succ a) ∧ idx.val < arenaLen out.u.levels ∧
      out.u.map.base.flat = t.u.map.base.flat := by
  rw [Twin.Body.Kernel.term.Terms.succ.eq_body] at run
  obtain ⟨⟨i, u'⟩, _, hsucc, run⟩ := body_bind_ok run
  obtain ⟨fin, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  rw [Twin.Body.Kernel.term.Universes.succ.eq_body] at hsucc
  obtain ⟨hw', hext, hfk, hcell, hlt, hmFlat, _, _, _, _⟩ :=
    term_universes_level_frameP levels legal hsucc
  have store' : StoreOK u'.levels t.scope := store.mono_levels hext hw'.mem
  have ext : TermsPrivExt t { t with u := u' } :=
    ⟨store', hw', instOK_mono_levels inst hext,
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      hfk, .refl _, hext, rfl⟩
  exact ⟨ext, rfl, hcell, hlt, hmFlat⟩

/-- Generated-run counterpart of `verifier_one`, without requiring `LevelMapBaseOK`. -/
theorem verifier_oneP {rows G Δ en t one} {o : Option InputId} {q rest : Cursor pureSignature}
    (state : VerifierState rows G Δ en)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.succ en.t 0#u32).eval
      (Twin.Body.Kernel.term.Terms.succ en.t 0#u32).entry q = .ok ((one, t), rest)) :
    VerifierState rows G Δ {en with t} ∧ TermsPrivExt en.t t ∧ t.scope = en.t.scope ∧
      arenaCell t.u.levels 0 = some .Zero ∧ arenaCell t.u.levels one.val = some (.Succ 0#u32) ∧
      t.u.map.base.flat = en.t.u.map.base.flat ∧
      WorldExtends (natFree (engineWorld en)) (natFree (engineWorld {en with t})) := by
  obtain ⟨growth, scopeEq, hOne, _, hMap⟩ := term_succ_frameP state.store state.levels state.inst legal run
  obtain ⟨st, ext⟩ := state.terms growth
  exact ⟨st, growth, scopeEq, st.levels.zeroAt0, hOne, hMap, ext⟩

private theorem rewind_levels_loop_frameP {s out : LevelInterner} {removed : alloc.vec.Vec level_ast.Univ}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_level_store.rewind_loop s removed).eval
      (Twin.Body.Kernel.verified_level_store.rewind_loop s removed).entry q = .ok (out, rest)) :
    out.base.flat = s.base.flat ∧ out.leases = s.leases ∧ out.private = s.private := by
  rw [Twin.Body.Kernel.verified_level_store.rewind_loop.eq_body] at run
  let spec (_ : Unit) (p : LevelInterner × alloc.vec.Vec level_ast.Univ)
      (q : Cursor pureSignature) (out : LevelInterner) (_ : Cursor pureSignature) : Prop :=
    AllReplies (LegalReply pureClosures o) q →
      out.base.flat = p.1.base.flat ∧ out.leases = p.1.leases ∧ out.private = p.1.private
  refine Body.mutual_spec (spec := spec) _ ?_ () (s, removed) q out rest run legal
  intro _ ⟨s, removed⟩ cc ih q out rest run legal
  obtain ⟨empty, _, run⟩ := bind_lift_ok run
  by_cases done : empty = true
  · obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok ((evalWith_dite_pos done).symm.trans run)
    cases Result.ok_injective fin
    exact ⟨rfl, rfl, rfl⟩
  · replace run := (evalWith_dite_neg done).symm.trans run
    iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨_, next⟩, mid, remove, run⟩ := bind_body_ok run
    obtain ⟨hflat, hleases, hpriv⟩ := levelInterner_remove_frameP legal remove
    obtain ⟨_, front⟩ := body_prefix _ _ remove
    obtain ⟨hflat2, hleases2, hpriv2⟩ := ih () (_, _) mid out rest (MBody.evalWith_call_ok run)
      (allReplies_suffix (front ▸ legal))
    exact ⟨hflat2.trans hflat, hleases2.trans hleases, hpriv2.trans hpriv⟩

/-- `term.Universes.rewind` replays `drain_from` on `levels` and preserves `map.base.flat` and
`map.leases` without requiring `LevelMapBaseOK`. -/
theorem term_universes_rewind_frameP {s out : term.Universes} {len : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Universes.rewind s len).eval
      (Twin.Body.Kernel.term.Universes.rewind s len).entry q = .ok (out, rest)) :
    ∃ removed, s.levels.drain_from len = .ok (some removed, out.levels) ∧
      out.map.base.flat = s.map.base.flat ∧ out.map.leases = s.map.leases ∧
      out.map.private = s.map.private := by
  rw [Twin.Body.Kernel.term.Universes.rewind.eq_body,
    Twin.Body.Kernel.verified_level_store.rewind.eq_body] at run
  obtain ⟨⟨bl, al, im⟩, _, rewind, run⟩ := body_bind_ok run
  obtain ⟨fin, _⟩ := body_lift_ok run
  simp only [Aeneas.Std.uncurry_apply_pair] at fin
  obtain ⟨uMl, hml, fin⟩ := bind_eq_ok fin
  cases uMl
  have hbl : bl = true := Layered.Terms.massert_ok hml
  subst hbl
  simp only [massert, ↓reduceIte, bind_ok] at fin
  cases Result.ok_injective fin
  obtain ⟨⟨removed, src1⟩, mid, drain, rewind⟩ := body_bind_ok rewind
  have hDrain := Leap.Host.Transfer.verified_arena.Arena.drain_from.i1000815313_src legal drain
  cases removed with
  | none =>
    obtain ⟨fin2, _⟩ := body_lift_ok rewind
    cases (Prod.mk.inj (Result.ok_injective fin2)).1
  | some removed =>
    dsimp only at rewind
    obtain ⟨_, front⟩ := body_prefix _ _ drain
    obtain ⟨im', _, loopRun, rewind⟩ := body_bind_ok rewind
    obtain ⟨hflat, hleases, hpriv⟩ := rewind_levels_loop_frameP (allReplies_suffix (front ▸ legal)) loopRun
    obtain ⟨fin2, _⟩ := body_lift_ok rewind
    have eq := Result.ok_injective fin2
    simp only [Prod.mk.injEq] at eq
    obtain ⟨_, rfl, rfl⟩ := eq
    exact ⟨removed, hDrain, hflat, hleases, hpriv⟩

private theorem arena_drain_reads' {α : Type} [ArenaRecord α] {a0 a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α} (hw0 : ArenaWF a0) (hw : ArenaWF a)
    (hpre : arenaVals a0 <+: arenaVals a) (hn : n.val = arenaLen a0)
    (h : verified_arena.Arena.drain_from a n = .ok (some rem, a')) : Layered.Stateful.ArenaReads a0 a' := by
  obtain ⟨hw', hv⟩ := arena_drain_vals hw h
  have hv' : arenaVals a' = arenaVals a0 := by
    rw [hv, hn, ← arenaVals_length hw0]
    exact (List.prefix_iff_eq_take.mp hpre).symm
  exact ⟨fun _ => hw', funext fun k => by rw [arenaCell_eq_vals hw', arenaCell_eq_vals hw0, hv'],
    by rw [← arenaVals_length hw', ← arenaVals_length hw0, hv']⟩

/-- Rewinding an extended verifier store on a generated run restores the entry's cells, store
invariants, and `PackingKeep` without requiring `LevelMapBaseOK`. -/
theorem verifier_rewind_frameP {entry built out : term.Terms} {cp : term.TermsCheckpoint}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (store : StoreOK entry.u.levels entry.scope) (levels : LevelArenaWF entry.u.levels)
    (_inst : InstOK entry) (checkpoint : term.Terms.checkpoint entry = .ok cp)
    (ext : TermsPrivExt entry built)
    (mapKeep : built.u.map.base.flat = entry.u.map.base.flat)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind built cp).eval
      (Twin.Body.Kernel.term.Terms.rewind built cp).entry q = .ok (out, rest)) :
    StoreOK out.u.levels out.scope ∧ LevelArenaWF out.u.levels ∧ InstOK out ∧
      TermArenasEq out.scope entry.scope ∧ arenaVals out.u.levels = arenaVals entry.u.levels ∧
      PackingKeep entry out ∧ out.scope.free_bounds = entry.scope.free_bounds := by
  rw [Twin.Body.Kernel.term.Terms.rewind.eq_body] at run
  obtain ⟨nodesMid, mid, rwNodes, run⟩ := body_bind_ok run
  have hNodesSrc : built.rewind_nodes cp.storage = .ok nodesMid := by
    rw [Twin.Body.Kernel.term.Terms.rewind_nodes.eq_body] at rwNodes
    rw [term.Terms.rewind_nodes.eq_def]
    iterate 3
      obtain ⟨_, lifted, rwNodes⟩ := body_bind_lift_ok rwNodes
      rw [lifted, bind_ok]
    obtain ⟨⟨_, _⟩, _, storage, rwNodes⟩ := body_bind_ok rwNodes
    rw [Leap.Host.Transfer.scope_backend.Storage.rewind_unpacked_src
      ext.1.terms.store legal storage, bind_ok]
    exact (body_lift_ok rwNodes).1
  obtain ⟨_, front⟩ := body_prefix _ _ rwNodes
  obtain ⟨u', _, rwLevels, run⟩ := body_bind_ok run
  obtain ⟨fin, _⟩ := body_lift_ok run
  cases Result.ok_injective fin
  obtain ⟨removed, hDrain, hMapFlat, _, _⟩ :=
    term_universes_rewind_frameP (allReplies_suffix (front ▸ legal)) rwLevels
  unfold term.Terms.rewind_nodes at hNodesSrc
  obtain ⟨hm, hhm, hNodesSrc⟩ := bind_eq_ok hNodesSrc
  obtain ⟨vp, -, hNodesSrc⟩ := bind_eq_ok hNodesSrc
  obtain ⟨vl, hvl, hNodesSrc⟩ := bind_eq_ok hNodesSrc
  obtain ⟨⟨b, s'⟩, hs', hNodesSrc⟩ := bind_eq_ok hNodesSrc
  simp only [Aeneas.Std.uncurry_apply_pair] at hNodesSrc
  obtain ⟨uMb, hmb, hNodesSrc⟩ := bind_eq_ok hNodesSrc
  cases uMb
  have hbt : b = true := Layered.Terms.massert_ok hmb
  subst hbt
  simp only [massert, ↓reduceIte, bind_ok] at hNodesSrc
  cases Result.ok_injective hNodesSrc
  dsimp only at hDrain hMapFlat ⊢
  unfold term.Terms.checkpoint at checkpoint
  obtain ⟨sc, hsc, checkpoint⟩ := bind_eq_ok checkpoint
  obtain ⟨il, hil, checkpoint⟩ := bind_eq_ok checkpoint
  cases Result.ok_injective checkpoint
  unfold scope_backend.Storage.checkpoint at hsc
  obtain ⟨i0, hi0, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i1, hi1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i2, hi2, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i3, hi3, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i4, hi4, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i5, hi5, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  dsimp only at hs' hDrain
  have hw₀ := store.terms.store
  have extNodes := ext.nodesExt
  have extLevels := ext.levelsExt
  obtain ⟨storeBuilt, levelBuilt, instBuilt, keeps, keepsLevels, _, _, baseLen⟩ := ext
  have hprePacked := arenaVals_prefix_of_extends hw₀.packed storeBuilt.terms.store.packed extNodes.packed
  have hpreExtra := arenaVals_prefix_of_extends hw₀.extra storeBuilt.terms.store.extra extNodes.extra
  have hpreArgs := arenaVals_prefix_of_extends hw₀.level_args storeBuilt.terms.store.level_args extNodes.level_args
  have hpreMasks := arenaVals_prefix_of_extends hw₀.wide_masks storeBuilt.terms.store.wide_masks extNodes.wide_masks
  have hpreNats := arenaVals_prefix_of_extends hw₀.nats storeBuilt.terms.store.nats extNodes.nats
  have hpreStrs := arenaVals_prefix_of_extends hw₀.strs storeBuilt.terms.store.strs extNodes.strs
  have hpreLevels := arenaVals_prefix_of_extends levels.mem levelBuilt.mem extLevels
  have hbl : built.scope.base_len.val ≤ termLen entry.scope := by
    rw [baseLen]; exact store.terms.freeBounds.baseLen
  have hLr : Layered.Stateful.ArenaReads entry.u.levels u'.levels :=
    arena_drain_reads' levels.mem levelBuilt.mem hpreLevels
      (arena_len_of_bounded levels.mem.bounded hil) hDrain
  obtain ⟨hst', _, hEq⟩ := Layered.Stateful.storeOK_rewind store storeBuilt
    hprePacked hpreExtra hpreArgs hpreMasks hpreNats hpreStrs
    (arena_len_of_bounded hw₀.packed.bounded hi0)
    (arena_len_of_bounded hw₀.extra.bounded hi1)
    (arena_len_of_bounded hw₀.level_args.bounded hi2)
    (arena_len_of_bounded hw₀.wide_masks.bounded hi3)
    (arena_len_of_bounded hw₀.nats.bounded hi4)
    (arena_len_of_bounded hw₀.strs.bounded hi5)
    hbl hLr hs'
  have hInst' : InstOK { scope := s', u := u', instantiated := hm, instance_params := vp, instance_levels := vl } := by
    refine ⟨[], ?_, fun e r hlk => ?_⟩
    · rw [← (Result.ok_injective hvl : alloc.vec.Vec.new U32 = vl)]
      exact .nil
    · rw [← (Result.ok_injective hhm)] at hlk
      simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hlk
  obtain ⟨cut, _, after, packedCall, extraCall, argsCall, masksCall, natsCall, strsCall, fbCall, _⟩ :=
    storage_rewind_post storeBuilt.terms.store.free_bounds storeBuilt.terms.freeBounds.sorted hs'
  have aBound {T : Type} [ArenaRecord T] (a : verified_arena.Arena T) :
      a.base.len.val ≤ arenaLen a := Nat.le_add_right _ _
  have bound {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (rel : ArenaForkKeep a b) {i : Usize} (size : i.val = arenaLen a) :
      b.base.len.val ≤ i.val := by rw [rel.1, size]; exact aBound _
  have truncKeep {T : Type} {a b c : verified_arena.Arena T} (p : ArenaForkKeep a b) {i : Usize}
      (le : b.base.len.val ≤ i.val) (call : verified_arena.Arena.truncate b i = .ok (true, c)) :
      c.base.flat = a.base.flat := by
    unfold verified_arena.Arena.truncate at call
    simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at call
    rw [ite_eq_left (show i ≥ b.base.len from le)] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rw [p.1]
  have boundsCut : arenaLen built.scope.free_bounds ≤ cut.val := by
    by_contra tooSoon
    have oldLt : cut.val < arenaLen entry.scope.free_bounds := by
      rw [← keeps.freeBounds]; omega
    obtain ⟨item, cell⟩ := store.terms.store.free_bounds.cells _ oldLt
    have cutoff := after cut.val item (Nat.le_refl _) (keeps.freeBounds.symm ▸ cell)
    have old := store.terms.freeBounds.inStore cut.val item cell
    dsimp only at cutoff
    have hi0Val : i0.val = termLen entry.scope := arena_len_of_bounded hw₀.packed.bounded hi0
    omega
  have hFbEq : s'.free_bounds = entry.scope.free_bounds := by
    have hTrunc : s'.free_bounds = built.scope.free_bounds := by
      change arenaLen built.scope.free_bounds ≤ cut.val at boundsCut
      change built.scope.free_bounds.base.len.val + built.scope.free_bounds.tail.val.length ≤ cut.val at boundsCut
      have above : built.scope.free_bounds.base.len ≤ cut := by
        change built.scope.free_bounds.base.len.val ≤ cut.val; omega
      unfold verified_arena.Arena.truncate at fbCall
      simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok, ge_iff_le, above,
        ↓reduceIte] at fbCall
      obtain ⟨tail, truncated, fbCall⟩ := bind_eq_ok fbCall
      unfold alloc.vec.Vec.truncate at truncated
      have cutSub : (Usize.wrapping_sub cut built.scope.free_bounds.base.len).val =
          cut.val - built.scope.free_bounds.base.len.val :=
        Leap.Refinement.Models.uscalar_wrapping_sub_val cut built.scope.free_bounds.base.len above
      have tailEq : tail = built.scope.free_bounds.tail := by
        have vals := congrArg alloc.vec.Vec.val (Result.ok_injective truncated)
        apply alloc.vec.Vec.ext
        rw [← vals, alloc.vec.Vec.from_val, cutSub, List.take_of_length_le (by omega)]
      have outEq := (Prod.mk.inj (Result.ok_injective fbCall)).2.symm
      rw [outEq, tailEq]
    exact hTrunc.trans keeps.freeBounds
  have hLevFlat : u'.levels.base.flat = entry.u.levels.base.flat := by
    have le := bound keepsLevels (arena_len_of_bounded levels.mem.bounded hil)
    unfold verified_arena.Arena.drain_from at hDrain
    simp only [lift, alloc.sync.Arc.deref, storage.Base.impl.len, bind_ok] at hDrain
    rw [ite_eq_left (show il ≥ built.u.levels.base.len from le)] at hDrain
    obtain ⟨⟨_, _⟩, _, hDrain⟩ := bind_eq_ok hDrain
    have hEqL := (Prod.mk.inj (Result.ok_injective hDrain)).2.symm
    rw [hEqL, keepsLevels.1]
  refine ⟨hst', levels.of_same hLr, hInst', hEq, hLr.vals levels.mem,
    ⟨truncKeep keeps.packed (bound keeps.packed (arena_len_of_bounded hw₀.packed.bounded hi0)) packedCall,
     truncKeep keeps.extra (bound keeps.extra (arena_len_of_bounded hw₀.extra.bounded hi1)) extraCall,
     truncKeep keeps.level_args (bound keeps.level_args (arena_len_of_bounded hw₀.level_args.bounded hi2)) argsCall,
     truncKeep keeps.wide_masks (bound keeps.wide_masks (arena_len_of_bounded hw₀.wide_masks.bounded hi3)) masksCall,
     truncKeep keeps.nats (bound keeps.nats (arena_len_of_bounded hw₀.nats.bounded hi4)) natsCall,
     truncKeep keeps.strs (bound keeps.strs (arena_len_of_bounded hw₀.strs.bounded hi5)) strsCall,
     by rw [hFbEq], hLevFlat, fun _ => hMapFlat.trans mapKeep⟩, hFbEq⟩

end Layered.Check

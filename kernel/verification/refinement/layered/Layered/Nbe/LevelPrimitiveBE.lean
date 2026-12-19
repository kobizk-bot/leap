import Layered.Nbe.AllocationBE
import Layered.Nbe.Judgments
import LeapRefinement.Levels.Store

/-!
# Universe-Level Primitives for NBE (`LevelPrimitiveBE`)

Route-independent physical specs for pin `9f5a5d8b4d`'s level operations used by `eval_leaf` and
`project` (zero `ConLeche` dependency):
- `definitely_positive_lvlEval` and `never_zero_spec` (`term.Terms.positive` → `NeverZeroOwner`);
- `universes_level_spec`, `make_max_lvlEval`, `make_imax_lvlEval`, `substitute_lvlEval_aux`,
  `universes_subst_level_lvlEval` (directly on `LvlEval` and `substOf`, no `Nodup` needed);
- `ImportedTableOK`, `ConstListsTableOK`, `SubstLevelsTableOK`, `SubstListsTableOK`;
- `import_level_spec`, `const_levels_spec`, `subst_level_spec`, `subst_list_spec`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
  Leap.Refinement.Terms Leap.EndStatement

namespace Layered.Nbe

/-! ### 1. `LvlEval` Level-Store & Positivity Bridges -/

theorem LvlEval.zero_of_wf {a : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF a) :
    LvlEval (arenaCell a) 0#u32 Lvl.zero :=
  .zero hw.zeroAt0

theorem definitely_positive_lvlEval {source : verified_arena.Arena level_ast.Univ}
    {a : U32} {u : Lvl}
    (hu : LvlEval (arenaCell source) a u)
    (h : verified_universe.definitely_positive source a = ok true) :
    u.Positive := by
  induction hu with
  | zero hi =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    simp at h
  | param hi =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    simp at h
  | succ _ _ _ =>
    intro φ
    exact Nat.succ_pos _
  | @max l a b ua ub hi _ _ iha ihb =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h <;> (simp at h)
    split at h <;> try (simp at h)
    obtain ⟨left, hl, h⟩ := bind_eq_ok h
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨right, hr, h⟩ := bind_eq_ok h
      have he := Result.ok_injective h
      subst right
      intro φ
      have hp := ihb hr φ
      exact Nat.lt_of_lt_of_le hp (Nat.le_max_right (ua φ) (ub φ))
    · intro φ
      have hp := iha hl φ
      exact Nat.lt_of_lt_of_le hp (Nat.le_max_left (ua φ) (ub φ))
  | @imax l a b ua ub hi _ _ _ ihb =>
    rw [verified_universe.definitely_positive.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    have hn := (arenaCell_of_try_get ho).symm
    simp only [U32.cast_Usize_val_eq, hi] at hn
    rw [hn] at h
    dsimp only at h
    split at h <;> (simp at h)
    split at h <;> try (simp at h)
    intro φ
    have hp := ihb h φ
    change 0 < if ub φ = 0 then 0 else Nat.max (ua φ) (ub φ)
    rw [ite_eq_right (by omega)]
    exact Nat.lt_of_lt_of_le hp (Nat.le_max_right (ua φ) (ub φ))

theorem universes_level_spec {u0 u1 : term.Universes} {node : level_ast.Univ} {r : U32}
    (hw : LevelArenaWF u0.levels)
    (h : term.Universes.level u0 node = ok (r, u1)) :
    LevelArenaWF u1.levels ∧ ArenaExtends u0.levels u1.levels ∧
    arenaCell u1.levels r.val = some node := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, a', m'⟩, hint, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  cases o with
  | none => simp [core.option.Option.expect, ofOption] at hi1
  | some idx =>
    simp only [core.option.Option.expect, ofOption] at hi1
    have hidx : idx = i1 := Result.ok_injective hi1
    subst hidx
    cases Result.ok_injective h
    exact intern_spec hw hint

theorem make_max_lvlEval {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b idx : U32} {u v : Lvl}
    (hw : LevelArenaWF source)
    (ha : LvlEval (arenaCell source) a u)
    (hb : LvlEval (arenaCell source) b v)
    (h : verified_level_store.make_max source hints a b = ok (some idx, source', hints')) :
    LevelArenaWF source' ∧ ArenaExtends source source' ∧
    LvlEval (arenaCell source') idx (u.max v) := by
  unfold verified_level_store.make_max at h
  split at h
  · next ha0 =>
    cases Result.ok_injective h; subst ha0
    have hu0 : u = Lvl.zero := ha.functional (.zero_of_wf hw)
    subst hu0
    have hmax : Lvl.zero.max v = v := by funext φ; simp [Lvl.max, Lvl.zero]
    rw [hmax]; exact ⟨hw, .refl _, hb⟩
  · split at h
    · next hab =>
      cases Result.ok_injective h; subst hab
      have huv : u = v := ha.functional hb
      subst huv
      have hmax : u.max u = u := by funext φ; simp [Lvl.max]
      rw [hmax]; exact ⟨hw, .refl _, hb⟩
    · split at h
      · next hb0 =>
        cases Result.ok_injective h; subst hb0
        have hv0 : v = Lvl.zero := hb.functional (.zero_of_wf hw)
        subst hv0
        have hmax : u.max Lvl.zero = u := by funext φ; simp [Lvl.max, Lvl.zero]
        rw [hmax]; exact ⟨hw, .refl _, ha⟩
      · obtain ⟨hw', hext, hcell⟩ := intern_spec hw h
        exact ⟨hw', hext, .max hcell (ha.mono hext) (hb.mono hext)⟩

theorem make_imax_lvlEval {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b idx : U32} {u v : Lvl}
    (hw : LevelArenaWF source)
    (ha : LvlEval (arenaCell source) a u)
    (hb : LvlEval (arenaCell source) b v)
    (h : verified_level_store.make_imax source hints a b = ok (some idx, source', hints')) :
    LevelArenaWF source' ∧ ArenaExtends source source' ∧
    LvlEval (arenaCell source') idx (u.imax v) := by
  unfold verified_level_store.make_imax at h
  split at h
  · next hb0 =>
    cases Result.ok_injective h; subst hb0
    have hv0 : v = Lvl.zero := hb.functional (.zero_of_wf hw)
    subst hv0
    have himax : u.imax Lvl.zero = Lvl.zero := by funext φ; simp [Lvl.imax, Lvl.zero]
    rw [himax]; exact ⟨hw, .refl _, .zero_of_wf hw⟩
  · split at h
    · next ha0 =>
      cases Result.ok_injective h; subst ha0
      have hu0 : u = Lvl.zero := ha.functional (.zero_of_wf hw)
      subst hu0
      have himax : Lvl.zero.imax v = v := by
        funext φ; simp only [Lvl.imax, Lvl.zero]; split
        · rename_i hv0; exact hv0.symm
        · exact Nat.zero_max (v φ)
      rw [himax]; exact ⟨hw, .refl _, hb⟩
    · split at h
      · next hab =>
        cases Result.ok_injective h; subst hab
        have huv : u = v := ha.functional hb
        subst huv
        have himax : u.imax u = u := by
          funext φ; simp only [Lvl.imax]; split
          · rename_i hv0; exact hv0.symm
          · exact Nat.max_self (u φ)
        rw [himax]; exact ⟨hw, .refl _, hb⟩
      · obtain ⟨bpos, hpos, h⟩ := bind_eq_ok h
        cases bpos with
        | true =>
          have hvpos := definitely_positive_lvlEval hb hpos
          obtain ⟨hw', hext, hd⟩ := make_max_lvlEval hw ha hb h
          have heq : u.max v = u.imax v := by
            funext φ
            have hlt := hvpos φ
            simp [Lvl.max, Lvl.imax, show v φ ≠ 0 by omega]
          rw [← heq]; exact ⟨hw', hext, hd⟩
        | false =>
          obtain ⟨hw', hext, hcell⟩ := intern_spec hw h
          exact ⟨hw', hext, .imax hcell (ha.mono hext) (hb.mono hext)⟩

private theorem selected_lvlEval {source : verified_arena.Arena level_ast.Univ}
    {ps args : List U32} {vals : List Lvl} {n : U32}
    (hlen : ps.length = args.length)
    (hvals : List.Forall₂ (LvlEval (arenaCell source)) args vals) :
    (∀ a, selected ps args n = some a →
      LvlEval (arenaCell source) a (fun φ => substOf ps vals φ n)) ∧
    (selected ps args n = none → (fun φ => substOf ps vals φ n) = Lvl.param n) := by
  induction ps generalizing args vals with
  | nil =>
    cases args with
    | nil =>
      cases hvals
      exact ⟨(fun _ h => nomatch h), fun _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases args with
    | nil => simp at hlen
    | cons a args =>
      cases vals with
      | nil => cases hvals
      | cons v vs =>
      cases hvals with
      | cons ha htl =>
        by_cases hpn : p = n
        · subst hpn
          simp only [selected, ↓reduceIte]
          constructor
          · intro a' ha'
            cases ha'
            have hEq : (fun φ => substOf (p :: ps) (v :: vs) φ p) = v := by
              funext φ; simp [substOf]
            rw [hEq]; exact ha
          · intro h; cases h
        · have hbeq : (p == n) = false := beq_eq_false_iff_ne.mpr hpn
          have hsubEq : ∀ φ, substOf (p :: ps) (v :: vs) φ n = substOf ps vs φ n := by
            intro φ; simp [substOf, hbeq]
          simp only [selected, hpn, ↓reduceIte, hsubEq]
          exact ih (by simpa using hlen) htl

private theorem substitute_lvlEval_aux {params args : Slice U32} {vals : List Lvl}
    (hlen : params.val.length = args.val.length)
    {cells : Nat → Option level_ast.Univ} {l : U32} {lv : Lvl}
    (hl : LvlEval cells l lv) :
    ∀ {source source' : verified_arena.Arena level_ast.Univ}
      {hints hints' : verified_interner.Interner level_ast.Univ U32} {res : U32},
      (∀ i x, cells i = some x → arenaCell source i = some x) →
      LevelArenaWF source →
      List.Forall₂ (LvlEval (arenaCell source)) args.val vals →
      verified_level_subst.substitute source hints l params args = ok (some res, source', hints') →
      LevelArenaWF source' ∧ ArenaExtends source source' ∧
      LvlEval (arenaCell source') res (fun φ => lv (substOf params.val vals φ)) := by
  induction hl with
  | @zero l hi =>
    intro source source' hints hints' res hsub hw hvals h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨hw, .refl _, .zero_of_wf hw⟩
  | @param l p hi =>
    intro source source' hints hints' res hsub hw hvals h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨o, hlook, h⟩ := bind_eq_ok h
    have hlookEq := lookup_spec hlen hlook
    have hsel := selected_lvlEval hlen hvals (n := p)
    cases o with
    | some a =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      exact ⟨hw, .refl _, hsel.1 _ hlookEq.symm⟩
    | none =>
      simp only [bind_ok] at h
      cases Result.ok_injective h
      have heq : (fun φ => Lvl.param p (substOf params.val vals φ)) = Lvl.param p :=
        hsel.2 hlookEq.symm
      rw [heq]
      exact ⟨hw, .refl _, .param hi'⟩
  | @succ l a ua hi ha ih =>
    intro source source' hints hints' res hsub hw hvals h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨⟨o1, s1, m1⟩, hsub1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some a' =>
      obtain ⟨hw1, hext1, ha'⟩ := ih hsub hw hvals hsub1
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨⟨o2, s2, m2⟩, hint, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      obtain ⟨hw2, hext2, hcell2⟩ := intern_spec hw1 hint
      exact ⟨hw2, hext1.trans hext2, .succ hcell2 (ha'.mono hext2)⟩
  | @max l a b ua ub hi ha hb iha ihb =>
    intro source source' hints hints' res hsub hw hvals h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [bind_ok] at h
    change (do
      let (o1, s1, m1) ← verified_level_subst.substitute source hints a params args
      match o1 with
      | none => ok (none, s1, m1)
      | some a' => do
        let (o2, s2, m2) ← verified_level_subst.substitute s1 m1 b params args
        match o2 with
        | none => ok (none, s2, m2)
        | some b' => verified_level_store.make_max s2 m2 a' b') = ok (some res, source', hints') at h
    obtain ⟨⟨o1, s1, m1⟩, hsub1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some a' =>
      obtain ⟨hw1, hext1, ha'⟩ := iha hsub hw hvals hsub1
      obtain ⟨⟨o2, s2, m2⟩, hsub2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some b' =>
        have hsub1' : ∀ i x, cells i = some x → arenaCell s1 i = some x :=
          fun i x hx => hext1 i x (hsub i x hx)
        have hvals1 : List.Forall₂ (LvlEval (arenaCell s1)) args.val vals :=
          hvals.imp (fun _ _ hr => hr.mono hext1)
        obtain ⟨hw2, hext2, hb'⟩ := ihb hsub1' hw1 hvals1 hsub2
        obtain ⟨hw3, hext3, hm⟩ := make_max_lvlEval hw2 (ha'.mono hext2) hb' h
        exact ⟨hw3, (hext1.trans hext2).trans hext3, hm⟩
  | @imax l a b ua ub hi ha hb iha ihb =>
    intro source source' hints hints' res hsub hw hvals h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [bind_ok] at h
    change (do
      let (o1, s1, m1) ← verified_level_subst.substitute source hints a params args
      match o1 with
      | none => ok (none, s1, m1)
      | some a' => do
        let (o2, s2, m2) ← verified_level_subst.substitute s1 m1 b params args
        match o2 with
        | none => ok (none, s2, m2)
        | some b' => verified_level_store.make_imax s2 m2 a' b') = ok (some res, source', hints') at h
    obtain ⟨⟨o1, s1, m1⟩, hsub1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some a' =>
      obtain ⟨hw1, hext1, ha'⟩ := iha hsub hw hvals hsub1
      obtain ⟨⟨o2, s2, m2⟩, hsub2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some b' =>
        have hsub1' : ∀ i x, cells i = some x → arenaCell s1 i = some x :=
          fun i x hx => hext1 i x (hsub i x hx)
        have hvals1 : List.Forall₂ (LvlEval (arenaCell s1)) args.val vals :=
          hvals.imp (fun _ _ hr => hr.mono hext1)
        obtain ⟨hw2, hext2, hb'⟩ := ihb hsub1' hw1 hvals1 hsub2
        obtain ⟨hw3, hext3, hm⟩ := make_imax_lvlEval hw2 (ha'.mono hext2) hb' h
        exact ⟨hw3, (hext1.trans hext2).trans hext3, hm⟩

theorem universes_subst_level_lvlEval {u0 u1 : term.Universes}
    {params args : Slice U32} {vals : List Lvl} {l res : U32} {lv : Lvl}
    (hw : LevelArenaWF u0.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell u0.levels)) args.val vals)
    (hl : LvlEval (arenaCell u0.levels) l lv)
    (h : term.Universes.subst_level u0 l params args = ok (res, u1)) :
    LevelArenaWF u1.levels ∧ ArenaExtends u0.levels u1.levels ∧
    LvlEval (arenaCell u1.levels) res (fun φ => lv (substOf params.val vals φ)) := by
  unfold term.Universes.subst_level at h
  dsimp only at h
  split at h
  · next hlenEq =>
    have hlen : params.val.length = args.val.length := by
      simpa [Slice.len] using congrArg UScalar.val hlenEq
    obtain ⟨⟨o, a', m'⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    cases o with
    | none => simp [core.option.Option.expect, ofOption] at hi1
    | some idx =>
      simp only [core.option.Option.expect, ofOption] at hi1
      have hidx : idx = i1 := Result.ok_injective hi1
      subst hidx
      cases Result.ok_injective h
      exact substitute_lvlEval_aux hlen hl (fun _ _ hx => hx) hw hvals hsub
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h


private theorem make_max_levelWF {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b res : U32} (hw : LevelArenaWF source)
    (h : verified_level_store.make_max source hints a b = ok (some res, source', hints')) :
    LevelArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; exact ⟨hw, .refl _⟩
  · split at h
    · cases Result.ok_injective h; exact ⟨hw, .refl _⟩
    · split at h
      · cases Result.ok_injective h; exact ⟨hw, .refl _⟩
      · obtain ⟨hw', hx, _⟩ := intern_spec hw h; exact ⟨hw', hx⟩

private theorem make_imax_levelWF {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b res : U32} (hw : LevelArenaWF source)
    (h : verified_level_store.make_imax source hints a b = ok (some res, source', hints')) :
    LevelArenaWF source' ∧ ArenaExtends source source' := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; exact ⟨hw, .refl _⟩
  · split at h
    · cases Result.ok_injective h; exact ⟨hw, .refl _⟩
    · split at h
      · cases Result.ok_injective h; exact ⟨hw, .refl _⟩
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · exact make_max_levelWF hw h
        · obtain ⟨hw', hx, _⟩ := intern_spec hw h; exact ⟨hw', hx⟩

theorem make_max_uFlat {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32}
    (hf : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (h : verified_level_store.make_max source hints a b = ok (o, source', hints')) :
    ∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; exact hf
  · split at h
    · cases Result.ok_injective h; exact hf
    · split at h
      · cases Result.ok_injective h; exact hf
      · exact intern_uFlat hf h

theorem make_imax_uFlat {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {a b : U32} {o : Option U32}
    (hf : ∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (h : verified_level_store.make_imax source hints a b = ok (o, source', hints')) :
    ∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; exact hf
  · split at h
    · cases Result.ok_injective h; exact hf
    · split at h
      · cases Result.ok_injective h; exact hf
      · obtain ⟨_, _, h⟩ := bind_eq_ok h
        split at h
        · exact make_max_uFlat hf h
        · exact intern_uFlat hf h

private theorem substitute_uFlat_aux {params args : Slice U32}
    {cells : Nat → Option level_ast.Univ} {l : U32} {lv : Lvl}
    (hl : LvlEval cells l lv) :
    ∀ {source source' : verified_arena.Arena level_ast.Univ}
      {hints hints' : verified_interner.Interner level_ast.Univ U32} {res : U32},
      (∀ i x, cells i = some x → arenaCell source i = some x) →
      LevelArenaWF source →
      (∀ fm, (alloc.sync.Arc.deref hints.base).flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      verified_level_subst.substitute source hints l params args = ok (some res, source', hints') →
      LevelArenaWF source' ∧ ArenaExtends source source' ∧
      (∀ fm, (alloc.sync.Arc.deref hints'.base).flat = some fm →
        FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  induction hl with
  | @zero l hi =>
    intro source source' hints hints' res hsub hw hf h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨hw, .refl _, hf⟩
  | @param l p hi =>
    intro source source' hints hints' res hsub hw hf h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨o, _, h⟩ := bind_eq_ok h
    cases o <;> (simp only [bind_ok] at h; cases Result.ok_injective h; exact ⟨hw, .refl _, hf⟩)
  | @succ l a ua hi ha ih =>
    intro source source' hints hints' res hsub hw hf h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [Aeneas.Std.bind_assoc] at h
    obtain ⟨⟨o1, s1, m1⟩, hsub1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some a' =>
      obtain ⟨hw1, hext1, hf1⟩ := ih hsub hw hf hsub1
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      obtain ⟨⟨o2, s2, m2⟩, hint, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      obtain ⟨hw2, hext2, _⟩ := intern_spec hw1 hint
      exact ⟨hw2, hext1.trans hext2, intern_uFlat hf1 hint⟩
  | @max l a b ua ub hi ha hb iha ihb =>
    intro source source' hints hints' res hsub hw hf h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [bind_ok] at h
    change (do
      let (o1, s1, m1) ← verified_level_subst.substitute source hints a params args
      match o1 with
      | none => ok (none, s1, m1)
      | some a' => do
        let (o2, s2, m2) ← verified_level_subst.substitute s1 m1 b params args
        match o2 with
        | none => ok (none, s2, m2)
        | some b' => verified_level_store.make_max s2 m2 a' b') = ok (some res, source', hints') at h
    obtain ⟨⟨o1, s1, m1⟩, hsub1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some a' =>
      obtain ⟨hw1, hext1, hf1⟩ := iha hsub hw hf hsub1
      obtain ⟨⟨o2, s2, m2⟩, hsub2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some b' =>
        have hsub1' : ∀ i x, cells i = some x → arenaCell s1 i = some x :=
          fun i x hx => hext1 i x (hsub i x hx)
        obtain ⟨hw2, hext2, hf2⟩ := ihb hsub1' hw1 hf1 hsub2
        change verified_level_store.make_max s2 m2 a' b' = ok (some res, source', hints') at h
        have hwf3 := make_max_levelWF hw2 h
        exact ⟨hwf3.1, (hext1.trans hext2).trans hwf3.2, make_max_uFlat hf2 h⟩
  | @imax l a b ua ub hi ha hb iha ihb =>
    intro source source' hints hints' res hsub hw hf h
    have hi' := hsub _ _ hi
    rw [verified_level_subst.substitute.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨node, hget, h⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hget
    simp only [U32.cast_Usize_val_eq, hi'] at hcell
    cases Option.some.inj hcell
    simp only [bind_ok] at h
    change (do
      let (o1, s1, m1) ← verified_level_subst.substitute source hints a params args
      match o1 with
      | none => ok (none, s1, m1)
      | some a' => do
        let (o2, s2, m2) ← verified_level_subst.substitute s1 m1 b params args
        match o2 with
        | none => ok (none, s2, m2)
        | some b' => verified_level_store.make_imax s2 m2 a' b') = ok (some res, source', hints') at h
    obtain ⟨⟨o1, s1, m1⟩, hsub1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => simp at h
    | some a' =>
      obtain ⟨hw1, hext1, hf1⟩ := iha hsub hw hf hsub1
      obtain ⟨⟨o2, s2, m2⟩, hsub2, h⟩ := bind_eq_ok h
      cases o2 with
      | none => simp at h
      | some b' =>
        have hsub1' : ∀ i x, cells i = some x → arenaCell s1 i = some x :=
          fun i x hx => hext1 i x (hsub i x hx)
        obtain ⟨hw2, hext2, hf2⟩ := ihb hsub1' hw1 hf1 hsub2
        change verified_level_store.make_imax s2 m2 a' b' = ok (some res, source', hints') at h
        have hwf3 := make_imax_levelWF hw2 h
        exact ⟨hwf3.1, (hext1.trans hext2).trans hwf3.2, make_imax_uFlat hf2 h⟩

theorem universes_subst_level_uFlat {u0 u1 : term.Universes}
    {params args : Slice U32} {l res : U32} {lv : Lvl}
    (hw : LevelArenaWF u0.levels) (hf : LevelMapFlatOK u0)
    (hl : LvlEval (arenaCell u0.levels) l lv)
    (h : term.Universes.subst_level u0 l params args = ok (res, u1)) :
    LevelMapFlatOK u1 := by
  unfold term.Universes.subst_level at h
  dsimp only at h
  split at h
  · obtain ⟨⟨o, a', m'⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    cases o with
    | none => simp [core.option.Option.expect, ofOption] at hi1
    | some idx =>
      simp only [core.option.Option.expect, ofOption] at hi1
      have hidx : idx = i1 := Result.ok_injective hi1
      subst hidx
      cases Result.ok_injective h
      exact (substitute_uFlat_aux hl (fun _ _ hx => hx) hw hf hsub).2.2
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp at h

/-! ### 2. Table Invariants for Level Caches -/

/-- Exact syntactic DAG correspondence between a store universe level `r` in arena `a` and a
source universe level `l` in `W.srcLevel` (preserved by `import_level`, which copies nodes
without simplification). -/
inductive LvlMatchesSrc (W : World) (a : verified_arena.Arena level_ast.Univ) : U32 → U32 → Prop where
  | zero {r l} : arenaCell a r.val = some .Zero → W.srcLevel l = some .Zero → LvlMatchesSrc W a r l
  | param {r l p} : arenaCell a r.val = some (.Param p) → W.srcLevel l = some (.Param p) →
      LvlMatchesSrc W a r l
  | succ {r l ra la} : arenaCell a r.val = some (.Succ ra) → W.srcLevel l = some (.Succ la) →
      LvlMatchesSrc W a ra la → LvlMatchesSrc W a r l
  | max {r l ra rb la lb} : arenaCell a r.val = some (.Max ra rb) →
      W.srcLevel l = some (.Max la lb) →
      LvlMatchesSrc W a ra la → LvlMatchesSrc W a rb lb → LvlMatchesSrc W a r l
  | imax {r l ra rb la lb} : arenaCell a r.val = some (.IMax ra rb) →
      W.srcLevel l = some (.IMax la lb) →
      LvlMatchesSrc W a ra la → LvlMatchesSrc W a rb lb → LvlMatchesSrc W a r l

theorem LvlMatchesSrc.mono {W : World} {a a' : verified_arena.Arena level_ast.Univ}
    (hext : ArenaExtends a a') {r l : U32} (h : LvlMatchesSrc W a r l) :
    LvlMatchesSrc W a' r l := by
  induction h with
  | zero h1 h2 => exact .zero (hext _ _ h1) h2
  | param h1 h2 => exact .param (hext _ _ h1) h2
  | succ h1 h2 _ ih => exact .succ (hext _ _ h1) h2 ih
  | max h1 h2 _ _ ih1 ih2 => exact .max (hext _ _ h1) h2 ih1 ih2
  | imax h1 h2 _ _ ih1 ih2 => exact .imax (hext _ _ h1) h2 ih1 ih2

/-- Syntactic correspondence between an interned store level list `l` and a list of source
universe IDs `js`. -/
def LvlsMatchesSrc (W : World) (R : Rd) (l : nbe.List) (js : List U32) : Prop :=
  ∃ sl, R.s.lists.val[l.val]? = some sl ∧ List.Forall₂ (LvlMatchesSrc W R.s.u.levels) sl.val js

theorem LvlsMatchesSrc.mono {W : World} {R R' : Rd} (hext : StoreExtends R R')
    {l : nbe.List} {js : List U32} (h : LvlsMatchesSrc W R l js) :
    LvlsMatchesSrc W R' l js := by
  obtain ⟨sl, hsl, hfor⟩ := h
  exact ⟨sl, hext.lists _ _ hsl, hfor.imp (fun _ _ hm => hm.mono hext.levels)⟩

def ImportedTableOK (W : World) (R : Rd) : Prop :=
  ∀ k r, TableHas R.s.imported k r →
    ∃ l u, k.val = l.val ∧ W.level l = some u ∧ R.LvlReads r u ∧ LvlMatchesSrc W R.s.u.levels r l

def ConstListsTableOK (W : World) (R : Rd) : Prop :=
  ∀ k l, TableHas R.s.const_lists k l →
    ∃ e n tus ls, k.val = e.val ∧ W.node e = some (.Const n tus) ∧ W.args tus = some ls ∧
      R.LvlsReads l ls ∧ LvlsMatchesSrc W R l (UniverseArgs.toList tus)

def SubstLevelsTableOK (R : Rd) : Prop :=
  ∀ k r, TableHas R.s.subst_levels k r →
    ∃ s l f u, k.val = s.val * 2 ^ 32 + l.val ∧ R.SubstReads s f ∧ R.LvlReads l u ∧
      R.LvlReads r (fun φ => u (f φ))

def SubstListsTableOK (R : Rd) : Prop :=
  ∀ k r, TableHas R.s.subst_lists k r →
    ∃ s l f us, k.val = s.val * 2 ^ 32 + l.val ∧ R.SubstReads s f ∧ R.LvlsReads l us ∧
      R.LvlsReads r (us.map (fun u φ => u (f φ)))

theorem ImportedTableOK.mono {W : World} {R R' : Rd} (h : ImportedTableOK W R)
    (hext : StoreExtends R R') (hsame : R'.s.imported = R.s.imported) : ImportedTableOK W R' := by
  intro k r hk
  obtain ⟨l, u, hkv, hlv, hr, hm⟩ := h k r (hsame ▸ hk)
  exact ⟨l, u, hkv, hlv, hext.lvl hr, hm.mono hext.levels⟩

theorem ConstListsTableOK.mono {W : World} {R R' : Rd} (h : ConstListsTableOK W R)
    (hext : StoreExtends R R') (hsame : R'.s.const_lists = R.s.const_lists) : ConstListsTableOK W R' := by
  intro k l hk
  obtain ⟨e, n, tus, ls, hkv, hn, ha, hr, hm⟩ := h k l (hsame ▸ hk)
  exact ⟨e, n, tus, ls, hkv, hn, ha, hext.lvls hr, hm.mono hext⟩

theorem SubstLevelsTableOK.mono {R R' : Rd} (h : SubstLevelsTableOK R)
    (hext : StoreExtends R R') (hsame : R'.s.subst_levels = R.s.subst_levels) : SubstLevelsTableOK R' := by
  intro k r hk
  obtain ⟨s, l, f, u, hkv, hsf, hlu, hru⟩ := h k r (hsame ▸ hk)
  exact ⟨s, l, f, u, hkv, hext.subst hsf, hext.lvl hlu, hext.lvl hru⟩

theorem SubstListsTableOK.mono {R R' : Rd} (h : SubstListsTableOK R)
    (hext : StoreExtends R R') (hsame : R'.s.subst_lists = R.s.subst_lists) : SubstListsTableOK R' := by
  intro k r hk
  obtain ⟨s, l, f, us, hkv, hsf, hlu, hru⟩ := h k r (hsame ▸ hk)
  exact ⟨s, l, f, us, hkv, hext.subst hsf, hext.lvls hlu, hext.lvls hru⟩

theorem StoreExtends.of_universes {s s' : nbe.Store} {env : env.Environment}
    (hu : ArenaExtends s.u.levels s'.u.levels)
    (hvals : s'.vals = s.vals) (henvs : s'.envs = s.envs)
    (hspines : s'.spines = s.spines) (hsa : s'.spine_args = s.spine_args)
    (hfv : s'.frame_values = s.frame_values) (hlists : s'.lists = s.lists)
    (hnats : s'.nats = s.nats) (hsubsts : s'.substs = s.substs) (hlocals : s'.locals = s.locals) :
    StoreExtends ⟨s, env⟩ ⟨s', env⟩ where
  levels := hu
  vals := by simp only [Rd.slotVal, hvals]; exact fun _ _ h => h
  envs := by simp only [Rd.envAt, henvs]; exact fun _ _ h => h
  spines := by rw [hspines]; exact fun _ _ h => h
  spine_args := by rw [hsa]; exact fun _ _ h => h
  frame_values := by rw [hfv]; exact fun _ _ h => h
  lists := by rw [hlists]; exact fun _ _ h => h
  nats := by rw [hnats]; exact fun _ _ h => h
  substs := by rw [hsubsts]; exact fun _ _ h => h
  locals := by rw [hlocals]; exact fun _ _ h => h

/-- Source-arena level agreement with `W.level`. -/
def SourceLevelsMatch (W : World) (t : term.Terms) : Prop :=
  ArenaWF t.u.levels ∧
  (∀ l u, LvlEval (arenaCell t.u.levels) l u → W.level l = some u) ∧
  ∀ l u, l.val < arenaLen t.u.levels → W.level l = some u → LvlEval (arenaCell t.u.levels) l u

private theorem import_level_finish {W : World} {e e1 e' : nbe.Engine} {l r : U32}
    {node : level_ast.Univ} {u : Lvl}
    (he1Eq : e1 = { e with s := { e.s with u := e1.s.u, imported := e1.s.imported } })
    (hw1 : LevelArenaWF e1.s.u.levels)
    (hext1 : StoreExtends (EngineRd e) (EngineRd e1))
    (hcl1 : StoreClearable e1.s)
    (himp1 : ImportedTableOK W (EngineRd e1))
    (hl : W.level l = some u)
    (hbuild : ∀ (a : verified_arena.Arena level_ast.Univ) (r1 : U32),
      ArenaExtends e1.s.u.levels a → arenaCell a r1.val = some node →
      LvlEval (arenaCell a) r1 u ∧ LvlMatchesSrc W a r1 l)
    (h : (do
      let (r1, u1) ← term.Universes.level e1.s.u node
      let i2 ← verified_arena.Arena.base_len e1.t.u.levels
      if UScalar.cast .Usize l < i2 then do
        let t ← table.Table.insert core.marker.CopyU32 core.default.DefaultU32
          e1.s.imported (core.convert.num.FromU64U32.from l) r1
        ok (r1, { e1 with s := { e1.s with u := u1, imported := t } })
      else ok (r1, { e1 with s := { e1.s with u := u1 } })) = ok (r, e')) :
    LevelArenaWF e'.s.u.levels ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ImportedTableOK W (EngineRd e') ∧
    (EngineRd e').LvlReads r u ∧
    LvlMatchesSrc W e'.s.u.levels r l ∧
    e' = { e with s := { e.s with u := e'.s.u, imported := e'.s.imported } } := by
  obtain ⟨⟨r1, u1⟩, hlv, h⟩ := bind_eq_ok h
  obtain ⟨hw2, hext2, hcell2⟩ := universes_level_spec hw1 hlv
  obtain ⟨blen, _, h⟩ := bind_eq_ok h
  obtain ⟨hread0, hmatch0⟩ := hbuild u1.levels r1 hext2 hcell2
  split at h
  · obtain ⟨t', hins, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hext2' := StoreExtends.of_universes (s := e1.s) (s' := { e1.s with u := u1, imported := t' })
      (env := e1.env) hext2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have heq : { e1 with s := { e1.s with u := u1, imported := t' } } =
        { e with s := { e.s with u := u1, imported := t' } } := by rw [he1Eq]
    refine ⟨hw2, hext1.trans hext2',
      { hcl1 with imported := hcl1.imported.insert (table_key_u32_live l) hins, uFlat := universes_level_uFlat hcl1.uFlat hlv },
      ?_, hread0, hmatch0, heq⟩
    intro k' r' hk'
    rcases table_insert_has hins hk' with ⟨rfl, rfl⟩ | hold
    · exact ⟨l, u, from_u64_u32_val l, hl, hread0, hmatch0⟩
    · obtain ⟨l0, u0, h0, h1, h2, h3⟩ := himp1 k' r' hold
      exact ⟨l0, u0, h0, h1, hext2'.lvl h2, h3.mono hext2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hext2' := StoreExtends.of_universes (s := e1.s) (s' := { e1.s with u := u1 })
      (env := e1.env) hext2 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have heq : { e1 with s := { e1.s with u := u1 } } =
        { e with s := { e.s with u := u1, imported := e1.s.imported } } := by rw [he1Eq]
    exact ⟨hw2, hext1.trans hext2', { hcl1 with uFlat := universes_level_uFlat hcl1.uFlat hlv }, himp1.mono hext2' rfl, hread0, hmatch0, heq⟩

private theorem import_level_spec_aux {W : World} {t : term.Terms}
    (hsrc : SourceLevelsMatch W t)
    (hsrcCell : ∀ l x, arenaCell t.u.levels l.val = some x → W.srcLevel l = some x)
    {l : U32} {u : Lvl} (hev : LvlEval (arenaCell t.u.levels) l u) :
    ∀ {e e' : nbe.Engine} {r : U32},
      e.t = t →
      LevelArenaWF e.s.u.levels →
      StoreClearable e.s →
      ImportedTableOK W (EngineRd e) →
      nbe.Engine.import_level e l = ok (r, e') →
      LevelArenaWF e'.s.u.levels ∧
      StoreExtends (EngineRd e) (EngineRd e') ∧
      StoreClearable e'.s ∧
      ImportedTableOK W (EngineRd e') ∧
      (EngineRd e').LvlReads r u ∧
      LvlMatchesSrc W e'.s.u.levels r l ∧
      e' = { e with s := { e.s with u := e'.s.u, imported := e'.s.imported } } := by
  induction hev with
  | @zero l hi =>
    intro e e' r ht hw hcl himp h
    have hl : W.level l = some Lvl.zero := hsrc.2.1 l Lvl.zero (.zero hi)
    rw [nbe.Engine.import_level.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, hget, h⟩ := bind_eq_ok h
    cases o with
    | some rv =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨l', u', hkEq, hlv', hread, hm⟩ := himp _ rv (table_get_has' hget)
      rw [from_u64_u32_val] at hkEq
      have hlEq : l' = l := UScalar.eq_of_val_eq hkEq.symm
      subst hlEq; rw [hl] at hlv'; cases hlv'
      exact ⟨hw, .refl _, hcl, himp, hread, hm, rfl⟩
    | none =>
      obtain ⟨un, hun, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hun
      rw [cast_u32_usize_val, ht, hi] at hcell
      cases Option.some.inj hcell
      obtain ⟨⟨e1, node⟩, hpair, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
      exact import_level_finish rfl hw (.refl _) hcl himp hl
        (fun _ _ _ hc => ⟨.zero hc, .zero hc (hsrcCell _ _ hi)⟩) h
  | @param l p hi =>
    intro e e' r ht hw hcl himp h
    have hl : W.level l = some (Lvl.param p) := hsrc.2.1 l (Lvl.param p) (.param hi)
    rw [nbe.Engine.import_level.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, hget, h⟩ := bind_eq_ok h
    cases o with
    | some rv =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨l', u', hkEq, hlv', hread, hm⟩ := himp _ rv (table_get_has' hget)
      rw [from_u64_u32_val] at hkEq
      have hlEq : l' = l := UScalar.eq_of_val_eq hkEq.symm
      subst hlEq; rw [hl] at hlv'; cases hlv'
      exact ⟨hw, .refl _, hcl, himp, hread, hm, rfl⟩
    | none =>
      obtain ⟨un, hun, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hun
      rw [cast_u32_usize_val, ht, hi] at hcell
      cases Option.some.inj hcell
      obtain ⟨⟨e1, node⟩, hpair, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
      exact import_level_finish rfl hw (.refl _) hcl himp hl
        (fun _ _ _ hc => ⟨.param hc, .param hc (hsrcCell _ _ hi)⟩) h
  | @succ l a ua hi ha ih =>
    intro e e' r ht hw hcl himp h
    have hl : W.level l = some ua.succ := hsrc.2.1 l ua.succ (.succ hi ha)
    rw [nbe.Engine.import_level.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, hget, h⟩ := bind_eq_ok h
    cases o with
    | some rv =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨l', u', hkEq, hlv', hread, hm⟩ := himp _ rv (table_get_has' hget)
      rw [from_u64_u32_val] at hkEq
      have hlEq : l' = l := UScalar.eq_of_val_eq hkEq.symm
      subst hlEq; rw [hl] at hlv'; cases hlv'
      exact ⟨hw, .refl _, hcl, himp, hread, hm, rfl⟩
    | none =>
      obtain ⟨un, hun, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hun
      rw [cast_u32_usize_val, ht, hi] at hcell
      cases Option.some.inj hcell
      obtain ⟨⟨e1, node⟩, hpair, h⟩ := bind_eq_ok h
      dsimp only at hpair
      obtain ⟨⟨a', e1'⟩, haImp, hpair⟩ := bind_eq_ok hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
      obtain ⟨hw1, hext1, hcl1, himp1, hreadA, hmA, he1Eq⟩ := ih ht hw hcl himp haImp
      exact import_level_finish he1Eq hw1 hext1 hcl1 himp1 hl
        (fun _ _ hex hc => ⟨.succ hc (hreadA.mono hex), .succ hc (hsrcCell _ _ hi) (hmA.mono hex)⟩) h
  | @max l a b ua ub hi ha hb iha ihb =>
    intro e e' r ht hw hcl himp h
    have hl : W.level l = some (ua.max ub) := hsrc.2.1 l (ua.max ub) (.max hi ha hb)
    rw [nbe.Engine.import_level.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, hget, h⟩ := bind_eq_ok h
    cases o with
    | some rv =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨l', u', hkEq, hlv', hread, hm⟩ := himp _ rv (table_get_has' hget)
      rw [from_u64_u32_val] at hkEq
      have hlEq : l' = l := UScalar.eq_of_val_eq hkEq.symm
      subst hlEq; rw [hl] at hlv'; cases hlv'
      exact ⟨hw, .refl _, hcl, himp, hread, hm, rfl⟩
    | none =>
      obtain ⟨un, hun, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hun
      rw [cast_u32_usize_val, ht, hi] at hcell
      cases Option.some.inj hcell
      obtain ⟨⟨e2, node⟩, hpair, h⟩ := bind_eq_ok h
      dsimp only at hpair
      obtain ⟨⟨a', e1⟩, haImp, hpair⟩ := bind_eq_ok hpair
      obtain ⟨⟨b', e2'⟩, hbImp, hpair⟩ := bind_eq_ok hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
      obtain ⟨hw1, hext1, hcl1, himp1, hreadA, hmA, he1Eq⟩ := iha ht hw hcl himp haImp
      have ht1 : e1.t = t := by rw [he1Eq, ht]
      obtain ⟨hw2, hext2, hcl2, himp2, hreadB, hmB, he2Eq⟩ := ihb ht1 hw1 hcl1 himp1 hbImp
      have he2Eq' : e2' = { e with s := { e.s with u := e2'.s.u, imported := e2'.s.imported } } := by
        rw [he2Eq, he1Eq]
      exact import_level_finish he2Eq' hw2 (hext1.trans hext2) hcl2 himp2 hl
        (fun _ _ hex hc => ⟨.max hc ((hext2.lvl hreadA).mono hex) (hreadB.mono hex),
          .max hc (hsrcCell _ _ hi) ((hmA.mono hext2.levels).mono hex) (hmB.mono hex)⟩) h
  | @imax l a b ua ub hi ha hb iha ihb =>
    intro e e' r ht hw hcl himp h
    have hl : W.level l = some (ua.imax ub) := hsrc.2.1 l (ua.imax ub) (.imax hi ha hb)
    rw [nbe.Engine.import_level.eq_def] at h
    simp only [lift, bind_ok] at h
    obtain ⟨o, hget, h⟩ := bind_eq_ok h
    cases o with
    | some rv =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨l', u', hkEq, hlv', hread, hm⟩ := himp _ rv (table_get_has' hget)
      rw [from_u64_u32_val] at hkEq
      have hlEq : l' = l := UScalar.eq_of_val_eq hkEq.symm
      subst hlEq; rw [hl] at hlv'; cases hlv'
      exact ⟨hw, .refl _, hcl, himp, hread, hm, rfl⟩
    | none =>
      obtain ⟨un, hun, h⟩ := bind_eq_ok h
      have hcell := arenaCell_of_get hun
      rw [cast_u32_usize_val, ht, hi] at hcell
      cases Option.some.inj hcell
      obtain ⟨⟨e2, node⟩, hpair, h⟩ := bind_eq_ok h
      dsimp only at hpair
      obtain ⟨⟨a', e1⟩, haImp, hpair⟩ := bind_eq_ok hpair
      obtain ⟨⟨b', e2'⟩, hbImp, hpair⟩ := bind_eq_ok hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpair)
      obtain ⟨hw1, hext1, hcl1, himp1, hreadA, hmA, he1Eq⟩ := iha ht hw hcl himp haImp
      have ht1 : e1.t = t := by rw [he1Eq, ht]
      obtain ⟨hw2, hext2, hcl2, himp2, hreadB, hmB, he2Eq⟩ := ihb ht1 hw1 hcl1 himp1 hbImp
      have he2Eq' : e2' = { e with s := { e.s with u := e2'.s.u, imported := e2'.s.imported } } := by
        rw [he2Eq, he1Eq]
      exact import_level_finish he2Eq' hw2 (hext1.trans hext2) hcl2 himp2 hl
        (fun _ _ hex hc => ⟨.imax hc ((hext2.lvl hreadA).mono hex) (hreadB.mono hex),
          .imax hc (hsrcCell _ _ hi) ((hmA.mono hext2.levels).mono hex) (hmB.mono hex)⟩) h

/-- `nbe.Engine.import_level` imports a source level into `s.u`, preserving `LevelArenaWF`,
`StoreClearable`, `StoreExtends`, `ImportedTableOK`, and `LvlMatchesSrc`. -/
theorem import_level_spec {W : World} {e e' : nbe.Engine} {l r : U32} {u : Lvl}
    (hsrc : SourceLevelsMatch W e.t)
    (hsrcCell : ∀ j x, arenaCell e.t.u.levels j.val = some x → W.srcLevel j = some x)
    (hw : LevelArenaWF e.s.u.levels)
    (hcl : StoreClearable e.s)
    (himp : ImportedTableOK W (EngineRd e))
    (hl : W.level l = some u)
    (h : nbe.Engine.import_level e l = ok (r, e')) :
    LevelArenaWF e'.s.u.levels ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ImportedTableOK W (EngineRd e') ∧
    (EngineRd e').LvlReads r u ∧
    LvlMatchesSrc W e'.s.u.levels r l ∧
    e' = { e with s := { e.s with u := e'.s.u, imported := e'.s.imported } } := by
  by_cases hlt : l.val < arenaLen e.t.u.levels
  · exact import_level_spec_aux hsrc hsrcCell (hsrc.2.2 l u hlt hl) rfl hw hcl himp h
  -- A handle outside the source arena can only be served by the imported table.
  rw [nbe.Engine.import_level.eq_def] at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, hget, h⟩ := bind_eq_ok h
  cases o with
  | some rv =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨l', u', hkEq, hlv', hread, hm⟩ := himp _ rv (table_get_has' hget)
    rw [from_u64_u32_val] at hkEq
    have hlEq : l' = l := UScalar.eq_of_val_eq hkEq.symm
    subst hlEq; rw [hl] at hlv'; cases hlv'
    exact ⟨hw, .refl _, hcl, himp, hread, hm, rfl⟩
  | none =>
    obtain ⟨un, hun, _⟩ := bind_eq_ok h
    have hcell := arenaCell_of_get hun
    rw [cast_u32_usize_val] at hcell
    exact absurd (hsrc.1.some_lt hcell) hlt

private theorem smallvec_push_data {A T : Type} (inst : smallvec.Array A T)
    {v v' : smallvec.SmallVec A T} {x : T}
    (h : smallvec.SmallVec.push inst v x = ok v') : v'.data.val = v.data.val ++ [x] := by
  unfold smallvec.SmallVec.push at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact vec_push_eq hd

private theorem drop_cons_of_lt {α : Type} {xs : List α} {i : Nat} (hi : i < xs.length) :
    xs.drop i = (xs[i]'hi) :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a xs ih =>
    cases i with
    | zero => simp
    | succ i => exact ih (by simpa using hi)

private theorem forall2_append {α β : Type _} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

private theorem const_levels_loop_spec {W : World} :
    ∀ (rem : List U32) (iter : core.slice.iter.Iter U32)
      (e e' : nbe.Engine) (acc res : smallvec.SmallVec (Array U32 4#usize) U32)
      (accUs remUs : List Lvl) (accSrc : List U32),
      iter.slice.val.drop iter.i = rem →
      SourceLevelsMatch W e.t →
      (∀ j x, arenaCell e.t.u.levels j.val = some x → W.srcLevel j = some x) →
      LevelArenaWF e.s.u.levels →
      StoreClearable e.s →
      ImportedTableOK W (EngineRd e) →
      List.Forall₂ (EngineRd e).LvlReads acc.data.val accUs →
      List.Forall₂ (LvlMatchesSrc W e.s.u.levels) acc.data.val accSrc →
      rem.mapM W.level = some remUs →
      nbe.Engine.const_levels_loop iter e acc = ok (e', res) →
      LevelArenaWF e'.s.u.levels ∧
      StoreExtends (EngineRd e) (EngineRd e') ∧
      StoreClearable e'.s ∧
      ImportedTableOK W (EngineRd e') ∧
      List.Forall₂ (EngineRd e').LvlReads res.data.val (accUs ++ remUs) ∧
      List.Forall₂ (LvlMatchesSrc W e'.s.u.levels) res.data.val (accSrc ++ rem) ∧
      e' = { e with s := { e.s with u := e'.s.u, imported := e'.s.imported } } := by
  intro rem
  induction rem with
  | nil =>
    intro iter e e' acc res accUs remUs accSrc hrem hsrc hsrcCell hw hcl himp hacc haccSrc hmap h
    rw [nbe.Engine.const_levels_loop.eq_def] at h
    unfold core.slice.iter.IteratorSliceIter.next at h
    have hge : ¬ (iter.i < iter.slice.val.length) := by
      intro hlt
      have hne : (iter.slice.val.drop iter.i).length > 0 := by rw [List.length_drop]; omega
      rw [hrem] at hne; simp at hne
    have hge' : ¬ (iter.i < iter.slice.len.val) := by simpa [Slice.len] using hge
    simp only [hge', ↓reduceDIte, bind_ok] at h
    cases Result.ok_injective h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
    subst remUs
    exact ⟨hw, .refl _, hcl, himp, by simpa using hacc, by simpa using haccSrc, rfl⟩
  | cons hd tl ih =>
    intro iter e e' acc res accUs remUs accSrc hrem hsrc hsrcCell hw hcl himp hacc haccSrc hmap h
    rw [nbe.Engine.const_levels_loop.eq_def] at h
    unfold core.slice.iter.IteratorSliceIter.next at h
    have hlt : iter.i < iter.slice.val.length := by
      by_contra hge
      rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)] at hrem
      cases hrem
    have hlt' : iter.i < iter.slice.len.val := by simpa [Slice.len] using hlt
    have hcons := drop_cons_of_lt hlt
    rw [hrem] at hcons
    have hhd : iter.slice.val[iter.i]'hlt = hd := (List.cons.inj hcons).1.symm
    have htl : iter.slice.val.drop (iter.i + 1) = tl := (List.cons.inj hcons).2.symm
    simp only [hlt', ↓reduceDIte, bind_ok] at h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hmap
    obtain ⟨uHd, huHd, uTl, huTl, rfl⟩ := hmap
    obtain ⟨⟨r1, e1⟩, himpCall, h⟩ := bind_eq_ok h
    obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
    have hpushVal : acc1.data.val = acc.data.val ++ [r1] := smallvec_push_data _ hpush
    change e.import_level (iter.slice.val[iter.i]'hlt) = ok (r1, e1) at himpCall
    rw [hhd] at himpCall
    obtain ⟨hw1, hext1, hcl1, himp1, hread1, hm1, he1Eq⟩ :=
      import_level_spec hsrc hsrcCell hw hcl himp huHd himpCall
    have hsrc1 : SourceLevelsMatch W e1.t := by rw [he1Eq]; exact hsrc
    have hsrcCell1 : ∀ j x, arenaCell e1.t.u.levels j.val = some x → W.srcLevel j = some x := by
      rw [he1Eq]; exact hsrcCell
    have hacc1 : List.Forall₂ (EngineRd e1).LvlReads acc1.data.val (accUs ++ [uHd]) := by
      rw [hpushVal]
      exact forall2_append (hacc.imp (fun _ _ hr => hext1.lvl hr)) (.cons hread1 .nil)
    have haccSrc1 : List.Forall₂ (LvlMatchesSrc W e1.s.u.levels) acc1.data.val (accSrc ++ [hd]) := by
      rw [hpushVal]
      exact forall2_append (haccSrc.imp (fun _ _ hr => hr.mono hext1.levels)) (.cons hm1 .nil)
    obtain ⟨hw2, hext2, hcl2, himp2, hres, hresSrc, he2Eq⟩ :=
      ih _ e1 e' acc1 res (accUs ++ [uHd]) uTl (accSrc ++ [hd]) htl hsrc1 hsrcCell1 hw1 hcl1 himp1 hacc1 haccSrc1 huTl h
    refine ⟨hw2, hext1.trans hext2, hcl2, himp2, by simpa [List.append_assoc] using hres,
      by simpa [List.append_assoc] using hresSrc, ?_⟩
    rw [he2Eq, he1Eq]

/-- `nbe.Engine.const_levels` imports and interns a constant term's universe arguments. -/
theorem const_levels_spec {W : World} {e e' : nbe.Engine} {id n : U32}
    {tus : expr_ast.universe_args.UniverseArgs} {ls : List Lvl} {l : nbe.List}
    (hsrc : SourceLevelsMatch W e.t)
    (hsrcCell : ∀ j x, arenaCell e.t.u.levels j.val = some x → W.srcLevel j = some x)
    (huargs : ∀ vw us, nbe.Engine.view e = ok vw → nbe.View.universe_args vw id = ok us → us.data.val = UniverseArgs.toList tus)
    (hw : LevelArenaWF e.s.u.levels)
    (hcl : StoreClearable e.s)
    (himp : ImportedTableOK W (EngineRd e))
    (hlists : ListTablesOK (EngineRd e))
    (hclists : ConstListsTableOK W (EngineRd e))
    (hlist0 : e.s.lists.val[0]? = some (Slice.from [] (by simp)))
    (hid : W.node id = some (.Const n tus))
    (hargs : W.args tus = some ls)
    (h : nbe.Engine.const_levels e id = ok (l, e')) :
    LevelArenaWF e'.s.u.levels ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ImportedTableOK W (EngineRd e') ∧
    ListTablesOK (EngineRd e') ∧
    ConstListsTableOK W (EngineRd e') ∧
    (EngineRd e').LvlsReads l ls ∧
    LvlsMatchesSrc W (EngineRd e') l (UniverseArgs.toList tus) ∧
    e' = { e with s := { e.s with u := e'.s.u, imported := e'.s.imported,
                                  lists := e'.s.lists, lists_bytes := e'.s.lists_bytes,
                                  list1 := e'.s.list1, list2 := e'.s.list2,
                                  list_ids := e'.s.list_ids,
                                  const_lists := e'.s.const_lists } } := by
  unfold nbe.Engine.const_levels at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, hget, h⟩ := bind_eq_ok h
  cases o with
  | some lv =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨id', n', tus', ls', hkEq, hid', hargs', hread, hm⟩ := hclists _ lv (table_get_has' hget)
    rw [from_u64_u32_val] at hkEq
    have hidEq : id' = id := UScalar.eq_of_val_eq hkEq.symm
    subst hidEq; rw [hid] at hid'; cases hid'; rw [hargs] at hargs'; cases hargs'
    exact ⟨hw, .refl _, hcl, himp, hlists, hclists, hread, hm, rfl⟩
  | none =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨us, hus, h⟩ := bind_eq_ok h
    have husVal : us.data.val = UniverseArgs.toList tus := huargs vw us hvw hus
    obtain ⟨bemp, hbemp, h⟩ := bind_eq_ok h
    have hbempEq : bemp = us.data.val.isEmpty := by
      unfold smallvec.SmallVec.is_empty at hbemp
      exact (Result.ok_injective hbemp).symm
    cases bemp with
    | true =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hnil : UniverseArgs.toList tus = [] := by
        rw [← husVal]; exact List.isEmpty_iff.mp hbempEq.symm
      have hlsNil : ls = [] := by
        unfold World.args at hargs; rw [hnil] at hargs
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hargs
        exact hargs.symm
      subst hlsNil
      exact ⟨hw, .refl _, hcl, himp, hlists, hclists,
        ⟨Slice.from [] (by simp), hlist0, by simp [Slice.from_val]⟩,
        ⟨Slice.from [] (by simp), hlist0, by rw [hnil]; simp [Slice.from_val]⟩, rfl⟩
    | false =>
      obtain ⟨len, _, h⟩ := bind_eq_ok h
      obtain ⟨levels0, hlv0, h⟩ := bind_eq_ok h
      have hlv0Val : levels0.data.val = [] := by
        unfold smallvec.SmallVec.with_capacity at hlv0
        obtain ⟨_, _, hlv0⟩ := bind_eq_ok hlv0
        dsimp only at hlv0
        split at hlv0
        · cases Result.ok_injective hlv0; rfl
        · simp at hlv0
      obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
      have hiterRem : iter.slice.val.drop iter.i = UniverseArgs.toList tus := by
        unfold SharedASmallVec.Insts.CoreIterTraitsCollectIntoIteratorSharedAClause0_ItemIter.into_iter
          core.slice.Slice.iter at hiter
        cases Result.ok_injective hiter
        change us.data.val.drop 0 = UniverseArgs.toList tus
        simp [husVal]
      obtain ⟨⟨e1, levels1⟩, hloop, h⟩ := bind_eq_ok h
      obtain ⟨hw1, hext1, hcl1, himp1, hreadL, hsrcL, he1Eq⟩ :=
        const_levels_loop_spec (UniverseArgs.toList tus) iter e e1 levels0 levels1 [] ls []
          hiterRem hsrc hsrcCell hw hcl himp (by rw [hlv0Val]; exact .nil) (by rw [hlv0Val]; exact .nil) hargs hloop
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      have hslVal : sl.val = levels1.data.val := by
        unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl
        cases Result.ok_injective hsl; rfl
      obtain ⟨⟨l1, e2⟩, hlistCall, h⟩ := bind_eq_ok h
      have hlists1 : ListTablesOK (EngineRd e1) :=
        hlists.mono hext1
          (fun _ _ hk => by rw [he1Eq] at hk; exact hk)
          (fun _ _ hk => by rw [he1Eq] at hk; exact hk)
          (fun _ _ hk => by rw [he1Eq] at hk; exact hk)
      have hclists1 : ConstListsTableOK W (EngineRd e1) := hclists.mono hext1 (by rw [he1Eq])
      have hreadSl : List.Forall₂ (EngineRd e1).LvlReads sl.val ls := by
        rw [hslVal]; simpa using hreadL
      obtain ⟨⟨sl2, hsl2Get, hsl2Val⟩, hext2, hcl2, hlists2, _, _, _, _⟩ := list_spec hcl1 hlists1 hlistCall
      have hlvReads := list_reads hcl1 hlists1 hreadSl hlistCall
      have he2Eq := list_engine_eq hlistCall
      have hw2 : LevelArenaWF e2.s.u.levels := by rw [he2Eq]; exact hw1
      have hsrcSl : List.Forall₂ (LvlMatchesSrc W e1.s.u.levels) sl.val (UniverseArgs.toList tus) := by
        rw [hslVal]; simpa using hsrcL
      have hlvSrc : LvlsMatchesSrc W (EngineRd e2) l1 (UniverseArgs.toList tus) :=
        ⟨sl2, hsl2Get, by rw [hsl2Val]; exact hsrcSl.imp (fun _ _ hm => hm.mono hext2.levels)⟩
      have himp2 : ImportedTableOK W (EngineRd e2) := himp1.mono hext2 (by rw [he2Eq])
      have hclists2 : ConstListsTableOK W (EngineRd e2) := hclists1.mono hext2 (by rw [he2Eq])
      obtain ⟨s1, _, h⟩ := bind_eq_ok h
      obtain ⟨blen, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨t', hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hext3 : StoreExtends (EngineRd e2) (EngineRd { e2 with s := { e2.s with const_lists := t' } }) :=
          StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        have heq : { e2 with s := { e2.s with const_lists := t' } } =
            { e with s := { e.s with u := e2.s.u, imported := e2.s.imported,
                                     lists := e2.s.lists, lists_bytes := e2.s.lists_bytes,
                                     list1 := e2.s.list1, list2 := e2.s.list2,
                                     list_ids := e2.s.list_ids,
                                     const_lists := t' } } := by rw [he2Eq, he1Eq]
        refine ⟨hw2, (hext1.trans hext2).trans hext3,
          { hcl2 with const_lists := hcl2.const_lists.insert (table_key_u32_live id) hins },
          himp2.mono hext3 rfl,
          hlists2.mono hext3 (fun _ _ hk => hk) (fun _ _ hk => hk) (fun _ _ hk => hk),
          ?_, hext3.lvls hlvReads, hlvSrc.mono hext3, heq⟩
        intro k' l' hk'
        rcases table_insert_has hins hk' with ⟨rfl, rfl⟩ | hold
        · exact ⟨id, n, tus, ls, from_u64_u32_val id, hid, hargs, hext3.lvls hlvReads, hlvSrc.mono hext3⟩
        · obtain ⟨e0, n0, tus0, ls0, h0, h1, h2, h3, h4⟩ := hclists2 k' l' hold
          exact ⟨e0, n0, tus0, ls0, h0, h1, h2, hext3.lvls h3, h4.mono hext3⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have heq : e2 = { e with s := { e.s with u := e2.s.u, imported := e2.s.imported,
                                                 lists := e2.s.lists, lists_bytes := e2.s.lists_bytes,
                                                 list1 := e2.s.list1, list2 := e2.s.list2,
                                                 list_ids := e2.s.list_ids,
                                                 const_lists := e2.s.const_lists } } := by
          rw [he2Eq, he1Eq]
        exact ⟨hw2, hext1.trans hext2, hcl2, himp2, hlists2, hclists2, hlvReads, hlvSrc, heq⟩

/-- `nbe.Engine.subst_level` substitutes an environment's universe substitution into a store level. -/
theorem subst_level_spec {e e' : nbe.Engine} {env1 : nbe.EnvId} {l r : U32} {σ : CEnv} {u : Lvl}
    (hw : LevelArenaWF e.s.u.levels)
    (hcl : StoreClearable e.s)
    (hsub : SubstLevelsTableOK (EngineRd e))
    (henv : EnvRep (EngineRd e) env1 σ)
    (hl : (EngineRd e).LvlReads l u)
    (h : nbe.Engine.subst_level e env1 l = ok (r, e')) :
    LevelArenaWF e'.s.u.levels ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    SubstLevelsTableOK (EngineRd e') ∧
    (EngineRd e').LvlReads r (u.under σ) ∧
    (∀ f, e.region = some f → e'.s.subst_levels = e.s.subst_levels) ∧
    e' = { e with s := { e.s with u := e'.s.u, subst_levels := e'.s.subst_levels } } := by
  unfold nbe.Engine.subst_level at h
  simp only [lift, bind_ok] at h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  rw [alloc.vec.Vec.index_slice_index] at hen
  unfold alloc.vec.Vec.index_usize at hen
  split at hen
  · simp at hen
  · rename_i hgetEn
    cases Result.ok_injective hen
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hgetEn
    have hsubR : (EngineRd e).SubstReads en.subst σ.subst := by
      have henAt : (EngineRd e).envAt env1 = some (Rd.EnvCore.ofNode en) := by
        simp [Rd.envAt, hgetEn]
      cases henv with
      | root ha _ _ hs | cons ha _ _ hs _ _ | dense ha _ _ _ hs _ _ _ _
      | frame ha _ _ _ _ hs _ _ _ _ _ | chain ha _ _ _ _ hs _ _ _ _ _ _ _ =>
        rw [henAt] at ha; cases ha; exact hs.toSubstReads
    by_cases hnone : en.subst = nbe.NONE
    · simp only [hnone, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hid : σ.subst = id := hsubR.functional (.inl ⟨hnone, rfl⟩)
      have huEq : u.under σ = u := by funext φ; simp [Lvl.under, hid]
      rw [huEq]
      exact ⟨hw, .refl _, hcl, hsub, hl, fun _ _ => rfl, rfl⟩
    · simp only [hnone, ↓reduceIte] at h
      obtain ⟨key, hpack, h⟩ := bind_eq_ok h
      have hkeyVal : key.val = en.subst.val * 2 ^ 32 + l.val := pack_val hpack
      have keyLive := pack_ne_empty hpack (subst_index_lt_max hnone)
      obtain ⟨o, hget, h⟩ := bind_eq_ok h
      cases o with
      | some rv =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨s0, l0, f0, u0, hk0, hsf0, hlu0, hru0⟩ := hsub key rv (table_get_has' hget)
        obtain ⟨hsEq, hlEq⟩ := pack_inj (hk0.symm.trans hkeyVal)
        subst hsEq; subst hlEq
        have hfEq : f0 = σ.subst := hsf0.functional hsubR
        have huEq : u0 = u := hlu0.functional hl
        subst hfEq; subst huEq
        exact ⟨hw, .refl _, hcl, hsub, hru0, fun _ _ => rfl, rfl⟩
      | none =>
        obtain ⟨sb, hsbCall, h⟩ := bind_eq_ok h
        rw [alloc.vec.Vec.index_slice_index] at hsbCall
        unfold alloc.vec.Vec.index_usize at hsbCall
        split at hsbCall
        · simp at hsbCall
        · rename_i hsbGet
          cases Result.ok_injective hsbCall
          rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hsbGet
          obtain ⟨lvSlice, hlvCall, h⟩ := bind_eq_ok h
          rw [alloc.vec.Vec.index_slice_index] at hlvCall
          unfold alloc.vec.Vec.index_usize at hlvCall
          split at hlvCall
          · simp at hlvCall
          · rename_i hlvGet
            cases Result.ok_injective hlvCall
            rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hlvGet
            rcases hsubR with ⟨habs, _⟩ | ⟨_, sb', us, hsb', hus, hfEq⟩
            · exact absurd habs hnone
            · rw [hsbGet] at hsb'; cases hsb'
              obtain ⟨lvSlice', hlvGet', hlvForall⟩ := hus
              rw [hlvGet] at hlvGet'; cases hlvGet'
              have hsubR' : (EngineRd e).SubstReads en.subst σ.subst :=
                .inr ⟨hnone, sb, us, hsbGet, ⟨lvSlice, hlvGet, hlvForall⟩, hfEq⟩
              by_cases hlenEq : Slice.len (alloc.sync.Arc.deref sb.params) = Slice.len lvSlice
              · simp only [hlenEq, ↓reduceIte] at h
                obtain ⟨_, branch, h⟩ := bind_eq_ok h
                obtain ⟨⟨r1, u1⟩, hsubCall, branch⟩ := bind_eq_ok branch
                cases Result.ok_injective branch
                have hlen : sb.params.val.length = us.length := by
                  have h1 : sb.params.val.length = lvSlice.val.length := by
                    simpa [Slice.len, alloc.sync.Arc.deref] using congrArg UScalar.val hlenEq
                  rw [h1, List.Forall₂.length_eq hlvForall]
                have hfSubst : σ.subst = substOf sb.params.val us := by
                  rw [hfEq, ite_eq_left hlen]
                obtain ⟨hw1, hext1, hread1⟩ :=
                  universes_subst_level_lvlEval hw hlvForall hl hsubCall
                obtain ⟨_, mode, h⟩ := bind_eq_ok h
                cases Result.ok_injective mode
                split at h
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  have ext := StoreExtends.of_universes (s := e.s) (s' := { e.s with u := u1 })
                    (env := e.env) hext1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
                  refine ⟨hw1, ext, { hcl with uFlat := universes_subst_level_uFlat hw hcl.uFlat hl hsubCall },
                    hsub.mono ext rfl, ?_, fun _ _ => rfl, rfl⟩
                  have fn : (fun φ => u (substOf sb.params.val us φ)) = u.under σ := by
                    funext φ; simp [Lvl.under, hfSubst]
                  change LvlEval (arenaCell u1.levels) _ (u.under σ)
                  rw [← fn]
                  exact hread1
                rename_i idle
                obtain ⟨t', hins, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hext := StoreExtends.of_universes (s := e.s)
                  (s' := { e.s with u := u1, subst_levels := t' }) (env := e.env)
                  hext1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
                have hread1' : (EngineRd { e with s := { e.s with u := u1, subst_levels := t' } }).LvlReads r1 (u.under σ) := by
                  have hfun : (fun φ => u (substOf sb.params.val us φ)) = u.under σ := by
                    funext φ; simp [Lvl.under, hfSubst]
                  dsimp only [alloc.sync.Arc.deref] at hread1
                  change LvlEval (arenaCell u1.levels) r1 (u.under σ)
                  rw [← hfun]
                  exact hread1
                refine ⟨hw1, hext, { hcl with subst_levels := hcl.subst_levels.insert keyLive hins, uFlat := universes_subst_level_uFlat hw hcl.uFlat hl hsubCall },
                  ?_, hread1', fun f hf => False.elim (idle (by rw [hf]; rfl)), rfl⟩
                intro k' r' hk'
                rcases table_insert_has hins hk' with ⟨rfl, rfl⟩ | hold
                · exact ⟨en.subst, l, σ.subst, u, hkeyVal, hext.subst hsubR', hext.lvl hl, hread1'⟩
                · obtain ⟨s0, l0, f0, u0, h0, h1, h2, h3⟩ := hsub k' r' hold
                  exact ⟨s0, l0, f0, u0, h0, hext.subst h1, hext.lvl h2, hext.lvl h3⟩
              · simp only [hlenEq, ↓reduceIte] at h
                obtain ⟨_, branch, h⟩ := bind_eq_ok h
                cases Result.ok_injective branch
                have hne : sb.params.val.length ≠ us.length := by
                  intro heq
                  apply hlenEq
                  apply UScalar.eq_of_val_eq
                  simpa [Slice.len, alloc.sync.Arc.deref, List.Forall₂.length_eq hlvForall] using heq
                have hfId : σ.subst = id := by rw [hfEq, ite_eq_right hne]
                obtain ⟨_, mode, h⟩ := bind_eq_ok h
                cases Result.ok_injective mode
                split at h
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  have eq : u.under σ = u := by funext φ; simp [Lvl.under, hfId]
                  rw [eq]
                  exact ⟨hw, .refl _, hcl, hsub, hl, fun _ _ => rfl, rfl⟩
                rename_i idle
                obtain ⟨t', hins, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hext : StoreExtends (EngineRd e)
                    (EngineRd { e with s := { e.s with subst_levels := t' } }) :=
                  StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                have hread' : (EngineRd { e with s := { e.s with subst_levels := t' } }).LvlReads l (u.under σ) := by
                  have : u.under σ = u := by funext φ; simp [Lvl.under, hfId]
                  rw [this]; exact hl
                refine ⟨hw, hext, { hcl with subst_levels := hcl.subst_levels.insert keyLive hins },
                  ?_, hread', fun f hf => False.elim (idle (by rw [hf]; rfl)), rfl⟩
                intro k' r' hk'
                rcases table_insert_has hins hk' with ⟨rfl, rfl⟩ | hold
                · exact ⟨en.subst, r', σ.subst, u, hkeyVal, hext.subst hsubR', hext.lvl hl, hread'⟩
                · obtain ⟨s0, l0, f0, u0, h0, h1, h2, h3⟩ := hsub k' r' hold
                  exact ⟨s0, l0, f0, u0, h0, hext.subst h1, hext.lvl h2, hext.lvl h3⟩

private theorem range_next_usize_ge {iter : core.ops.range.Range Usize}
    (hge : iter.«end».val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, iter) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
  simp [Nat.not_lt.mpr hge]

private theorem range_next_usize_lt {iter iter1 : core.ops.range.Range Usize} {o : Option Usize}
    (hlt : iter.start.val < iter.«end».val)
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (o, iter1)) :
    ∃ nxt : Usize, o = some iter.start ∧ iter1 = { start := nxt, «end» := iter.«end» } ∧
      nxt.val = iter.start.val + 1 := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize core.cmp.impls.PartialOrdUsize.lt
    core.clone.CloneUsize core.clone.impls.CloneUsize.clone at h
  simp only [hlt, decide_true, ↓reduceIte, bind_ok] at h
  obtain ⟨nxtOpt, hnxtOpt, h⟩ := bind_eq_ok h
  cases nxtOpt with
  | none => simp at h
  | some nxt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    refine ⟨nxt, rfl, rfl, ?_⟩
    unfold core.iter.range.UScalarStep.forward_checked at hnxtOpt
    split at hnxtOpt
    · have heq := Option.some.inj (Result.ok_injective hnxtOpt)
      subst heq
      rfl
    · cases Option.some_ne_none _ (Result.ok_injective hnxtOpt).symm

private theorem subst_list_loop_spec {env1 : nbe.EnvId} {listId : nbe.List} {σ : CEnv}
    {sl : Slice U32} {us : List Lvl} :
    ∀ (k : Nat) (iter : core.ops.range.Range Usize)
      (e e' : nbe.Engine) (acc res : smallvec.SmallVec (Array U32 4#usize) U32),
      iter.start.val + k = iter.«end».val →
      iter.«end».val = sl.val.length →
      e.s.lists.val[listId.val]? = some sl →
      List.Forall₂ (EngineRd e).LvlReads sl.val us →
      LevelArenaWF e.s.u.levels →
      StoreClearable e.s →
      SubstLevelsTableOK (EngineRd e) →
      EnvRep (EngineRd e) env1 σ →
      List.Forall₂ (EngineRd e).LvlReads acc.data.val ((us.take iter.start.val).map (·.under σ)) →
      nbe.Engine.subst_list_loop iter e env1 listId acc = ok (e', res) →
      LevelArenaWF e'.s.u.levels ∧
      StoreExtends (EngineRd e) (EngineRd e') ∧
      StoreClearable e'.s ∧
      SubstLevelsTableOK (EngineRd e') ∧
      List.Forall₂ (EngineRd e').LvlReads res.data.val (us.map (·.under σ)) ∧
      (∀ f, e.region = some f → e'.s.subst_levels = e.s.subst_levels) ∧
      e' = { e with s := { e.s with u := e'.s.u, subst_levels := e'.s.subst_levels } } := by
  intro k
  induction k with
  | zero =>
    intro iter e e' acc res hk hend hlist hfor hw hcl hsub henv hacc h
    rw [nbe.Engine.subst_list_loop.eq_def] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    rw [range_next_usize_ge (by omega)] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hlen : us.length = iter.start.val := by
      have := List.Forall₂.length_eq hfor; omega
    have htake : us.take iter.start.val = us := List.take_of_length_le (by omega)
    rw [htake] at hacc
    exact ⟨hw, .refl _, hcl, hsub, hacc, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    intro iter e e' acc res hk hend hlist hfor hw hcl hsub henv hacc h
    rw [nbe.Engine.subst_list_loop.eq_def] at h
    obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨nxt, rfl, rfl, hnxtVal⟩ := range_next_usize_lt (by omega) hnext
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    simp only [lift] at hi3
    cases Result.ok_injective hi3
    obtain ⟨s, hsCall, h⟩ := bind_eq_ok h
    rw [alloc.vec.Vec.index_slice_index] at hsCall
    unfold alloc.vec.Vec.index_usize at hsCall
    split at hsCall
    · simp at hsCall
    · rename_i hsGet
      cases Result.ok_injective hsCall
      rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val, hlist] at hsGet
      cases Option.some.inj hsGet
      obtain ⟨l0, hl0Call, h⟩ := bind_eq_ok h
      have hidx : iter.start.val < sl.val.length := by omega
      have hidxU : iter.start.val < us.length := by
        have := List.Forall₂.length_eq hfor; omega
      have hl0Eq : l0 = sl.val[iter.start.val]'hidx := by
        have hg := slice_index_usize_eq hl0Call
        rw [List.getElem?_eq_getElem hidx] at hg
        exact (Option.some.inj hg).symm
      have hl0Reads : (EngineRd e).LvlReads l0 (us[iter.start.val]'hidxU) := by
        rw [hl0Eq]
        have hget : ∀ {xs : List U32} {ys : List Lvl} (hr : List.Forall₂ (EngineRd e).LvlReads xs ys)
            (i : Nat) (hi1 : i < xs.length) (hi2 : i < ys.length),
            (EngineRd e).LvlReads (xs[i]'hi1) (ys[i]'hi2) := by
          intro xs ys hr
          induction hr with
          | nil => intro i hi1; cases hi1
          | cons hd _ ih =>
            intro i hi1 hi2
            cases i with
            | zero => exact hd
            | succ i => exact ih i (by simpa using hi1) (by simpa using hi2)
        exact hget hfor iter.start.val hidx hidxU
      obtain ⟨⟨r1, e1⟩, hsubCall, h⟩ := bind_eq_ok h
      obtain ⟨acc1, hpush, h⟩ := bind_eq_ok h
      have hpushVal : acc1.data.val = acc.data.val ++ [r1] := smallvec_push_data _ hpush
      obtain ⟨hw1, hext1, hcl1, hsub1, hread1, hold1, he1Eq⟩ :=
        subst_level_spec hw hcl hsub henv hl0Reads hsubCall
      have hacc1 : List.Forall₂ (EngineRd e1).LvlReads acc1.data.val
          ((us.take nxt.val).map (·.under σ)) := by
        rw [hpushVal, hnxtVal, List.take_succ_eq_append_getElem hidxU, List.map_append, List.map_singleton]
        exact forall2_append (hacc.imp (fun _ _ hr => hext1.lvl hr)) (.cons hread1 .nil)
      obtain ⟨hw2, hext2, hcl2, hsub2, hres, hold2, he2Eq⟩ :=
        ih { start := nxt, «end» := iter.«end» } e1 e' acc1 res (by dsimp only; omega) hend
          (by rw [he1Eq]; exact hlist) (hfor.imp (fun _ _ hr => hext1.lvl hr))
          hw1 hcl1 hsub1 (henv.mono hext1) hacc1 h
      refine ⟨hw2, hext1.trans hext2, hcl2, hsub2, hres, ?_, ?_⟩
      · intro f hf
        exact (hold2 f (by rw [he1Eq]; exact hf)).trans (hold1 f hf)
      rw [he2Eq, he1Eq]

/-- `nbe.Engine.subst_list` substitutes an environment's universe substitution across a level list. -/
theorem subst_list_spec {e e' : nbe.Engine} {env1 : nbe.EnvId} {l r : nbe.List}
    {σ : CEnv} {us : List Lvl}
    (hw : LevelArenaWF e.s.u.levels)
    (hcl : StoreClearable e.s)
    (hlists : ListTablesOK (EngineRd e))
    (hsub : SubstLevelsTableOK (EngineRd e))
    (hsubL : SubstListsTableOK (EngineRd e))
    (henv : EnvRep (EngineRd e) env1 σ)
    (hl : (EngineRd e).LvlsReads l us)
    (hlist0 : e.s.lists.val[0]? = some (Slice.from [] (by simp)))
    (h : nbe.Engine.subst_list e env1 l = ok (r, e')) :
    LevelArenaWF e'.s.u.levels ∧
    StoreExtends (EngineRd e) (EngineRd e') ∧
    StoreClearable e'.s ∧
    ListTablesOK (EngineRd e') ∧
    SubstLevelsTableOK (EngineRd e') ∧
    SubstListsTableOK (EngineRd e') ∧
    (EngineRd e').LvlsReads r (us.map (·.under σ)) ∧
    (∀ f, e.region = some f → e'.s.subst_levels = e.s.subst_levels ∧ e'.s.subst_lists = e.s.subst_lists) ∧
    e' = { e with s := { e.s with u := e'.s.u, lists := e'.s.lists,
                                  lists_bytes := e'.s.lists_bytes,
                                  list1 := e'.s.list1, list2 := e'.s.list2,
                                  list_ids := e'.s.list_ids,
                                  subst_levels := e'.s.subst_levels,
                                  subst_lists := e'.s.subst_lists } } := by
  unfold nbe.Engine.subst_list at h
  simp only [lift, bind_ok] at h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  rw [alloc.vec.Vec.index_slice_index] at hen
  unfold alloc.vec.Vec.index_usize at hen
  split at hen
  · simp at hen
  · rename_i hgetEn
    cases Result.ok_injective hen
    rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hgetEn
    have hsubR : (EngineRd e).SubstReads en.subst σ.subst := by
      have henAt : (EngineRd e).envAt env1 = some (Rd.EnvCore.ofNode en) := by
        simp [Rd.envAt, hgetEn]
      cases henv with
      | root ha _ _ hs | cons ha _ _ hs _ _ | dense ha _ _ _ hs _ _ _ _
      | frame ha _ _ _ _ hs _ _ _ _ _ | chain ha _ _ _ _ hs _ _ _ _ _ _ _ =>
        rw [henAt] at ha; cases ha; exact hs.toSubstReads
    by_cases hnone : en.subst = nbe.NONE
    · simp only [hnone, ↓reduceIte] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hid : σ.subst = id := hsubR.functional (.inl ⟨hnone, rfl⟩)
      have hmap : us.map (·.under σ) = us := by
        have : (fun u : Lvl => u.under σ) = id := by funext u φ; simp [Lvl.under, hid]
        simp [this]
      rw [hmap]
      exact ⟨hw, .refl _, hcl, hlists, hsub, hsubL, hl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
    · simp only [hnone, ↓reduceIte] at h
      by_cases hl0 : l = 0#u32
      · simp only [hl0, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        rw [hl0] at hl
        have husNil : us = [] :=
          hl.functional ⟨Slice.from [] (by simp), hlist0, by simp [Slice.from_val]⟩
        subst husNil
        exact ⟨hw, .refl _, hcl, hlists, hsub, hsubL, hl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
      · simp only [hl0, ↓reduceIte] at h
        obtain ⟨key, hpack, h⟩ := bind_eq_ok h
        have hkeyVal : key.val = en.subst.val * 2 ^ 32 + l.val := pack_val hpack
        have keyLive := pack_ne_empty_right hpack (list_read_lt_max hcl hl)
        obtain ⟨o, hget, h⟩ := bind_eq_ok h
        cases o with
        | some rv =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨s0, l0, f0, us0, hk0, hsf0, hlu0, hru0⟩ := hsubL key rv (table_get_has' hget)
          obtain ⟨hsEq, hlEq⟩ := pack_inj (hk0.symm.trans hkeyVal)
          subst hsEq; subst hlEq
          have hfEq : f0 = σ.subst := hsf0.functional hsubR
          have huEq : us0 = us := hlu0.functional hl
          subst hfEq; subst huEq
          exact ⟨hw, .refl _, hcl, hlists, hsub, hsubL, hru0, fun _ _ => ⟨rfl, rfl⟩, rfl⟩
        | none =>
          obtain ⟨sl, hslCall, h⟩ := bind_eq_ok h
          rw [alloc.vec.Vec.index_slice_index] at hslCall
          unfold alloc.vec.Vec.index_usize at hslCall
          split at hslCall
          · simp at hslCall
          · rename_i hslGet
            cases Result.ok_injective hslCall
            rw [alloc.vec.Vec.getElem?_Nat_eq, cast_u32_usize_val] at hslGet
            obtain ⟨sl', hsl', hfor⟩ := hl
            rw [hslGet] at hsl'; cases hsl'
            obtain ⟨acc0, hacc0, h⟩ := bind_eq_ok h
            have hacc0Val : acc0.data.val = [] := by
              unfold smallvec.SmallVec.with_capacity at hacc0
              obtain ⟨_, _, hacc0⟩ := bind_eq_ok hacc0
              dsimp only at hacc0
              split at hacc0
              · cases Result.ok_injective hacc0; rfl
              · simp at hacc0
            obtain ⟨⟨e1, acc1⟩, hloop, h⟩ := bind_eq_ok h
            obtain ⟨hw1, hext1, hcl1, hsub1, hres1, hold1, he1Eq⟩ :=
              subst_list_loop_spec sl.val.length { start := 0#usize, «end» := Slice.len sl }
                e e1 acc0 acc1 (by simp [Slice.len]) (by simp [Slice.len]) hslGet hfor
                hw hcl hsub henv (by rw [hacc0Val]; simp) hloop
            obtain ⟨slOut, hslOut, h⟩ := bind_eq_ok h
            have hslOutVal : slOut.val = acc1.data.val := by
              unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hslOut
              cases Result.ok_injective hslOut; rfl
            obtain ⟨⟨r1, e2⟩, hlistCall, h⟩ := bind_eq_ok h
            have hlists1 : ListTablesOK (EngineRd e1) :=
              hlists.mono hext1
                (fun _ _ hk => by rw [he1Eq] at hk; exact hk)
                (fun _ _ hk => by rw [he1Eq] at hk; exact hk)
                (fun _ _ hk => by rw [he1Eq] at hk; exact hk)
            have hreadSl : List.Forall₂ (EngineRd e1).LvlReads slOut.val (us.map (·.under σ)) := by
              rw [hslOutVal]; exact hres1
            obtain ⟨_, hext2, hcl2, hlists2, _, _, _, _⟩ := list_spec hcl1 hlists1 hlistCall
            have hlvReads := list_reads hcl1 hlists1 hreadSl hlistCall
            have he2Eq := list_engine_eq hlistCall
            have hw2 : LevelArenaWF e2.s.u.levels := by rw [he2Eq]; exact hw1
            have hsub2 : SubstLevelsTableOK (EngineRd e2) := hsub1.mono hext2 (by rw [he2Eq])
            have hsubL2 : SubstListsTableOK (EngineRd e2) :=
              hsubL.mono (hext1.trans hext2) (by rw [he2Eq, he1Eq])
            obtain ⟨_, mode, h⟩ := bind_eq_ok h
            cases Result.ok_injective mode
            split at h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨hw2, hext1.trans hext2, hcl2, hlists2, hsub2, hsubL2, hlvReads,
                fun f hf => ⟨by rw [he2Eq]; exact hold1 f hf, by rw [he2Eq, he1Eq]⟩, by rw [he2Eq, he1Eq]⟩
            rename_i idle
            obtain ⟨t', hins, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hext3 : StoreExtends (EngineRd e2) (EngineRd { e2 with s := { e2.s with subst_lists := t' } }) :=
              StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            have heq : { e2 with s := { e2.s with subst_lists := t' } } =
                { e with s := { e.s with u := e2.s.u, lists := e2.s.lists,
                                         lists_bytes := e2.s.lists_bytes,
                                         list1 := e2.s.list1, list2 := e2.s.list2,
                                         list_ids := e2.s.list_ids,
                                         subst_levels := e2.s.subst_levels,
                                         subst_lists := t' } } := by rw [he2Eq, he1Eq]
            refine ⟨hw2, (hext1.trans hext2).trans hext3,
              { hcl2 with subst_lists := hcl2.subst_lists.insert keyLive hins },
              hlists2.mono hext3 (fun _ _ hk => hk) (fun _ _ hk => hk) (fun _ _ hk => hk),
              hsub2.mono hext3 rfl, ?_, hext3.lvls hlvReads,
              fun f hf => False.elim (idle (by rw [he2Eq, he1Eq]; change core.option.Option.is_some e.region = true; rw [hf]; rfl)), heq⟩
            intro k' r' hk'
            rcases table_insert_has hins hk' with ⟨rfl, rfl⟩ | hold
            · exact ⟨en.subst, l, σ.subst, us, hkeyVal,
                ((hext1.trans hext2).trans hext3).subst hsubR,
                ((hext1.trans hext2).trans hext3).lvls ⟨sl, hslGet, hfor⟩,
                hext3.lvls hlvReads⟩
            · obtain ⟨s0, l0, f0, us0, h0, h1, h2, h3⟩ := hsubL2 k' r' hold
              exact ⟨s0, l0, f0, us0, h0, hext3.subst h1, hext3.lvls h2, hext3.lvls h3⟩

/-- `nbe.Engine.never_zero` leaves the engine unchanged on `Ok` (only possibly setting `failure`
on `Err`) and certifies `NeverZeroOwner W n` when returning `Ok true`. -/
theorem never_zero_spec {W : World} {e e' : nbe.Engine} {n : U32}
    {res : core.result.Result Bool nbe.Fail}
    (hsrc : SourceLevelsMatch W e.t)
    (hdecl : ∀ d, env.Environment.get_opt e.env n = ok (some d) →
      ∃ di, W.decl n = some di ∧ di.kind = d.kind)
    (hresLvl : ∀ d np ni ctors rec refl nst all resLvl idx,
      W.decl n = some d → d.kind = .Inductive np ni ctors rec refl nst all resLvl idx →
      resLvl.val < arenaLen e.t.u.levels ∧ (W.level resLvl).isSome)
    (h : nbe.Engine.never_zero e n = ok (res, e')) :
    e' = { e with failure := e'.failure } ∧
    (∀ b, res = .Ok b → e' = e) ∧
    (res = .Ok true → NeverZeroOwner W n) := by
  unfold nbe.Engine.never_zero at h
  obtain ⟨⟨r, e1⟩, hdeclCall, h⟩ := bind_eq_ok h
  unfold nbe.Engine.decl at hdeclCall
  obtain ⟨o, ho, hdeclCall⟩ := bind_eq_ok hdeclCall
  cases o with
  | none =>
    obtain ⟨⟨f, e2⟩, hunk, hdeclCall⟩ := bind_eq_ok hdeclCall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdeclCall)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold nbe.Engine.unknown_decl nbe.Engine.fail at hunk
    obtain ⟨_, _, hunk⟩ := bind_eq_ok hunk
    obtain ⟨_, _, hunk⟩ := bind_eq_ok hunk
    obtain ⟨_, he2⟩ := Prod.mk.inj (Result.ok_injective hunk)
    rw [← he2]
    exact ⟨rfl, (fun _ h0 => by cases h0), (fun h0 => by cases h0)⟩
  | some d =>
    obtain ⟨hr, he1⟩ := Prod.mk.inj (Result.ok_injective hdeclCall)
    subst hr; subst he1
    cases hk : d.kind with
    | Inductive np ni ctors rec refl nst all resLvl idx =>
      simp [hk] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      refine ⟨rfl, fun _ _ => rfl, fun htrue => ?_⟩
      cases htrue
      obtain ⟨di, hdi, hdk⟩ := hdecl d ho
      rw [hk] at hdk
      obtain ⟨hlt, hsome⟩ := hresLvl di np ni ctors rec refl nst all resLvl idx hdi hdk
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
      have hev : LvlEval (arenaCell e.t.u.levels) resLvl u := hsrc.2.2 resLvl u hlt hu
      unfold term.Terms.positive term.Universes.positive at hb
      exact ⟨di, np, ni, ctors, rec, refl, nst, all, resLvl, idx, u, hdi, hdk, hu,
        definitely_positive_lvlEval hev hb⟩
    | _ =>
      simp [hk] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ _ => rfl, fun h => by cases h⟩

end Layered.Nbe

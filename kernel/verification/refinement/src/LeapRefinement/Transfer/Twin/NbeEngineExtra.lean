module

public import LeapRefinement.Transfer.Twin.NbeEngine
public import LeapRefinement.Transfer.Twin.NbeEngineFunctions
public import LeapRefinement.Transfer.Twin.NbeEngineImport
public import LeapRefinement.Transfer.Twin.NbeView
public import LeapRefinement.Transfer.Twin.NbeViewImpl
public import LeapRefinement.Transfer.Twin.NbeViewNode
public import LeapRefinement.Transfer.Twin.UniverseSubstitute
public import LeapRefinement.Transfer.Twin.Error
public import LeapRefinement.Transfer.Twin.LevelStoreWF
public import LeapRefinement.Host.Twin.Bodies.L000_3
public import LeapRefinement.Host.Twin.Bodies.L000_4
public import LeapRefinement.Host.Twin.Bodies.L001_6
public import LeapRefinement.Host.Twin.Bodies.L002_1
public import LeapRefinement.Host.Twin.Bodies.L002_2
public import LeapRefinement.Host.Twin.Bodies.L003_1
public import LeapRefinement.Host.Twin.Bodies.L004_2
public import LeapRefinement.Host.Twin.Bodies.L004_3
public import LeapRefinement.Host.Twin.Bodies.L004_4
public import LeapRefinement.Host.Twin.Bodies.L005_2
public import LeapRefinement.Host.Twin.Bodies.L005_3
public import LeapRefinement.Host.Twin.Bodies.L006_1
public import LeapRefinement.Host.Twin.Bodies.L006_2
public import LeapRefinement.Host.Twin.Bodies.L007_2
public import LeapRefinement.Host.Twin.Bodies.L008_1
public import LeapRefinement.Host.Twin.Bodies.L009_0

/-! Additional `nbe.Engine` and `nbe.View` pure-run transfers consumed by the evaluator mutual block. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

private theorem engine_view_fields {en : nbe.Engine} {v : nbe.View}
    (h : nbe.Engine.view en = ok v) :
    v.t = en.t ∧ v.env = en.env ∧ v.s = en.s := by
  unfold nbe.Engine.view at h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

private theorem engine_fail_env {F : Type} {inst : core.convert.Into F nbe.Failure}
    {en en' : nbe.Engine} {msg : F} {f : nbe.Fail}
    (h : nbe.Engine.fail inst en msg = ok (f, en')) : en'.env = en.env := by
  unfold nbe.Engine.fail at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h; rfl

private theorem engine_decl_env {en en' : nbe.Engine} {n : U32} {r}
    (h : nbe.Engine.decl en n = ok (r, en')) : en'.env = en.env := by
  unfold nbe.Engine.decl at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some _ => cases Result.ok_injective h; rfl
  | none =>
    obtain ⟨⟨_, e1⟩, hu, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold nbe.Engine.unknown_decl at hu
    obtain ⟨_, -, hu⟩ := bind_eq_ok hu
    exact engine_fail_env hu

theorem engine_impl_known_env {en en' : nbe.Engine} {k : Option U32} {what : Str} {r}
    (h : nbe.Engine.impl.known en k what = ok (r, en')) : en'.env = en.env := by
  unfold nbe.Engine.impl.known at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases Result.ok_injective h
    cases k with
    | some _ => simp at hs
    | none =>
      obtain ⟨r1, -, hs⟩ := bind_eq_ok hs
      cases r1 with
      | Ok _ => simp at hs
      | Err _ =>
        obtain ⟨⟨_, e1⟩, hf, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        exact engine_fail_env hf
  | inl n1 =>
    obtain ⟨⟨r1, e1⟩, hd, h⟩ := bind_eq_ok h
    cases r1 with
    | Ok _ => cases Result.ok_injective h; exact engine_decl_env hd
    | Err _ => cases Result.ok_injective h; exact engine_decl_env hd

private theorem engine_list_frame {e e' : nbe.Engine} {levels : Slice U32} {l : nbe.List}
    (h : nbe.Engine.list e levels = ok (l, e')) :
    e'.env = e.env ∧ e'.t = e.t ∧ e'.s.u = e.s.u := by
  unfold nbe.Engine.list at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
  · split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨o1, -, h⟩ := bind_eq_ok h
      cases o1 with
      | some _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
      | none =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases s with
      | inr p =>
        cases Result.ok_injective h
        split at hs
        · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
          obtain ⟨_, -, hs⟩ := bind_eq_ok hs
          obtain ⟨_, -, hs⟩ := bind_eq_ok hs
          split at hs
          · obtain ⟨o1, -, hs⟩ := bind_eq_ok hs
            cases o1 with
            | some _ => cases Result.ok_injective hs; exact ⟨rfl, rfl, rfl⟩
            | none =>
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              obtain ⟨_, -, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs; exact ⟨rfl, rfl, rfl⟩
          · cases Result.ok_injective hs
        · cases Result.ok_injective hs
      | inl _ =>
        obtain ⟨o1, -, h⟩ := bind_eq_ok h
        cases o1 with
        | some _ => cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩
        | none =>
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩

private theorem term_univ_level_wf {u u' : term.Universes} {node : level_ast.Univ} {r : U32}
    (hw : ArenaWF u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (h : term.Universes.level u node = ok (r, u')) :
    ArenaWF u'.levels ∧
    (∀ fm, (alloc.sync.Arc.deref u'.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  unfold term.Universes.level at h
  obtain ⟨⟨o, a, i⟩, hi, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact verified_level_store.intern_wf hw hfm hi

private theorem import_level_body_frame {self : nbe.Engine} {l : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (sourceWF : ArenaWF self.t.u.levels)
    (targetWF : ArenaWF self.s.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level self l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level self l).entry q = ok (r, rest)) :
    r.2.env = self.env ∧ r.2.t = self.t ∧ ArenaWF r.2.s.u.levels ∧
    (∀ fm, (alloc.sync.Arc.deref r.2.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32) (q : Cursor pureSignature) (out : U32 × nbe.Engine) (rest : Cursor pureSignature) =>
      (∃ u, q = u ++ rest) ∧
      (ArenaWF p.1.t.u.levels → ArenaWF p.1.s.u.levels →
        (∀ fm, (alloc.sync.Arc.deref p.1.s.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
        AllReplies (LegalReply pureClosures own) q →
        out.2.env = p.1.env ∧ out.2.t = p.1.t ∧ ArenaWF out.2.s.u.levels ∧
        (∀ fm, (alloc.sync.Arc.deref out.2.s.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)))
    _ ?_ () (self, l) q r rest h).2 sourceWF targetWF hfm hq
  intro _ ⟨en, lv⟩ callCore hcall q' out' mid' hrun
  have hpre : ∀ i x q w mid, callCore i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
    fun i x q w mid hc => (hcall i x q w mid hc).1
  refine ⟨member_prefix hpre _ _ hrun, fun hsWF htWF hfm' hq' => ?_⟩
  dsimp only at hrun hsWF htWF hfm' ⊢
  obtain ⟨_, -, hrun⟩ := bind_lift_ok hrun
  obtain ⟨o, -, hrun⟩ := bind_lift_ok hrun
  cases o with
  | some _ =>
    obtain ⟨h1, _⟩ := MBody.evalWith_lift_ok hrun
    cases Result.ok_injective h1
    exact ⟨rfl, rfl, htWF, hfm'⟩
  | none =>
    obtain ⟨_, -, hrun⟩ := bind_lift_ok hrun
    obtain ⟨u, mid0, hu, hrun⟩ := bind_body_ok hrun
    obtain ⟨p0, hp0⟩ := body_prefix _ _ hu
    have hq0 := allReplies_suffix (hp0 ▸ hq')
    obtain ⟨⟨self1, node⟩, midS, hmatch, hrun⟩ := MBody.evalWith_bind_ok hrun
    have hmatchF : self1.env = en.env ∧ self1.t = en.t ∧ ArenaWF self1.s.u.levels ∧
        (∀ fm, (alloc.sync.Arc.deref self1.s.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
        AllReplies (LegalReply pureClosures own) midS := by
      cases u with
      | Zero =>
        obtain ⟨h1, hm⟩ := MBody.evalWith_lift_ok hmatch
        cases Result.ok_injective h1
        exact ⟨rfl, rfl, htWF, hfm', hm ▸ hq0⟩
      | Param _ =>
        obtain ⟨h1, hm⟩ := MBody.evalWith_lift_ok hmatch
        cases Result.ok_injective h1
        exact ⟨rfl, rfl, htWF, hfm', hm ▸ hq0⟩
      | Succ a =>
        obtain ⟨⟨_, e1⟩, mid1, hc1, hmatch⟩ := bind_call_ok hmatch
        have ⟨⟨p1, hp1⟩, hres1⟩ := hcall () (en, a) mid0 _ mid1 hc1
        have ⟨he1, ht1, hw1, hfm1⟩ := hres1 hsWF htWF hfm' hq0
        have hq1 := allReplies_suffix (hp1 ▸ hq0)
        obtain ⟨h1, hm⟩ := MBody.evalWith_lift_ok hmatch
        cases Result.ok_injective h1
        exact ⟨he1, ht1, hw1, hfm1, hm ▸ hq1⟩
      | Max a b =>
        obtain ⟨⟨_, e1⟩, mid1, hc1, hmatch⟩ := bind_call_ok hmatch
        have ⟨⟨p1, hp1⟩, hres1⟩ := hcall () (en, a) mid0 _ mid1 hc1
        have ⟨he1, ht1, hw1, hfm1⟩ := hres1 hsWF htWF hfm' hq0
        have hq1 := allReplies_suffix (hp1 ▸ hq0)
        obtain ⟨⟨_, e2⟩, mid2, hc2, hmatch⟩ := bind_call_ok hmatch
        have ⟨⟨p2, hp2⟩, hres2⟩ := hcall () (e1, b) mid1 _ mid2 hc2
        have ⟨he2, ht2, hw2, hfm2⟩ := hres2 (ht1 ▸ hsWF) hw1 hfm1 hq1
        have hq2 := allReplies_suffix (hp2 ▸ hq1)
        obtain ⟨h1, hm⟩ := MBody.evalWith_lift_ok hmatch
        cases Result.ok_injective h1
        exact ⟨he2.trans he1, ht2.trans ht1, hw2, hfm2, hm ▸ hq2⟩
      | IMax a b =>
        obtain ⟨⟨_, e1⟩, mid1, hc1, hmatch⟩ := bind_call_ok hmatch
        have ⟨⟨p1, hp1⟩, hres1⟩ := hcall () (en, a) mid0 _ mid1 hc1
        have ⟨he1, ht1, hw1, hfm1⟩ := hres1 hsWF htWF hfm' hq0
        have hq1 := allReplies_suffix (hp1 ▸ hq0)
        obtain ⟨⟨_, e2⟩, mid2, hc2, hmatch⟩ := bind_call_ok hmatch
        have ⟨⟨p2, hp2⟩, hres2⟩ := hcall () (e1, b) mid1 _ mid2 hc2
        have ⟨he2, ht2, hw2, hfm2⟩ := hres2 (ht1 ▸ hsWF) hw1 hfm1 hq1
        have hq2 := allReplies_suffix (hp2 ▸ hq1)
        obtain ⟨h1, hm⟩ := MBody.evalWith_lift_ok hmatch
        cases Result.ok_injective h1
        exact ⟨he2.trans he1, ht2.trans ht1, hw2, hfm2, hm ▸ hq2⟩
    obtain ⟨he1, ht1, hw1, hfm1, hqS⟩ := hmatchF
    obtain ⟨⟨_, u1⟩, midL, hlv, hrun⟩ := bind_body_ok hrun
    have hlv' := term.Universes.level_src hw1 hfm1 hqS hlv
    have ⟨hw2, hfm2⟩ := term_univ_level_wf hw1 hfm1 hlv'
    have htail := (MBody.evalWith_lift_ok hrun).1
    obtain ⟨_, -, htail⟩ := bind_eq_ok htail
    obtain ⟨_, -, htail⟩ := bind_eq_ok htail
    split at htail
    · obtain ⟨_, -, htail⟩ := bind_eq_ok htail
      cases Result.ok_injective htail
      exact ⟨he1, ht1, hw2, hfm2⟩
    · cases Result.ok_injective htail
      exact ⟨he1, ht1, hw2, hfm2⟩

private theorem const_levels_loop_body_frame {iter : core.slice.iter.Iter U32}
    {self : nbe.Engine} {levels : smallvec.SmallVec (Array U32 4#usize) U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32}
    (sourceWF : ArenaWF self.t.u.levels)
    (targetWF : ArenaWF self.s.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels_loop iter self levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels_loop iter self levels).entry q = ok (r, rest)) :
    r.1.env = self.env ∧ r.1.t = self.t ∧ ArenaWF r.1.s.u.levels ∧
    (∀ fm, (alloc.sync.Arc.deref r.1.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels_loop.eq_body] at h
  have replay : (∃ u, q = u ++ rest) ∧
      (ArenaWF self.t.u.levels → ArenaWF self.s.u.levels →
        (∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
        AllReplies (LegalReply pureClosures own) q →
        r.1.env = self.env ∧ r.1.t = self.t ∧ ArenaWF r.1.s.u.levels ∧
        (∀ fm, (alloc.sync.Arc.deref r.1.s.u.map.base).flat = some fm →
          FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : core.slice.iter.Iter U32 × nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32)
        (q : Cursor pureSignature) (out : nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32)
        (rest : Cursor pureSignature) =>
        (∃ u, q = u ++ rest) ∧
        (ArenaWF p.2.1.t.u.levels → ArenaWF p.2.1.s.u.levels →
          (∀ fm, (alloc.sync.Arc.deref p.2.1.s.u.map.base).flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
          AllReplies (LegalReply pureClosures own) q →
          out.1.env = p.2.1.env ∧ out.1.t = p.2.1.t ∧ ArenaWF out.1.s.u.levels ∧
          (∀ fm, (alloc.sync.Arc.deref out.1.s.u.map.base).flat = some fm →
            FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)))
      _ ?_ () (iter, self, levels) q r rest h
    intro _ ⟨it, en, buf⟩ callCore hcall q' out' mid' hrun
    have hpre : ∀ i x q w mid, callCore i x q = ok (w, mid) → ∃ u, q = u ++ mid :=
      fun i x q w mid hc => (hcall i x q w mid hc).1
    refine ⟨member_prefix hpre _ _ hrun, fun hsWF htWF hfm' hq' => ?_⟩
    dsimp only at hrun hsWF htWF hfm' ⊢
    obtain ⟨⟨o, it1⟩, -, hrun⟩ := bind_lift_ok hrun
    cases o with
    | none =>
      obtain ⟨h1, _⟩ := MBody.evalWith_lift_ok hrun
      cases Result.ok_injective h1
      exact ⟨rfl, rfl, htWF, hfm'⟩
    | some lv =>
      obtain ⟨⟨l1, e1⟩, mid1, himp, hrun⟩ := bind_body_ok hrun
      have ⟨he1, ht1, hw1, hfm1⟩ := import_level_body_frame hsWF htWF hfm' hq' himp
      obtain ⟨p1, hp1⟩ := body_prefix _ _ himp
      have hq1 := allReplies_suffix (hp1 ▸ hq')
      obtain ⟨buf1, -, hrun⟩ := bind_lift_ok hrun
      have ⟨he2, ht2, hw2, hfm2⟩ := (hcall () (it1, e1, buf1) mid1 out' mid' (MBody.evalWith_call_ok hrun)).2
        (ht1 ▸ hsWF) hw1 hfm1 hq1
      exact ⟨he2.trans he1, ht2.trans ht1, hw2, hfm2⟩
  exact replay.2 sourceWF targetWF hfm hq

private theorem const_levels_body_frame {self : nbe.Engine} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (sourceWF : ArenaWF self.t.u.levels)
    (targetWF : ArenaWF self.s.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels self e).entry q = ok (r, rest)) :
    r.2.env = self.env ∧ r.2.t = self.t ∧ ArenaWF r.2.s.u.levels ∧
    (∀ fm, (alloc.sync.Arc.deref r.2.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels.eq_body] at h
  obtain ⟨_, -, h⟩ := body_bind_lift_ok h
  obtain ⟨o, -, h⟩ := body_bind_lift_ok h
  cases o with
  | some _ => cases Result.ok_injective (body_lift_ok h).1; exact ⟨rfl, rfl, targetWF, hfm⟩
  | none =>
    obtain ⟨_, -, h⟩ := body_bind_lift_ok h
    obtain ⟨_, mid0, hu, h⟩ := body_bind_ok h
    obtain ⟨p0, hp0⟩ := body_prefix _ _ hu
    have hq0 := allReplies_suffix (hp0 ▸ hq)
    obtain ⟨b, -, h⟩ := body_bind_lift_ok h
    by_cases hbt : b = true
    · replace h := (body_dite_pos hbt).symm.trans h
      cases Result.ok_injective (body_lift_ok h).1; exact ⟨rfl, rfl, targetWF, hfm⟩
    · replace h := (body_dite_neg hbt).symm.trans h
      obtain ⟨_, -, h⟩ := body_bind_lift_ok h
      obtain ⟨_, -, h⟩ := body_bind_lift_ok h
      obtain ⟨_, -, h⟩ := body_bind_lift_ok h
      obtain ⟨⟨e1, _⟩, mid1, hloop, h⟩ := body_bind_ok h
      have ⟨he1, ht1, hw1, hfm1⟩ := const_levels_loop_body_frame sourceWF targetWF hfm hq0 hloop
      have htail := (body_lift_ok h).1
      obtain ⟨_, -, htail⟩ := bind_eq_ok htail
      obtain ⟨⟨_, e2⟩, hlist, htail⟩ := bind_eq_ok htail
      have ⟨he2, ht2, hu2⟩ := engine_list_frame hlist
      obtain ⟨_, -, htail⟩ := bind_eq_ok htail
      obtain ⟨_, -, htail⟩ := bind_eq_ok htail
      obtain ⟨_, -, htail⟩ := bind_eq_ok htail
      split at htail
      · obtain ⟨_, -, htail⟩ := bind_eq_ok htail
        cases Result.ok_injective htail
        exact ⟨he2.trans he1, ht2.trans ht1, hu2 ▸ hw1, hu2 ▸ hfm1⟩
      · cases Result.ok_injective htail
        exact ⟨he2.trans he1, ht2.trans ht1, hu2 ▸ hw1, hu2 ▸ hfm1⟩

private theorem subst_level_body_env {self : nbe.Engine} {env1 : nbe.EnvId} {l : U32}
    {q rest : Cursor pureSignature} {r : U32 × nbe.Engine}
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level self env1 l).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level self env1 l).entry q = ok (r, rest)) :
    r.2.env = self.env := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level.eq_body] at h
  obtain ⟨_, -, h⟩ := body_bind_lift_ok h
  obtain ⟨nd, -, h⟩ := body_bind_lift_ok h
  by_cases hns : nd.subst = nbe.NONE
  · replace h := (body_dite_pos hns).symm.trans h
    cases Result.ok_injective (body_lift_ok h).1; rfl
  · replace h := (body_dite_neg hns).symm.trans h
    obtain ⟨_, -, h⟩ := body_bind_lift_ok h
    obtain ⟨o, -, h⟩ := body_bind_lift_ok h
    cases o with
    | some _ => cases Result.ok_injective (body_lift_ok h).1; rfl
    | none =>
      obtain ⟨_, -, h⟩ := body_bind_lift_ok h
      obtain ⟨_, -, h⟩ := body_bind_lift_ok h
      obtain ⟨_, -, h⟩ := body_bind_lift_ok h
      obtain ⟨levels, -, h⟩ := body_bind_lift_ok h
      obtain ⟨s, -, h⟩ := body_bind_lift_ok h
      obtain ⟨⟨_, _⟩, _, _, h⟩ := body_bind_ok h
      have tail := (body_lift_ok h).1
      obtain ⟨active, _, tail⟩ := bind_eq_ok tail
      cases active
      · obtain ⟨_, _, tail⟩ := bind_eq_ok tail
        cases Result.ok_injective tail
        rfl
      · cases Result.ok_injective tail
        rfl

private theorem subst_list_loop_body_env {iter : core.ops.range.Range Usize}
    {self : nbe.Engine} {envId list : U32}
    {substituted : smallvec.SmallVec (Array U32 4#usize) U32}
    {q rest : Cursor pureSignature}
    {r : nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32}
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list_loop iter self envId list substituted).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list_loop iter self envId list substituted).entry q =
        ok (r, rest)) :
    r.1.env = self.env := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.ops.range.Range Usize × nbe.Engine × U32 × U32 × smallvec.SmallVec (Array U32 4#usize) U32)
      _ (out : nbe.Engine × smallvec.SmallVec (Array U32 4#usize) U32) _ =>
      out.1.env = p.2.1.env)
    _ ?_ () (iter, self, envId, list, substituted) q r rest h
  intro _ ⟨it, en, ev, ls, buf⟩ callCore hcall q' out' mid' hrun
  dsimp only at hrun ⊢
  obtain ⟨⟨o, it1⟩, -, hrun⟩ := bind_lift_ok hrun
  cases o with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok hrun).1; rfl
  | some idx =>
    obtain ⟨_, -, hrun⟩ := bind_lift_ok hrun
    obtain ⟨_, -, hrun⟩ := bind_lift_ok hrun
    obtain ⟨_, -, hrun⟩ := bind_lift_ok hrun
    obtain ⟨⟨_, e1⟩, mid1, hsub, hrun⟩ := bind_body_ok hrun
    have he1 : e1.env = en.env := subst_level_body_env hsub
    obtain ⟨buf1, -, hrun⟩ := bind_lift_ok hrun
    exact (hcall () (it1, e1, ev, ls, buf1) mid1 out' mid' (MBody.evalWith_call_ok hrun)).trans he1

private theorem subst_list_body_env {self : nbe.Engine} {env1 : nbe.EnvId} {list : nbe.List}
    {q rest : Cursor pureSignature} {r : nbe.List × nbe.Engine}
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list self env1 list).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list self env1 list).entry q = ok (r, rest)) :
    r.2.env = self.env := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list.eq_body] at h
  obtain ⟨_, -, h⟩ := body_bind_lift_ok h
  obtain ⟨nd, -, h⟩ := body_bind_lift_ok h
  by_cases hns : nd.subst = nbe.NONE
  · replace h := (body_dite_pos hns).symm.trans h
    cases Result.ok_injective (body_lift_ok h).1; rfl
  · replace h := (body_dite_neg hns).symm.trans h
    by_cases hl0 : list = 0#u32
    · replace h := (body_dite_pos hl0).symm.trans h
      cases Result.ok_injective (body_lift_ok h).1; rfl
    · replace h := (body_dite_neg hl0).symm.trans h
      obtain ⟨_, -, h⟩ := body_bind_lift_ok h
      obtain ⟨o, -, h⟩ := body_bind_lift_ok h
      cases o with
      | some _ => cases Result.ok_injective (body_lift_ok h).1; rfl
      | none =>
        obtain ⟨_, -, h⟩ := body_bind_lift_ok h
        obtain ⟨_, -, h⟩ := body_bind_lift_ok h
        obtain ⟨_, -, h⟩ := body_bind_lift_ok h
        obtain ⟨⟨e1, _⟩, _, hloop, h⟩ := body_bind_ok h
        have he1 : e1.env = self.env := subst_list_loop_body_env hloop
        have htail := (body_lift_ok h).1
        obtain ⟨_, -, htail⟩ := bind_eq_ok htail
        obtain ⟨⟨_, e2⟩, hlist, htail⟩ := bind_eq_ok htail
        obtain ⟨active, -, htail⟩ := bind_eq_ok htail
        cases active
        · obtain ⟨_, _, htail⟩ := bind_eq_ok htail
          cases Result.ok_injective htail
          exact (engine_list_frame hlist).1.trans he1
        · cases Result.ok_injective htail
          exact (engine_list_frame hlist).1.trans he1

/-- 3. `nbe.Engine.apply_many_loop0_loop0_src` -/
theorem nbe.Engine.apply_many_loop0_loop0_src
    {args : Slice nbe.V} {e : nbe.Engine} {f : nbe.V} {i : Usize} {i1 : U32}
    {env1 : nbe.EnvId} {body : U32} {env2 : nbe.EnvId} {body1 : U32} {i2 : Usize}
    {body2 : U32} {e1 : env.Environment} {c : synthetic.Context}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : nbe.Engine × Usize × U32}
    (hp : ArenaWF e.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0
        args e f i i1 env1 body env2 body1 i2 body2 e1 c).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0
        args e f i i1 env1 body env2 body1 i2 body2 e1 c).entry q = ok (r, rest)) :
    nbe.Engine.apply_many_loop0_loop0 args e f i i1 env1 body env2 body1 i2 body2 e1 c = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_many_loop0_loop0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (x : Slice nbe.V × nbe.Engine × nbe.V × Usize × U32 × nbe.EnvId × U32 ×
        nbe.EnvId × U32 × Usize × U32 × env.Environment × synthetic.Context)
      (q : Cursor pureSignature) (r : nbe.Engine × Usize × U32) _ =>
      ArenaWF x.2.1.t.scope.packed → AllReplies (LegalReply pureClosures own) q →
      nbe.Engine.apply_many_loop0_loop0 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2.2.2.2 = ok r)
    _ ?_ () (args, e, f, i, i1, env1, body, env2, body1, i2, body2, e1, c) q r rest h hp hq
  intro _ ⟨args', e', f', i', i1', env1', body', env2', body1', i2', body2', e1', c'⟩
    callCore hcall q' r' mid' hrun hp' hq'
  dsimp only at hrun hp' ⊢
  rw [nbe.Engine.apply_many_loop0_loop0]
  obtain ⟨s, mid1, hs, hrun⟩ := MBody.evalWith_bind_ok hrun
  by_cases hlt : i' < Slice.len args'
  · replace hs := (evalWith_dite_pos hlt).symm.trans hs
    simp only [hlt, ↓reduceIte]
    obtain ⟨v, hv, hs⟩ := bind_lift_ok hs
    rw [hv, bind_ok]
    obtain ⟨p, mid0, hp0, hs⟩ := bind_body_ok hs
    have hvF := engine_view_fields hv
    have hp0' : nbe.View.impl.packed v body2' = ok p :=
      nbe.View.impl.packed_src (hvF.1 ▸ hp') hq' hp0
    rw [hp0', bind_ok]
    obtain ⟨u0, hu0⟩ := body_prefix _ _ hp0
    obtain ⟨hs_eq, hm1⟩ := MBody.evalWith_lift_ok hs
    rw [hs_eq, bind_ok]
    cases s with
    | inl _ => exact (MBody.evalWith_lift_ok hrun).1
    | inr t =>
      have hq1' : AllReplies (LegalReply pureClosures own) mid1 := by
        rw [hm1]; exact allReplies_suffix (hu0 ▸ hq')
      obtain ⟨pk, -, hs_eq⟩ := bind_eq_ok hs_eq
      obtain ⟨b, -, hs_eq⟩ := bind_eq_ok hs_eq
      split at hs_eq
      · cases Result.ok_injective hs_eq
      · obtain ⟨⟨_, cur_body⟩, -, hs_eq⟩ := bind_eq_ok hs_eq
        obtain ⟨i4, -, hs_eq⟩ := bind_eq_ok hs_eq
        cases Result.ok_injective hs_eq
        exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' hq1'
  · replace hs := (evalWith_dite_neg hlt).symm.trans hs
    simp only [hlt, ↓reduceIte]
    have ⟨hs_eq, _⟩ := MBody.evalWith_lift_ok hs
    cases Result.ok_injective hs_eq
    rw [bind_ok]
    exact (MBody.evalWith_lift_ok hrun).1

/-- 6. `nbe.View.nonrec_structure_src` -/
theorem nbe.View.nonrec_structure_src {self : nbe.View} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hfm : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure self n).entry q = ok (r, rest)) :
    nbe.View.nonrec_structure self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.nonrec_structure.eq_body] at h
  unfold nbe.View.nonrec_structure
  obtain ⟨ie, hie, h⟩ := body_bind_lift_ok h
  rw [hie, bind_ok]
  by_cases he : ie = true
  · replace h := (body_dite_pos he).symm.trans h
    simp only [he, ↓reduceIte]
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    rw [hm, bind_ok]
    obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
    have hg' := Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
      (hfm m hm) hq hg
    rw [hg', bind_ok]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg he).symm.trans h
    simp only [he, ↓reduceIte, Bool.false_eq_true]
    exact (body_lift_ok h).1

/-- 7. `nbe.Engine.nat_constructor_src` -/
theorem nbe.Engine.nat_constructor_src {self : nbe.Engine} {v : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor self v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor self v).entry q = ok (r, rest)) :
    nbe.Engine.nat_constructor self v = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor.eq_body] at h
  unfold nbe.Engine.nat_constructor
  obtain ⟨v1, hv1, h⟩ := body_bind_lift_ok h; rw [hv1, bind_ok]
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h; rw [ho, bind_ok]
  obtain ⟨bu, hbu, h⟩ := body_bind_lift_ok h; rw [hbu, bind_ok]
  obtain ⟨n, hn, h⟩ := body_bind_lift_ok h; rw [hn, bind_ok]
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h; rw [hb, bind_ok]
  by_cases hbt : b = true
  · replace h := (body_dite_pos hbt).symm.trans h
    simp only [hbt, ↓reduceIte]
    obtain ⟨⟨res, self1⟩, mid1, hk, h⟩ := body_bind_ok h
    have hk' := nbe.Engine.impl.known_src hfmD hfmN hw hq hk
    rw [hk', bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hk
    have hq1 := allReplies_suffix (hu1 ▸ hq)
    have he1 : self1.env = self.env := engine_impl_known_env hk'
    cases res with
    | Err e => exact (body_lift_ok h).1
    | Ok val =>
      dsimp only at h ⊢
      obtain ⟨s, hs, h⟩ := body_bind_lift_ok h; rw [hs, bind_ok]
      obtain ⟨⟨v2, self2⟩, mid2, hnm, h⟩ := body_bind_ok h
      have hnm' := nbe.Engine.named_src (he1 ▸ hfmD) (he1 ▸ hw) hq1 hnm
      rw [hnm', bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only
      exact (body_lift_ok h).1
  · replace h := (body_dite_neg hbt).symm.trans h
    simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨res, self1⟩, mid1, hk, h⟩ := body_bind_ok h
    have hk' := nbe.Engine.impl.known_src hfmD hfmN hw hq hk
    rw [hk', bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hk
    have hq1 := allReplies_suffix (hu1 ▸ hq)
    have he1 : self1.env = self.env := engine_impl_known_env hk'
    cases res with
    | Err e => exact (body_lift_ok h).1
    | Ok val =>
      dsimp only at h ⊢
      obtain ⟨s, hs, h⟩ := body_bind_lift_ok h; rw [hs, bind_ok]
      obtain ⟨⟨succ, self2⟩, mid2, hnm, h⟩ := body_bind_ok h
      have hnm' := nbe.Engine.named_src (he1 ▸ hfmD) (he1 ▸ hw) hq1 hnm
      rw [hnm', bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only
      exact (body_lift_ok h).1

/-- 8. `nbe.Engine.string_parts_src` -/
theorem nbe.Engine.string_parts_src {self : nbe.Engine} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (U32 × U32 × U32 × U32 × U32) nbe.Fail × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts self).entry q = ok (r, rest)) :
    nbe.Engine.string_parts self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.string_parts.eq_body] at h
  unfold nbe.Engine.string_parts
  obtain ⟨⟨r0, self1⟩, mid1, hk0, h⟩ := body_bind_ok h
  have hk0' := nbe.Engine.impl.known_src hfmD hfmN hw hq hk0
  rw [hk0', bind_ok]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hk0
  have hq1 := allReplies_suffix (hu1 ▸ hq)
  have he1 : self1.env = self.env := engine_impl_known_env hk0'
  cases r0 with
  | Err e => exact (body_lift_ok h).1
  | Ok val =>
    dsimp only at h ⊢
    obtain ⟨⟨r1, self2⟩, mid2, hk1, h⟩ := body_bind_ok h
    have hk1' := nbe.Engine.impl.known_src (he1 ▸ hfmD) (he1 ▸ hfmN) (he1 ▸ hw) hq1 hk1
    rw [hk1', bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hk1
    have hq2 := allReplies_suffix (hu2 ▸ hq1)
    have he2 : self2.env = self.env := (engine_impl_known_env hk1').trans he1
    cases r1 with
    | Err e => exact (body_lift_ok h).1
    | Ok val1 =>
      dsimp only at h ⊢
      obtain ⟨⟨r2, self3⟩, mid3, hk2, h⟩ := body_bind_ok h
      have hk2' := nbe.Engine.impl.known_src (he2 ▸ hfmD) (he2 ▸ hfmN) (he2 ▸ hw) hq2 hk2
      rw [hk2', bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only
      obtain ⟨u3, hu3⟩ := body_prefix _ _ hk2
      have hq3 := allReplies_suffix (hu3 ▸ hq2)
      have he3 : self3.env = self.env := (engine_impl_known_env hk2').trans he2
      cases r2 with
      | Err e => exact (body_lift_ok h).1
      | Ok val2 =>
        dsimp only at h ⊢
        obtain ⟨⟨r3, self4⟩, mid4, hk3, h⟩ := body_bind_ok h
        have hk3' := nbe.Engine.impl.known_src (he3 ▸ hfmD) (he3 ▸ hfmN) (he3 ▸ hw) hq3 hk3
        rw [hk3', bind_ok]
        dsimp! (config := {zeta := true, iota := true, proj := true}) only
        obtain ⟨u4, hu4⟩ := body_prefix _ _ hk3
        have hq4 := allReplies_suffix (hu4 ▸ hq3)
        have he4 : self4.env = self.env := (engine_impl_known_env hk3').trans he3
        cases r3 with
        | Err e => exact (body_lift_ok h).1
        | Ok val3 =>
          dsimp only at h ⊢
          obtain ⟨⟨r4, self5⟩, mid5, hk4, h⟩ := body_bind_ok h
          have hk4' := nbe.Engine.impl.known_src (he4 ▸ hfmD) (he4 ▸ hfmN) (he4 ▸ hw) hq4 hk4
          rw [hk4', bind_ok]
          dsimp! (config := {zeta := true, iota := true, proj := true}) only
          cases r4 with
          | Err e => exact (body_lift_ok h).1
          | Ok val4 => exact (body_lift_ok h).1

/-- 10. `nbe.Engine.eval_const_head_src` -/
theorem nbe.Engine.eval_const_head_src {self : nbe.Engine} {env1 : nbe.EnvId} {head : U32}
    {hp_node : scope_backend.PackedNode} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Head × nbe.Engine}
    (hp : ArenaWF self.t.scope.packed)
    (argsWF : ∀ a : scope_backend.Storage,
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t = ok a → ArenaWF a.level_args)
    (sourceWF : ArenaWF self.t.u.levels)
    (targetWF : ArenaWF self.s.u.levels)
    (hfmU : ∀ fm, (alloc.sync.Arc.deref self.s.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmD : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head self env1 head hp_node).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head self env1 head hp_node).entry q = ok (r, rest)) :
    nbe.Engine.eval_const_head self env1 head hp_node = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_const_head.eq_body] at h
  unfold nbe.Engine.eval_const_head
  obtain ⟨n, hn, h⟩ := body_bind_lift_ok h; rw [hn, bind_ok]
  obtain ⟨empty, hempty, h⟩ := body_bind_lift_ok h; rw [hempty, bind_ok]
  by_cases hem : empty = true
  · replace h := (body_dite_pos hem).symm.trans h
    simp only [hem, ↓reduceIte]
    obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
    have hvF := engine_view_fields hv
    obtain ⟨c, mid, hc, h⟩ := body_bind_ok h
    have hc' := nbe.View.class_src (hvF.2.1 ▸ hfmD) hq hc
    rw [hc', bind_ok]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hem).symm.trans h
    simp only [hem, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, h⟩ := body_bind_lift_ok h; rw [hi, bind_ok]
    obtain ⟨en, hen, h⟩ := body_bind_lift_ok h; rw [hen, bind_ok]
    by_cases hns : en.subst = nbe.NONE
    · replace h := (body_dite_pos hns).symm.trans h
      simp only [hns, ↓reduceIte]
      obtain ⟨⟨levels, self1⟩, mid1, hcl, h⟩ := body_bind_ok h
      have hcl' := nbe.Engine.const_levels_src hp argsWF sourceWF targetWF hfmU hq hcl
      rw [hcl', bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hcl
      have hq1 := allReplies_suffix (hu1 ▸ hq)
      have ⟨he1, _, _, _⟩ := const_levels_body_frame sourceWF targetWF hfmU hq hcl
      obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
      have hvF := engine_view_fields hv
      obtain ⟨c, mid2, hc, h⟩ := body_bind_ok h
      have hc' := nbe.View.class_src ((hvF.2.1.trans he1) ▸ hfmD) hq1 hc
      rw [hc', bind_ok]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hns).symm.trans h
      simp only [hns, ↓reduceIte]
      obtain ⟨key, hkey, h⟩ := body_bind_lift_ok h; rw [hkey, bind_ok]
      obtain ⟨o, ho, h⟩ := body_bind_lift_ok h; rw [ho, bind_ok]
      cases o with
      | some l =>
        dsimp only at h ⊢
        obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
        have hvF := engine_view_fields hv
        obtain ⟨c, mid, hc, h⟩ := body_bind_ok h
        have hc' := nbe.View.class_src (hvF.2.1 ▸ hfmD) hq hc
        rw [hc', bind_ok]
        exact (body_lift_ok h).1
      | none =>
        dsimp only at h ⊢
        obtain ⟨⟨base, self1⟩, mid1, hcl, h⟩ := body_bind_ok h
        have hcl' := nbe.Engine.const_levels_src hp argsWF sourceWF targetWF hfmU hq hcl
        rw [hcl', bind_ok]
        dsimp! (config := {zeta := true, iota := true, proj := true}) only
        obtain ⟨u1, hu1⟩ := body_prefix _ _ hcl
        have hq1 := allReplies_suffix (hu1 ▸ hq)
        have ⟨he1, _, hw1, hfm1⟩ := const_levels_body_frame sourceWF targetWF hfmU hq hcl
        obtain ⟨⟨l, self2⟩, mid2, hsl, h⟩ := body_bind_ok h
        have hsl' := nbe.Engine.subst_list_src hw1 hfm1 hq1 hsl
        rw [hsl', bind_ok]
        dsimp! (config := {zeta := true, iota := true, proj := true}) only
        obtain ⟨u2, hu2⟩ := body_prefix _ _ hsl
        have hq2 := allReplies_suffix (hu2 ▸ hq1)
        have he2 : self2.env = self.env := (subst_list_body_env hsl).trans he1
        obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h; rw [hi1, bind_ok]
        obtain ⟨s, hs, h⟩ := body_bind_lift_ok h; rw [hs, bind_ok]
        obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h; rw [hi2, bind_ok]
        by_cases hlt : i1 < i2
        · replace h := (body_dite_pos hlt).symm.trans h
          simp only [hlt, ↓reduceIte]
          obtain ⟨active, ha, h⟩ := body_bind_lift_ok h
          rw [ha, bind_ok]
          cases active
          · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨t, ht, h⟩ := body_bind_lift_ok h; rw [ht, bind_ok]
            obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
            have hvF := engine_view_fields hv
            obtain ⟨c, mid3, hc, h⟩ := body_bind_ok h
            have hc' := nbe.View.class_src ((hvF.2.1.trans he2) ▸ hfmD) hq2 hc
            rw [hc', bind_ok]
            exact (body_lift_ok h).1
          · simp only [↓reduceIte] at h ⊢
            obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
            have hvF := engine_view_fields hv
            obtain ⟨c, mid3, hc, h⟩ := body_bind_ok h
            have hc' := nbe.View.class_src ((hvF.2.1.trans he2) ▸ hfmD) hq2 hc
            rw [hc', bind_ok]
            exact (body_lift_ok h).1
        · replace h := (body_dite_neg hlt).symm.trans h
          simp only [hlt, ↓reduceIte]
          obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
          have hvF := engine_view_fields hv
          obtain ⟨c, mid3, hc, h⟩ := body_bind_ok h
          have hc' := nbe.View.class_src ((hvF.2.1.trans he2) ▸ hfmD) hq2 hc
          rw [hc', bind_ok]
          exact (body_lift_ok h).1

private abbrev AbsentMaskState :=
  nbe.Engine × term.Terms × env.Environment × synthetic.Context × nbe.Store ×
  alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) ×
  table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool ×
  nbe.Known × limits.Config × Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 ×
  limits.Budget × nbe.reduction.Admission × Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
  Usize ×
  Option nbe.region.RegionFrame ×
  std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
  std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
  std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
  Option U32 × Bool × Option nbe.Failure × U32 × U32 × alloc.vec.Vec U32 × U32 × U32 ×
  env.Hints × Bool × Bool × Option (alloc.sync.Arc env.Identity) × U32 × U32 × I32 ×
  U64 × U32 × U64 × core.ops.range.Range I32 × U64 × Slice scope_backend.PackedNode ×
  Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment

private noncomputable def absentMaskLoop : AbsentMaskState → Result U64
  | (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3,
        b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2, b4, o3, n1, i5, v5, ty, value, hh, b5, b6, o4, value1, body,
        arity, used, ty1, absent, iter, i6, s1, s2, s3, e1) =>
    nbe.Engine.absent_arguments_loop1 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 n1 i5 v5 ty value hh b5 b6 o4 value1 body
        arity used ty1 absent iter i6 s1 s2 s3 e1

/-- 11b. `nbe.Engine.absent_arguments_loop1_src` -/
theorem nbe.Engine.absent_arguments_loop1_src
    {self : nbe.Engine} {t : term.Terms} {e : env.Environment} {c : synthetic.Context}
    {s : nbe.Store} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec (U32 × Option U32)}
    {v2 : alloc.vec.Vec (U32 × U32)} {t1 t2 : table.Table nbe.V}
    {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known} {cf : limits.Config}
    {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {n1 i5 : U32} {v5 : alloc.vec.Vec U32} {ty value : U32}
    {hh : env.Hints} {b5 b6 : Bool} {o4 : Option (alloc.sync.Arc env.Identity)}
    {value1 body : U32} {arity : I32} {used : U64} {ty1 : U32} {absent : U64}
    {iter : core.ops.range.Range I32} {i6 : U64}
    {s1 : Slice scope_backend.PackedNode} {s2 : Slice (Array U32 2#usize)}
    {s3 : Slice env.DeclMeta} {e1 : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U64}
    (hp : ArenaWF t.scope.packed)
    (hwm : ArenaWF t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments_loop1
        self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3
        n1 i5 v5 ty value hh b5 b6 o4 value1 body arity used ty1 absent iter i6 s1 s2 s3 e1).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments_loop1
        self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3
        n1 i5 v5 ty value hh b5 b6 o4 value1 body arity used ty1 absent iter i6 s1 s2 s3 e1).entry q = ok (r, rest)) :
    nbe.Engine.absent_arguments_loop1 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
      b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 n1 i5 v5 ty value hh b5 b6 o4 value1 body arity used ty1 absent
      iter i6 s1 s2 s3 e1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments_loop1.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : AbsentMaskState) (q : Cursor pureSignature) (r : U64) _ =>
      ArenaWF x.2.1.scope.packed → ArenaWF x.2.1.scope.wide_masks →
      AllReplies (LegalReply pureClosures own) q → absentMaskLoop x = ok r)
    _ ?_ () (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3,
        b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2, b4, o3, n1, i5, v5, ty, value, hh, b5, b6, o4, value1, body,
        arity, used, ty1, absent, iter, i6, s1, s2, s3, e1) q r rest h hp hwm hq
  intro _ ⟨self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3,
        b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2, b4, o3, n1, i5, v5, ty, value, hh, b5, b6, o4, value1, body,
        arity, used, ty1, absent, iter, i6, s1, s2, s3, e1⟩ callCore hcall q' r' mid' hrun hp' hwm' hq'
  dsimp only at hrun hp' hwm' ⊢
  rw [absentMaskLoop, nbe.Engine.absent_arguments_loop1.eq_def]
  obtain ⟨⟨o5, iter1⟩, ho5, hrun⟩ := bind_lift_ok hrun
  rw [ho5, bind_ok]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only
  obtain ⟨s4, mid1, hs4, hrun⟩ := MBody.evalWith_bind_ok hrun
  cases o5 with
  | none =>
    obtain ⟨hs4_eq, _⟩ := MBody.evalWith_lift_ok hs4
    cases Result.ok_injective hs4_eq
    rw [bind_ok]
    exact (MBody.evalWith_lift_ok hrun).1
  | some i7 =>
    dsimp only at hs4 ⊢
    obtain ⟨v6, hv6, hs4⟩ := bind_lift_ok hs4; rw [hv6, bind_ok]
    have hv6F := engine_view_fields hv6
    obtain ⟨p, mid0, hp0, hs4⟩ := bind_body_ok hs4
    have hp0' := nbe.View.impl.packed_src (hv6F.1 ▸ hp') hq' hp0
    rw [hp0', bind_ok]
    obtain ⟨u0, hu0⟩ := body_prefix _ _ hp0
    have hq0 := allReplies_suffix (hu0 ▸ hq')
    obtain ⟨pk, hpk, hs4⟩ := bind_lift_ok hs4; rw [hpk, bind_ok]
    obtain ⟨b7, hb7, hs4⟩ := bind_lift_ok hs4; rw [hb7, bind_ok]
    by_cases hb7t : b7 = true
    · replace hs4 := (evalWith_dite_pos hb7t).symm.trans hs4
      rw [ite_eq_left hb7t]
      obtain ⟨hs4_eq, _⟩ := MBody.evalWith_lift_ok hs4
      cases Result.ok_injective hs4_eq
      rw [bind_ok]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hs4 := (evalWith_dite_neg hb7t).symm.trans hs4
      rw [ite_eq_right hb7t]
      obtain ⟨⟨_, rest1⟩, hbin, hs4⟩ := bind_lift_ok hs4
      rw [hbin, bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only
      obtain ⟨i8, hi8, hs4⟩ := bind_lift_ok hs4; rw [hi8, bind_ok]
      obtain ⟨i9, hi9, hs4⟩ := bind_lift_ok hs4; rw [hi9, bind_ok]
      obtain ⟨i10, hi10, hs4⟩ := bind_lift_ok hs4; rw [hi10, bind_ok]
      obtain ⟨i11, hi11, hs4⟩ := bind_lift_ok hs4; rw [hi11, bind_ok]
      by_cases h11 : i11 = 0#u64
      · replace hs4 := (evalWith_dite_pos h11).symm.trans hs4
        rw [ite_eq_left h11]
        obtain ⟨v7, hv7, hs4⟩ := bind_lift_ok hs4
        have hv7e : v7 = v6 := Result.ok_injective (hv7.symm.trans hv6)
        rw [bind_ok]
        obtain ⟨i12, mid2, hm2, hs4⟩ := bind_body_ok hs4
        rw [hv7e] at hm2
        have hm2' := nbe.View.mask_src (hv6F.1 ▸ hp') (hv6F.1 ▸ hwm') hq0 hm2
        rw [hm2', bind_ok]
        obtain ⟨u2, hu2⟩ := body_prefix _ _ hm2
        have hq2 := allReplies_suffix (hu2 ▸ hq0)
        obtain ⟨hs4_eq, hm1⟩ := MBody.evalWith_lift_ok hs4
        rw [hs4_eq, bind_ok]
        have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hm1 ▸ hq2
        obtain ⟨i13, -, hs4_eq⟩ := bind_eq_ok hs4_eq
        split at hs4_eq
        · obtain ⟨_, -, hs4_eq⟩ := bind_eq_ok hs4_eq
          obtain ⟨_, -, hs4_eq⟩ := bind_eq_ok hs4_eq
          cases Result.ok_injective hs4_eq
          exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' hwm' hq1
        · cases Result.ok_injective hs4_eq
          exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' hwm' hq1
      · replace hs4 := (evalWith_dite_neg h11).symm.trans hs4
        rw [ite_eq_right h11]
        obtain ⟨hs4_eq, hm1⟩ := MBody.evalWith_lift_ok hs4
        cases Result.ok_injective hs4_eq
        rw [bind_ok]
        exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' hwm' (hm1 ▸ hq0)

/-- 11c. `nbe.Engine.absent_arguments_src` -/
theorem nbe.Engine.absent_arguments_src {self : nbe.Engine} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U64 × nbe.Engine}
    (hp : ArenaWF self.t.scope.packed)
    (hwm : ArenaWF self.t.scope.wide_masks)
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments self n).entry q = ok (r, rest)) :
    nbe.Engine.absent_arguments self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments.eq_body] at h
  unfold nbe.Engine.absent_arguments
  obtain ⟨hidden, hh, h⟩ := body_bind_lift_ok h
  rw [hh, bind_ok]
  by_cases hide : hidden = true
  · simp only [hide, ↓reduceIte]
    exact (body_lift_ok ((body_dite_pos hide).symm.trans h)).1
  replace h := (body_dite_neg hide).symm.trans h
  simp only [hide]
  obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
  have hvF := engine_view_fields hv
  obtain ⟨o, mid1, hd, h⟩ := body_bind_ok h
  have hd' := nbe.View.decl_src (hvF.2.1 ▸ hfmD) hq hd
  rw [hd', bind_ok]
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hd
  have hq1 := allReplies_suffix (hu1 ▸ hq)
  cases o with
  | none => exact (body_lift_ok h).1
  | some d =>
    cases d with
    | mk d_name d_params d_ty d_kind d_unsafe d_partial d_id =>
    dsimp only at h ⊢
    cases d_kind with
    | Definition value hh =>
      dsimp only at h ⊢
      by_cases hu : d_unsafe = true
      · replace h := (body_dite_pos hu).symm.trans h
        simp only [hu, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hu).symm.trans h
        have huf : d_unsafe = false := Bool.eq_false_iff.mpr hu
        subst huf
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hpa : d_partial = true
        · replace h := (body_dite_pos hpa).symm.trans h
          simp only [hpa, ↓reduceIte]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hpa).symm.trans h
          have hpaf : d_partial = false := Bool.eq_false_iff.mpr hpa
          subst hpaf
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨⟨body, arity⟩, mid2, hl0, h⟩ := body_bind_ok h
          have hl0' := nbe.Engine.absent_arguments_loop0_src hp hq1 hl0
          rw [hl0', bind_ok]
          dsimp! (config := {zeta := true, iota := true, proj := true}) only
          obtain ⟨u2, hu2⟩ := body_prefix _ _ hl0
          have hq2 := allReplies_suffix (hu2 ▸ hq1)
          obtain ⟨v1, hv1, h⟩ := body_bind_lift_ok h
          have hv1e : v1 = v := Result.ok_injective (hv1.symm.trans hv)
          subst hv1e
          rw [bind_ok]
          obtain ⟨used, mid3, hm, h⟩ := body_bind_ok h
          have hm' := nbe.View.mask_src (hvF.1 ▸ hp) (hvF.1 ▸ hwm) hq2 hm
          rw [hm', bind_ok]
          obtain ⟨u3, hu3⟩ := body_prefix _ _ hm
          have hq3 := allReplies_suffix (hu3 ▸ hq2)
          by_cases hall : used = scope_backend.ALL_VARIABLES
          · replace h := (body_dite_pos hall).symm.trans h
            simp only [hall, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hall).symm.trans h
            simp only [hall, ↓reduceIte]
            obtain ⟨absent, mid4, hl1, h⟩ := body_bind_ok h
            have hl1' := nbe.Engine.absent_arguments_loop1_src hp hwm hq3 hl1
            rw [hl1', bind_ok]
            exact (body_lift_ok h).1
    | _ =>
      dsimp only at h ⊢
      exact (body_lift_ok h).1

/-- 12a. `nbe.Engine.exact_vars_loop0_src` -/
theorem nbe.Engine.exact_vars_loop0_src
    {self : nbe.Engine} {ret : alloc.vec.Vec (U32 × Bool)} {t : term.Terms}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store}
    {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec (U32 × Option U32)}
    {v2 : alloc.vec.Vec (U32 × U32)} {t1 t2 : table.Table nbe.V}
    {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool} {k : nbe.Known} {cf : limits.Config}
    {o : Option Bool} {b1 : Bool} {n : nbe.Native} {o1 : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {e1 : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : nbe.Store}
    (hp : ArenaWF t.scope.packed)
    (he : ArenaWF t.scope.extra)
    (hwm : ArenaWF t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars_loop0
        self ret t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 e1).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars_loop0
        self ret t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 e1).entry q = ok (r, rest)) :
    nbe.Engine.exact_vars_loop0 self ret t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
      b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 e1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars_loop0.eq_body] at h
  have replay :
      ArenaWF t.scope.packed → ArenaWF t.scope.extra → ArenaWF t.scope.wide_masks →
      AllReplies (LegalReply pureClosures own) q →
      nbe.Engine.exact_vars_loop0 self ret t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3
        b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 e1 = ok r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (x : nbe.Engine × alloc.vec.Vec (U32 × Bool) × term.Terms × env.Environment ×
          synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) ×
          alloc.vec.Vec (U32 × U32) × table.Table nbe.V × table.Table nbe.V ×
          alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known × limits.Config × Option Bool × Bool ×
          nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
          Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
          Usize ×
          Option nbe.region.RegionFrame ×
          std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
          std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
          std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global × Option U32 × Bool ×
          Option nbe.Failure × U32)
        (q : Cursor pureSignature) (r : nbe.Store) _ =>
        let (a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
          a19, a20, a21, a22, a23, a24, a25, a26, threshold, region, fps, keys, closures, a27, a28, a29, a30, a31) := x
        ArenaWF a2.scope.packed → ArenaWF a2.scope.extra → ArenaWF a2.scope.wide_masks →
        AllReplies (LegalReply pureClosures own) q →
        nbe.Engine.exact_vars_loop0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
          a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 threshold region fps keys closures a27 a28 a29 a30 a31 = ok r)
      _ ?_ () (self, ret, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3,
        b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2, b4, o3, e1) q r rest h
    intro _ ⟨self', ret', t', e', c', s', v', v1', v2', t1', t2', v3', i', b', k', cf', o', b1', n', o1',
      i1', i2', i3', b2', a', b3', i4', v4', threshold', region', fps', keys', closures', o2', b4', o3', e1'⟩
      callCore hcall q' r' mid' hrun hp' he' hwm' hq'
    dsimp only at hrun hp' he' hwm' ⊢
    rw [nbe.Engine.exact_vars_loop0]
    obtain ⟨⟨o4, ret1⟩, ho4, hrun⟩ := bind_lift_ok hrun
    rw [ho4, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    cases o4 with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some p =>
      obtain ⟨e2, ready⟩ := p
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at hrun ⊢
      obtain ⟨b5, hb5, hrun⟩ := bind_lift_ok hrun; rw [hb5, bind_ok]
      obtain ⟨s1, mid1, hs1, hrun⟩ := MBody.evalWith_bind_ok hrun
      by_cases hb5t : b5 = true
      · replace hs1 := (evalWith_dite_pos hb5t).symm.trans hs1
        simp only [hb5t, ↓reduceIte]
        obtain ⟨hs1_eq, hm1⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1_eq
        rw [bind_ok]
        exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' he' hwm' (hm1 ▸ hq')
      · replace hs1 := (evalWith_dite_neg hb5t).symm.trans hs1
        simp only [hb5t, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨v5, hv5, hs1⟩ := bind_lift_ok hs1
        rw [hv5, bind_ok]
        have hv5F := engine_view_fields hv5
        obtain ⟨bits, mid0, hbits, hs1⟩ := bind_body_ok hs1
        have hbits' := nbe.View.mask_src (hv5F.1 ▸ hp') (hv5F.1 ▸ hwm') hq' hbits
        rw [hbits', bind_ok]
        obtain ⟨u0, hu0⟩ := body_prefix _ _ hbits
        have hq0 := allReplies_suffix (hu0 ▸ hq')
        obtain ⟨s2, mid2, hs2, hs1⟩ := MBody.evalWith_bind_ok hs1
        obtain ⟨hs1_eq, hm1⟩ := MBody.evalWith_lift_ok hs1
        by_cases hall : (bits != scope_backend.ALL_VARIABLES) = true
        · replace hs2 := (evalWith_dite_pos hall).symm.trans hs2
          simp only [hall, ↓reduceIte]
          obtain ⟨hs2_eq, hm2⟩ := MBody.evalWith_lift_ok hs2
          rw [hs2_eq, bind_ok, hs1_eq, bind_ok]
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hm1 ▸ hm2 ▸ hq0
          cases s2 with
          | inr v6 =>
            cases Result.ok_injective hs1_eq
            exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' he' hwm' hq1
          | inl p1 =>
            rcases p1 with ⟨todo, vars⟩
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at hs1_eq
            obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
            obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
            obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
            obtain ⟨⟨_, hm⟩, -, hs1_eq⟩ := bind_eq_ok hs1_eq
            cases Result.ok_injective hs1_eq
            dsimp! (config := {zeta := true, iota := true, proj := true}) only
            exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' he' hwm' hq1
        · replace hs2 := (evalWith_dite_neg hall).symm.trans hs2
          simp only [hall, Bool.false_eq_true, ↓reduceIte]
          by_cases hready : ready = true
          · replace hs2 := (evalWith_dite_pos hready).symm.trans hs2
            simp only [hready, ↓reduceIte]
            obtain ⟨v6, hv6, hs2⟩ := bind_lift_ok hs2
            have hv6e : v6 = v5 := Result.ok_injective (hv6.symm.trans hv5)
            rw [bind_ok]
            obtain ⟨nv, mid3, hnv, hs2⟩ := bind_body_ok hs2
            rw [hv6e] at hnv
            have hnv' := nbe.View.view_node_src (hv5F.1 ▸ hp') (hv5F.1 ▸ he') hq0 hnv
            rw [hnv', bind_ok]
            obtain ⟨u3, hu3⟩ := body_prefix _ _ hnv
            have hq3 := allReplies_suffix (hu3 ▸ hq0)
            obtain ⟨hs2_eq, hm2⟩ := MBody.evalWith_lift_ok hs2
            rw [hs2_eq, bind_ok, hs1_eq, bind_ok]
            have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hm1 ▸ hm2 ▸ hq3
            cases s2 with
            | inr v6 =>
              cases Result.ok_injective hs1_eq
              exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' he' hwm' hq1
            | inl p1 =>
              rcases p1 with ⟨todo, vars⟩
              dsimp! (config := {zeta := true, iota := true, proj := true}) only at hs1_eq
              obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              obtain ⟨⟨_, hm⟩, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              cases Result.ok_injective hs1_eq
              dsimp! (config := {zeta := true, iota := true, proj := true}) only
              exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' he' hwm' hq1
          · replace hs2 := (evalWith_dite_neg hready).symm.trans hs2
            simp only [hready, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨ret2, hret2, hs2⟩ := bind_lift_ok hs2; rw [hret2, bind_ok]
            obtain ⟨v6, hv6, hs2⟩ := bind_lift_ok hs2
            have hv6e : v6 = v5 := Result.ok_injective (hv6.symm.trans hv5)
            rw [bind_ok]
            obtain ⟨nv, mid3, hnv, hs2⟩ := bind_body_ok hs2
            rw [hv6e] at hnv
            have hnv' := nbe.View.view_node_src (hv5F.1 ▸ hp') (hv5F.1 ▸ he') hq0 hnv
            rw [hnv', bind_ok]
            obtain ⟨u3, hu3⟩ := body_prefix _ _ hnv
            have hq3 := allReplies_suffix (hu3 ▸ hq0)
            obtain ⟨hs2_eq, hm2⟩ := MBody.evalWith_lift_ok hs2
            rw [hs2_eq, bind_ok, hs1_eq, bind_ok]
            have hq1 : AllReplies (LegalReply pureClosures own) mid1 := hm1 ▸ hm2 ▸ hq3
            cases s2 with
            | inr v6 =>
              cases Result.ok_injective hs1_eq
              exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' he' hwm' hq1
            | inl p1 =>
              rcases p1 with ⟨todo, vars⟩
              dsimp! (config := {zeta := true, iota := true, proj := true}) only at hs1_eq
              obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              obtain ⟨_, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              obtain ⟨⟨_, hm⟩, -, hs1_eq⟩ := bind_eq_ok hs1_eq
              cases Result.ok_injective hs1_eq
              dsimp! (config := {zeta := true, iota := true, proj := true}) only
              exact hcall () _ _ _ _ (MBody.evalWith_call_ok hrun) hp' he' hwm' hq1
  exact replay hp he hwm hq

/-- 12b. `nbe.Engine.exact_vars_src` -/
theorem nbe.Engine.exact_vars_src {self : nbe.Engine} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Engine}
    (hp : ArenaWF self.t.scope.packed)
    (he : ArenaWF self.t.scope.extra)
    (hwm : ArenaWF self.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars self e).entry q = ok (r, rest)) :
    nbe.Engine.exact_vars self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars.eq_body] at h
  unfold nbe.Engine.exact_vars
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h; rw [hb, bind_ok]
  by_cases hbt : b = true
  · replace h := (body_dite_pos hbt).symm.trans h
    simp only [hbt, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hbt).symm.trans h
    simp only [hbt, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨y, hy, h⟩ := body_bind_lift_ok h; rw [hy, bind_ok]
    obtain ⟨s, mid, hl, h⟩ := body_bind_ok h
    have hl' := nbe.Engine.exact_vars_loop0_src hp he hwm hq hl
    rw [hl', bind_ok]
    exact (body_lift_ok h).1

private theorem engine_exact_vars_t {self self' : nbe.Engine} {e : U32}
    (h : nbe.Engine.exact_vars self e = ok self') : self'.t = self.t := by
  unfold nbe.Engine.exact_vars at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · cases Result.ok_injective h; rfl
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

/-- 12c. `nbe.Engine.sparse_key_src` -/
theorem nbe.Engine.sparse_key_src {self : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hp : ArenaWF self.t.scope.packed)
    (he : ArenaWF self.t.scope.extra)
    (hwm : ArenaWF self.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.sparse_key self env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.sparse_key self env1 e).entry q = ok (r, rest)) :
    nbe.Engine.sparse_key self env1 e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.sparse_key.eq_body] at h
  unfold nbe.Engine.sparse_key
  obtain ⟨ck, hck, h⟩ := body_bind_lift_ok h; rw [hck, bind_ok]
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h; rw [ho, bind_ok]
  cases o with
  | some key => exact (body_lift_ok h).1
  | none =>
    obtain ⟨self1, mid1, hex, h⟩ := body_bind_ok h
    have hex' := nbe.Engine.exact_vars_src hp he hwm hq hex
    rw [hex', bind_ok]
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hex
    have hq1 := allReplies_suffix (hu1 ▸ hq)
    have ht1 : self1.t = self.t := engine_exact_vars_t hex'
    obtain ⟨o1, ho1, h⟩ := body_bind_lift_ok h; rw [ho1, bind_ok]
    obtain ⟨vars, hvars, h⟩ := body_bind_lift_ok h; rw [hvars, bind_ok]
    obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
    have hvF := engine_view_fields hv
    obtain ⟨pn, mid2, hpn, h⟩ := body_bind_ok h
    have hpn' := nbe.View.impl.packed_src ((hvF.1.trans ht1) ▸ hp) hq1 hpn
    rw [hpn', bind_ok]
    exact (body_lift_ok h).1

/-- 12d. `nbe.Engine.fast_key_env_slow_src` -/
theorem nbe.Engine.fast_key_env_slow_src {self : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hp : ArenaWF self.t.scope.packed)
    (he : ArenaWF self.t.scope.extra)
    (hwm : ArenaWF self.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_slow self env1 e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_slow self env1 e).entry q = ok (r, rest)) :
    nbe.Engine.fast_key_env_slow self env1 e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_slow.eq_body] at h
  unfold nbe.Engine.fast_key_env_slow
  obtain ⟨v, hv, h⟩ := body_bind_lift_ok h; rw [hv, bind_ok]
  have hvF := engine_view_fields hv
  obtain ⟨p, mid1, hp1, h⟩ := body_bind_ok h
  have hp1' := nbe.View.impl.packed_src (hvF.1 ▸ hp) hq hp1
  rw [hp1', bind_ok]
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hp1
  have hq1 := allReplies_suffix (hu1 ▸ hq)
  obtain ⟨mask, mid2, hm, h⟩ := body_bind_ok h
  have hm' := scope_backend.Storage.mask_from_packed_src hwm hq1 hm
  rw [hm', bind_ok]
  obtain ⟨u2, hu2⟩ := body_prefix _ _ hm
  have hq2 := allReplies_suffix (hu2 ▸ hq1)
  by_cases hmall : (mask != scope_backend.ALL_VARIABLES) = true
  · replace h := (body_dite_pos hmall).symm.trans h
    simp only [hmall, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hmall).symm.trans h
    simp only [hmall, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨loose, mid3, hl, h⟩ := body_bind_ok h
    have hl' := scope_backend.Storage.loose_from_packed_src hwm hq2 hl
    rw [hl', bind_ok]
    obtain ⟨u3, hu3⟩ := body_prefix _ _ hl
    have hq3 := allReplies_suffix (hu3 ▸ hq2)
    obtain ⟨i, hi, h⟩ := body_bind_lift_ok h; rw [hi, bind_ok]
    obtain ⟨node, hnode, h⟩ := body_bind_lift_ok h; rw [hnode, bind_ok]
    obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h; rw [hi1, bind_ok]
    by_cases hgt : loose > i1
    · replace h := (body_dite_pos hgt).symm.trans h
      simp only [hgt, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hgt).symm.trans h
      simp only [hgt, ↓reduceIte]
      obtain ⟨b, hb, h⟩ := body_bind_lift_ok h; rw [hb, bind_ok]
      obtain ⟨complete, hcomp, h⟩ := body_bind_lift_ok h; rw [hcomp, bind_ok]
      by_cases hct : complete = true
      · replace h := (body_dite_pos hct).symm.trans h
        simp only [hct, ↓reduceIte]
        by_cases hle : node.len ≤ 128#u32
        · replace h := (body_dite_pos hle).symm.trans h
          simp only [hle, ↓reduceIte]
          obtain ⟨pk, hpk, h⟩ := body_bind_lift_ok h; rw [hpk, bind_ok]
          obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h; rw [hb1, bind_ok]
          by_cases hb1t : b1 = true
          · replace h := (body_dite_pos hb1t).symm.trans h
            simp only [hb1t, ↓reduceIte]
            exact nbe.Engine.sparse_key_src hp he hwm hq3 h
          · replace h := (body_dite_neg hb1t).symm.trans h
            simp only [hb1t, Bool.false_eq_true, ↓reduceIte]
            exact (body_lift_ok h).1
        · replace h := (body_dite_neg hle).symm.trans h
          simp only [hle, ↓reduceIte]
          exact (body_lift_ok h).1
      · replace h := (body_dite_neg hct).symm.trans h
        simp only [hct, Bool.false_eq_true, ↓reduceIte]
        exact nbe.Engine.sparse_key_src hp he hwm hq3 h

/-- 12e. `nbe.Engine.fast_key_env_inline_src` -/
theorem nbe.Engine.fast_key_env_inline_src {self : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {m : scope_backend.PackedMeta} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.EnvId nbe.Fail × nbe.Engine}
    (hp : ArenaWF self.t.scope.packed)
    (he : ArenaWF self.t.scope.extra)
    (hwm : ArenaWF self.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline self env1 e m).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline self env1 e m).entry q = ok (r, rest)) :
    nbe.Engine.fast_key_env_inline self env1 e m = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline.eq_body] at h
  unfold nbe.Engine.fast_key_env_inline
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h; rw [hi, bind_ok]
  by_cases hi0 : i = 0#u16
  · replace h := (body_dite_pos hi0).symm.trans h
    simp only [hi0, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hi0).symm.trans h
    simp only [hi0, ↓reduceIte]
    obtain ⟨o, ho, h⟩ := body_bind_lift_ok h; rw [ho, bind_ok]
    cases o with
    | none => exact nbe.Engine.fast_key_env_slow_src hp he hwm hq h
    | some mask => exact (body_lift_ok h).1

/-! ## 13. `nbe.Engine.check_constant` -/

private theorem decl_ok_self {self self1 : nbe.Engine} {n : U32} {val : env.Decl}
    (h : nbe.Engine.decl self n = ok (core.result.Result.Ok val, self1)) :
    self1 = self := by
  unfold nbe.Engine.decl at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
    simp at h
  | some d =>
    cases Result.ok_injective h
    rfl

private theorem check_constant_any_src {self : core.slice.iter.Iter U32}
    {p : nbe.Engine.check_constant.closure} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × core.slice.iter.Iter U32}
    (hw : ArenaWF p.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.StdModel.any.i1755419342.LeapRefinement.Host.Twin.Bodies.L004_2 self p).eval
      (Leap.Host.Twin.Body.StdModel.any.i1755419342.LeapRefinement.Host.Twin.Bodies.L004_2 self p).entry q = ok (r, rest)) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool self p = ok r := by
  rw [Leap.Host.Twin.Body.StdModel.any.i1755419342.LeapRefinement.Host.Twin.Bodies.L004_2.eq_body] at h
  have hmain : ArenaWF p.1.levels → AllReplies (LegalReply pureClosures own) q →
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
        nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool self p = ok r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (x : core.slice.iter.Iter U32 × nbe.Engine.check_constant.closure)
        (q' : Cursor pureSignature) (r' : Bool × core.slice.iter.Iter U32) _ =>
        ArenaWF x.2.1.levels → AllReplies (LegalReply pureClosures own) q' →
        StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
          nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool x.1 x.2 = ok r')
      _ ?_ () (self, p) q r rest h
    intro _ ⟨it', p'⟩ callCore hcall q' r' mid' hrun hw' hq'
    dsimp only at hrun hw' ⊢
    obtain ⟨⟨item, self_it⟩, ha, hrun⟩ := bind_lift_ok hrun
    unfold StdModel.any
    have ha' : (core.iter.traits.iterator.IteratorSliceIter U32).next it' = ok (item, self_it) := ha
    rw [ha', bind_ok]
    dsimp only at hrun ⊢
    cases item with
    | none =>
      exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      obtain ⟨a1, mid1, hcm, hrun⟩ := bind_body_ok hrun
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hcm
      have hq1 := allReplies_suffix (hu1 ▸ hq')
      have hcm' : nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut p' val = ok a1 :=
        nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut_src hw' hq' hcm
      have ha12 : a1.2 = p' := by
        unfold nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut at hcm'
        obtain ⟨b, -, hcm'⟩ := bind_eq_ok hcm'
        cases Result.ok_injective hcm'
        rfl
      change (nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool.call_mut p' val >>=
        fun (keep, p1) => if keep = true then ok (true, self_it)
          else StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
            nbe.Engine.check_constant.closure.Insts.CoreOpsFunctionFnMutTupleShared1U32Bool self_it p1) = ok r'
      rw [hcm', Aeneas.Std.bind_tc_ok]
      dsimp only
      by_cases hb : a1.1 = true
      · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
        simp only [hb, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hrun).1
      · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact hcall () (self_it, a1.2) mid1 r' mid' (MBody.evalWith_call_ok hrun) (ha12 ▸ hw') hq1
  exact hmain hw hq

private theorem check_constant_find_src {self : core.slice.iter.Iter U32}
    {p : nbe.Engine.check_constant.closure_1} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option U32 × core.slice.iter.Iter U32}
    (hw : ArenaWF p.1.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.StdModel.find.i3007632758.LeapRefinement.Host.Twin.Bodies.L004_2 self p).eval
      (Leap.Host.Twin.Body.StdModel.find.i3007632758.LeapRefinement.Host.Twin.Bodies.L004_2 self p).entry q = ok (r, rest)) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
      nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool self p = ok r := by
  rw [Leap.Host.Twin.Body.StdModel.find.i3007632758.LeapRefinement.Host.Twin.Bodies.L004_2.eq_body] at h
  have hmain : ArenaWF p.1.levels → AllReplies (LegalReply pureClosures own) q →
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter U32)
        nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool self p = ok r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (x : core.slice.iter.Iter U32 × nbe.Engine.check_constant.closure_1)
        (q' : Cursor pureSignature) (r' : Option U32 × core.slice.iter.Iter U32) _ =>
        ArenaWF x.2.1.levels → AllReplies (LegalReply pureClosures own) q' →
        StdModel.find (core.iter.traits.iterator.IteratorSliceIter U32)
          nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool x.1 x.2 = ok r')
      _ ?_ () (self, p) q r rest h
    intro _ ⟨it', p'⟩ callCore hcall q' r' mid' hrun hw' hq'
    dsimp only at hrun hw' ⊢
    obtain ⟨⟨item, self_it⟩, ha, hrun⟩ := bind_lift_ok hrun
    unfold StdModel.find
    have ha' : (core.iter.traits.iterator.IteratorSliceIter U32).next it' = ok (item, self_it) := ha
    rw [ha', bind_ok]
    dsimp only at hrun ⊢
    cases item with
    | none =>
      exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      obtain ⟨a1, mid1, hcm, hrun⟩ := bind_body_ok hrun
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hcm
      have hq1 := allReplies_suffix (hu1 ▸ hq')
      have hcm' : nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut p' val = ok a1 :=
        nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut_src hw' hq' hcm
      have ha12 : a1.2 = p' := by
        unfold nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut at hcm'
        obtain ⟨b, -, hcm'⟩ := bind_eq_ok hcm'
        cases Result.ok_injective hcm'
        rfl
      change (nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool.call_mut p' val >>=
        fun (keep, p1) => if keep = true then ok (some val, self_it)
          else StdModel.find (core.iter.traits.iterator.IteratorSliceIter U32)
            nbe.Engine.check_constant.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1U32Bool self_it p1) = ok r'
      rw [hcm', Aeneas.Std.bind_tc_ok]
      dsimp only
      by_cases hb : a1.1 = true
      · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
        simp only [hb, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hrun).1
      · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact hcall () (self_it, a1.2) mid1 r' mid' (MBody.evalWith_call_ok hrun) (ha12 ▸ hw') hq1
  exact hmain hw hq

private abbrev ConstantRestriction := Unit ⊕ (core.result.Result Unit nbe.Fail × nbe.Engine)

private def constantRestrictionBody (self : nbe.Engine) (n : U32) (restricted : Bool)
    (report : Str → Result ConstantRestriction) : Body pureSignature ConstantRestriction :=
  if _ : restricted = true then
    if _ : self.unsafe_ = true then Body.lift (ok (.inl ()))
    else
      (Body.lift (nbe.Engine.view self)).bind fun view =>
        (Twin.Body.Kernel.nbe.View.name view n).bind fun label =>
          Body.lift (report label)
  else Body.lift (ok (.inl ()))

private theorem constantRestriction_src {self : nbe.Engine} {n : U32} {restricted : Bool}
    {report : Str → Result ConstantRestriction} {own : Option InputId}
    {q rest : Cursor pureSignature} {out : ConstantRestriction}
    (names : ArenaWF self.env.names) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (constantRestrictionBody self n restricted report).eval
      (constantRestrictionBody self n restricted report).entry q = ok (out, rest)) :
    (if restricted = true then
      if self.unsafe_ = true then ok (.inl ()) else do
        let view ← nbe.Engine.view self
        let label ← nbe.View.name view n
        report label
      else ok (.inl ())) = ok out := by
  unfold constantRestrictionBody at run
  by_cases blocked : restricted = true
  · rw [ite_eq_left blocked]
    replace run := (body_dite_pos blocked).symm.trans run
    by_cases allowed : self.unsafe_ = true
    · rw [ite_eq_left allowed]
      exact (body_lift_ok ((body_dite_pos allowed).symm.trans run)).1
    · rw [ite_eq_right allowed]
      replace run := (body_dite_neg allowed).symm.trans run
      obtain ⟨view, viewEq, run⟩ := body_bind_lift_ok run
      have fields := engine_view_fields viewEq
      obtain ⟨label, middle, read, run⟩ := body_bind_ok run
      have labelEq := nbe.View.name_src (fields.2.1 ▸ names) legal read
      rw [viewEq, bind_ok, labelEq, bind_ok]
      exact (body_lift_ok run).1
  · rw [ite_eq_right blocked]
    exact (body_lift_ok ((body_dite_neg blocked).symm.trans run)).1

/-- 13. `nbe.Engine.check_constant_src` -/
theorem nbe.Engine.check_constant_src {self : nbe.Engine} {n : U32} {levels : nbe.List}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit nbe.Fail × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF self.env.names)
    (hlevels : ArenaWF self.s.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant self n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant self n levels).entry q = ok (r, rest)) :
    nbe.Engine.check_constant self n levels = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.check_constant.eq_body] at h
  unfold nbe.Engine.check_constant
  obtain ⟨a, mid0, hdec, h0⟩ := body_bind_ok h
  have hdec' := nbe.Engine.decl_src hfmD hnames hq hdec
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hdec
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  rcases a with ⟨ar, self1⟩
  refine (congrArg (fun x => Aeneas.Std.bind x _) hdec').trans ?_
  rw [bind_ok]
  dsimp only
  cases ar with
  | Err e => exact (body_lift_ok h0).1
  | Ok val =>
    have hs1 : self1 = self := decl_ok_self hdec'
    cases hs1
    dsimp only at h0
    obtain ⟨v0, hv0, h0⟩ := body_bind_lift_ok h0
    obtain ⟨s0, hs0, h0⟩ := body_bind_lift_ok h0
    refine (congrArg (fun x => Aeneas.Std.bind x _) hv0).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Aeneas.Std.bind x _) hs0).trans ?_
    rw [bind_ok]
    by_cases hne : (alloc.vec.Vec.len val.params != Slice.len s0) = true
    · replace h0 := (body_dite_pos hne).symm.trans h0
      simp only [hne, ↓reduceIte]
      obtain ⟨v1, hv1, h0⟩ := body_bind_lift_ok h0
      rw [hv1, bind_ok]
      obtain ⟨s1, hs1, h0⟩ := body_bind_lift_ok h0
      rw [hs1, bind_ok]
      obtain ⟨err, mid1, herr, h0⟩ := body_bind_ok h0
      have herr' := error.universe_arity_src hnames hq0 herr
      rw [herr', bind_ok]
      exact (body_lift_ok h0).1
    · replace h0 := (body_dite_neg hne).symm.trans h0
      rw [ite_eq_right_iff.mpr (fun hc => False.elim (hne hc))]
      obtain ⟨s1, mid1, hs1b, h0⟩ := body_bind_ok h0
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hs1b
      have hq1 := allReplies_suffix (hu1 ▸ hq0)
      have hs1' := constantRestriction_src
        (self := self) (n := n) (restricted := val.unsafe_) hnames hq0 hs1b
      refine (congrArg (fun x => Aeneas.Std.bind x _) hs1').trans ?_
      rw [bind_ok]
      cases s1 with
      | inr p => exact (body_lift_ok h0).1
      | inl u =>
        dsimp only at h0 ⊢
        obtain ⟨s2, mid2, hs2b, h0⟩ := body_bind_ok h0
        obtain ⟨u2, hu2⟩ := body_prefix _ _ hs2b
        have hq2 := allReplies_suffix (hu2 ▸ hq1)
        have hs2' := constantRestriction_src
          (self := self) (n := n) (restricted := val.partial) hnames hq1 hs2b
        refine (congrArg (fun x => Aeneas.Std.bind x _) hs2').trans ?_
        rw [bind_ok]
        cases s2 with
        | inr p => exact (body_lift_ok h0).1
        | inl u' =>
          dsimp only at h0 ⊢
          obtain ⟨v1, hv1, h0⟩ := body_bind_lift_ok h0
          refine (congrArg (fun x => Aeneas.Std.bind x _) hv1).trans ?_
          rw [bind_ok]
          obtain ⟨s3, hs3, h0⟩ := body_bind_lift_ok h0
          refine (congrArg (fun x => Aeneas.Std.bind x _) hs3).trans ?_
          rw [bind_ok]
          obtain ⟨i2, hi2, h0⟩ := body_bind_lift_ok h0
          refine (congrArg (fun x => Aeneas.Std.bind x _) hi2).trans ?_
          rw [bind_ok]
          obtain ⟨⟨b1, b_it⟩, mid3, hany, h0⟩ := body_bind_ok h0
          have hany' := check_constant_any_src hlevels hq2 hany
          obtain ⟨u3, hu3⟩ := body_prefix _ _ hany
          have hq3 := allReplies_suffix (hu3 ▸ hq2)
          refine (congrArg (fun x => Aeneas.Std.bind x _) hany').trans ?_
          rw [bind_ok]
          dsimp! (config := {zeta := true, iota := true, proj := true}) only at h0 ⊢
          by_cases hbt : b1 = true
          · replace h0 := (body_dite_pos hbt).symm.trans h0
            rw [hbt]
            simp only [↓reduceIte]
            obtain ⟨v2, hv2, h0⟩ := body_bind_lift_ok h0
            refine (congrArg (fun x => Aeneas.Std.bind x _) hv2).trans ?_
            rw [bind_ok]
            obtain ⟨s4, hs4, h0⟩ := body_bind_lift_ok h0
            refine (congrArg (fun x => Aeneas.Std.bind x _) hs4).trans ?_
            rw [bind_ok]
            obtain ⟨i3, hi3, h0⟩ := body_bind_lift_ok h0
            refine (congrArg (fun x => Aeneas.Std.bind x _) hi3).trans ?_
            rw [bind_ok]
            obtain ⟨⟨o1, o_it⟩, mid4, hfind, h0⟩ := body_bind_ok h0
            have hfind' := check_constant_find_src hlevels hq3 hfind
            obtain ⟨u4, hu4⟩ := body_prefix _ _ hfind
            have hq4 := allReplies_suffix (hu4 ▸ hq3)
            refine (congrArg (fun x => Aeneas.Std.bind x _) hfind').trans ?_
            rw [bind_ok]
            dsimp! (config := {zeta := true, iota := true, proj := true}) only at h0 ⊢
            obtain ⟨lv, hlv, h0⟩ := body_bind_lift_ok h0
            rw [hlv, bind_ok]
            obtain ⟨err, mid5, herr, h0⟩ := body_bind_ok h0
            have herr' := error.undefined_universe_src hnames hlevels hq4 herr
            rw [herr', bind_ok]
            exact (body_lift_ok h0).1
          · replace h0 := (body_dite_neg hbt).symm.trans h0
            have hbf : b1 = false := Bool.eq_false_iff.mpr hbt
            rw [hbf]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact (body_lift_ok h0).1

end Leap.Host.Transfer

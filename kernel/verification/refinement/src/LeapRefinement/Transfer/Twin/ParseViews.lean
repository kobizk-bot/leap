module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Storage
public import LeapRefinement.Transfer.Twin.Env

/-! Transfers for `parse.views`: a returning twin run on a cursor of legal replies is the source's result. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (GetKind twinGet get_transfer)
open Leap.Host.Generated (PageRecordKind)
open Leap.Refinement.Terms (FlatBaseOK)

namespace Leap.Host.Transfer

theorem parse.views.ModuleViews.includes_src {self : parse.views.ModuleViews}
    {current owner : U32} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).entry q = ok (b, rest)) :
    parse.views.ModuleViews.includes self current owner = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.includes.eq_body] at h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨cl, mid, hcl, h⟩ := body_bind_ok h
  have hcl' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord self.closures i1 = ok cl :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.VecU64 hb hq hcl
  unfold parse.views.ModuleViews.includes
  rw [hi1, bind_ok, hcl', bind_ok]
  exact (body_lift_ok h).1

theorem parse.views.ModuleViews.name_precedes_src {self : parse.views.ModuleViews}
    {left right : Usize} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : FlatBaseOK GetKind.ArcStr.kind.record self.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes self left right).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes self left right).entry q = ok (b, rest)) :
    parse.views.ModuleViews.name_precedes self left right = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.name_precedes.eq_body] at h
  obtain ⟨cl, mid, hcl, h⟩ := body_bind_ok h
  have hq1 : AllReplies (LegalReply pureClosures own) mid := by
    obtain ⟨u, rfl⟩ := body_prefix _ _ hcl; exact allReplies_suffix hq
  have hcl' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names left = ok cl :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.ArcStr hb hq hcl
  obtain ⟨u1, hu1, h⟩ := body_bind_lift_ok h
  obtain ⟨u2, hu2, h⟩ := body_bind_lift_ok h
  obtain ⟨cl2, mid2, hcl2, h⟩ := body_bind_ok h
  have hcl2' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names right = ok cl2 :=
    storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src GetKind.ArcStr hb hq1 hcl2
  unfold parse.views.ModuleViews.name_precedes
  rw [hcl', bind_ok, hu1, bind_ok, hu2, bind_ok, hcl2', bind_ok]
  exact (body_lift_ok h).1

theorem parse.views.ModuleViews.visible_src {self : parse.views.ModuleViews}
    {n : U32} {own : Option InputId} {q rest : Cursor pureSignature} {b : Bool}
    (hb : ∀ current, self.current = some current → FlatBaseOK GetKind.VecU64.kind.record self.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible self n).entry q = ok (b, rest)) :
    parse.views.ModuleViews.visible self n = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.visible.eq_body] at h
  unfold parse.views.ModuleViews.visible
  generalize hc : self.current = c at h
  cases c with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some current =>
    dsimp only at h ⊢
    obtain ⟨oo, hoo, h⟩ := body_bind_lift_ok h
    cases oo with
    | none =>
      dsimp only at h ⊢
      rw [hoo, bind_ok]
      exact (body_lift_ok h).1
    | some n' =>
      rw [hoo, bind_ok]
      exact parse.views.ModuleViews.includes_src (hb current hc) hq h

/-- A returning pure run of `has_copy_component_loop` gives the source equation, by
`Body.mutual_spec` with the prefix-shaped spec. -/
theorem parse.views.has_copy_component_loop_src {env1 : env.Environment} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (hw : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord env1.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component_loop env1 n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component_loop env1 n).entry q = ok (out, rest)) :
    parse.views.has_copy_component_loop env1 n = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : env.Environment × U32) (q : Cursor pureSignature) (out : Bool) mid =>
      (∃ used, q = used ++ mid) ∧
        (FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord p.1.name_keys.base → AllReplies (LegalReply pureClosures own) q →
          parse.views.has_copy_component_loop p.1 p.2 = ok out)) _ ?_ () (env1, n) q out rest h |>.2 hw hq
  intro _ p callCore hcall q' out' mid' hrun
  obtain ⟨env2, n2⟩ := p
  refine ⟨member_prefix (fun i x q w mid hs => (hcall i x q w mid hs).1) _ _ hrun, fun hw' hq' => ?_⟩
  obtain ⟨nk, mid1, hnk, hrun⟩ := bind_body_ok hrun
  have hnk' : env.Environment.name_key env2 n2 = ok nk := env.Environment.name_key_src hw' hq' hnk
  obtain ⟨u, hu⟩ := body_prefix _ _ hnk
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu ▸ hq')
  rw [parse.views.has_copy_component_loop]
  rw [hnk', bind_ok]
  obtain ⟨vo, hvo, hrun⟩ := bind_lift_ok hrun
  rw [hvo, bind_ok]
  dsimp only at hrun
  cases vo with
  | inl pre =>
    dsimp only at hrun
    have hrec : (∃ used, mid1 = used ++ mid') ∧
        (FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord env2.name_keys.base → AllReplies (LegalReply pureClosures own) mid1 →
          parse.views.has_copy_component_loop env2 pre = ok out') :=
      hcall () (env2, pre) mid1 out' mid' (MBody.evalWith_call_ok hrun)
    exact hrec.2 hw' hq1
  | inr b =>
    dsimp only at hrun
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `has_copy_component` gives the source equation. -/
theorem parse.views.has_copy_component_src {env1 : env.Environment} {n : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (hw : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord env1.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component env1 n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component env1 n).entry q = ok (out, rest)) :
    parse.views.has_copy_component env1 n = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.has_copy_component.eq_body] at h
  unfold parse.views.has_copy_component
  exact parse.views.has_copy_component_loop_src hw hq h

/-- A returning pure run of `Input::visible_constant` gives the source equation. -/
theorem parse.views.Input.visible_constant_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant self n).entry q = ok (r, rest)) :
    parse.views.Input.visible_constant self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant.eq_body] at h
  unfold parse.views.Input.visible_constant
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  by_cases hz : a = 0#usize
  · replace h := (body_dite_pos hz).symm.trans h
    simp only [hz, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hz).symm.trans h
    simp only [hz, ↓reduceIte]
    obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
    have hg' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq hg
    rw [hg', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::repeated` gives the source equation. -/
theorem parse.views.Input.repeated_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated self n).entry q = ok (r, rest)) :
    parse.views.Input.repeated self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated.eq_body] at h
  unfold parse.views.Input.repeated
  obtain ⟨b, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapContainsKey_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hg
  rw [hg', bind_ok]
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨u, hu⟩ := body_prefix _ _ hg
    have hq2 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
    obtain ⟨o, mid2, hg2, h⟩ := body_bind_ok h
    have hg2' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq2 hg2
    unfold storage.Map.contains_key
    rw [hg2', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::is_current_view_copy` gives the source equation. -/
theorem parse.views.Input.is_current_view_copy_src {self : parse.Input} {copy : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.is_current_view_copy self copy).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.is_current_view_copy self copy).entry q = ok (r, rest)) :
    parse.views.Input.is_current_view_copy self copy = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.is_current_view_copy.eq_body] at h
  unfold parse.views.Input.is_current_view_copy
  obtain ⟨b, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq hg
  rw [hg', bind_ok]
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨u, hu⟩ := body_prefix _ _ hg
    have hq2 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
    obtain ⟨o, mid2, hg2, h⟩ := body_bind_ok h
    have hg2' := Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq2 hg2
    rw [hg2', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::declared` gives the source equation. -/
theorem parse.views.Input.declared_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hfmD : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmC : FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.declared self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.declared self n).entry q = ok (r, rest)) :
    parse.views.Input.declared self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.declared.eq_body] at h
  unfold parse.views.Input.declared
  obtain ⟨c, mid1, hvc, h⟩ := body_bind_ok h
  have hvc' : parse.views.Input.visible_constant self n = ok c :=
    parse.views.Input.visible_constant_src hq hvc
  rw [hvc', bind_ok]
  obtain ⟨u, hu⟩ := body_prefix _ _ hvc
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu ▸ hq)
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  rw [hm, bind_ok]
  obtain ⟨b, mid2, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
    (hfmD m hm) hq1 hg
  rw [hg', bind_ok]
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hg
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
    exact parse.views.ModuleViews.visible_src (fun _ _ => hfmC) hq2 h
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb, ↓reduceIte, Bool.false_eq_true]
    exact (body_lift_ok h).1

/-- A returning pure run of `Input::spelling` gives the source equation. -/
theorem parse.views.Input.spelling_src {self : parse.Input} {text : Str} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option U32}
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmD : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hfmC : ∀ current, self.views.current = some current → FlatBaseOK GetKind.VecU64.kind.record self.views.closures)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.spelling self text).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.spelling self text).entry q = ok (r, rest)) :
    parse.views.Input.spelling self text = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.spelling.eq_body] at h
  unfold parse.views.Input.spelling
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  rw [hm, bind_ok]
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 (hfmN m hm) hq hg
  rw [hg', bind_ok]
  obtain ⟨u, hu⟩ := body_prefix _ _ hg
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  cases o with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨i, mid2, hvc, h⟩ := body_bind_ok h
    have hvc' : parse.views.Input.visible_constant self val = ok i :=
      parse.views.Input.visible_constant_src hq1 hvc
    rw [hvc', bind_ok]
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hvc
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
    by_cases hiv : i = val
    · replace h := (body_dite_pos hiv).symm.trans h
      simp only [hiv, ↓reduceIte]
      obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
      rw [hm1, bind_ok]
      obtain ⟨b, mid3, hg2, h⟩ := body_bind_ok h
      have hg2' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
        (hfmD m1 hm1) hq2 hg2
      rw [hg2', bind_ok]
      obtain ⟨u3, hu3⟩ := body_prefix _ _ hg2
      have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hu3 ▸ hq2)
      by_cases hb : b = true
      · replace h := (body_dite_pos hb).symm.trans h
        simp only [hb, ↓reduceIte]
        obtain ⟨v, mid4, hvis, h⟩ := body_bind_ok h
        have hvis' : parse.views.ModuleViews.visible self.views val = ok v :=
          parse.views.ModuleViews.visible_src hfmC hq3 hvis
        rw [hvis', bind_ok]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb).symm.trans h
        simp only [hb, ↓reduceIte, Bool.false_eq_true]
        exact (body_lift_ok h).1
    · replace h := (body_dite_neg hiv).symm.trans h
      simp only [hiv, ↓reduceIte]
      exact (body_lift_ok h).1

/-- The display fallback looks up the captured name in the minted-name map. -/
theorem parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once_src
    {c : parse.views.Input.display.closure} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once
        c ()).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once
        c ()).entry q = ok (r, rest)) :
    parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once c () = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once.eq_body]
    at h
  change storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord c.1 c.2 = ok r
  exact Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq h

/-- A returning run of `quotient.prerequisite_of` gives the source equation: it reads the environment's
name map, and on a hit, a root input resolves the name through `visible_constant`. -/
theorem quotient.prerequisite_of_src {input : parse.Input} {text : Str}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hnm : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.quotient.prerequisite_of input text).eval
      (Leap.Host.Twin.Body.Kernel.quotient.prerequisite_of input text).entry q = ok (r, rest)) :
    quotient.prerequisite_of input text = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.quotient.prerequisite_of.eq_body] at h
  unfold quotient.prerequisite_of
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  rw [hm, bind_ok]
  have hm' : m = alloc.sync.Arc.deref input.env.name_map := (Result.ok_injective hm).symm
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
    (fun fm hfm => hnm fm (by rw [hm'] at hfm; exact hfm)) hq hg
  rw [hg', bind_ok]
  obtain ⟨u, hu⟩ := body_prefix _ _ hg
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  cases o with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
    rw [hb, bind_ok]
    by_cases hbool : b = true
    · replace h := (body_dite_pos hbool).symm.trans h
      simp only [hbool, ↓reduceIte]
      obtain ⟨v, mid2, hvis, h⟩ := body_bind_ok h
      have hvis' : parse.views.Input.visible_constant input val = ok v :=
        parse.views.Input.visible_constant_src hq1 hvis
      rw [hvis', bind_ok]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hbool).symm.trans h
      simp only [hbool, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok h).1

/-- A returning run of `DependencyWalk.declaration_resolving` gives the source equation. Only the
`env.Kind.Quot` arm reads the name map; every other arm and the three dependency loops are pure. -/
theorem inductive.dependencies.DependencyWalk.declaration_resolving_src
    {self : inductive.dependencies.DependencyWalk} {input : parse.Input} {d : env.Decl}
    {seen_names needed : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {missing : Usize} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : inductive.dependencies.DependencyWalk ×
      (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) ×
      (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) × Usize}
    (hnm : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
        (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.dependencies.DependencyWalk.declaration_resolving
        self input d seen_names needed missing).eval
      (Leap.Host.Twin.Body.Kernel.inductive.dependencies.DependencyWalk.declaration_resolving
        self input d seen_names needed missing).entry q = ok (r, rest)) :
    inductive.dependencies.DependencyWalk.declaration_resolving
      self input d seen_names needed missing = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.dependencies.DependencyWalk.declaration_resolving.eq_body] at h
  unfold inductive.dependencies.DependencyWalk.declaration_resolving
  obtain ⟨v, hv, h⟩ := body_bind_lift_ok h
  rw [hv, bind_ok]
  dsimp only at h ⊢
  cases hk : d.kind with
  | Definition value _ =>
    rw [hk] at h
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Inductive _ _ _ _ _ _ _ _ _ =>
    rw [hk] at h
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Constructor _ _ _ =>
    rw [hk] at h
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Recursor _ _ _ _ _ _ _ =>
    rw [hk] at h
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Quot kind =>
    rw [hk] at h
    dsimp only at h ⊢
    obtain ⟨o, mid1, ho, h⟩ := body_bind_ok h
    have ho' : quotient.prerequisite_of input (toStr "Eq") = ok o :=
      quotient.prerequisite_of_src hnm hq ho
    obtain ⟨pre, hpre⟩ := body_prefix _ _ ho
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
      rw [hpre] at hq; exact allReplies_suffix hq
    rw [ho', bind_ok]
    cases o with
    | none =>
      dsimp only at h ⊢
      obtain ⟨t, ht, h⟩ := body_bind_lift_ok h
      rw [ht, bind_ok]
      obtain ⟨v1, sn1, n1, m1⟩ := t
      simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
      by_cases hm : (m1 != 0#usize) = true
      · replace h := (body_dite_pos hm).symm.trans h
        rw [ite_eq_left hm]
        obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
        rw [hs, bind_ok]
        obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
        rw [hb, bind_ok]
        obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
        rw [hb1, bind_ok]
        by_cases hb1' : b1 = true
        · replace h := (body_dite_pos hb1').symm.trans h
          rw [ite_eq_left hb1']
          obtain ⟨o1, _, ho1, h⟩ := body_bind_ok h
          have ho1' : quotient.prerequisite_of input (toStr "Quot.mk") = ok o1 :=
            quotient.prerequisite_of_src hnm hq1 ho1
          rw [ho1', bind_ok]
          cases o1 with
          | none =>
            dsimp only at h ⊢
            exact (body_lift_ok h).1
          | some nm2 =>
            exact (body_lift_ok h).1
        · replace h := (body_dite_neg hb1').symm.trans h
          rw [ite_eq_right hb1']
          dsimp only at h ⊢
          exact (body_lift_ok h).1
      · replace h := (body_dite_neg hm).symm.trans h
        rw [ite_eq_right hm]
        dsimp only at h ⊢
        exact (body_lift_ok h).1
    | some nm =>
      dsimp only at h ⊢
      obtain ⟨t, ht, h⟩ := body_bind_lift_ok h
      rw [ht, bind_ok]
      obtain ⟨v1, sn1, n1, m1⟩ := t
      simp only [Aeneas.Std.uncurry_apply_pair] at h ⊢
      by_cases hm : (m1 != 0#usize) = true
      · replace h := (body_dite_pos hm).symm.trans h
        rw [ite_eq_left hm]
        obtain ⟨s, hs, h⟩ := body_bind_lift_ok h
        rw [hs, bind_ok]
        obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
        rw [hb, bind_ok]
        obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
        rw [hb1, bind_ok]
        by_cases hb1' : b1 = true
        · replace h := (body_dite_pos hb1').symm.trans h
          rw [ite_eq_left hb1']
          obtain ⟨o1, _, ho1, h⟩ := body_bind_ok h
          have ho1' : quotient.prerequisite_of input (toStr "Quot.mk") = ok o1 :=
            quotient.prerequisite_of_src hnm hq1 ho1
          rw [ho1', bind_ok]
          cases o1 with
          | none =>
            dsimp only at h ⊢
            exact (body_lift_ok h).1
          | some nm2 =>
            exact (body_lift_ok h).1
        · replace h := (body_dite_neg hb1').symm.trans h
          rw [ite_eq_right hb1']
          dsimp only at h ⊢
          exact (body_lift_ok h).1
      · replace h := (body_dite_neg hm).symm.trans h
        rw [ite_eq_right hm]
        dsimp only at h ⊢
        exact (body_lift_ok h).1
  | Axiom =>
    rw [hk] at h
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | Opaque =>
    rw [hk] at h
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- The `current_module_is` closure looks the captured module up in the captured view's module map. -/
theorem parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : parse.views.Input.current_module_is.closure} {tupled_args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        c tupled_args).entry q = ok (r, rest)) :
    parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body]
    at h
  unfold parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
  change Std.bind
    (storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord
      c.1.views.modules c.2) _ = ok r
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h).1

/-- `Input::current_module_is` tests whether the current ordinal equals the lookup of the supplied module in
`views.modules`. -/
theorem parse.views.Input.current_module_is_src {self : parse.Input} {module : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.current_module_is self module).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.current_module_is self module).entry q = ok (r, rest)) :
    parse.views.Input.current_module_is self module = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.current_module_is.eq_body] at h
  unfold parse.views.Input.current_module_is core.option.Option.is_some_and
  generalize hc : self.views.current = cur at h ⊢
  cases cur with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    exact parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      hq h

/-- The `in_root_view` closure delegates to `current_module_is`. -/
theorem parse.Input.in_root_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : parse.Input.in_root_view.closure} {tupled_args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.in_root_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.in_root_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        c tupled_args).entry q = ok (r, rest)) :
    parse.Input.in_root_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.in_root_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body]
    at h
  exact parse.views.Input.current_module_is_src hq h

/-- `Input::in_root_view` tests the root view's module index. -/
theorem parse.Input.in_root_view_src {self : parse.Input} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.in_root_view self).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.in_root_view self).entry q = ok (r, rest)) :
    parse.Input.in_root_view self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.in_root_view.eq_body] at h
  unfold parse.Input.in_root_view core.option.Option.is_some_and
  generalize hr : self.root_view = rv at h ⊢
  cases rv with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    exact parse.Input.in_root_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
      hq h

/-- A returning pure run of `Input::name_native_module` gives the source equation. -/
theorem parse.views.Input.name_native_module_src {self : parse.Input} {module : U32} {name_ : Str}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input}
    (hni : ∀ fm, self.views.native_indices.flat = some fm →
      FlatBaseOK Kernel.PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module self module name_).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module self module name_).entry q =
        ok (r, rest)) :
    parse.views.Input.name_native_module self module name_ = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module.eq_body] at h
  unfold parse.views.Input.name_native_module
  obtain ⟨r0, hr0, h⟩ := body_bind_lift_ok h
  rw [hr0, bind_ok]
  cases r0 with
  | Err e => exact (body_lift_ok h).1
  | Ok u =>
    dsimp only at h ⊢
    by_cases htx : core.option.Option.is_some self.transaction = true
    · replace h := (body_dite_pos htx).symm.trans h
      simp only [htx, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg htx).symm.trans h
      simp only [htx, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
      rw [hb1, bind_ok]
      by_cases hb1' : b1 = true
      · replace h := (body_dite_pos hb1').symm.trans h
        simp only [hb1', ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb1').symm.trans h
        simp only [hb1', ↓reduceIte, Bool.false_eq_true]
        obtain ⟨b2, mid2, hg2, h⟩ := body_bind_ok h
        have hg2' := Leap.Host.Accessors.mapContainsKey_U32_EqU32_Blanket_PairU32U32 hq hg2
        obtain ⟨u2, hu2⟩ := body_prefix _ _ hg2
        have hq1 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq)
        rw [hg2', bind_ok]
        by_cases hb2 : b2 = true
        · replace h := (body_dite_pos hb2).symm.trans h
          simp only [hb2, ↓reduceIte]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hb2).symm.trans h
          simp only [hb2, ↓reduceIte, Bool.false_eq_true]
          obtain ⟨b3, mid3, hg3, h⟩ := body_bind_ok h
          have hg3' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr
            hq1 hg3
          obtain ⟨u3, hu3⟩ := body_prefix _ _ hg3
          have hq2 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hu3 ▸ hq1)
          rw [hg3', bind_ok]
          by_cases hb3 : b3 = true
          · replace h := (body_dite_pos hb3).symm.trans h
            simp only [hb3, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg hb3).symm.trans h
            simp only [hb3, ↓reduceIte, Bool.false_eq_true]
            obtain ⟨b4, mid4, hg4, h⟩ := body_bind_ok h
            have hg4' :=
              Leap.Host.Accessors.mapContainsKey_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
                hni hq2 hg4
            obtain ⟨u4, hu4⟩ := body_prefix _ _ hg4
            have hq3 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hu4 ▸ hq2)
            rw [hg4', bind_ok]
            by_cases hb4 : b4 = true
            · replace h := (body_dite_pos hb4).symm.trans h
              simp only [hb4, ↓reduceIte]
              exact (body_lift_ok h).1
            · replace h := (body_dite_neg hb4).symm.trans h
              simp only [hb4, ↓reduceIte, Bool.false_eq_true]
              obtain ⟨name1, hname1, h⟩ := body_bind_lift_ok h
              rw [hname1, bind_ok]
              obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
              rw [ha, bind_ok]
              obtain ⟨m, mid5, hins1, h⟩ := body_bind_ok h
              have hins1' := Leap.Host.Accessors.mapInsert_U32_Arc_Str_EqU32_CloneU32_PairU32ArcStr
                hq3 hins1
              obtain ⟨u5, hu5⟩ := body_prefix _ _ hins1
              have hq4 : AllReplies (LegalReply pureClosures own) mid5 := allReplies_suffix (hu5 ▸ hq3)
              rw [hins1', bind_ok]
              obtain ⟨m1, mid6, hins2, h⟩ := body_bind_ok h
              have hins2' :=
                Leap.Host.Accessors.mapInsert_Arc_Str_U32_Global_ArcStr_CloneArc_PairArcStrU32
                  hni hq4 hins2
              rw [hins2', bind_ok]
              exact (body_lift_ok h).1

/-- The `bootstrap_layout_writable` first closure tests native-module registration by module index. -/
theorem parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut_src
    {c : parse.views.bootstrap.Input.bootstrap_layout_writable.closure}
    {tupled_args : U32 × Array U8 32#usize} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : Bool × parse.views.bootstrap.Input.bootstrap_layout_writable.closure}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
        c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
        c tupled_args).entry q = ok (r, rest)) :
    parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
      c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut.eq_body]
    at h
  unfold parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
  change Std.bind
    (storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
      core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32)
      PairU32ArcStr.Insts.Leap_kernelStoragePageRecord c.views.native_modules
      tupled_args.1) _ = ok r
  obtain ⟨b, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Str_EqU32_Blanket_PairU32ArcStr hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h).1

/-- `Iterator::all` over the bootstrap layout predicate closure. -/
theorem StdModel.all.i827400028_src
    {self : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {p : parse.views.bootstrap.Input.bootstrap_layout_writable.closure}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × core.slice.iter.Iter (U32 × Array U8 32#usize)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_4 self p).eval
      (Leap.Host.Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_4 self p).entry q =
        ok (r, rest)) :
    StdModel.all (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize))
      parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool
      self p = ok r := by
  rw [Leap.Host.Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_4.eq_body] at h
  refine Body.mutual_spec (σ := pureSignature) (I := Unit)
    (In := fun _ => core.slice.iter.Iter (U32 × Array U8 32#usize) ×
      parse.views.bootstrap.Input.bootstrap_layout_writable.closure)
    (Out := fun _ => Bool × core.slice.iter.Iter (U32 × Array U8 32#usize))
    (spec := fun (_ : Unit)
      (x : core.slice.iter.Iter (U32 × Array U8 32#usize) ×
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure)
      (q' : Cursor pureSignature)
      (r' : Bool × core.slice.iter.Iter (U32 × Array U8 32#usize)) _ =>
      AllReplies (LegalReply pureClosures own) q' →
      StdModel.all (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize))
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool
        x.1 x.2 = ok r')
    _ ?_ () (self, p) q r rest h hq
  intro _ ⟨it', p'⟩ callCore hcall q' r' mid' hrun hq'
  dsimp only at hrun ⊢
  obtain ⟨⟨item, self_it⟩, ha, hrun⟩ := bind_lift_ok hrun
  rw [StdModel.all.eq_def]
  have ha' : (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize)).next it' =
      ok (item, self_it) := ha
  rw [ha', bind_ok]
  dsimp only at hrun ⊢
  cases item with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some val =>
    obtain ⟨a1, mid1, hcm, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hcm
    have hq1 := allReplies_suffix (hu1 ▸ hq')
    have hcm' :
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
          p' val = ok a1 :=
      parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut_src
        hq' hcm
    change (parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
        p' val >>= fun (keep, p1) => if keep = true then
          StdModel.all (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize))
            parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool
            self_it p1
          else ok (false, self_it)) = ok r'
    rw [hcm', Aeneas.Std.bind_tc_ok]
    dsimp only
    by_cases hb : a1.1 = true
    · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
      simp only [hb, ↓reduceIte]
      exact hcall () (self_it, a1.2) mid1 r' mid' (MBody.evalWith_call_ok hrun) hq1
    · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1

/-- The `bootstrap_layout_writable` second closure tests whether the module's ordinal in `views.modules`
equals the enumerated ordinal supplied in `tupled_args.1`. -/
theorem parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut_src
    {c : parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1}
    {tupled_args : Usize × (U32 × Array U8 32#usize)} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : Bool × parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
        c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
        c tupled_args).entry q = ok (r, rest)) :
    parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
      c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut.eq_body]
    at h
  unfold parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
  change Std.bind
    (storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
      core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      (core.borrow.Borrow.Blanket U32)
      PairU32U32.Insts.Leap_kernelStoragePageRecord c.views.modules
      tupled_args.2.1) _ = ok r
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq hg
  rw [hg', bind_ok]
  exact (body_lift_ok h).1

/-- `Iterator::all` over the enumerated bootstrap-layout check closure. -/
theorem StdModel.all.i2302669535_src
    {self : core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter (U32 × Array U8 32#usize))}
    {p : parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter (U32 × Array U8 32#usize))}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_4 self p).eval
      (Leap.Host.Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_4 self p).entry q =
        ok (r, rest)) :
    StdModel.all
      (core.iter.traits.iterator.IteratorEnumerate
        (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize)))
      parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool
      self p = ok r := by
  rw [Leap.Host.Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_4.eq_body] at h
  refine Body.mutual_spec (σ := pureSignature) (I := Unit)
    (In := fun _ => core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter (U32 × Array U8 32#usize)) ×
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1)
    (Out := fun _ => Bool × core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter (U32 × Array U8 32#usize)))
    (spec := fun (_ : Unit)
      (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (U32 × Array U8 32#usize)) ×
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1)
      (q' : Cursor pureSignature)
      (r' : Bool × core.iter.adapters.enumerate.Enumerate
        (core.slice.iter.Iter (U32 × Array U8 32#usize))) _ =>
      AllReplies (LegalReply pureClosures own) q' →
      StdModel.all
        (core.iter.traits.iterator.IteratorEnumerate
          (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize)))
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool
        x.1 x.2 = ok r')
    _ ?_ () (self, p) q r rest h hq
  intro _ ⟨it', p'⟩ callCore hcall q' r' mid' hrun hq'
  dsimp only at hrun ⊢
  obtain ⟨⟨item, self_it⟩, ha, hrun⟩ := bind_lift_ok hrun
  rw [StdModel.all.eq_def]
  have ha' :
      (core.iter.traits.iterator.IteratorEnumerate
        (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize))).next it' =
        ok (item, self_it) := ha
  rw [ha', bind_ok]
  dsimp only at hrun ⊢
  cases item with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some val =>
    obtain ⟨a1, mid1, hcm, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hcm
    have hq1 := allReplies_suffix (hu1 ▸ hq')
    have hcm' :
        parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
          p' val = ok a1 :=
      parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut_src
        hq' hcm
    change (parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
        p' val >>= fun (keep, p1) => if keep = true then
          StdModel.all
            (core.iter.traits.iterator.IteratorEnumerate
              (core.iter.traits.iterator.IteratorSliceIter (U32 × Array U8 32#usize)))
            parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool
            self_it p1
          else ok (false, self_it)) = ok r'
    rw [hcm', Aeneas.Std.bind_tc_ok]
    dsimp only
    by_cases hb : a1.1 = true
    · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
      simp only [hb, ↓reduceIte]
      exact hcall () (self_it, a1.2) mid1 r' mid' (MBody.evalWith_call_ok hrun) hq1
    · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `Input::bootstrap_layout_writable` gives the source equation. -/
theorem parse.views.bootstrap.Input.bootstrap_layout_writable_src {self : parse.Input}
    {sections : Slice (U32 × Array U8 32#usize)} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable self sections).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable self sections).entry q =
        ok (r, rest)) :
    parse.views.bootstrap.Input.bootstrap_layout_writable self sections = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.eq_body] at h
  unfold parse.views.bootstrap.Input.bootstrap_layout_writable
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    core.iter.traits.iterator.Iterator.all.default
  by_cases hbase : self.views.base = 0#usize
  · replace h := (body_dite_pos hbase).symm.trans h
    simp only [hbase, ↓reduceIte]
    by_cases hcur : core.option.Option.is_none self.views.current = true
    · replace h := (body_dite_pos hcur).symm.trans h
      simp only [hcur, ↓reduceIte]
      obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
      nth_rewrite 1 [hi]
      rw [bind_ok]
      obtain ⟨⟨b1, aTail⟩, mid1, hall1, h⟩ := body_bind_ok h
      have hall1' := StdModel.all.i827400028_src hq hall1
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hall1
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
      rw [hall1', bind_ok]
      dsimp only at h
      change (if b1 = true then _ else _) = _
      by_cases hb1 : b1 = true
      · replace h := (body_dite_pos hb1).symm.trans h
        simp only [hb1, ↓reduceIte]
        obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
        rw [hi1, bind_ok]
        by_cases hlen1 : i1 = sections.len
        · replace h := (body_dite_pos hlen1).symm.trans h
          simp only [hlen1, Slice.len, ↓reduceIte]
          obtain ⟨i3, hi3, h⟩ := body_bind_lift_ok h
          rw [hi3, bind_ok]
          by_cases hlen2 : i3 = sections.len
          · replace h := (body_dite_pos hlen2).symm.trans h
            simp only [hlen2, Slice.len, ↓reduceIte]
            obtain ⟨b2, hb2, h⟩ := body_bind_lift_ok h
            rw [hb2, bind_ok]
            by_cases hb2' : b2 = true
            · replace h := (body_dite_pos hb2').symm.trans h
              simp only [hb2', ↓reduceIte]
              exact (body_lift_ok h).1
            · replace h := (body_dite_neg hb2').symm.trans h
              simp only [hb2', ↓reduceIte, Bool.false_eq_true]
              obtain ⟨i5, hi5, h⟩ := body_bind_lift_ok h
              rw [hi5, bind_ok]
              obtain ⟨e, he, h⟩ := body_bind_lift_ok h
              rw [he, bind_ok]
              obtain ⟨a2, mid2, hall2, h⟩ := body_bind_ok h
              have hall2' := StdModel.all.i2302669535_src hq1 hall2
              rw [hall2', bind_ok]
              exact (body_lift_ok h).1
          · replace h := (body_dite_neg hlen2).symm.trans h
            simp only [hlen2, ↓reduceIte]
            exact (body_lift_ok h).1
        · replace h := (body_dite_neg hlen1).symm.trans h
          simp only [hlen1, Slice.len, ↓reduceIte]
          exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb1).symm.trans h
        simp only [hb1]
        exact (body_lift_ok h).1
    · replace h := (body_dite_neg hcur).symm.trans h
      simp only [hcur, ↓reduceIte, Bool.false_eq_true]
      exact (body_lift_ok h).1
  · replace h := (body_dite_neg hbase).symm.trans h
    simp only [hbase, ↓reduceIte]
    exact (body_lift_ok h).1

/-- A returning pure run of `ModuleViews::remove_last_module` on a cursor of legal replies gives the source
equation: popping the base vectors is site-free, and the two map removals go on `storage.Map.remove`. -/
theorem parse.views.ModuleViews.remove_last_module_src
    {self : parse.views.ModuleViews} {module : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : parse.views.ModuleViews}
    (hord : ∀ fm, self.ordinals_by_name.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.remove_last_module self module).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.remove_last_module self module).entry q =
        ok (r, rest)) :
    parse.views.ModuleViews.remove_last_module self module = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.remove_last_module.eq_body] at h
  unfold parse.views.ModuleViews.remove_last_module
  obtain ⟨⟨o, b⟩, hpop, h⟩ := body_bind_lift_ok h
  rw [hpop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  dsimp only at h ⊢
  obtain ⟨nm, hexp, h⟩ := body_bind_lift_ok h
  rw [hexp, bind_ok]
  obtain ⟨⟨bm, m⟩, mid1, hrem1, h⟩ := body_bind_ok h
  have hrem1' : storage.Map.remove U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord self.modules module = ok (bm, m) :=
    storage.Map.remove.i457470440_src hq hrem1
  rw [hrem1', bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  dsimp only at h ⊢
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hrem1
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
  obtain ⟨⟨bo, m1⟩, _, hrem2, h⟩ := body_bind_ok h
  have hrem2' : storage.Map.remove
      (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash (core.clone.CloneArc Str)
      PairArcStrU32.Insts.Leap_kernelStoragePageRecord self.ordinals_by_name nm = ok (bo, m1) :=
    storage.Map.remove.i3831448445_src hord hq1 hrem2
  rw [hrem2', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `bootstrap::Input::restore_bootstrap_copy` gives the source equation. -/
theorem parse.views.bootstrap.Input.restore_bootstrap_copy_src {self : parse.Input}
    {name_ display : U32} {seen_display : Bool} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : parse.Input}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy
        self name_ display seen_display).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy
        self name_ display seen_display).entry q = ok (r, rest)) :
    parse.views.bootstrap.Input.restore_bootstrap_copy self name_ display seen_display = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy.eq_body] at h
  unfold parse.views.bootstrap.Input.restore_bootstrap_copy
  by_cases hneq : (name_ != display) = true
  · replace h := (body_dite_pos hneq).symm.trans h
    simp only [hneq, ↓reduceIte]
    obtain ⟨o, mid1, hget, h⟩ := body_bind_ok h
    have hget' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hget
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hget
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    rw [hget', bind_ok]
    cases o with
    | none =>
      dsimp only at h ⊢
      obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
      rw [hb, bind_ok]
      by_cases hseen : seen_display = true
      · replace h := (body_dite_pos hseen).symm.trans h
        simp only [hseen, ↓reduceIte]
        obtain ⟨y, hy, h⟩ := body_bind_lift_ok h
        rw [hy, bind_ok]
        obtain ⟨ret1, hret1, h⟩ := body_bind_lift_ok h
        rw [hret1, bind_ok]
        obtain ⟨m, mid2, hins1, h⟩ := body_bind_ok h
        have hins1' :=
          Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32 hq1 hins1
        obtain ⟨u2, hu2⟩ := body_prefix _ _ hins1
        have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
        rw [hins1', bind_ok]
        obtain ⟨m1, mid3, hins2, h⟩ := body_bind_ok h
        have hins2' :=
          Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32 hq2 hins2
        rw [hins2', bind_ok]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hseen).symm.trans h
        simp only [hseen, ↓reduceIte, Bool.false_eq_true]
        obtain ⟨ret, hret, h⟩ := body_bind_lift_ok h
        rw [hret, bind_ok]
        obtain ⟨m, mid2, hins1, h⟩ := body_bind_ok h
        have hins1' :=
          Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32 hq1 hins1
        obtain ⟨u2, hu2⟩ := body_prefix _ _ hins1
        have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
        rw [hins1', bind_ok]
        obtain ⟨m1, mid3, hins2, h⟩ := body_bind_ok h
        have hins2' :=
          Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32 hq2 hins2
        rw [hins2', bind_ok]
        exact (body_lift_ok h).1
    | some val =>
      dsimp only at h ⊢
      obtain ⟨copies1, hclone, h⟩ := body_bind_lift_ok h
      rw [hclone, bind_ok]
      obtain ⟨ret, hret, h⟩ := body_bind_lift_ok h
      rw [hret, bind_ok]
      obtain ⟨m, mid2, hins1, h⟩ := body_bind_ok h
      have hins1' :=
        Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32 hq1 hins1
      obtain ⟨u2, hu2⟩ := body_prefix _ _ hins1
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
      rw [hins1', bind_ok]
      obtain ⟨m1, mid3, hins2, h⟩ := body_bind_ok h
      have hins2' :=
        Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32 hq2 hins2
      rw [hins2', bind_ok]
      exact (body_lift_ok h).1
  · replace h := (body_dite_neg hneq).symm.trans h
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, mid1, hget, h⟩ := body_bind_ok h
    have hget' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq hget
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hget
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    rw [hget', bind_ok]
    cases o with
    | none =>
      dsimp only at h ⊢
      exact (body_lift_ok h).1
    | some val =>
      dsimp only at h ⊢
      obtain ⟨copies1, hclone, h⟩ := body_bind_lift_ok h
      rw [hclone, bind_ok]
      obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
      rw [hb, bind_ok]
      by_cases hbtrue : b = true
      · replace h := (body_dite_pos hbtrue).symm.trans h
        simp only [hbtrue, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hbtrue).symm.trans h
        simp only [hbtrue, ↓reduceIte, Bool.false_eq_true]
        obtain ⟨copies2, hpush, h⟩ := body_bind_lift_ok h
        rw [hpush, bind_ok]
        obtain ⟨m, mid2, hins, h⟩ := body_bind_ok h
        have hins' := Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32 hq1 hins
        rw [hins', bind_ok]
        exact (body_lift_ok h).1

/-- A returning pure run of `ModuleViews::register` gives the source equation. -/
theorem parse.views.ModuleViews.register_src {self : parse.views.ModuleViews}
    {n display : U32} {env1 : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × parse.views.ModuleViews}
    (hid : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord self.identities)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref env1.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.register self n display env1).eval
      (Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.register self n display env1).entry q =
        ok (r, rest)) :
    parse.views.ModuleViews.register self n display env1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.views.ModuleViews.register.eq_body] at h
  unfold parse.views.ModuleViews.register
  generalize hcur : self.current = cur at h ⊢
  cases cur with
  | none =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
    rw [hi, bind_ok]
    obtain ⟨o, mid1, hidx, h⟩ := body_bind_ok h
    have hidx' : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
        core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord self.identities i = ok o :=
      storage.Base.Insts.CoreOpsIndexIndexUsizeT.index_src .OptionArcStr hid hq hidx
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hidx
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
    rw [hidx', bind_ok]
    obtain ⟨mu, hmu, h⟩ := body_bind_lift_ok h
    rw [hmu, bind_ok]
    obtain ⟨⟨i1, row⟩, ha, h⟩ := body_bind_lift_ok h
    rw [ha, bind_ok]
    change Std.bind (self.owners.insert n (val, row)) _ = ok r
    dsimp only at h
    obtain ⟨om, hom, h⟩ := body_bind_lift_ok h
    rw [hom, bind_ok]
    by_cases hdn : display = n
    · replace h := (body_dite_pos hdn).symm.trans h
      rw [ite_eq_left hdn]
      obtain ⟨o1, mid2, hget, h⟩ := body_bind_ok h
      have hget' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq1 hget
      obtain ⟨u2, hu2⟩ := body_prefix _ _ hget
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
      rw [hget', bind_ok]
      cases o1 with
      | none =>
        dsimp only at h ⊢
        exact (body_lift_ok h).1
      | some val_1 =>
        dsimp only at h ⊢
        obtain ⟨copies1, hclone, h⟩ := body_bind_lift_ok h
        rw [hclone, bind_ok]
        obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
        rw [hb1, bind_ok]
        by_cases hb1t : b1 = true
        · replace h := (body_dite_pos hb1t).symm.trans h
          rw [ite_eq_left hb1t]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hb1t).symm.trans h
          rw [ite_eq_right hb1t]
          obtain ⟨copies2, hpush, h⟩ := body_bind_lift_ok h
          rw [hpush, bind_ok]
          obtain ⟨m, mid3, hins, h⟩ := body_bind_ok h
          have hins' := Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32
            hq2 hins
          rw [hins', bind_ok]
          exact (body_lift_ok h).1
    · replace h := (body_dite_neg hdn).symm.trans h
      rw [ite_eq_right hdn]
      obtain ⟨o1, mid2, hget, h⟩ := body_bind_ok h
      have hget' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq1 hget
      obtain ⟨u2, hu2⟩ := body_prefix _ _ hget
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
      rw [hget', bind_ok]
      obtain ⟨⟨b1, copies⟩, mid3, hbranch, h⟩ := body_bind_ok h
      obtain ⟨u3, hu3⟩ := body_prefix _ _ hbranch
      have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hu3 ▸ hq2)
      refine (Leap.Host.Accessors.bind_ok_of (a := (b1, copies)) ?_).trans ?_
      · cases o1 with
        | none =>
          dsimp only at hbranch ⊢
          obtain ⟨b2, hb2, hbranch⟩ := body_bind_lift_ok hbranch
          rw [hb2, bind_ok]
          obtain ⟨m, hm, hbranch⟩ := body_bind_lift_ok hbranch
          rw [hm, bind_ok]
          have hmEq : m = alloc.sync.Arc.deref env1.decls := by
            unfold env.Environment.impl.decls at hm
            exact (Result.ok_injective hm).symm
          have hdeclsm : ∀ fm, m.flat = some fm →
              FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
                (alloc.sync.Arc.deref fm).entries := by
            intro fm hf
            exact hdecls fm (by rw [hmEq] at hf; exact hf)
          obtain ⟨b3, _, hck, hbranch⟩ := body_bind_ok hbranch
          have hck' := Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
            hdeclsm hq2 hck
          rw [hck', bind_ok]
          exact (body_lift_ok hbranch).1
        | some copies1 =>
          dsimp only at hbranch ⊢
          exact (body_lift_ok hbranch).1
      · change Std.bind (alloc.vec.Vec.push copies n) _ = ok r
        obtain ⟨copies1, hpush, h⟩ := body_bind_lift_ok h
        rw [hpush, bind_ok]
        obtain ⟨m, mid4, hins1, h⟩ := body_bind_ok h
        have hins1' := Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32
          hq3 hins1
        obtain ⟨u4, hu4⟩ := body_prefix _ _ hins1
        have hq4 : AllReplies (LegalReply pureClosures own) mid4 := allReplies_suffix (hu4 ▸ hq3)
        rw [hins1', bind_ok]
        obtain ⟨m1, mid5, hins2, h⟩ := body_bind_ok h
        have hins2' := Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32
          hq4 hins2
        obtain ⟨u5, hu5⟩ := body_prefix _ _ hins2
        have hq5 : AllReplies (LegalReply pureClosures own) mid5 := allReplies_suffix (hu5 ▸ hq4)
        rw [hins2', bind_ok]
        obtain ⟨o2, mid6, hget2, h⟩ := body_bind_ok h
        have hget2' := Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq5 hget2
        obtain ⟨u6, hu6⟩ := body_prefix _ _ hget2
        have hq6 : AllReplies (LegalReply pureClosures own) mid6 := allReplies_suffix (hu6 ▸ hq5)
        rw [hget2', bind_ok]
        obtain ⟨b2, hb2, h⟩ := body_bind_lift_ok h
        rw [hb2, bind_ok]
        by_cases hb2t : b2 = true
        · replace h := (body_dite_pos hb2t).symm.trans h
          rw [ite_eq_left hb2t]
          obtain ⟨m2, mid7, hins3, h⟩ := body_bind_ok h
          have hins3' := Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32
            hq6 hins3
          rw [hins3', bind_ok]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hb2t).symm.trans h
          rw [ite_eq_right hb2t]
          exact (body_lift_ok h).1

end Leap.Host.Transfer

end

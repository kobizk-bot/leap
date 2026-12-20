module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.ProjectionReplay

/-! Transfer lemmas for the `nbe.View` sources: a twin run on a cursor of legal replies is the source equation. -/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors

@[expose] public section

namespace Leap.Host.Transfer

/-- `nbe.View.name` reads the environment's name arena at the view's index. -/
theorem nbe.View.name_src {self : nbe.View} {n : U32} (hw : ArenaWF self.env.names)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Str}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.name self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.name self n).entry q = ok (r, rest)) :
    nbe.View.name self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.name.eq_body] at h
  unfold nbe.View.name
  obtain ⟨na, hna, h⟩ := body_bind_lift_ok h
  rw [hna, bind_ok]
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  cases Result.ok_injective hna
  obtain ⟨a1, mid, hc, h⟩ := body_bind_ok h
  have hc' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names i = ok a1 :=
    arena_index_transfer .ArcStr hw.base hq hc
  obtain ⟨pre, hpre⟩ := body_prefix _ _ hc
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre ▸ hq)
  rw [hc', bind_ok]
  exact (body_lift_ok h).1

/-- `nbe.View.identity_levels_loop` zips a view's parameter list against the levels it names. -/
theorem nbe.View.identity_levels_loop_src {s : nbe.Store} (hw : ArenaWF s.u.levels)
    {own : Option InputId}
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter U32)}
    {q rest : Cursor pureSignature} {w : Unit ⊕ Unit}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.identity_levels_loop iter s).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.identity_levels_loop iter s).entry q = ok (w, rest)) :
    nbe.View.identity_levels_loop iter s = ok w := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.identity_levels_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter U32) × nbe.Store)
      (q : Cursor pureSignature) (w : Unit ⊕ Unit) _ => p.2 = s →
      AllReplies (LegalReply pureClosures own) q →
      nbe.View.identity_levels_loop p.1 p.2 = ok w) _ ?_ () (iter, s) q w rest h rfl hq
  intro _ ⟨it, s'⟩ callCore hcall q' w' mid' hrun hs hq'
  dsimp only at hs hrun ⊢
  subst hs
  rw [nbe.View.identity_levels_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some pr =>
    obtain ⟨p1, l⟩ := pr
    dsimp only at hrun
    obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
    obtain ⟨u, mid1, hu, hrun⟩ := bind_body_ok hrun
    have hu' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        level_ast.Univ.Insts.Leap_kernelStoragePageRecord s'.u.levels i = ok u :=
      arena_index_transfer .Univ hw.base hq' hu
    obtain ⟨pre, hpre⟩ := body_prefix _ _ hu
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre ▸ hq')
    obtain ⟨bv, hb, hrun⟩ := bind_lift_ok hrun
    by_cases hbt : bv = true
    · replace hrun := (evalWith_dite_pos hbt).symm.trans hrun
      have hrec := hcall () (it1, s') _ _ _ (MBody.evalWith_call_ok hrun) rfl hq1
      simp [hi, hu', hb, hbt]
      exact hrec
    · replace hrun := (evalWith_dite_neg hbt).symm.trans hrun
      simp [hi, hu', hb, hbt]
      exact Result.ok_injective (MBody.evalWith_lift_ok hrun).1

/-- `nbe.View.identity_levels` checks a view's parameters against its levels. -/
theorem nbe.View.identity_levels_src {vw : nbe.View} (hw : ArenaWF vw.s.u.levels)
    {own : Option InputId} {params : Slice U32} {levels : nbe.List}
    {q rest : Cursor pureSignature} {b : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.identity_levels vw params levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.identity_levels vw params levels).entry q = ok (b, rest)) :
    nbe.View.identity_levels vw params levels = ok b := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.identity_levels.eq_body] at h
  unfold nbe.View.identity_levels
  obtain ⟨ls, hls, h⟩ := body_bind_lift_ok h
  rw [hls, bind_ok]
  dsimp only
  by_cases hc : (params.len != ls.len) = true
  · replace h := (body_dite_pos hc).symm.trans h
    simp only [hc, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hc).symm.trans h
    simp only [hc, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
    obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
    obtain ⟨r, mid, hl, h⟩ := body_bind_ok h
    have hl' := nbe.View.identity_levels_loop_src hw hq hl
    simp only [hi2, hit, hl', bind_ok]
    cases r <;> exact (body_lift_ok h).1

/-- A returning pure run of `View::decl` gives the source equation: the twin body is the
`Environment::get_opt` call itself. -/
theorem nbe.View.decl_src {self : nbe.View} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option env.Decl}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.decl self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.decl self n).entry q = ok (r, rest)) :
    nbe.View.decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.decl.eq_body] at h
  unfold nbe.View.decl
  exact Leap.Host.Transfer.env.Environment.get_opt_src hfm hq h

/-- A returning pure run of `View::class` gives the source equation: the `decl_meta` emptiness test, then
the declarations lookup and one `Option.map` lift. -/
theorem nbe.View.class_src {self : nbe.View} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.Class}
    (hfm : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.class self n).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.class self n).entry q = ok (r, rest)) :
    nbe.View.class self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.class.eq_body] at h
  unfold nbe.View.class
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

/-- A returning pure run of `View::delta_rank` gives the source equation. -/
theorem nbe.View.delta_rank_src {self : nbe.View} {ctx : synthetic.Context} {v : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U8 × U32}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.delta_rank self ctx v).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.delta_rank self ctx v).entry q = ok (r, rest)) :
    nbe.View.delta_rank self ctx v = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.delta_rank.eq_body] at h
  unfold nbe.View.delta_rank
  obtain ⟨v1, hv1, h⟩ := body_bind_lift_ok h
  rw [hv1, bind_ok]
  cases v1 with
  | Neutral hd sp =>
    cases hd with
    | Const n ls cls =>
      cases cls with
      | Definition =>
        obtain ⟨hidden, hh, h⟩ := body_bind_lift_ok h
        simp only [hh, bind_ok]
        by_cases hide : hidden = true
        · replace h := (body_dite_pos hide).symm.trans h
          simp only [hide, ↓reduceIte]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hide).symm.trans h
          simp only [hide, ↓reduceIte, Bool.false_eq_true]
          obtain ⟨ie, hie, h⟩ := body_bind_lift_ok h
          simp only [hie, bind_ok]
          by_cases he : ie = true
          · replace h := (body_dite_pos he).symm.trans h
            simp only [he, ↓reduceIte]
            obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
            rw [hm, bind_ok]
            obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
            have hmEq : m = alloc.sync.Arc.deref self.env.decls := (Result.ok_injective hm).symm
            have hg' := Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
              (hmEq ▸ hfm) hq hg
            rw [hg', bind_ok]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg he).symm.trans h
            simp only [he, ↓reduceIte, Bool.false_eq_true]
            exact (body_lift_ok h).1
      | _ => exact (body_lift_ok h).1
    | _ => exact (body_lift_ok h).1
  | _ => exact (body_lift_ok h).1

/-- A returning pure run of `View::quot_family` gives the source equation. -/
theorem nbe.View.quot_family_src {self : nbe.View} {n : U32} {binders : Usize} {domain : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord self.t.scope.packed.base)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.quot_family self n binders domain).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.quot_family self n binders domain).entry q = ok (r, rest)) :
    nbe.View.quot_family self n binders domain = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.quot_family.eq_body] at h
  unfold nbe.View.quot_family
  obtain ⟨o, mid1, hdecl, h⟩ := body_bind_ok h
  have hdecl' := nbe.View.decl_src hfm hq hdecl
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hdecl
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu1 ▸ hq)
  rw [hdecl', bind_ok]
  cases o with
  | none => exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    obtain ⟨s, mid2, hloop0, h⟩ := body_bind_ok h
    have hloop0' := nbe.View.quot_family_loop0_src hpacked hq1 hloop0
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hloop0
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu2 ▸ hq1)
    rw [hloop0', bind_ok]
    cases s with
    | inr _ => exact (body_lift_ok h).1
    | inl e =>
      dsimp only at h ⊢
      obtain ⟨s1, midS1, s1Run, h⟩ := body_bind_ok h
      have hdom' : (if domain then do
          let p ← nbe.View.impl.packed self e
          let pk ← scope_backend.PackedNode.impl.kind p
          let b ← core.cmp.PartialEq.ne.trait_default
            scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind pk
              scope_backend.PackedKind.Pi
          if b then Result.ok (Sum.inr none)
          else do
            let (e1, _) ← scope_backend.PackedNode.binary p
            Result.ok (Sum.inl e1)
        else Result.ok (Sum.inl e)) = Result.ok s1 := by
        cases domain with
        | false =>
          replace s1Run :=
            (body_dite_neg (by decide : ¬ (false = true))).symm.trans s1Run
          exact (body_lift_ok s1Run).1
        | true =>
          replace s1Run := (body_dite_pos rfl).symm.trans s1Run
          obtain ⟨p, midp, hp, s1Run⟩ := body_bind_ok s1Run
          have hp' := nbe.View.impl.packed_flat_src hpacked hq2 hp
          simp only [↓reduceIte, hp', bind_ok]
          exact (body_lift_ok s1Run).1
      obtain ⟨u3, hu3⟩ := body_prefix _ _ s1Run
      have hqS1 : AllReplies (LegalReply pureClosures own) midS1 :=
        allReplies_suffix (hu3 ▸ hq2)
      rw [hdom', bind_ok]
      cases s1 with
      | inr val => exact (body_lift_ok h).1
      | inl e1 =>
        dsimp only at h ⊢
        obtain ⟨p, mid4, hloop1, h⟩ := body_bind_ok h
        have hloop1' := nbe.View.quot_family_loop1_src hpacked hqS1 hloop1
        rw [hloop1', bind_ok]
        exact (body_lift_ok h).1

end Leap.Host.Transfer

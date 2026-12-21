import Layered.Nbe.Physical.Contracts
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0
import Layered.Nbe.Physical.CoreBodiesB

/-!
# Batch B Group 2: Value, Head, and Constant Typing Step Theorems (`ValueType`)

Proves the `Proof.Core` step theorems for the 4 typing components:
- `const_type_step`
- `head_type_step`
- `value_type_closure_step`
- `value_type_step`
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

private theorem lvlsReads_functional {R : Rd} {l : nbe.List} {us₁ us₂ : List Lvl}
    (h₁ : R.LvlsReads l us₁) (h₂ : R.LvlsReads l us₂) : us₁ = us₂ := by
  obtain ⟨sl₁, hsl₁, hf₁⟩ := h₁
  obtain ⟨sl₂, hsl₂, hf₂⟩ := h₂
  rw [hsl₁] at hsl₂; cases hsl₂
  generalize hslv : sl₁.val = ls at hf₁ hf₂
  clear hslv
  induction hf₁ generalizing us₂ with
  | nil => cases hf₂; rfl
  | cons ha _ ih =>
    cases hf₂ with
    | cons hb hrest => rw [ha.functional hb, ih hrest]

private theorem reads_spine_handles {R : Rd} {sp : U32} {args : List CVal}
    (h : Reads R .spine sp args) :
    ∃ vs, SpineHandles R sp vs := by
  cases h with
  | spine hsp hvlen _ hargs _ =>
    exact ⟨_, _, hsp, hvlen, hargs⟩

private theorem reads_spine_zero_nil {R : Rd} {args : List CVal}
    (hsp0 : R.s.spines.val[0]? = some { start := 0#u32, len := 0#u32 })
    (h : Reads R .spine 0#u32 args) : args = [] := by
  cases h with
  | spine hsp hvlen hlen _ _ =>
    have h0 : R.s.spines.val[0]? = _ := hsp
    rw [hsp0] at h0; cases h0
    have h0len : ({ start := 0#u32, len := 0#u32 } : nbe.Spine).len.val = 0 := by decide
    exact List.eq_nil_of_length_eq_zero (by omega)

private theorem usableBy_indep_eq {o : LocalOrigin} (h : UsableBy .independent o) :
    o = .independent := by
  cases o with
  | independent => rfl
  | dependent c =>
    have h1 := h { depth := 0, params := [], scope := 0, context := c + 1, unsafe_ := false, partial_ := false, locals := fun _ => none } trivial
    change c + 1 = c at h1
    omega

/-- Batch B step theorem for `nbe.Engine.const_type` on `Proof.Core`. -/
theorem const_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ConstTypeSpec W (Proof.Core.const_type (Proof.Core.body fs)) := by
  rw [Proof.Core.const_type.eq_body]
  intro G Δ en en' n levels us r hinv hl h
  core_opaque dsimp only [Proof.Core.const_type.body] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hmem := hashmap_get_mem_u32_list ho
    obtain ⟨us0, T, hl0, hT, hcl, hGv, hev⟩ := hinv.cache.constTypes n levels v hmem
    have husEq : us0 = us := lvlsReads_functional hl0 hl
    subst husEq
    exact ⟨G, EnginePost.refl hinv, T, hT, hcl, hGv, hev⟩
  | none =>
    obtain ⟨⟨rd, en1⟩, hrd, h⟩ := bind_eq_ok h
    obtain ⟨hpD, hokD⟩ := hinv.of_decl hrd
    cases rd with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, hpD, (by receipt)⟩
    | Ok val =>
      obtain ⟨hen1, hget⟩ := hokD val rfl
      subst en1
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
      simp only [hvw, bind_ok] at h
      have hrd : nbe.View.decl vw n = ok (some val) := by
        unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
      obtain ⟨di, hdi, hdiP, hdiTy, _, _, _⟩ := hinv.world.decl vw n val hvw hrd
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      by_cases hne : (alloc.vec.Vec.len val.params != Slice.len sl) = true
      · simp only [hne, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, en2⟩, hf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.of_fail hinv hf, (by receipt)⟩
      · simp only [hne] at h
        have hlenVal : val.params.val.length = sl.val.length := by
          simpa [bne_iff_ne] using hne
        have ⟨sl0, hsl0, hfor0⟩ := hl
        have hslEq : sl = sl0 := by
          obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
          unfold nbe.View.levels at hsl
          simp only [lift, bind_ok] at hsl
          have hg := vec_index_usize_eq hsl
          rw [hs, cast_u32_usize_val, hsl0] at hg
          exact (Option.some.inj hg).symm
        subst hslEq
        have hlen : di.params.length = us.length := by
          rw [hdiP, hlenVal, hfor0.length_eq]
        obtain ⟨⟨r1, self1⟩, hsr, h⟩ := bind_eq_ok h
        obtain ⟨G1, hp1, hsrOut⟩ := Inv.of_subst_root hinv hdi hl hlen hsr
        cases r1 with
        | Err e =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, (by receipt)⟩
        | Ok val1 =>
          obtain ⟨σ, hrep1, hroot1, hOrig1⟩ := hsrOut
          have hσBelAll : ∀ k, σ.Below k := by
            intro k
            cases σ with
            | mk f cells =>
              have hnil : cells = [] := hroot1.1
              subst hnil; exact CEnv.Below.root
          obtain ⟨⟨r2, self2⟩, heval, h⟩ := bind_eq_ok h
          obtain ⟨G2, hp2, hevOut⟩ := hc.eval hp1.inv hrep1 (hσBelAll self1.d.val)
            (by rw [hOrig1]; trivial) heval
          have hp12 := hp1.trans hp2
          cases r2 with
          | Err e =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, (by receipt)⟩
          | Ok val2 =>
            obtain ⟨T, hT, hscT, huT, hevT⟩ := hevOut
            have hnfTy : ¬ HasFree W val.ty := hdiTy ▸ (hinv.world.declNoFree n di hdi).1
            have hevOrig : evalOrigin W Δ G2.handles val1 val.ty = .independent := by
              rw [evalOrigin_no_free hnfTy, hp2.ghost.envOrigin hrep1, hOrig1]
            rw [hevOrig] at huT hevT
            have hclT : Closed T := fun k => hscT k (hσBelAll k)
            have hGval2 : G2.handles.val val2 = .independent := usableBy_indep_eq huT
            have hevCT : Evidence W G2.locals .independent (.constType n us T) :=
              fun Δ' hcur _ => .constType hdi hlen hroot1 (hdiTy ▸ hevT Δ' hcur trivial)
            obtain ⟨_, frameMode, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G2, hp12, T, hT, hclT, hGval2, hevCT⟩
            obtain ⟨_, hins, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hp3 := Inv.setConstTypes hp2.inv (Region.idle frameMode (by assumption)) (hashmap_insert_mem_u32_list hins)
              (hp12.ext.lvls hl) hT hclT hGval2 hevCT
            exact ⟨G2, hp12.trans hp3, T, hT.mono hp3.ext, hclT, hGval2, hevCT⟩

/-! ### Twin replay of `const_type_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.const_type`. -/
noncomputable abbrev constTypeMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.member

/-- `const_type_step` over the twin's pure member. -/
theorem const_type_stepP {W : World} {c : PureClosures} {o : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply c o) q →
      EvalFnSpec W (fun x1 x2 x3 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (x1, x2, x3)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply c o) q → nbe.Engine.decl en n = ok out)
    (hUniv : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32}
        {i i' : Usize} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.error.universe_arity en.env n i i').eval
          (Leap.Host.Twin.Body.Kernel.error.universe_arity en.env n i i').entry q = ok (out, q') →
      AllReplies (LegalReply c o) q → error.universe_arity en.env n i i' = ok out)
    (hSubst : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {levels : nbe.List} {out}
        {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n levels).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_root en n levels).entry q = ok (out, q') →
      AllReplies (LegalReply c o) q → nbe.Engine.subst_root en n levels = ok out) :
    ∀ q, AllReplies (LegalReply c o) q →
      ConstTypeSpec W (fun en n levels =>
        atCursor (fun x => (constTypeMember x).evalWith cc (constTypeMember x).entry) q (en, n, levels)) := by
  intro q hleg G Δ en en' n levels us r hinv hl h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [constTypeMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.member.eq_body] at h
  obtain ⟨o, ho, h⟩ := bind_lift_ok h
  cases o with
  | some v =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hmem := hashmap_get_mem_u32_list ho
    obtain ⟨us0, T, hl0, hT, hcl, hGv, hev⟩ := hinv.cache.constTypes n levels v hmem
    have husEq : us0 = us := lvlsReads_functional hl0 hl
    subst husEq
    exact ⟨G, EnginePost.refl hinv, T, hT, hcl, hGv, hev⟩
  | none =>
    obtain ⟨⟨rd, en1⟩, q2, hrdT, h⟩ := bind_body_ok h
    have hrd : nbe.Engine.decl en n = ok (rd, en1) := hDecl hinv hrdT hleg
    have hleg2 : AllReplies (LegalReply c o) q2 := by
      obtain ⟨u, rfl⟩ := body_prefix _ _ hrdT; exact allReplies_suffix hleg
    obtain ⟨hpD, hokD⟩ := hinv.of_decl hrd
    dsimp only at h
    cases rd with
    | Err e =>
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, hpD, (by receipt)⟩
    | Ok val =>
      obtain ⟨hen1, hget⟩ := hokD val rfl
      subst en1
      obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
      have hrd' : nbe.View.decl vw n = ok (some val) := by
        unfold nbe.View.decl; rw [(view_spec hvw).2.2.2.2.1]; exact hget
      obtain ⟨di, hdi, hdiP, hdiTy, _, _, _⟩ := hinv.world.decl vw n val hvw hrd'
      obtain ⟨sl, hsl, h⟩ := bind_lift_ok h
      by_cases hne : (alloc.vec.Vec.len val.params != Slice.len sl) = true
      · rw [dite_eq_left hne] at h
        obtain ⟨_, _, h⟩ := bind_lift_ok h
        obtain ⟨_, _, h⟩ := bind_lift_ok h
        obtain ⟨err, q3, herrT, h⟩ := bind_body_ok h
        have herr : error.universe_arity en.env n (alloc.vec.Vec.len val.params) (Slice.len sl) = ok err :=
          hUniv hinv herrT hleg2
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨_, en2⟩, hf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G, EnginePost.of_fail hinv hf, (by receipt)⟩
      · rw [dite_eq_right hne] at h
        have hlenVal : val.params.val.length = sl.val.length := by
          simpa [bne_iff_ne] using hne
        have ⟨sl0, hsl0, hfor0⟩ := hl
        have hslEq : sl = sl0 := by
          obtain ⟨_, hs, _, _, _, _, _⟩ := view_spec hvw
          unfold nbe.View.levels at hsl
          simp only [lift, bind_ok] at hsl
          have hg := vec_index_usize_eq hsl
          rw [hs, cast_u32_usize_val, hsl0] at hg
          exact (Option.some.inj hg).symm
        subst hslEq
        have hlen : di.params.length = us.length := by
          rw [hdiP, hlenVal, hfor0.length_eq]
        obtain ⟨⟨r1, self1⟩, q4, hsrT, h⟩ := bind_body_ok h
        have hsr : nbe.Engine.subst_root en n levels = ok (r1, self1) := hSubst hinv hsrT hleg2
        have hleg4 : AllReplies (LegalReply c o) q4 := by
          obtain ⟨u, rfl⟩ := body_prefix _ _ hsrT; exact allReplies_suffix hleg2
        obtain ⟨G1, hp1, hsrOut⟩ := Inv.of_subst_root hinv hdi hl hlen hsr
        dsimp only at h
        cases r1 with
        | Err e =>
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, (by receipt)⟩
        | Ok val1 =>
          obtain ⟨σ, hrep1, hroot1, hOrig1⟩ := hsrOut
          have hσBelAll : ∀ k, σ.Below k := by
            intro k
            cases σ with
            | mk f cells =>
              have hnil : cells = [] := hroot1.1
              subst hnil; exact CEnv.Below.root
          obtain ⟨⟨r2, self2⟩, q5, hevalT, h⟩ := bind_call_ok h
          have hleg5 : AllReplies (LegalReply c o) q5 := by
            obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hevalT; exact allReplies_suffix hleg4
          obtain ⟨G2, hp2, hevOut⟩ := (hEval q4 hleg4) hp1.inv hrep1 (hσBelAll self1.d.val)
            (by rw [hOrig1]; trivial) (atCursor_of hevalT)
          have hp12 := hp1.trans hp2
          cases r2 with
          | Err e =>
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, (by receipt)⟩
          | Ok val2 =>
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨T, hT, hscT, huT, hevT⟩ := hevOut
            have hnfTy : ¬ HasFree W val.ty := hdiTy ▸ (hinv.world.declNoFree n di hdi).1
            have hevOrig : evalOrigin W Δ G2.handles val1 val.ty = .independent := by
              rw [evalOrigin_no_free hnfTy, hp2.ghost.envOrigin hrep1, hOrig1]
            rw [hevOrig] at huT hevT
            have hclT : Closed T := fun k => hscT k (hσBelAll k)
            have hGval2 : G2.handles.val val2 = .independent := usableBy_indep_eq huT
            have hevCT : Evidence W G2.locals .independent (.constType n us T) :=
              fun Δ' hcur _ => .constType hdi hlen hroot1 (hdiTy ▸ hevT Δ' hcur trivial)
            obtain ⟨_, frameMode, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G2, hp12, T, hT, hclT, hGval2, hevCT⟩
            obtain ⟨_, hins, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            have hp3 := Inv.setConstTypes hp2.inv (Region.idle frameMode (by assumption)) (hashmap_insert_mem_u32_list hins)
              (hp12.ext.lvls hl) hT hclT hGval2 hevCT
            exact ⟨G2, hp12.trans hp3, T, hT.mono hp3.ext, hclT, hGval2, hevCT⟩

/-- Batch B step theorem for `nbe.Engine.head_type` on `Proof.Core`. -/
theorem head_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    HeadTypeSpec W (Proof.Core.head_type (Proof.Core.body fs)) := by
  rw [Proof.Core.head_type.eq_body]
  intro G Δ en en' hd ch r hinv hh hbel hallow hheadCh h
  core_opaque dsimp only [Proof.Core.head_type.body] at h
  cases hd with
  | Var lv ty =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | rigid htyR =>
      exact ⟨G, EnginePost.refl hinv, _, htyR,
        fun _ hk => by cases hk with | neutral h1 _ => cases h1 with | rigid _ h2 => exact h2,
        LocalOrigin.Refines.refl _, fun _ _ _ => .headRigid⟩
  | Local lid =>
    simp only [lift, bind_ok] at h
    obtain ⟨li, hli, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | loc hinfo htyR =>
      have hget := vec_index_usize_eq hli
      rw [cast_u32_usize_val, hinfo] at hget
      cases hget
      obtain ⟨c, ty0, hty0, hcl0, huTy, _, hheadOrig, _⟩ := hinv.localHead lid li hinfo
      have htyEq : ty0 = _ := Reads.functional hty0 htyR
      subst htyEq
      have hho : headOrigin G (EngineRd en) (.Local lid) = .dependent c := by
        simp [headOrigin, hinfo, hheadOrig]
      rw [hho]
      exact ⟨G, EnginePost.refl hinv, _, htyR, hcl0.scopedBy, huTy, fun _ _ _ => .headLoc⟩
  | Let _ tv =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | letVal _ htvR =>
      refine ⟨G, EnginePost.refl hinv, _, htvR, ?_, hheadCh.2, fun _ _ _ => .headLet⟩
      intro k hk
      cases hk with | neutral h1 _ => cases h1 with | letVal _ h2 => exact h2
  | Proj n i s =>
    cases hh with
    | proj hsR =>
      rename_i vs
      have hsBel : vs.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | proj h2 => exact h2
      obtain ⟨⟨r0, self1⟩, hvt, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv hsR hsBel hallow hvt
      cases r0 with
      | Err e0 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
        obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hvtOut
        have hallowS1 : (G1.handles.val s).Allows Δ := by
          rw [hp1.ghost.valOrigin hsR]; exact hallow
        obtain ⟨G2, hp2, hptOut⟩ := hc.projection_type hp1.inv (hsR.mono hp1.ext) hstR
          (hp1.sameD ▸ hsBel) (hp1.sameD ▸ hscSt en.d.val hsBel)
          hallowS1 (huSt Δ hallow) h
        have hp12 := hp1.trans hp2
        refine ⟨G2, hp12, ?_⟩
        cases r with
        | Err _ => receipt
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hptOut
          simp only [Bool.false_eq_true, ↓reduceIte] at hevτ
          have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hsR
          have hjoinRef : ((G1.handles.val s).join (G1.handles.val val)).Refines (G.handles.val s) := by
            intro Δ' hΔ'
            rw [hsOrig1]
            exact (LocalOrigin.join_allows_refines hΔ' (huSt Δ' hΔ')).1
          have hevSt2 := Evidence.mono_locals hp2.ghost.locals hevSt
          refine ⟨τ, htR, ?_, huτ.trans hjoinRef, fun Δ' hcur hΔ' =>
            .headProj (hevSt2 Δ' hcur hΔ') (hevτ Δ' hcur (hjoinRef Δ' hΔ'))⟩
          intro k hk
          have hsk : vs.Below k := by
            cases hk with | neutral h1 _ => cases h1 with | proj h2 => exact h2
          exact hscτ k ⟨hsk, hscSt k hsk⟩
  | Stuck f =>
    cases hh with
    | stuck hfR _ =>
      rename_i vf _
      have hfBel : vf.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
      obtain ⟨G1, hp1, hvtOut⟩ := hc.value_type hinv hfR hfBel hallow h
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        refine ⟨τ, htR, ?_, huτ, fun Δ' hcur hΔ' => .headStuck (hevτ Δ' hcur hΔ')⟩
        intro k hk
        have hfk : vf.Below k := by
          cases hk with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
        exact hscτ k hfk
  | Const n levels c =>
    cases hh with
    | const hl =>
      obtain ⟨G1, hp1, hctOut⟩ := hc.const_type hinv hl h
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok t =>
        obtain ⟨T, htR, hclT, hGt, hevCT⟩ := hctOut
        exact ⟨T, htR, hclT.scopedBy, by rw [hGt]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur _ => Derives.headConst_io (hevCT Δ' hcur trivial)⟩

/-- Batch B step theorem for `nbe.Engine.value_type.closure` on `Proof.Core`. -/
theorem value_type_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ValueTypeClosureSpec W
      (Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.eq_body]
  intro G Δ en en' hd sp ch args vs o r hinv hh hcls hsp hbvs hbel hallow hheadUs hheadCh hargUs h
  core_opaque dsimp only [Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.body] at h
  obtain ⟨G1, hp1, hspOut⟩ := hc.spine_type hinv hh hcls hsp hbvs hbel hallow hheadUs hheadCh hargUs h
  refine ⟨G1, hp1, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok t =>
    obtain ⟨τ, htR, hsc, hu, hev⟩ := hspOut
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    exact ⟨τ, htR, hsc, hu, hev⟩

private theorem value_type_neutral_cached {W G Δ} {en en' : nbe.Engine}
    {fs : Proof.Core.Functions} (hc : CoreContract W fs)
    {v : nbe.V} {hd : nbe.Head} {sp : U32} {ch : CHead} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hsp : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp vs)
    (hbel : (CVal.neutral ch args).Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (h : (do
      let o ← nbe.region.Engine.lookup_type en v
      match o with
      | none =>
        let (r0, self1) ← nbe.Engine.guarded
          ({ call_once := Proof.Core.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once fs } :
            core.ops.function.FnOnce nbe.Engine.value_type.closure nbe.Engine
              ((core.result.Result nbe.V nbe.Fail) × nbe.Engine))
          en (hd, sp)
        match r0 with
        | core.result.Result.Ok val =>
          let self2 ← nbe.region.Engine.insert_type self1 v val
          ok (r0, self2)
        | core.result.Result.Err _ => ok (r0, self1)
      | some t => ok (core.result.Result.Ok t, en)) = ok (r, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          Evidence W G'.locals (G.handles.val v) (.vtype .io (.neutral ch args) τ) := by
  have hread : ReadsVal (EngineRd en) v (.neutral ch args) := .neutral hsv hh hsp
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some t =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨a0, τ, ha0, htR, hsc, hu, hev⟩ := hinv.lookupType ho
    have haEq : a0 = .neutral ch args := Reads.functional ha0 hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, τ, htR, hsc, hu, hev⟩
  | none =>
    obtain ⟨⟨r0, self1⟩, hguard, h⟩ := bind_eq_ok h
    have hheadUs : UsableBy (G.handles.val v) (headOrigin G (EngineRd en) hd) :=
      hinv.neuOrigin.head_usable hsv hbvs
    have hheadCh : HeadChildrenUsable G (EngineRd en) hd (headOrigin G (EngineRd en) hd) :=
      hinv.neuOrigin.head_children_usable hsv hbvs
    have hargUs : ∀ u ∈ vs, UsableBy (G.handles.val v) (G.handles.val u) :=
      (hinv.neuOrigin v hd sp vs hsv hbvs).2.1
    have hres : ∃ G1, EnginePost W G Δ en self1 G1 ∧
        match r0 with
        | .Err f => FailureIn W G1 Δ self1 f
        | .Ok val =>
          ∃ τ, ReadsVal (EngineRd self1) val τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
            UsableBy (G.handles.val v) (G1.handles.val val) ∧
            Evidence W G1.locals (G.handles.val v) (.vtype .io (.neutral ch args) τ) := by
      rcases guarded_spec hinv hguard with ⟨rfl, hp, hfi⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
      · exact ⟨G, hp, hfi⟩
      · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hpB, hcallOut⟩ := hc.value_type_c hinv1 hh
          (fun n ls c heq => hinv.valsClass v hd sp n ls c hsv heq) hsp hbvs hbel hallow hheadUs hheadCh hargUs hcall
        have hpC : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r0 with
        | Err _ => receipt
        | Ok val => exact hcallOut
    obtain ⟨G1, hp1, hok1⟩ := hres
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨_, hins, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨τ, hvalR, hsc, hu, hev⟩ := hok1
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := hp1.inv.insertType hins ⟨_, _, hread.mono hp1.ext, hvalR, hsc,
        hvOrig1.symm ▸ hu, hvOrig1.symm ▸ hev⟩
      exact ⟨G1, hp1.trans hp2, τ, hvalR.mono hp2.ext, hsc, hu, hev⟩

private theorem value_type_head_finish {W G G1 Δ} {en en' : nbe.Engine} {v : nbe.V}
    {hd : nbe.Head} {ch : CHead} {vs : List nbe.V} {r0 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hsv : (EngineRd en).slotVal v = some (.Neutral hd 0#u32))
    (hbvs : SpineHandles (EngineRd en) 0#u32 vs)
    (hp1 : EnginePost W G Δ en en' G1)
    (hhtOut : match (generalizing := false) r0 with
      | .Err f => FailureIn W G1 Δ en' f
      | .Ok t =>
        ∃ T, ReadsVal (EngineRd en') t T ∧ ScopedBy (CVal.neutral ch []).Below T ∧
          UsableBy (headOrigin G (EngineRd en) hd) (G1.handles.val t) ∧
          Evidence W G1.locals (headOrigin G (EngineRd en) hd) (.headTy .io ch T)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r0 with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy (CVal.neutral ch []).Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          Evidence W G'.locals (G.handles.val v) (.vtype .io (.neutral ch []) τ) := by
  have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
  refine ⟨G1, hp1, ?_⟩
  cases r0 with
  | Err _ => receipt
  | Ok t =>
    obtain ⟨T, htR, hsc, hu, hev⟩ := hhtOut
    exact ⟨T, htR, hsc, hu.trans hheadUs,
      fun Δ' hcur hΔ' => .vNeutral (hev Δ' hcur (hheadUs Δ' hΔ')) .spineNil⟩

private theorem value_type_lam_finish {W G G1 Δ} {en self1 en' : nbe.Engine} {v : nbe.V}
    {d body : U32} {env1 : nbe.EnvId} {σ : CEnv} {r0 r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hsv : (EngineRd en).slotVal v = some (.Lam d env1 body))
    (henvR : Reads (EngineRd en) .env env1 σ)
    (hp1 : EnginePost W G Δ en self1 G1)
    (hdomOut : match (generalizing := false) r0 with
      | .Err f => FailureIn W G1 Δ self1 f
      | .Ok val =>
        ∃ D, ReadsVal (EngineRd self1) val D ∧ ScopedBy (CVal.lam d σ body).Below D ∧
          UsableBy (G.handles.val v) (G1.handles.val val) ∧
          Evidence W G1.locals (G.handles.val v) (.dom (.lam d σ body) D))
    (hErr : ∀ e0, r0 = .Err e0 → r = .Err e0 ∧ en' = self1)
    (hOk : ∀ val, r0 = .Ok val →
      ∃ v3, nbe.Engine.push self1 (.LamType val env1 body) = ok (v3, en') ∧ r = .Ok v3) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy (CVal.lam d σ body).Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          Evidence W G'.locals (G.handles.val v) (.vtype .io (.lam d σ body) τ) := by
  obtain ⟨hEnvUs, _, hFreeB⟩ := hinv.closureOrigin.1 v d env1 body (.inl hsv)
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := hErr e0 rfl
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨v3, hpush, rfl⟩ := hOk val rfl
    obtain ⟨D, hD, hscD, huD, hevD⟩ := hdomOut
    have hEnvOrig1 : G1.handles.env env1 = G.handles.env env1 := hp1.ghost.envOrigin henvR
    obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_push_lamType hp1.inv hD (henvR.mono hp1.ext) hpush
      huD (hEnvOrig1.symm ▸ hEnvUs) hFreeB (hinv.closureOrigin.2.2.1 v d env1 body (.inl hsv)).2
    refine ⟨G2, hp1.trans hp2, .lamType D _ body, hv3R,
      fun k hk => .lamType (hscD k hk) (CVal.Below.lam_inv hk),
      by rw [hGv3]; exact LocalOrigin.Refines.refl _,
      fun Δ' hcur hΔ' => .vLamIO (Evidence.mono_locals hp2.ghost.locals hevD Δ' hcur hΔ')⟩

private theorem value_type_pi_finish {W G G1 Δ} {en self1 en' : nbe.Engine} {v : nbe.V}
    {a : CVal} {r0 : core.result.Result U32 nbe.Fail} {r : core.result.Result nbe.V nbe.Fail}
    (hpi : IsPi a) (hp1 : EnginePost W G Δ en self1 G1)
    (htlOut : match (generalizing := false) r0 with
      | .Err f => FailureIn W G1 Δ self1 f
      | .Ok l =>
        ∃ u, (EngineRd self1).LvlReads l u ∧ Evidence W G1.locals (G.handles.val v) (.level a u))
    (hErr : ∀ e0, r0 = .Err e0 → r = .Err e0 ∧ en' = self1)
    (hOk : ∀ val, r0 = .Ok val → ∃ v3, nbe.Engine.sort self1 val = ok (v3, en') ∧ r = .Ok v3) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy a.Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          Evidence W G'.locals (G.handles.val v) (.vtype .io a τ) := by
  cases r0 with
  | Err e0 =>
    obtain ⟨rfl, rfl⟩ := hErr e0 rfl
    exact ⟨G1, hp1, (by receipt)⟩
  | Ok val =>
    obtain ⟨v3, hsort, rfl⟩ := hOk val rfl
    obtain ⟨u, hl, hevLv⟩ := htlOut
    obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_sort hp1.inv hl hsort
    exact ⟨G2, hp1.trans hp2, .sort u, hv3R, fun _ _ => .sort,
      by rw [hGv3]; exact LocalOrigin.Refines.independent _,
      fun Δ' hcur hΔ' => .vPiIO hpi (Evidence.mono_locals hp2.ghost.locals hevLv Δ' hcur hΔ')⟩

/-- Batch B step theorem for `nbe.Engine.value_type` on `Proof.Core`. -/
theorem value_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ValueTypeSpec W (Proof.Core.value_type (Proof.Core.body fs)) := by
  rw [Proof.Core.value_type.eq_body]
  intro G Δ en en' v a r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.value_type.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  simp only at h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv2
  cases hread with
  | neutral hsv' hh hsp =>
    rename_i hd sp ch args
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨vs, hbvs⟩ := reads_spine_handles hsp
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    by_cases hsp0 : sp = 0#u32
    · subst hsp0
      have hargsNil : _ = [] := reads_spine_zero_nil hinv.cache.spines0 hsp
      subst hargsNil
      change (do
        let b ← match hd with | nbe.Head.Proj _ _ _ => ok true | _ => ok false
        if b then ok (Sum.inl hd)
        else let (r, self1) ← Proof.Core.head_type fs en hd; ok (Sum.inr (r, self1))) = ok s at hs
      obtain ⟨b, hb, hs⟩ := bind_eq_ok hs
      cases hd with
      | Proj n i rec =>
        cases Result.ok_injective hb
        simp only [↓reduceIte] at hs
        cases Result.ok_injective hs
        exact value_type_neutral_cached hc hinv hsv hh hsp hbvs hbel hallow h
      | Var _ _ | Local _ | Let _ _ | Const _ _ _ | Stuck _ =>
        cases Result.ok_injective hb
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨⟨r0, self1⟩, hht, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
        have hheadCh := hinv.neuOrigin.head_children_usable hsv hbvs
        obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv hh hbel (hheadUs Δ hallow) hheadCh hht
        exact value_type_head_finish hinv hsv hbvs hp1 hhtOut
    · have hsInl : s = .inl hd := by
        split at hs
        · exact absurd rfl hsp0
        · exact (Result.ok_injective hs).symm
      subst hsInl
      exact value_type_neutral_cached hc hinv hsv hh hsp hbvs hbel hallow h
  | lam hsv' henvR =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨r0, self1⟩, hdom, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hdomOut⟩ := hc.lam_domain hinv (.lam hsv henvR)
      (.inl ⟨_, _, _, rfl⟩) hbel hallow hdom
    exact value_type_lam_finish hinv hsv henvR hp1 hdomOut
      (fun _ hr => by subst hr; exact Prod.mk.inj (Result.ok_injective h).symm)
      (fun _ hr => by
        subst hr
        obtain ⟨⟨v3, self2⟩, hpush, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨v3, hpush, rfl⟩)
  | sort hsv' hl =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨l1, u1⟩, hsucc, h⟩ := bind_eq_ok h
    obtain ⟨⟨v3, self1⟩, hsort, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp1, hl1⟩ := Inv.of_univ_succ hinv hl hsucc
    obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_sort hp1.inv hl1 hsort
    exact ⟨G2, hp1.trans hp2, _, hv3R, fun _ _ => .sort,
      by rw [hGv3]; exact LocalOrigin.Refines.independent _,
      fun _ _ _ => .vSortIO⟩
  | nat hsv' _ =>
    rw [hsv] at hsv'; cases hsv'
    iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨f, self1⟩, hov, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
      exact ⟨G, hpov, hfov⟩
    obtain ⟨⟨r0, self0⟩, hr0, h⟩ := bind_eq_ok h
    obtain ⟨hp0, hok0⟩ := hinv.of_known hr0
    cases r0 with
    | Err e0 =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, hp0, (by receipt)⟩
    | Ok val =>
      have hself0 : self0 = en := hok0 val rfl
      subst self0
      simp only [lift, bind_ok] at h
      obtain ⟨⟨v3, self1⟩, hnamed, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hres : W.ReservedSafe W.known.nat val := by
        rw [← hinv.world.known]
        exact hinv.world.knownReserved en.known.nat (toStr "Nat") val en (.inl ⟨rfl, rfl⟩) hr0
      have hempty : (Array.to_slice (Std.Array.empty U32)).val = [] := by
        simp [Array.to_slice, Std.Array.empty]
      obtain ⟨G1, c, hp1, hfit, hv3R, hGv3⟩ := Inv.of_named_empty hinv hempty hnamed
      exact ⟨G1, hp1, _, hv3R, fun _ _ => .neutral .const (fun _ hx => nomatch hx),
        by rw [hGv3]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ => .vNat hres ⟨c, hfit, rfl⟩⟩
  | str hsv' =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨G1, hp1, hstrOut⟩ := string_type_step hinv h
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok t =>
      obtain ⟨n, τ, known, named, read, closed, origin, schema⟩ := hstrOut
      obtain ⟨text, cell⟩ := hinv.extra.valsStr _ _ hsv
      exact ⟨τ, read, closed.scopedBy, by rw [origin]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ => .vStr (.stringIO known named (schema _ text cell))⟩
  | unused hsv' =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_fail_str hinv hf, FailureIn.of_plain (fail_str_plain hf)⟩
  | pi hsv' henvR =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨r0, self1⟩, htl, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, htlOut⟩ := hc.type_level hinv (.pi hsv henvR) hbel hallow htl
    exact value_type_pi_finish trivial hp1 htlOut
      (fun _ hr => by subst hr; exact Prod.mk.inj (Result.ok_injective h).symm)
      (fun _ hr => by
        subst hr
        obtain ⟨⟨v3, self2⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨v3, hsort, rfl⟩)
  | lamType hsv' hD henvR =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨r0, self1⟩, htl, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, htlOut⟩ := hc.type_level hinv (.lamType hsv hD henvR) hbel hallow htl
    exact value_type_pi_finish trivial hp1 htlOut
      (fun _ hr => by subst hr; exact Prod.mk.inj (Result.ok_injective h).symm)
      (fun _ hr => by
        subst hr
        obtain ⟨⟨v3, self2⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨v3, hsort, rfl⟩)

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The `Neutral` cache arm of `nbe.Engine.value_type`'s member: the type-cache lookup, the guarded
closure call, the depth bookkeeping around it, and the cache insert. Written with record
updates, which are definitionally the twin's field-by-field literals (`rfl`), and linked to the
member's `Sum.casesOn` arm by `rfl` at the use site. -/
private noncomputable abbrev valueTypeCacheBody (en : nbe.Engine) (v : nbe.V) (sp : U32)
    (hd : nbe.Head) :
    MBody Twin.signature (Fin 149)
      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
      (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
  (MBody.lift
      (nbe.region.Engine.lookup_type en v)).bind fun o =>
    Option.casesOn o
      (((MBody.lift (Aeneas.Std.lift (en.depth.wrapping_add 1#u32))).bind fun d =>
          if h : d > en.depth_limit then
            MBody.lift do
              let i1 ← Aeneas.Std.lift (d.wrapping_sub 1#u32)
              let (f1, self1) ← ({ en with depth := i1 } : nbe.Engine).fail_depth_limit
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f1, self1)
          else
            (MBody.call
                  (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
                  (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
                  Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index
                  ((hd, sp), { en with depth := d })).bind
                (fun (a : core.result.Result nbe.V nbe.Fail × nbe.Engine) =>
              MBody.lift
                (let (r, self1) := a
                do
                let i1 ← Aeneas.Std.lift (self1.depth.wrapping_sub 1#u32)
                Aeneas.Std.Result.ok (r, { self1 with depth := i1 })))).bind fun a =>
        MBody.lift
          (let (r, self1) := a
          match r with
          | Aeneas.Std.core.result.Result.Ok val =>
            do
            let self2 ← nbe.region.Engine.insert_type self1 v val
            Aeneas.Std.Result.ok (r, self2)
          | Aeneas.Std.core.result.Result.Err _ =>
            Aeneas.Std.Result.ok (r, self1)))
      fun val => MBody.lift (Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok val, en))

private theorem value_type_neutral_cachedP {W G Δ} {en en' : nbe.Engine}
    {cl : PureClosures} {own : Option InputId} {q rest : Cursor pureSignature}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hClosure : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeClosureSpec W (fun f en =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) q (f, en)))
    (hq : AllReplies (LegalReply cl own) q)
    {v : nbe.V} {hd : nbe.Head} {sp : U32} {ch : CHead} {args : List CVal} {vs : List nbe.V}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp))
    (hh : Reads (EngineRd en) .head hd ch)
    (hsp : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp vs)
    (hbel : (CVal.neutral ch args).Below en.d.val)
    (hallow : (G.handles.val v).Allows Δ)
    (run : (valueTypeCacheBody en v sp hd).evalWith cc (valueTypeCacheBody en v sp hd).entry q =
      ok ((r, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok t =>
        ∃ τ, ReadsVal (EngineRd en') t τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy (G.handles.val v) (G'.handles.val t) ∧
          Evidence W G'.locals (G.handles.val v) (.vtype .io (.neutral ch args) τ) := by
  have hread : ReadsVal (EngineRd en) v (.neutral ch args) := .neutral hsv hh hsp
  dsimp only [valueTypeCacheBody] at run
  obtain ⟨o, ho, run⟩ := bind_lift_ok run
  cases o with
  | some t =>
    obtain ⟨out, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
    obtain ⟨a0, τ, ha0, htR, hsc, hu, hev⟩ := hinv.lookupType ho
    have haEq : a0 = .neutral ch args := Reads.functional ha0 hread
    subst haEq
    exact ⟨G, EnginePost.refl hinv, τ, htR, hsc, hu, hev⟩
  | none =>
    obtain ⟨⟨r0, self1⟩, _, guardRun, afterGuard⟩ := MBody.evalWith_bind_ok run
    have hheadUs : UsableBy (G.handles.val v) (headOrigin G (EngineRd en) hd) :=
      hinv.neuOrigin.head_usable hsv hbvs
    have hheadCh : HeadChildrenUsable G (EngineRd en) hd (headOrigin G (EngineRd en) hd) :=
      hinv.neuOrigin.head_children_usable hsv hbvs
    have hargUs : ∀ u ∈ vs, UsableBy (G.handles.val v) (G.handles.val u) :=
      (hinv.neuOrigin v hd sp vs hsv hbvs).2.1
    have hres : ∃ G1, EnginePost W G Δ en self1 G1 ∧
        match r0 with
        | .Err f => FailureIn W G1 Δ self1 f
        | .Ok val =>
          ∃ τ, ReadsVal (EngineRd self1) val τ ∧ ScopedBy (CVal.neutral ch args).Below τ ∧
            UsableBy (G.handles.val v) (G1.handles.val val) ∧
            Evidence W G1.locals (G.handles.val v) (.vtype .io (.neutral ch args) τ) := by
      obtain ⟨depth, _, guardRun⟩ := bind_lift_ok guardRun
      by_cases limit : depth > en.depth_limit
      · replace guardRun := (evalWith_dite_pos limit).symm.trans guardRun
        obtain ⟨out, _⟩ := MBody.evalWith_lift_ok guardRun
        obtain ⟨restored, _, out⟩ := bind_eq_ok out
        obtain ⟨⟨failure, _⟩, failed, out⟩ := bind_eq_ok out
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
        have hp : EnginePost W G Δ en { en with depth := restored } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        exact ⟨G, hp.trans (EnginePost.of_fail_depth_limit hp.inv failed),
          FailureIn.of_plain (fail_depth_limit_plain failed)⟩
      · replace guardRun := (evalWith_dite_neg limit).symm.trans guardRun
        obtain ⟨⟨r0, afterCall⟩, _, callRun, guardRun⟩ := bind_call_ok guardRun
        have hpA : EnginePost W G Δ en { en with depth := depth } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        obtain ⟨G2, hpB, hcallOut⟩ := hClosure q hq hpA.inv hh
          (fun n ls c heq => hinv.valsClass v hd sp n ls c hsv heq) hsp hbvs hbel
          hallow hheadUs hheadCh hargUs (atCursor_of callRun)
        obtain ⟨out, _⟩ := MBody.evalWith_lift_ok guardRun
        obtain ⟨restored, _, out⟩ := bind_eq_ok out
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
        have hpC : EnginePost W G2 Δ afterCall { afterCall with depth := restored } G2 :=
          hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
        refine ⟨G2, (hpA.trans hpB).trans hpC, ?_⟩
        cases r0 with
        | Err _ => receipt
        | Ok _ => exact hcallOut
    obtain ⟨G1, hp1, hok1⟩ := hres
    cases r0 with
    | Err e0 =>
      obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterGuard
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok afterGuard
      obtain ⟨_, hins, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨τ, hvalR, hsc, hu, hev⟩ := hok1
      have hvOrig1 : G1.handles.val v = G.handles.val v := hp1.ghost.valOrigin hread
      have hp2 := hp1.inv.insertType hins ⟨_, _, hread.mono hp1.ext, hvalR, hsc,
        hvOrig1.symm ▸ hu, hvOrig1.symm ▸ hev⟩
      exact ⟨G1, hp1.trans hp2, τ, hvalR.mono hp2.ext, hsc, hu, hev⟩


private noncomputable abbrev valueTypeClosureMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member

/-- The guarded value-type closure calls the spine-type member in inference mode. -/
theorem value_type_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hSpine : ∀ q, AllReplies (LegalReply cl own) q →
      SpineTypeSpec W (fun en hd sp full =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type.index) q (en, hd, sp, full))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeClosureSpec W (fun f en =>
        atCursor (fun arg => (valueTypeClosureMember arg).evalWith cc
          (valueTypeClosureMember arg).entry) q (f, en)) := by
  intro q hq G Δ en en' hd sp ch args vs o r hinv hh hcls hsp hbvs hbel hallow hheadUs hheadCh hargUs run
  obtain ⟨_, run⟩ := of_atCursor run
  dsimp only [valueTypeClosureMember] at run
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member.eq_body] at run
  obtain ⟨G1, hp1, hspOut⟩ :=
    hSpine q hq hinv hh hcls hsp hbvs hbel hallow hheadUs hheadCh hargUs
      (atCursor_of (MBody.evalWith_call_ok run))
  refine ⟨G1, hp1, ?_⟩
  cases r with
  | Err _ => receipt
  | Ok _ =>
    obtain ⟨τ, htR, hsc, hu, hev⟩ := hspOut
    simp only [Bool.false_eq_true, ↓reduceIte] at hev
    exact ⟨τ, htR, hsc, hu, hev⟩


/-- Replay value typing on a legal reply cursor, including the guarded cache miss. -/
theorem value_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hHead : ∀ q, AllReplies (LegalReply cl own) q →
      HeadTypeSpec W (fun en hd =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.head_type.index) q (en, hd)))
    (hDomain : ∀ q, AllReplies (LegalReply cl own) q →
      LamDomainSpec W (fun en v =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.lam_domain.index) q (en, v)))
    (hLevel : ∀ q, AllReplies (LegalReply cl own) q →
      TypeLevelSpec W (fun en v =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.type_level.index) q (en, v)))
    (hClosure : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeClosureSpec W (fun f en =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.value_type.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) q (f, en)))
    (hSucc : ∀ {G Δ en l q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.term.Universes.succ en.s.u l) q = ok out →
        term.Universes.succ en.s.u l = ok out)
    (hKnown : ∀ {G Δ en n text q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.impl.known en n text) q = ok out →
        nbe.Engine.impl.known en n text = ok out)
    (hNamed : ∀ {G Δ en n slice q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.named en n slice) q = ok out →
        nbe.Engine.named en n slice = ok out)
    (hString : ∀ {G Δ en q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.Engine.string_type en) q = ok out →
        nbe.Engine.string_type en = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun en v =>
        atCursor (fun arg => (Twin.Body.Kernel.nbe.Engine.value_type.member arg).evalWith cc
          (Twin.Body.Kernel.nbe.Engine.value_type.member arg).entry) q (en, v)) := by
  intro q hq G Δ en en' v a r hinv hread hbel hallow h
  obtain ⟨_, h⟩ := of_atCursor h
  rw [Twin.Body.Kernel.nbe.Engine.value_type.member.eq_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv2
  cases hread with
  | neutral hsv' hh hsp =>
    rename_i hd sp ch args
    rw [hsv] at hsv'; cases hsv'; dsimp only at h
    obtain ⟨vs, hbvs⟩ := reads_spine_handles hsp
    obtain ⟨selected, mid, selectRun, h⟩ := MBody.evalWith_bind_ok h
    by_cases zero : sp = 0#u32
    · subst sp
      have hargsNil : _ = [] := reads_spine_zero_nil hinv.cache.spines0 hsp
      subst hargsNil
      replace selectRun := (evalWith_dite_pos (show (0#u32 : U32).bv = 0#32 from rfl)).symm.trans selectRun
      obtain ⟨b, hb, selectRun⟩ := bind_lift_ok selectRun
      cases hd with
      | Proj n i rec =>
        cases Result.ok_injective hb
        replace selectRun := (evalWith_dite_pos (show (true : Bool) = true from rfl)).symm.trans selectRun
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok selectRun
        cases Result.ok_injective eq
        exact value_type_neutral_cachedP hClosure hq hinv hsv hh hsp hbvs hbel hallow h
      | Var _ _ | Local _ | Let _ _ | Const _ _ _ | Stuck _ =>
        cases Result.ok_injective hb
        replace selectRun := (evalWith_dite_neg Bool.false_ne_true).symm.trans selectRun
        obtain ⟨⟨r0, self1⟩, _, headRun, selectRun⟩ := bind_call_ok selectRun
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok selectRun
        cases Result.ok_injective eq
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
        have hheadUs := hinv.neuOrigin.head_usable hsv hbvs
        have hheadCh := hinv.neuOrigin.head_children_usable hsv hbvs
        obtain ⟨G1, hp1, headPost⟩ := hHead q hq hinv hh hbel (hheadUs Δ hallow) hheadCh
          (atCursor_of headRun)
        exact value_type_head_finish hinv hsv hbvs hp1 headPost
    · have hb : sp.bv ≠ 0#32 := fun h => zero (UScalar.eq_of_val_eq
        (congrArg BitVec.toNat h))
      replace selectRun := (evalWith_dite_neg hb).symm.trans selectRun
      obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok selectRun
      cases Result.ok_injective eq
      exact value_type_neutral_cachedP hClosure hq hinv hsv hh hsp hbvs hbel hallow h
  | lam hsv' henvR =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨r0, self1⟩, _, hdom, h⟩ := bind_call_ok h
    obtain ⟨G1, hp1, hdomOut⟩ := hDomain q hq hinv (.lam hsv henvR)
      (.inl ⟨_, _, _, rfl⟩) hbel hallow (atCursor_of hdom)
    exact value_type_lam_finish hinv hsv henvR hp1 hdomOut
      (fun _ hr => by
        subst hr
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        exact Prod.mk.inj (Result.ok_injective h).symm)
      (fun _ hr => by
        subst hr
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨v3, self2⟩, hpush, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨v3, hpush, rfl⟩)
  | sort hsv' hl =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨l1, u1⟩, _, succRun, h⟩ := bind_body_ok h
    have hsucc := hSucc hinv hq (bodyAt_of succRun)
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨v3, self1⟩, hsort, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hp1, hl1⟩ := Inv.of_univ_succ hinv hl hsucc
    obtain ⟨G2, hp2, hv3R, hGv3⟩ := Inv.of_sort hp1.inv hl1 hsort
    exact ⟨G2, hp1.trans hp2, _, hv3R, fun _ _ => .sort,
      by rw [hGv3]; exact LocalOrigin.Refines.independent _,
      fun _ _ _ => .vSortIO⟩
  | nat hsv' _ =>
    rw [hsv] at hsv'; cases hsv'
    iterate 3 obtain ⟨_, -, h⟩ := bind_lift_ok h
    obtain ⟨i2, -, h⟩ := bind_lift_ok h
    by_cases hbig : i2 > (en, v).1.config.nat_max_size
    · rw [evalWith_dite_pos hbig] at h
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨⟨f, self1⟩, hov, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hpov, hfov⟩ := oversized_nat_post hinv hov
      exact ⟨G, hpov, hfov⟩
    rw [evalWith_dite_neg hbig] at h
    obtain ⟨⟨r0, self0⟩, mid, knownRun, h⟩ := bind_body_ok h
    have hr0 := hKnown hinv hq (bodyAt_of knownRun)
    have legalMid : AllReplies (LegalReply cl own) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ knownRun
      exact allReplies_suffix hq
    obtain ⟨hp0, hok0⟩ := hinv.of_known hr0
    cases r0 with
    | Err e0 =>
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, hp0, (by receipt)⟩
    | Ok val =>
      have hself0 : self0 = en := hok0 val rfl
      subst self0
      obtain ⟨slice, hs, h⟩ := bind_lift_ok h
      cases Result.ok_injective hs
      obtain ⟨⟨v3, self1⟩, _, namedRun, h⟩ := bind_body_ok h
      have hnamed := hNamed hinv legalMid (bodyAt_of namedRun)
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hres : W.ReservedSafe W.known.nat val := by
        rw [← hinv.world.known]
        exact hinv.world.knownReserved en.known.nat (toStr "Nat") val en (.inl ⟨rfl, rfl⟩) hr0
      have hempty : (Array.to_slice (Std.Array.empty U32)).val = [] := by
        simp [Array.to_slice, Std.Array.empty]
      obtain ⟨G1, c, hp1, hfit, hv3R, hGv3⟩ := Inv.of_named_empty hinv hempty hnamed
      exact ⟨G1, hp1, _, hv3R, fun _ _ => .neutral .const (fun _ hx => nomatch hx),
        by rw [hGv3]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ => .vNat hres ⟨c, hfit, rfl⟩⟩
  | str hsv' =>
    rw [hsv] at hsv'; cases hsv'; dsimp only at h
    obtain ⟨G1, hp1, hstrOut⟩ := string_type_step hinv (hString hinv hq (bodyAt_of (MBody.evalWith_ofBody_ok h)))
    refine ⟨G1, hp1, ?_⟩
    cases r with
    | Err _ => receipt
    | Ok t =>
      obtain ⟨n, τ, known, named, read, closed, origin, schema⟩ := hstrOut
      obtain ⟨text, cell⟩ := hinv.extra.valsStr _ _ hsv
      exact ⟨τ, read, closed.scopedBy, by rw [origin]; exact LocalOrigin.Refines.independent _,
        fun _ _ _ => .vStr (.stringIO known named (schema _ text cell))⟩
  | unused hsv' =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_fail_str hinv hf, FailureIn.of_plain (fail_str_plain hf)⟩
  | pi hsv' henvR =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨r0, self1⟩, _, htl, h⟩ := bind_call_ok h
    obtain ⟨G1, hp1, htlOut⟩ := hLevel q hq hinv (.pi hsv henvR) hbel hallow (atCursor_of htl)
    exact value_type_pi_finish trivial hp1 htlOut
      (fun _ hr => by
        subst hr
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        exact Prod.mk.inj (Result.ok_injective h).symm)
      (fun _ hr => by
        subst hr
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨v3, self2⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨v3, hsort, rfl⟩)
  | lamType hsv' hD henvR =>
    rw [hsv] at hsv'; cases hsv'
    obtain ⟨⟨r0, self1⟩, _, htl, h⟩ := bind_call_ok h
    obtain ⟨G1, hp1, htlOut⟩ := hLevel q hq hinv (.lamType hsv hD henvR) hbel hallow (atCursor_of htl)
    exact value_type_pi_finish trivial hp1 htlOut
      (fun _ hr => by
        subst hr
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        exact Prod.mk.inj (Result.ok_injective h).symm)
      (fun _ hr => by
        subst hr
        obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨v3, self2⟩, hsort, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨v3, hsort, rfl⟩)



/-! ### Twin replay of `head_type_step` over the pure member -/

private noncomputable abbrev headTypeMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.head_type.member

/-- `head_type_step` over the twin's pure member. -/
theorem head_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hValueType : ∀ q, AllReplies (LegalReply cl own) q →
      ValueTypeSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.value_type.index) q (x1, x2)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (x1, x2, x3, x4, x5, x6)))
    (hConstType : ∀ q, AllReplies (LegalReply cl own) q →
      ConstTypeSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.const_type.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      HeadTypeSpec W (fun en hd =>
        atCursor (fun x => (headTypeMember x).evalWith cc (headTypeMember x).entry) q (en, hd)) := by
  intro q hleg G Δ en en' hd ch r hinv hh hbel hallow hheadCh h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [headTypeMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.head_type.member.eq_body] at h
  cases hd with
  | Var lv ty =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | rigid htyR =>
      exact ⟨G, EnginePost.refl hinv, _, htyR,
        fun _ hk => by cases hk with | neutral h1 _ => cases h1 with | rigid _ h2 => exact h2,
        LocalOrigin.Refines.refl _, fun _ _ _ => .headRigid⟩
  | Local lid =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨li, hli, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | loc hinfo htyR =>
      have hget := vec_index_usize_eq hli
      rw [cast_u32_usize_val, hinfo] at hget
      cases hget
      obtain ⟨c, ty0, hty0, hcl0, huTy, _, hheadOrig, _⟩ := hinv.localHead lid li hinfo
      have htyEq : ty0 = _ := Reads.functional hty0 htyR
      subst htyEq
      have hho : headOrigin G (EngineRd en) (.Local lid) = .dependent c := by
        simp [headOrigin, hinfo, hheadOrig]
      rw [hho]
      exact ⟨G, EnginePost.refl hinv, _, htyR, hcl0.scopedBy, huTy, fun _ _ _ => .headLoc⟩
  | Let _ tv =>
    dsimp only at h
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hh with
    | letVal _ htvR =>
      refine ⟨G, EnginePost.refl hinv, _, htvR, ?_, hheadCh.2, fun _ _ _ => .headLet⟩
      intro k hk
      cases hk with | neutral h1 _ => cases h1 with | letVal _ h2 => exact h2
  | Proj n i s =>
    dsimp only at h
    cases hh with
    | proj hsR =>
      rename_i vs
      have hsBel : vs.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | proj h2 => exact h2
      obtain ⟨⟨r0, self1⟩, q1, hvtT, h⟩ := bind_call_ok h
      have hleg1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hvtT; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hvtOut⟩ := hValueType q hleg hinv hsR hsBel hallow (atCursor_of hvtT)
      cases r0 with
      | Err e0 =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val =>
        dsimp only at h
        obtain ⟨st, hstR, hscSt, huSt, hevSt⟩ := hvtOut
        have hallowS1 : (G1.handles.val s).Allows Δ := by
          rw [hp1.ghost.valOrigin hsR]; exact hallow
        obtain ⟨G2, hp2, hptOut⟩ := hProjType q1 hleg1 hp1.inv (hsR.mono hp1.ext) hstR
          (hp1.sameD ▸ hsBel) (hp1.sameD ▸ hscSt en.d.val hsBel)
          hallowS1 (huSt Δ hallow) (atCursor_of (MBody.evalWith_call_ok h))
        have hp12 := hp1.trans hp2
        refine ⟨G2, hp12, ?_⟩
        cases r with
        | Err _ => receipt
        | Ok t =>
          obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hptOut
          simp only [Bool.false_eq_true, ↓reduceIte] at hevτ
          have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hsR
          have hjoinRef : ((G1.handles.val s).join (G1.handles.val val)).Refines (G.handles.val s) := by
            intro Δ' hΔ'
            rw [hsOrig1]
            exact (LocalOrigin.join_allows_refines hΔ' (huSt Δ' hΔ')).1
          have hevSt2 := Evidence.mono_locals hp2.ghost.locals hevSt
          refine ⟨τ, htR, ?_, huτ.trans hjoinRef, fun Δ' hcur hΔ' =>
            .headProj (hevSt2 Δ' hcur hΔ') (hevτ Δ' hcur (hjoinRef Δ' hΔ'))⟩
          intro k hk
          have hsk : vs.Below k := by
            cases hk with | neutral h1 _ => cases h1 with | proj h2 => exact h2
          exact hscτ k ⟨hsk, hscSt k hsk⟩
  | Stuck f =>
    dsimp only at h
    cases hh with
    | stuck hfR _ =>
      rename_i vf _
      have hfBel : vf.Below en.d.val := by
        cases hbel with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
      obtain ⟨G1, hp1, hvtOut⟩ := hValueType q hleg hinv hfR hfBel hallow (atCursor_of (MBody.evalWith_call_ok h))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok t =>
        obtain ⟨τ, htR, hscτ, huτ, hevτ⟩ := hvtOut
        refine ⟨τ, htR, ?_, huτ, fun Δ' hcur hΔ' => .headStuck (hevτ Δ' hcur hΔ')⟩
        intro k hk
        have hfk : vf.Below k := by
          cases hk with | neutral h1 _ => cases h1 with | stuck h2 => exact h2
        exact hscτ k hfk
  | Const n levels c =>
    dsimp only at h
    cases hh with
    | const hl =>
      obtain ⟨G1, hp1, hctOut⟩ := hConstType q hleg hinv hl (atCursor_of (MBody.evalWith_call_ok h))
      refine ⟨G1, hp1, ?_⟩
      cases r with
      | Err _ => receipt
      | Ok t =>
        obtain ⟨T, htR, hclT, hGt, hevCT⟩ := hctOut
        exact ⟨T, htR, hclT.scopedBy, by rw [hGt]; exact LocalOrigin.Refines.independent _,
          fun Δ' hcur _ => Derives.headConst_io (hevCT Δ' hcur trivial)⟩

end Layered.Nbe.Physical

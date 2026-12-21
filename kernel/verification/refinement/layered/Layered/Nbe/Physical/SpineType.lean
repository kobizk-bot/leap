import LeapRefinement.Host.Twin.Bodies.L015_0
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesD
import SessionTheory.ListLemmas

/-!
# Batch D: `spine_type_loop` and `spine_type` Step Theorems

Proves step preservation on `Proof.Core` for:
- `nbe.Engine.spine_type_loop` (`SpineTypeLoopSpec`),
- `nbe.Engine.spine_type` (`SpineTypeSpec`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Leap.Refinement.Models

namespace Layered.Nbe.Physical

private theorem smallvec_from_slice_v_val {s : Slice nbe.V}
    {sv : smallvec.SmallVec (Array nbe.V 8#usize) nbe.V} {s' : Slice nbe.V}
    (h1 : smallvec.SmallVec.from_slice (ArrayT8.Insts.SmallvecArray nbe.V)
      nbe.V.Insts.CoreMarkerCopy s = ok sv)
    (h2 : smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
      (ArrayT8.Insts.SmallvecArray nbe.V) sv = ok s') :
    s'.val = s.val := by
  unfold smallvec.SmallVec.from_slice at h1
  cases Result.ok_injective h1
  unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at h2
  cases Result.ok_injective h2
  rfl

private theorem spineHandles_mono {R R' : Rd} (hx : StoreExtends R R') {sp : U32} {vs : List nbe.V}
    (h : SpineHandles R sp vs) : SpineHandles R' sp vs := by
  obtain ⟨nd, hnd, hlen, hat⟩ := h
  exact ⟨nd, hx.spines _ _ hnd, hlen, fun k hk => hx.spine_args _ _ (hat k hk)⟩

private theorem spine_forall2 {R : Rd} {sp : U32} {args : List CVal} {vs : List nbe.V}
    (hsp : Reads R .spine sp args) (hbvs : SpineHandles R sp vs) :
    List.Forall₂ (ReadsVal R) vs args := by
  cases hsp with
  | @spine _ nd0 vs0 _ hnd0 hvs0 hlen0 hall0 hreads0 =>
    obtain ⟨nd1, hnd1, hlen1, ha1⟩ := hbvs
    have hndEq : nd1 = nd0 := Option.some.inj (hnd1.symm.trans hnd0)
    subst hndEq
    have hvsEq : vs = vs0 := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < vs.length
      · have hk0 : k < vs0.length := by omega
        have h1 := ha1 k hk
        have h2 := hall0 k hk0
        have hEq : vs[k]'hk = vs0[k]'hk0 := Option.some.inj (h1.symm.trans h2)
        rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk0, hEq]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [hvsEq]
    exact List.forall₂_iff_get.mpr ⟨by omega, fun k hk1 hk2 => hreads0 k hk1⟩

private theorem forall₂_take {α β : Type} {P : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β}, List.Forall₂ P xs ys →
      List.Forall₂ P (xs.take n) (ys.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], .nil => by simp
  | n + 1, _ :: _, _ :: _, .cons hp hr => .cons hp (forall₂_take n hr)

private theorem joinList_allows_of_mem {Δ : Ctx} {H : nbe.V → LocalOrigin}
    {xs : List nbe.V} (hall : ∀ u ∈ xs, (H u).Allows Δ) :
    (LocalOrigin.joinList (xs.map H)).Allows Δ := by
  induction xs with
  | nil => trivial
  | cons y ys ihy =>
    simp only [List.map_cons, LocalOrigin.joinList]
    exact (LocalOrigin.join_allows_refines (hall y (.head _))
      (ihy (fun u hu => hall u (.tail _ hu)))).1

private theorem joinList_usable_of_mem {Δ : Ctx} {H : nbe.V → LocalOrigin}
    {xs : List nbe.V} (hall : ∀ u ∈ xs, (H u).Allows Δ) :
    ∀ u ∈ xs, UsableBy (LocalOrigin.joinList (xs.map H)) (H u) := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    have hxA : (H x).Allows Δ := hall x (.head _)
    have hxsA : ∀ u ∈ xs, (H u).Allows Δ := fun u hu => hall u (.tail _ hu)
    have hjlA : (LocalOrigin.joinList (xs.map H)).Allows Δ := joinList_allows_of_mem hxsA
    have hjr := LocalOrigin.join_allows_refines hxA hjlA
    intro u hu
    simp only [List.map_cons, LocalOrigin.joinList]
    rcases List.mem_cons.mp hu with rfl | htail
    · exact hjr.2.1
    · exact (ih hxsA u htail).trans hjr.2.2

private theorem spine_prefix_neutral_err {W G Δ} {en en' : nbe.Engine}
    {h : nbe.Head} {sp : U32} {start1 i : Usize} {pref : nbe.V}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {nd : nbe.Spine} {pos : Nat} {o : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hh : Reads (EngineRd en) .head h ch)
    (hcls : ∀ n ls cls, h = .Const n ls cls → W.ClassFits n cls)
    (hsp : Reads (EngineRd en) .spine sp args)
    (hbvs : SpineHandles (EngineRd en) sp vs)
    (hnd : en.s.spines.val[sp.val]? = some nd)
    (hstart : start1.val = nd.start.val)
    (hpos : pos < nd.len.val)
    (hi : i.val = start1.val + pos)
    (hoA : o.Allows Δ)
    (hheadUs : UsableBy o (headOrigin G (EngineRd en) h))
    (hheadCh : HeadChildrenUsable G (EngineRd en) h (headOrigin G (EngineRd en) h))
    (hargUs : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hbel : (CVal.neutral ch args).Below en.d.val)
    (hcall : (do
      let i1 ← lift (Usize.wrapping_add i 1#usize)
      let s7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V)
        en.s.spine_args { start := start1, «end» := i1 }
      let prefix_args ← smallvec.SmallVec.from_slice (ArrayT8.Insts.SmallvecArray nbe.V)
        nbe.V.Insts.CoreMarkerCopy s7
      let s8 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
        (ArrayT8.Insts.SmallvecArray nbe.V) prefix_args
      nbe.Engine.neutral_apply_slice en h 0#u32 s8) = ok (pref, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ValAt G' Δ (EngineRd en') en'.d pref := by
  obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s7, hs7, hcall⟩ := bind_eq_ok hcall
  obtain ⟨pa, hpa, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s8, hs8, hnas⟩ := bind_eq_ok hcall
  have hi1Val : i1.val = i.val + 1 := by
    obtain ⟨nd0, found, len, cells⟩ := hbvs
    rw [hnd] at found
    cases found
    have hcell := (List.getElem?_eq_some_iff.mp (cells pos (by omega))).1
    change nd.start.val + pos < en.s.spine_args.val.length at hcell
    rw [← Result.ok_injective hi1]
    apply usize_wrapping_succ_val i (by rw [hi, hstart]; exact hcell) en.s.spine_args.slice.property
  obtain ⟨_, _, hs7Val⟩ := vec_index_range_spec hs7
  have hs8Val : s8.val = vs.take (pos + 1) := by
    rw [smallvec_from_slice_v_val hpa hs8, hs7Val, hi1Val, hi, Nat.add_assoc, Nat.add_sub_cancel_left]
    obtain ⟨nd0, hnd0, hlen0, ha0⟩ := hbvs
    rw [hnd] at hnd0; cases hnd0
    apply List.ext_getElem?
    intro k
    by_cases hk : k < pos + 1
    · have hkLt : k < vs.length := by omega
      rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop,
        hstart, ha0 k hkLt, List.getElem?_eq_getElem hkLt]
    · have hge1 : ((en.s.spine_args.val.drop start1.val).take (pos + 1)).length ≤ k := by
        simp only [List.length_take]; omega
      have hge2 : (vs.take (pos + 1)).length ≤ k := by
        simp only [List.length_take]; omega
      rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
  have hextra : List.Forall₂ (ReadsVal (EngineRd en)) s8.val (args.take (pos + 1)) := by
    rw [hs8Val]
    exact forall₂_take (pos + 1) hforAll
  obtain ⟨hsp0, hbvs0⟩ : Reads (EngineRd en) .spine 0#u32 [] ∧ SpineHandles (EngineRd en) 0#u32 [] :=
    ⟨Reads.spine (vs := []) hinv.cache.spines0 rfl rfl (fun _ hk => nomatch hk) (fun _ hk => nomatch hk),
     ⟨{ start := 0#u32, len := 0#u32 }, hinv.cache.spines0, rfl, fun _ hk => nomatch hk⟩⟩
  have hallS8 : ∀ u ∈ s8.val, (G.handles.val u).Allows Δ := fun u hu =>
    hargUs u (List.mem_of_mem_take (hs8Val ▸ hu)) Δ hoA
  have hjlA : (LocalOrigin.joinList (s8.val.map G.handles.val)).Allows Δ := by
    have haux : ∀ xs : List nbe.V, (∀ u ∈ xs, (G.handles.val u).Allows Δ) →
        (LocalOrigin.joinList (xs.map G.handles.val)).Allows Δ := by
      intro xs
      induction xs with
      | nil => intro _; trivial
      | cons y ys ihy =>
        intro hall
        exact (LocalOrigin.join_allows_refines (hall y (.head _))
          (ihy (fun u hu => hall u (.tail _ hu)))).1
    exact haux s8.val hallS8
  have hcompat : ∀ u ∈ ([] : List nbe.V) ++ s8.val,
      UsableBy (((headOrigin G (EngineRd en) h).join (LocalOrigin.joinList (([] : List nbe.V).map G.handles.val))).join
        (LocalOrigin.joinList (s8.val.map G.handles.val))) (G.handles.val u) := by
    intro u hu
    simp only [List.nil_append, List.map_nil, LocalOrigin.joinList, LocalOrigin.join_independent_right] at hu ⊢
    exact (joinList_usable_of_mem hallS8 u hu).trans
      (LocalOrigin.join_allows_refines (hheadUs Δ hoA) hjlA).2.2
  obtain ⟨G', hp', hread', horig'⟩ := Inv.of_neutral_apply_slice hinv hh hsp0 hbvs0 hextra hcls hheadCh hcompat hnas
  refine ⟨G', hp', _, hread', ?_, ?_⟩
  · rw [hp'.sameD]
    cases hbel with
    | neutral hhd hargs =>
      exact .neutral hhd (fun x hx => hargs x (List.mem_of_mem_take (by simpa using hx)))
  · rw [horig']
    simp only [List.map_nil, LocalOrigin.joinList]
    exact (LocalOrigin.join_allows_refines
      (LocalOrigin.join_allows_refines (hheadUs Δ hoA) (by simp [LocalOrigin.Allows])).1
      hjlA).1

private theorem piRep_mono_origin {W : World} {G : Ghost} {R : Rd} {pi : nbe.Pi} {P : CVal}
    {o1 o2 : LocalOrigin} (Δ : Ctx) (hpiR : PiRep W G R pi P o1) (hUs : UsableBy o2 o1) :
    PiRep W G R pi P o2 := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpiR
    refine ⟨σ, henv, rfl, huE.trans hUs, ?_, ?_⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfd hf
      cases ho : o2 with
      | independent =>
        have hthis := hUs { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
    · intro hf
      obtain ⟨c0, hc0⟩ := hfb hf
      cases ho : o2 with
      | independent =>
        have hthis := hUs { Δ with context := c0 + 1 } (by simp [LocalOrigin.Allows, ho])
        rw [hc0] at hthis; change c0 + 1 = c0 at hthis; omega
      | dependent c1 => exact ⟨c1, rfl⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpiR
    exact ⟨d, σ, hsv, hpR, rfl, henv, huP.trans hUs⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpiR
    exact ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP.trans hUs⟩

private theorem piRep_mono_post {W : World} {G1 G2 : Ghost} {Δ : Ctx} {self1 self2 : nbe.Engine}
    {pi : nbe.Pi} {P : CVal} {o : LocalOrigin}
    (hp : EnginePost W G1 Δ self1 self2 G2) (hpiR : PiRep W G1 (EngineRd self1) pi P o) :
    PiRep W G2 (EngineRd self2) pi P o := by
  cases pi with
  | Term env1 d b =>
    obtain ⟨σ, henv, rfl, huE, hfd, hfb⟩ := hpiR
    exact ⟨σ, henv.mono hp.ext, rfl, by rw [hp.ghost.envOrigin henv]; exact huE, hfd, hfb⟩
  | Closure p env1 b =>
    obtain ⟨d, σ, hsv, hpR, rfl, henv, huP⟩ := hpiR
    exact ⟨d, σ, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩
  | Value p =>
    obtain ⟨d, D, env1, σ, b, hsv, hpR, rfl, henv, huP⟩ := hpiR
    exact ⟨d, D, env1, σ, b, hp.ext.vals _ _ hsv, hpR.mono hp.ext, rfl, henv.mono hp.ext,
      by rw [hp.ghost.valOrigin hpR]; exact huP⟩

private theorem spine_head_arg_us_post {W : World} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {h : nbe.Head} {ch : CHead} {vs : List nbe.V} {args : List CVal} {o : LocalOrigin}
    (hinv : Inv W G Δ en) (hp : EnginePost W G Δ en en' G')
    (hh : Reads (EngineRd en) .head h ch) (hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hheadUs : UsableBy o (headOrigin G (EngineRd en) h))
    (hheadCh : HeadChildrenUsable G (EngineRd en) h (headOrigin G (EngineRd en) h))
    (hargUs : ∀ u ∈ vs, UsableBy o (G.handles.val u)) :
    UsableBy o (headOrigin G' (EngineRd en') h) ∧
    HeadChildrenUsable G' (EngineRd en') h (headOrigin G' (EngineRd en') h) ∧
    ∀ u ∈ vs, UsableBy o (G'.handles.val u) := by
  have hhoEq : headOrigin G' (EngineRd en') h = headOrigin G (EngineRd en) h :=
    headOrigin_mono hp.ext hp.ghost (fun lid info hi0 => by
      obtain ⟨_, _, _, _, _, hsv0, _, _⟩ := hinv.localHead lid info hi0
      exact Option.isSome_iff_exists.mpr ⟨_, hsv0⟩) hh
  refine ⟨by rw [hhoEq]; exact hheadUs, by rw [hhoEq]; exact headChildrenUsable_mono hp.ghost hh hheadCh, ?_⟩
  · intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hkA : k < args.length := hforAll.length_eq ▸ hk
    have hru : ReadsVal (EngineRd en) (vs[k]'hk) (args[k]'hkA) :=
      List.Forall₂.getElem hforAll k hk hkA
    rw [hp.ghost.valOrigin hru]
    exact hargUs _ hu

private theorem spine_type_conv_true_ok {W : World} {G1 G2 G3 G4 : Ghost} {Δ : Ctx}
    {self1 self2 self3 self4 : nbe.Engine} {iter1 : core.ops.range.Range Usize}
    {pi : nbe.Pi} {a valD valTa : nbe.V} {P D ta arg : CVal} {o : LocalOrigin}
    (hp2 : EnginePost W G1 Δ self1 self2 G2) (hp3 : EnginePost W G2 Δ self2 self3 G3)
    (hp4 : EnginePost W G3 Δ self3 self4 G4)
    (hevD : Evidence W G2.locals o (.dom P D))
    (haUs2 : UsableBy o (G2.handles.val a))
    (hevTa : ScopedEvidence W G3 (G2.handles.val a) Δ.scope (.vtype .full arg ta))
    (hDUs3 : UsableBy o (G3.handles.val valD))
    (htaUs3 : UsableBy o (G3.handles.val valTa))
    (hconv : ConversionEvidence W G4.locals ((G3.handles.val valD).join (G3.handles.val valTa)) D ta) :
    ∃ G' self', Sum.inl (self4, iter1, pi) = (Sum.inl (self', iter1, pi) :
        Sum (nbe.Engine × core.ops.range.Range Usize × nbe.Pi) (core.result.Result nbe.V nbe.Fail × nbe.Engine)) ∧
      EnginePost W G1 Δ self1 self' G' ∧
      (true = true →
        ∃ D ta, Evidence W G'.locals o (.dom P D) ∧
          ScopedEvidence W G' o Δ.scope (.vtype .full arg ta) ∧
          ConversionEvidence W G'.locals o D ta) := by
  have hjoinRef : ((G3.handles.val valD).join (G3.handles.val valTa)).Refines o := fun Δ' hΔ' =>
    (LocalOrigin.join_allows_refines (hDUs3 Δ' hΔ') (htaUs3 Δ' hΔ')).1
  refine ⟨G4, self4, rfl, (hp2.trans hp3).trans hp4, fun _ => ⟨D, ta,
    Evidence.mono_locals (hp3.ghost.trans hp4.ghost hp3.ext).locals hevD, ?_, ?_⟩⟩
  · obtain ⟨info, hinfo, hder⟩ := hevTa.mono hp4.ghost.locals hp4.ghost.scopes
    exact ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
      hder Δ' hcur hp' hsc' hu' hpa' (haUs2 Δ' hΔ')⟩
  · exact fun Δ' hcur hΔ' => hconv Δ' hcur (hjoinRef Δ' hΔ')

private theorem spine_type_loop_done {W : World} {G G1 : Ghost} {Δ : Ctx}
    {en self1 : nbe.Engine} {check1 : Bool} {start : Nat} {ty : nbe.Ty}
    {ch : CHead} {args : List CVal} {tc : TyCode} {o : LocalOrigin}
    {r1 : core.result.Result nbe.V nbe.Fail}
    (hp1 : EnginePost W G Δ en self1 G1)
    (htcBel : ∀ k, (CVal.neutral ch args).Below k → tc.Below k)
    (htyUs : UsableBy o (tyOrigin W Δ G.handles ty))
    (hge : args.length ≤ start)
    (htyvOut : match (generalizing := false) r1 with
      | .Err f => FailureIn W G1 Δ self1 f
      | .Ok outV =>
        ∃ b, ReadsVal (EngineRd self1) outV b ∧ ScopedBy tc.Below b ∧
          UsableBy (tyOrigin W Δ G.handles ty) (G1.handles.val outV) ∧
          TyEvalEv W G1.locals (tyOrigin W Δ G.handles ty) tc b) :
    ∃ G', EnginePost W G Δ en self1 G' ∧
      match (generalizing := false) r1 with
      | .Err f => FailureIn W G' Δ self1 f
      | .Ok outV =>
        ∃ τ T, ReadsVal (EngineRd self1) outV τ ∧
          ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy o (G'.handles.val outV) ∧
          TyEvalEv W G'.locals o tc T ∧
          (if check1 = true then
            ScopedEvidence W G' o Δ.scope
              (.spine .full (.neutral ch (args.take start)) T (args.drop start) τ)
          else
            Evidence W G'.locals o
              (.spine .io (.neutral ch (args.take start)) T (args.drop start) τ)) := by
  refine ⟨G1, hp1, ?_⟩
  cases r1 with
  | Err _ => exact htyvOut
  | Ok outV =>
    obtain ⟨b, hbR, hscB, huB, htyEv⟩ := htyvOut
    have hdropNil : args.drop start = [] := List.drop_eq_nil_of_le hge
    refine ⟨b, b, hbR, fun k hk => hscB k (htcBel k hk), huB.trans htyUs, htyEv.mono_origin htyUs, ?_⟩
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdropNil]
      exact fun _ _ _ => .spineNil
    | true =>
      simp only [↓reduceIte]
      rw [hdropNil]
      exact ⟨⟨Δ.params, Δ.unsafe_, Δ.partial_⟩, hp1.inv.frame.scopeEntry, fun _ _ _ _ _ _ _ => .spineNil⟩

private theorem spine_type_loop_finish_one {W : World} {G1 G2 G3 G4 : Ghost} {Δ : Ctx}
    {self1 self2 self3 enOut : nbe.Engine} {check1 : Bool}
    {iter iter1 : core.ops.range.Range Usize} {a : nbe.V}
    {ch : CHead} {args : List CVal} {tc tcNext : TyCode} {T0 P : CVal} {o : LocalOrigin}
    {rOut : core.result.Result nbe.V nbe.Fail}
    (hposArgs : iter.start.val < args.length)
    (hiter1Start : iter1.start.val = iter.start.val + 1)
    (hp2 : EnginePost W G1 Δ self1 self2 G2) (hp3 : EnginePost W G2 Δ self2 self3 G3)
    (hp4 : EnginePost W G3 Δ self3 enOut G4)
    (hIsPi : IsPi P) (haUs2 : UsableBy o (G2.handles.val a))
    (htyEv0_o : TyEvalEv W G1.locals o tc T0)
    (hwh0_o : Evidence W G1.locals o (.whnf T0 P))
    (hchkEv : check1 = true →
      ∃ D ta, Evidence W G2.locals o (.dom P D) ∧
        ScopedEvidence W G2 o Δ.scope (.vtype .full (args[iter.start.val]'hposArgs) ta) ∧
        ConversionEvidence W G2.locals o D ta)
    (hinstBridge : ∀ L' T', LocalTable.Grows G3.locals L' →
      TyEvalEv W L' (o.join (G2.handles.val a)) tcNext T' →
      Evidence W L' (o.join (G2.handles.val a)) (.inst P (args[iter.start.val]'hposArgs) T'))
    (hrecOut : match (generalizing := false) rOut with
      | .Err f => FailureIn W G4 Δ enOut f
      | .Ok outV =>
        ∃ τ T', ReadsVal (EngineRd enOut) outV τ ∧
          ScopedBy (CVal.neutral ch args).Below τ ∧
          UsableBy o (G4.handles.val outV) ∧
          TyEvalEv W G4.locals o tcNext T' ∧
          (if check1 = true then
            ScopedEvidence W G4 o Δ.scope
              (.spine .full (.neutral ch (args.take iter1.start.val)) T' (args.drop iter1.start.val) τ)
          else
            Evidence W G4.locals o
              (.spine .io (.neutral ch (args.take iter1.start.val)) T' (args.drop iter1.start.val) τ))) :
    match (generalizing := false) rOut with
    | .Err f => FailureIn W G4 Δ enOut f
    | .Ok outV =>
      ∃ τ T, ReadsVal (EngineRd enOut) outV τ ∧
        ScopedBy (CVal.neutral ch args).Below τ ∧
        UsableBy o (G4.handles.val outV) ∧
        TyEvalEv W G4.locals o tc T ∧
        (if check1 = true then
          ScopedEvidence W G4 o Δ.scope
            (.spine .full (.neutral ch (args.take iter.start.val)) T (args.drop iter.start.val) τ)
        else
          Evidence W G4.locals o
            (.spine .io (.neutral ch (args.take iter.start.val)) T (args.drop iter.start.val) τ)) := by
  cases rOut with
  | Err _ => exact hrecOut
  | Ok outV =>
    obtain ⟨τ, T', houtR, hscτ, huτ, htyEv', hspEv⟩ := hrecOut
    have hjoinRef : (o.join (G2.handles.val a)).Refines o := fun Δ' hΔ' =>
      (LocalOrigin.join_allows_refines hΔ' (haUs2 Δ' hΔ')).1
    have htyEv'_join : TyEvalEv W G4.locals (o.join (G2.handles.val a)) tcNext T' :=
      htyEv'.mono_origin (fun Δ' hΔ' => LocalOrigin.join_allows_left hΔ')
    have hinstEv : Evidence W G4.locals o (.inst P (args[iter.start.val]'hposArgs) T') :=
      fun Δ' hcur hΔ' =>
        hinstBridge G4.locals T' hp4.ghost.locals htyEv'_join Δ' hcur (hjoinRef Δ' hΔ')
    have htyEv0_4 : TyEvalEv W G4.locals o tc T0 :=
      htyEv0_o.mono_locals ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals
    have hwh0_4 : Evidence W G4.locals o (.whnf T0 P) :=
      Evidence.mono_locals ((hp2.ghost.trans hp3.ghost hp2.ext).trans hp4.ghost (hp2.ext.trans hp3.ext)).locals hwh0_o
    have hdropEq : args.drop iter.start.val = (args[iter.start.val]'hposArgs) :: args.drop iter1.start.val := by
      rw [hiter1Start]; exact List.drop_eq_getElem_cons hposArgs
    have htakeEq : args.take iter1.start.val = args.take iter.start.val ++ [args[iter.start.val]'hposArgs] := by
      rw [hiter1Start]; exact List.take_succ_eq_append_getElem hposArgs
    have hsnocEq : (CVal.neutral ch (args.take iter.start.val)).snocApp (args[iter.start.val]'hposArgs) =
        CVal.neutral ch (args.take iter1.start.val) := by
      simp [CVal.snocApp, htakeEq]
    refine ⟨τ, T0, houtR, hscτ, huτ, htyEv0_4, ?_⟩
    cases check1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hspEv ⊢
      rw [hdropEq]
      intro Δ' hcur hΔ'
      exact .spineAppIO (hwh0_4 Δ' hcur hΔ') hIsPi (hinstEv Δ' hcur hΔ')
        (hsnocEq.symm ▸ hspEv Δ' hcur hΔ')
    | true =>
      simp only [↓reduceIte] at hspEv ⊢
      obtain ⟨D, ta, hdomEv, hvtEv, hconvEv⟩ := hchkEv rfl
      have hg24 : LocalTable.Grows G2.locals G4.locals :=
        (hp3.ghost.trans hp4.ghost hp3.ext).locals
      have hsc24 := (hp3.ghost.trans hp4.ghost hp3.ext).scopes
      obtain ⟨info, hinfo, hderSp⟩ := hspEv
      obtain ⟨infoVt, hinfoVt, hderVt⟩ := hvtEv.mono hg24 hsc24
      have hinfoEq : infoVt = info := Option.some.inj (hinfoVt.symm.trans hinfo)
      subst infoVt
      have hdom4 := Evidence.mono_locals hg24 hdomEv
      have hconv4 := ConversionEvidence.mono_locals hg24 hconvEv
      refine ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
      rw [hdropEq]
      have hvtD := hderVt Δ' hcur hp' hsc' hu' hpa' hΔ'
      rcases hconv4 Δ' hcur hΔ' with hlr | hrl
      · exact .spineAppFull (dir := true) (hwh0_4 Δ' hcur hΔ') hIsPi
          (hdom4 Δ' hcur hΔ') hvtD (fun _ => hlr) (fun hc0 => nomatch hc0)
          (hinstEv Δ' hcur hΔ') (hsnocEq.symm ▸ hderSp Δ' hcur hp' hsc' hu' hpa' hΔ')
      · exact .spineAppFull (dir := false) (hwh0_4 Δ' hcur hΔ') hIsPi
          (hdom4 Δ' hcur hΔ') hvtD (fun hc0 => nomatch hc0) (fun _ => hrl)
          (hinstEv Δ' hcur hΔ') (hsnocEq.symm ▸ hderSp Δ' hcur hp' hsc' hu' hpa' hΔ')

private theorem spine_arg_read {R : Rd} {sp : U32} {start1 pos i : Usize} {a : nbe.V}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {nd : nbe.Spine}
    (hbvs : SpineHandles R sp vs) (hforAll : List.Forall₂ (ReadsVal R) vs args)
    (hnd : R.s.spines.val[sp.val]? = some nd) (hstart : start1.val = nd.start.val)
    (hposNd : pos.val < nd.len.val)
    (hi : lift (Std.Usize.wrapping_add start1 pos) = ok i)
    (ha : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) R.s.spine_args i = ok a) :
    ∃ (hposVs : pos.val < vs.length) (hposArgs : pos.val < args.length),
      i.val = start1.val + pos.val ∧
      a = vs[pos.val]'hposVs ∧
      ReadsVal R a (args[pos.val]'hposArgs) ∧
      a ∈ vs ∧
      (∀ d, (CVal.neutral ch args).Below d → (args[pos.val]'hposArgs).Below d) := by
  obtain ⟨nd', hnd', hvsLen, hargsAt⟩ := hbvs
  have hndEq : nd' = nd := Option.some.inj (hnd'.symm.trans hnd)
  subst nd'
  have hposVs : pos.val < vs.length := by omega
  have hposArgs : pos.val < args.length := by rw [← hforAll.length_eq]; exact hposVs
  have hiVal : i.val = start1.val + pos.val := by
    rw [← Result.ok_injective hi]
    apply usize_wrapping_add_val
    have hentry := (List.getElem?_eq_some_iff.mp (hargsAt pos.val hposVs)).1
    change nd.start.val + pos.val < R.s.spine_args.val.length at hentry
    rw [hstart]
    exact (Nat.le_of_lt hentry).trans R.s.spine_args.slice.property
  have haEq : a = vs[pos.val]'hposVs := by
    have hget := vec_index_usize_eq ha
    rw [hiVal, hstart, hargsAt pos.val hposVs] at hget
    exact Option.some.inj hget.symm
  have haR : ReadsVal R a (args[pos.val]'hposArgs) := by
    rw [haEq]
    exact List.Forall₂.getElem hforAll pos.val hposVs hposArgs
  refine ⟨hposVs, hposArgs, hiVal, haEq, haR, haEq ▸ List.getElem_mem hposVs, fun d hd => ?_⟩
  cases hd with
  | neutral _ hargsD => exact hargsD _ (List.getElem_mem hposArgs)

private theorem spine_prefix_bind_ok {W : World} {G G1 : Ghost} {Δ : Ctx}
    {en self1 : nbe.Engine} {h : nbe.Head} {sp : U32} {start1 position i : Usize}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {o : LocalOrigin} {nd : nbe.Spine}
    {β : Type} {k : nbe.V → nbe.Engine → Result β} {v : β}
    (hinv : Inv W G Δ en) (hp1 : EnginePost W G Δ en self1 G1)
    (hh : Reads (EngineRd en) .head h ch)
    (hcls : ∀ n ls c, h = .Const n ls c → W.ClassFits n c)
    (hsp : Reads (EngineRd en) .spine sp args) (hbvs : SpineHandles (EngineRd en) sp vs)
    (hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hnd : en.s.spines.val[sp.val]? = some nd) (hstart : start1.val = nd.start.val)
    (hposNd : position.val < nd.len.val)
    (hi : lift (Std.Usize.wrapping_add start1 position) = ok i)
    (hiVal : i.val = start1.val + position.val)
    (hoA : o.Allows Δ) (hheadUs : UsableBy o (headOrigin G (EngineRd en) h))
    (hheadCh : HeadChildrenUsable G (EngineRd en) h (headOrigin G (EngineRd en) h))
    (hargUs : ∀ u ∈ vs, UsableBy o (G.handles.val u))
    (hbel : (CVal.neutral ch args).Below en.d.val)
    (hcall : (do
      let i1 ← lift (Std.Usize.wrapping_add start1 position)
      let i2 ← lift (Std.Usize.wrapping_add i1 1#usize)
      let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice nbe.V)
        self1.s.spine_args { start := start1, «end» := i2 }
      let pa ← smallvec.SmallVec.from_slice (ArrayT8.Insts.SmallvecArray nbe.V)
        nbe.V.Insts.CoreMarkerCopy s3
      let s4 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
        (ArrayT8.Insts.SmallvecArray nbe.V) pa
      let (pref, self3) ← nbe.Engine.neutral_apply_slice self1 h 0#u32 s4
      k pref self3) = ok v) :
    ∃ pref self3 G3, EnginePost W G1 Δ self1 self3 G3 ∧
      ValAt G3 Δ (EngineRd self3) self3.d pref ∧ k pref self3 = ok v := by
  obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
  cases (Result.ok_injective hi1).symm.trans (Result.ok_injective hi)
  obtain ⟨i2, hi2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨pa, hpa, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s4, hs4, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨pref, self3⟩, hnas, hk⟩ := bind_eq_ok hcall
  obtain ⟨hheadUs1, hheadCh1, hargUs1⟩ := spine_head_arg_us_post hinv hp1 hh hforAll hheadUs hheadCh hargUs
  obtain ⟨G3, hp3, hpv⟩ := spine_prefix_neutral_err (pref := pref) (en' := self3) hp1.inv
    (hh.mono hp1.ext) hcls (hsp.mono hp1.ext) (spineHandles_mono hp1.ext hbvs)
    (hp1.ext.spines _ _ hnd) hstart hposNd hiVal hoA hheadUs1 hheadCh1 hargUs1 (hp1.sameD.symm ▸ hbel)
    (by simp only [hi2, hs3, hpa, hs4, hnas, bind_ok])
  exact ⟨pref, self3, G3, hp3, hpv, hk⟩

private theorem spine_type_loop_finish_rec {W : World} {G G1 G2 G3 : Ghost} {Δ : Ctx}
    {en self1 self2 self3 : nbe.Engine} {h : nbe.Head} {sp : U32} {check1 : Bool}
    {t : nbe.V} {start len : U32} {start1 len1 : Usize} {tyNext : nbe.Ty}
    {iter iter1 : core.ops.range.Range Usize} {a : nbe.V}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e : env.Environment} {c : synthetic.Context} {e1 : env.Environment} {c1 : synthetic.Context}
    {ch : CHead} {args : List CVal} {vs : List nbe.V} {tc : TyCode} {T0 P : CVal}
    {o : LocalOrigin} {nd : nbe.Spine}
    {out : Sum (core.result.Result nbe.V nbe.Fail × nbe.Engine) (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    {fn : core.ops.range.Range Usize → nbe.Engine → nbe.Head → U32 → Bool → nbe.V →
      U32 → U32 → Usize → Usize → nbe.Ty →
      Slice scope_backend.PackedNode → Slice (Array U32 2#usize) → Slice env.DeclMeta →
      env.Environment → synthetic.Context → env.Environment → synthetic.Context →
      Result (Sum (core.result.Result nbe.V nbe.Fail × nbe.Engine) (core.result.Result nbe.V nbe.Fail × nbe.Engine))}
    (hLoop : SpineTypeLoopSpec W fn)
    (hinv : Inv W G Δ en) (hp1 : EnginePost W G Δ en self1 G1)
    (hp2 : EnginePost W G1 Δ self1 self2 G2) (hp3 : EnginePost W G2 Δ self2 self3 G3)
    (hh : Reads (EngineRd en) .head h ch)
    (hcls : ∀ n ls c, h = .Const n ls c → W.ClassFits n c)
    (hsp : Reads (EngineRd en) .spine sp args) (hbvs : SpineHandles (EngineRd en) sp vs)
    (hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args)
    (hnd : en.s.spines.val[sp.val]? = some nd) (hstart : start1.val = nd.start.val)
    (hend : iter.end.val = nd.len.val) (hlt : iter.start.val < iter.end.val)
    (hiter1Start : iter1.start.val = iter.start.val + 1) (hiter1End : iter1.end = iter.end)
    (hposArgs : iter.start.val < args.length)
    (hbel : (CVal.neutral ch args).Below en.d.val)
    (htcBel : ∀ k, (CVal.neutral ch args).Below k → tc.Below k)
    (haBel : ∀ k, (CVal.neutral ch args).Below k → (args[iter.start.val]'hposArgs).Below k)
    (hscP : ScopedBy tc.Below P) (hIsPi : IsPi P)
    (hoA : o.Allows Δ) (hheadUs : UsableBy o (headOrigin G (EngineRd en) h))
    (hheadCh : HeadChildrenUsable G (EngineRd en) h (headOrigin G (EngineRd en) h))
    (hargUs : ∀ u ∈ vs, UsableBy o (G.handles.val u)) (haUs2 : UsableBy o (G2.handles.val a))
    (htyEv0_o : TyEvalEv W G1.locals o tc T0) (hwh0_o : Evidence W G1.locals o (.whnf T0 P))
    (hchkEv : check1 = true →
      ∃ D ta, Evidence W G2.locals o (.dom P D) ∧
        ScopedEvidence W G2 o Δ.scope (.vtype .full (args[iter.start.val]'hposArgs) ta) ∧
        ConversionEvidence W G2.locals o D ta)
    (hpiaOut : ∃ tcNext, TyRep (EngineRd self3) tyNext tcNext ∧
      (∀ k, P.Below k → (args[iter.start.val]'hposArgs).Below k → tcNext.Below k) ∧
      UsableBy (o.join (G2.handles.val a)) (tyOrigin W Δ G3.handles tyNext) ∧
      tyAllows G3.handles Δ tyNext ∧
      ∀ L' T', LocalTable.Grows G3.locals L' →
        TyEvalEv W L' (o.join (G2.handles.val a)) tcNext T' →
        Evidence W L' (o.join (G2.handles.val a)) (.inst P (args[iter.start.val]'hposArgs) T'))
    (hcall : fn iter1 self3 h sp check1 t start len start1 len1 tyNext s s1 s2 e c e1 c1 = ok out) :
    match (generalizing := false) (match out with | .inl p => p | .inr p => p) with
    | (rOut, enOut) =>
      ∃ G', EnginePost W G Δ en enOut G' ∧
        match (generalizing := false) rOut with
        | .Err f => FailureIn W G' Δ enOut f
        | .Ok outV =>
          ∃ τ T, ReadsVal (EngineRd enOut) outV τ ∧
            ScopedBy (CVal.neutral ch args).Below τ ∧
            UsableBy o (G'.handles.val outV) ∧
            TyEvalEv W G'.locals o tc T ∧
            (if check1 = true then
              ScopedEvidence W G' o Δ.scope
                (.spine .full (.neutral ch (args.take iter.start.val)) T (args.drop iter.start.val) τ)
            else
              Evidence W G'.locals o
                (.spine .io (.neutral ch (args.take iter.start.val)) T (args.drop iter.start.val) τ)) := by
  have hp13 := (hp1.trans hp2).trans hp3
  obtain ⟨tcNext, htcNextR, htcNextBel, htyNextUs, htyNextA, hinstBridge⟩ := hpiaOut
  have hjoinRef : (o.join (G2.handles.val a)).Refines o := fun Δ' hΔ' =>
    (LocalOrigin.join_allows_refines hΔ' (haUs2 Δ' hΔ')).1
  obtain ⟨hheadUs3, hheadCh3, hargUs3⟩ := spine_head_arg_us_post hinv hp13 hh hforAll hheadUs hheadCh hargUs
  have htcNextBelFull : ∀ k, (CVal.neutral ch args).Below k → tcNext.Below k := fun k hk =>
    htcNextBel k (hscP k (htcBel k hk)) (haBel k hk)
  have hrec := hLoop hp3.inv (hh.mono hp13.ext) hcls
    (hsp.mono hp13.ext) (spineHandles_mono hp13.ext hbvs)
    ⟨nd, hp13.ext.spines _ _ hnd, hstart, hiter1End.symm ▸ hend⟩
    (hiter1End ▸ hiter1Start ▸ hlt) htcNextR (hp13.sameD ▸ hbel) htcNextBelFull hoA
    hheadUs3 hheadCh3 hargUs3 (htyNextUs.trans hjoinRef) htyNextA hcall
  cases out with
  | inl p =>
    rcases p with ⟨rOut, enOut⟩
    obtain ⟨G4, hp4, hrecOut⟩ := hrec
    exact ⟨G4, hp13.trans hp4, spine_type_loop_finish_one hposArgs hiter1Start hp2 hp3 hp4 hIsPi haUs2
      htyEv0_o hwh0_o hchkEv hinstBridge hrecOut⟩
  | inr p =>
    rcases p with ⟨rOut, enOut⟩
    obtain ⟨G4, hp4, hrecOut⟩ := hrec
    exact ⟨G4, hp13.trans hp4, spine_type_loop_finish_one hposArgs hiter1Start hp2 hp3 hp4 hIsPi haUs2
      htyEv0_o hwh0_o hchkEv hinstBridge hrecOut⟩

/-- Batch D step theorem for `nbe.Engine.spine_type_loop` on `Proof.Core`. -/
theorem spine_type_loop_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SpineTypeLoopSpec W (Proof.Core.spine_type_loop (Proof.Core.body fs)) := by
  rw [Proof.Core.spine_type_loop.eq_body]
  intro G Δ iter en h sp check1 t start len start1 len1 ty s s1 dm1 e c e1 c1
    ch args vs tc o out hinv hh hcls hsp hbvs hspNd hle htyR hbel htcBel hoA hheadUs hheadCh hargUs htyUs htyA hcall
  core_opaque dsimp only [Proof.Core.spine_type_loop.body] at hcall
  obtain ⟨⟨opt, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_usize_spec hnext
  obtain ⟨nd, hnd, hstart, hend⟩ := hspNd
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨a, ha, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r0, self1⟩, htypi, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, hposArgs, hiVal, _, haR, haMem, haBel⟩ :=
      spine_arg_read (R := EngineRd en) hbvs hforAll hnd hstart (by omega) hi ha
    obtain ⟨G1, hp1, htypiOut⟩ := hc.ty_pi hinv htyR (htcBel en.d.val hbel) htyA htypi
    have haOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
    have haUs1 : UsableBy o (G1.handles.val a) := haOrig1.symm ▸ hargUs a haMem
    obtain ⟨s2, hs2, hcall⟩ := bind_eq_ok hcall
    cases r0 with
    | Err failure =>
      cases Result.ok_injective hs2
      cases Result.ok_injective hcall
      exact ⟨G1, hp1, htypiOut⟩
    | Ok opi =>
    cases opi with
    | none =>
      obtain ⟨pref, self3, G3, hp3, hpv, hs2⟩ := spine_prefix_bind_ok hinv hp1 hh hcls hsp hbvs hforAll
        hnd hstart (by omega) hi hiVal hoA hheadUs hheadCh hargUs hbel hs2
      obtain ⟨e2, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨f, self4⟩, hdiag, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2
      cases Result.ok_injective hcall
      exact ⟨G3, (hp1.trans hp3).trans (EnginePost.of_diagnostic hp3.inv hdiag),
        diagnostic_failureOK (by simp only [KindAt, ExprAt]; exact hpv) hdiag⟩
    | some pi =>
      obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
      have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_mono_origin Δ hpiR htyUs
      have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
      have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
        hwh0 Δ' hcur (htyUs Δ' hΔ')
      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
      have hs3Spec :
          (∃ G2 self2, s3 = .inl (self2, iter1, pi) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            (check1 = true →
              ∃ D ta, Evidence W G2.locals o (.dom P D) ∧
                ScopedEvidence W G2 o Δ.scope (.vtype .full (args[iter.start.val]'hposArgs) ta) ∧
                ConversionEvidence W G2.locals o D ta)) ∨
          (∃ G2 rErr self2, s3 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
        cases check1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          cases Result.ok_injective hs3
          exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, fun hc0 => nomatch hc0⟩
        | true =>
          simp only [↓reduceIte] at hs3
          obtain ⟨⟨r1, self2⟩, hdom, hs3⟩ := bind_eq_ok hs3
          obtain ⟨G2, hp2, hdomOut⟩ := hc.pi_domain hp1.inv hpiR_o
            (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val hbel)) hoA hdom
          cases r1 with
          | Err e1 =>
            cases Result.ok_injective hs3
            exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩
          | Ok valD =>
            obtain ⟨D, hDR, hscD, huD, hevD⟩ := hdomOut
            obtain ⟨⟨r2, self3⟩, hchk, hs3⟩ := bind_eq_ok hs3
            have haUs2 : UsableBy o (G2.handles.val a) := by
              rw [hp2.ghost.valOrigin (haR.mono hp1.ext)]; exact haUs1
            obtain ⟨G3, hp3, hchkOut⟩ := hc.checked_type hp2.inv (haR.mono (hp1.ext.trans hp2.ext))
              (hp2.sameD ▸ hp1.sameD ▸ haBel en.d.val hbel) (haUs2 Δ hoA) hchk
            have hp23 := hp2.trans hp3
            cases r2 with
            | Err e2 =>
              cases Result.ok_injective hs3
              exact .inr ⟨G3, .Err e2, self3, rfl, hp23, e2, rfl, hchkOut⟩
            | Ok valTa =>
              obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hchkOut
              obtain ⟨⟨r3, self4⟩, hconv, hs3⟩ := bind_eq_ok hs3
              obtain ⟨s6, hs6, hs3⟩ := bind_eq_ok hs3
              have hDUs3 : UsableBy o (G3.handles.val valD) := by
                rw [hp3.ghost.valOrigin hDR]; exact huD
              have htaUs3 : UsableBy o (G3.handles.val valTa) := huTa.trans haUs2
              obtain ⟨G4, hp4, hconvOut⟩ := hc.conv_types hp3.inv (hDR.mono hp3.ext) htaR
                (hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸ hscD en.d.val (hscP en.d.val (htcBel en.d.val hbel)))
                (hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸ hscTa en.d.val (haBel en.d.val hbel))
                (hDUs3 Δ hoA) (htaUs3 Δ hoA) hconv
              have hp24 := hp23.trans hp4
              cases r3 with
              | Err e3 =>
                cases Result.ok_injective hs6
                cases Result.ok_injective hs3
                exact .inr ⟨G4, .Err e3, self4, rfl, hp24, e3, rfl, hconvOut⟩
              | Ok eqB =>
                cases eqB with
                | true =>
                  simp only [↓reduceIte] at hs6
                  cases Result.ok_injective hs6
                  cases Result.ok_injective hs3
                  exact .inl (spine_type_conv_true_ok hp2 hp3 hp4 hevD haUs2 hevTa hDUs3 htaUs3 (hconvOut rfl))
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs6
                  have hp14 := hp1.trans hp24
                  obtain ⟨pref, self5, G5, hp5, hpv, hs6⟩ := spine_prefix_bind_ok hinv hp14 hh hcls hsp hbvs hforAll
                    hnd hstart (by omega) hi hiVal hoA hheadUs hheadCh hargUs hbel hs6
                  obtain ⟨⟨f0, self6⟩, hdiag, hs6⟩ := bind_eq_ok hs6
                  cases Result.ok_injective hs6
                  cases Result.ok_injective hs3
                  have hty5 : TyAt G5 Δ (EngineRd self5) self5.d ty :=
                    TyAt.post (hp14.trans hp5) (TyAt.of_rep htyR (htcBel en.d.val hbel) htyA)
                  have hta5 : ValAt G5 Δ (EngineRd self5) self5.d valTa :=
                    ValAt.post (hp4.trans hp5) ⟨ta, htaR, hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸
                      hscTa en.d.val (haBel en.d.val hbel), htaUs3 Δ hoA⟩
                  exact .inr ⟨G5, .Err f0, self6, rfl,
                    (hp24.trans hp5).trans (EnginePost.of_diagnostic hp5.inv hdiag), f0, rfl,
                    diagnostic_failureOK (by simp only [KindAt, ExprAt]; exact ⟨hpv, hty5, hta5⟩) hdiag⟩
      rcases hs3Spec with ⟨G2, self2, rfl, hp2, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
      · have hp12 := hp1.trans hp2
        obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨r1, self3⟩, hpia, hs5⟩ := bind_eq_ok hs5
        have hpiR2 : PiRep W G2 (EngineRd self2) pi P o := piRep_mono_post hp2 hpiR_o
        have haUs2 : UsableBy o (G2.handles.val a) := by
          rw [hp12.ghost.valOrigin haR]; exact hargUs a haMem
        obtain ⟨G3, hp3, hpiaOut⟩ := hc.pi_apply hp2.inv hpiR2 (haR.mono hp12.ext)
          (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val hbel))
          (hp12.sameD ▸ haBel en.d.val hbel) hoA (haUs2 Δ hoA) hpia
        have hp13 := hp12.trans hp3
        cases r1 with
        | Err e2 =>
          cases Result.ok_injective hs5
          cases Result.ok_injective hs2
          cases Result.ok_injective hcall
          exact ⟨G3, hp13, hpiaOut⟩
        | Ok tyNext =>
          cases Result.ok_injective hs5
          cases Result.ok_injective hs2
          exact spine_type_loop_finish_rec (fn := Proof.Core.spine_type_loop fs)
            (t := t) (start := start) (len := len) (len1 := len1) (s := s) (s1 := s1) (s2 := dm1)
            (e := e) (c := c) (e1 := e1) (c1 := c1)
            hc.spine_type_loop hinv hp1 hp2 hp3 hh hcls hsp hbvs hforAll
            hnd hstart hend hlt hiter1Start hiter1End hposArgs hbel htcBel haBel hscP hpiR_o.isPi
            hoA hheadUs hheadCh hargUs haUs2 htyEv0_o hwh0_o hchkEv hpiaOut hcall
      · obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs5
        cases Result.ok_injective hs2
        cases Result.ok_injective hcall
        exact ⟨G2, hp1.trans hp2, hf2⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨⟨r1, self1⟩, htyv, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    obtain ⟨G1, hp1, htyvOut⟩ := hc.ty_value hinv htyR (htcBel en.d.val hbel) htyA htyv
    obtain ⟨nd', hnd', hvsLen, _⟩ := hbvs
    cases Option.some.inj (hnd'.symm.trans hnd)
    have hargsLen : args.length = iter.end.val := by rw [← hforAll.length_eq, hvsLen, hend]
    exact spine_type_loop_done hp1 htcBel htyUs (by omega) htyvOut

/-- Batch D step theorem for `nbe.Engine.spine_type` on `Proof.Core`. -/
theorem spine_type_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    SpineTypeSpec W (Proof.Core.spine_type (Proof.Core.body fs)) := by
  rw [Proof.Core.spine_type.eq_body]
  intro G Δ en en' h sp check1 ch args vs o r hinv hh hcls hsp hbvs hbel hoA hheadUs hheadCh hargUs hcall
  core_opaque dsimp only [Proof.Core.spine_type.body] at hcall
  obtain ⟨s0, hs0, hcall⟩ := bind_eq_ok hcall
  have hheadBel : (CVal.neutral ch []).Below en.d.val := by
    cases hbel with | neutral h1 _ => exact .neutral h1 (fun _ hm => nomatch hm)
  have hs0Spec :
      (∃ G1 self1 t1 T_hd, s0 = .inl (self1, t1, en.env, en.context) ∧
        EnginePost W G Δ en self1 G1 ∧
        ReadsVal (EngineRd self1) t1 T_hd ∧
        ScopedBy (CVal.neutral ch []).Below T_hd ∧
        UsableBy o (G1.handles.val t1) ∧
        (if check1 then ScopedEvidence W G1 o Δ.scope (.headTy .full ch T_hd)
         else Evidence W G1.locals o (.headTy .io ch T_hd))) ∨
      (∃ G1 rErr self1, s0 = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
        ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err) := by
    cases check1 with
    | true =>
      simp only [↓reduceIte] at hs0
      obtain ⟨⟨r1, self1⟩, hcht, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G1, hp1, hchtOut⟩ := hc.checked_head_type hinv hh hheadBel (hheadUs Δ hoA) hheadCh hcht
      cases r1 with
      | Err e1 =>
        cases Result.ok_injective hs0
        exact .inr ⟨G1, .Err e1, self1, rfl, hp1, e1, rfl, hchtOut⟩
      | Ok t1 =>
        cases Result.ok_injective hs0
        obtain ⟨T_hd, ht1R, hscT, huT, hevT⟩ := hchtOut
        refine .inl ⟨G1, self1, t1, T_hd, rfl, hp1, ht1R, hscT, huT.trans hheadUs, ?_⟩
        simp only [↓reduceIte]
        obtain ⟨info, hinfo, hder⟩ := hevT
        exact ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          hder Δ' hcur hp' hsc' hu' hpa' (hheadUs Δ' hΔ')⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs0
      obtain ⟨⟨r1, self1⟩, hht, hs0⟩ := bind_eq_ok hs0
      obtain ⟨G1, hp1, hhtOut⟩ := hc.head_type hinv hh hheadBel (hheadUs Δ hoA) hheadCh hht
      cases r1 with
      | Err e1 =>
        cases Result.ok_injective hs0
        exact .inr ⟨G1, .Err e1, self1, rfl, hp1, e1, rfl, hhtOut⟩
      | Ok t1 =>
        cases Result.ok_injective hs0
        obtain ⟨T_hd, ht1R, hscT, huT, hevT⟩ := hhtOut
        refine .inl ⟨G1, self1, t1, T_hd, rfl, hp1, ht1R, hscT, huT.trans hheadUs, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun Δ' hcur hΔ' => hevT Δ' hcur (hheadUs Δ' hΔ')
  rcases hs0Spec with ⟨G1, self1, t1, T_hd, rfl, hp1, ht1R, hscT, huT, hhdEv⟩ |
      ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf1⟩
  · simp only [lift, bind_ok] at hcall
    obtain ⟨nd, hnd, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s2, hloop, hcall⟩ := bind_eq_ok hcall
    have hndGet : self1.s.spines.val[sp.val]? = some nd := by
      have hg := vec_index_usize_eq hnd
      rw [cast_u32_usize_val] at hg; exact hg
    have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
    obtain ⟨hheadUs1, hheadCh1, hargUs1⟩ := spine_head_arg_us_post hinv hp1 hh hforAll hheadUs hheadCh hargUs
    have htcBel : ∀ k, (CVal.neutral ch args).Below k → (TyCode.val T_hd).Below k := by
      intro k hk
      cases hk with | neutral h1 _ => exact hscT k (.neutral h1 (fun _ hm => nomatch hm))
    have hrec := hc.spine_type_loop hp1.inv (hh.mono hp1.ext) hcls
      (hsp.mono hp1.ext) (spineHandles_mono hp1.ext hbvs)
      ⟨nd, hndGet, cast_u32_usize_val nd.start, cast_u32_usize_val nd.len⟩
      (Nat.zero_le _) (.val ht1R) (hp1.sameD ▸ hbel) htcBel hoA
      hheadUs1 hheadCh1 hargUs1 huT (huT Δ hoA) hloop
    have hrec' : ∃ G2, EnginePost W G1 Δ self1 en' G2 ∧
        match (generalizing := false) r with
        | .Err f => FailureIn W G2 Δ en' f
        | .Ok outV =>
          ∃ τ T0, ReadsVal (EngineRd en') outV τ ∧
            ScopedBy (CVal.neutral ch args).Below τ ∧
            UsableBy o (G2.handles.val outV) ∧
            TyEvalEv W G2.locals o (.val T_hd) T0 ∧
            (if check1 then ScopedEvidence W G2 o Δ.scope (.spine .full (.neutral ch []) T0 args τ)
             else Evidence W G2.locals o (.spine .io (.neutral ch []) T0 args τ)) := by
      cases s2 with
      | inl p =>
        cases Result.ok_injective hcall
        obtain ⟨G2, hp2, hrecOut⟩ := hrec
        refine ⟨G2, hp2, ?_⟩
        cases r with
        | Err _ => exact hrecOut
        | Ok outV =>
          obtain ⟨τ, T0, h1, h2, h3, h4, h5⟩ := hrecOut
          exact ⟨τ, T0, h1, h2, h3, h4, by simpa [UScalar.ofNatCore_val_eq] using h5⟩
      | inr p =>
        cases Result.ok_injective hcall
        obtain ⟨G2, hp2, hrecOut⟩ := hrec
        refine ⟨G2, hp2, ?_⟩
        cases r with
        | Err _ => exact hrecOut
        | Ok outV =>
          obtain ⟨τ, T0, h1, h2, h3, h4, h5⟩ := hrecOut
          exact ⟨τ, T0, h1, h2, h3, h4, by simpa [UScalar.ofNatCore_val_eq] using h5⟩
    obtain ⟨G2, hp2, hrecOut⟩ := hrec'
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => exact hrecOut
    | Ok outV =>
      obtain ⟨τ, T0, houtR, hscτ, huτ, htyEv0, hspEv⟩ := hrecOut
      change T0 = T_hd at htyEv0
      subst T0
      refine ⟨τ, houtR, hscτ, huτ, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hhdEv hspEv ⊢
        intro Δ' hcur hΔ'
        exact .vNeutral (Evidence.mono_locals hp2.ghost.locals hhdEv Δ' hcur hΔ')
          (by simpa [CHead.bare] using hspEv Δ' hcur hΔ')
      | true =>
        simp only [↓reduceIte] at hhdEv hspEv ⊢
        obtain ⟨info1, hinfo1, hder1⟩ := hhdEv.mono hp2.ghost.locals hp2.ghost.scopes
        obtain ⟨info2, hinfo2, hder2⟩ := hspEv
        have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
        subst info1
        refine ⟨info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
        exact .vNeutral (hder1 Δ' hcur hp' hsc' hu' hpa' hΔ')
          (by simpa [CHead.bare] using hder2 Δ' hcur hp' hsc' hu' hpa' hΔ')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G1, hp1, hf1⟩


/-! ### Twin replay of `spine_type_loop` and `spine_type` -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev spineTypeLoopMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type_loop.member

private theorem legal_of_call {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    {i} {x} {q mid : Cursor pureSignature} {w}
    (hq : AllReplies (LegalReply cl own) q) (hcall : cc i x q = ok (w, mid)) :
    AllReplies (LegalReply cl own) mid := by
  obtain ⟨_, rfl⟩ := hpre _ _ _ _ _ hcall
  exact allReplies_suffix hq

private noncomputable abbrev spineTypeCheckBody (self1 : nbe.Engine) (pi : nbe.Pi) (a : nbe.V)
    (afterConv : nbe.V → core.result.Result Bool nbe.Fail × nbe.Engine →
      Result (Sum (nbe.Engine × core.ops.range.Range Usize × nbe.Pi) (core.result.Result nbe.V nbe.Fail × nbe.Engine))) :=
  (MBody.call (σ := Leap.Host.Twin.signature)
      (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
      (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
      Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.index (self1, pi)).bind fun p1 =>
    core.result.Result.casesOn p1.1
      (fun val1 =>
        (MBody.call
            (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
            (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
            Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index (p1.2, a)).bind fun p2 =>
          core.result.Result.casesOn p2.1
            (fun val2 =>
              (MBody.call
                  (In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
                  (Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
                  Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index (p2.2, val1, val2)).bind fun p3 =>
                MBody.lift (afterConv val2 p3))
            (fun e => MBody.lift (ok (Sum.inr (core.result.Result.Err e, p2.2)))))
      (fun e => MBody.lift (ok (Sum.inr (core.result.Result.Err e, p1.2))))

private theorem spine_type_check_callsP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hPiDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, a, b)))
    {q1 q3 : Cursor pureSignature} (hq1 : AllReplies (LegalReply cl own) q1)
    {G G1 : Ghost} {Δ : Ctx} {en self1 : nbe.Engine}
    {iter1 : core.ops.range.Range Usize} {pi : nbe.Pi} {a : nbe.V}
    {ch : CHead} {args : List CVal} {tc : TyCode} {P arg : CVal} {o : LocalOrigin}
    {s3 : Sum (nbe.Engine × core.ops.range.Range Usize × nbe.Pi) (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    {afterConv : nbe.V → core.result.Result Bool nbe.Fail × nbe.Engine →
      Result (Sum (nbe.Engine × core.ops.range.Range Usize × nbe.Pi) (core.result.Result nbe.V nbe.Fail × nbe.Engine))}
    (hp1 : EnginePost W G Δ en self1 G1)
    (haR : ReadsVal (EngineRd en) a arg) (haUs1 : UsableBy o (G1.handles.val a))
    (hbel : (CVal.neutral ch args).Below en.d.val)
    (htcBel : ∀ k, (CVal.neutral ch args).Below k → tc.Below k)
    (haBel : ∀ k, (CVal.neutral ch args).Below k → arg.Below k)
    (hoA : o.Allows Δ) (hpiR_o : PiRep W G1 (EngineRd self1) pi P o) (hscP : ScopedBy tc.Below P)
    (hs3 : (spineTypeCheckBody self1 pi a afterConv).evalWith cc
      (spineTypeCheckBody self1 pi a afterConv).entry q1 = ok (s3, q3))
    (hAfter : ∀ {G2 G3 G4 : Ghost} {self2 self3 self4 : nbe.Engine}
      {valD valTa : nbe.V} {D ta : CVal} {r3 : core.result.Result Bool nbe.Fail},
      EnginePost W G1 Δ self1 self2 G2 → EnginePost W G2 Δ self2 self3 G3 →
      EnginePost W G3 Δ self3 self4 G4 →
      Evidence W G2.locals o (.dom P D) →
      UsableBy o (G2.handles.val a) →
      ReadsVal (EngineRd self3) valTa ta →
      ScopedBy arg.Below ta →
      ScopedEvidence W G3 (G2.handles.val a) Δ.scope (.vtype .full arg ta) →
      UsableBy o (G3.handles.val valD) →
      UsableBy o (G3.handles.val valTa) →
      (match (generalizing := false) r3 with
        | .Err f => FailureIn W G4 Δ self4 f
        | .Ok eqB => eqB = true → ConversionEvidence W G4.locals ((G3.handles.val valD).join (G3.handles.val valTa)) D ta) →
      afterConv valTa (r3, self4) = ok s3 →
      (∃ G' self', s3 = .inl (self', iter1, pi) ∧ EnginePost W G1 Δ self1 self' G' ∧
        (true = true →
          ∃ D ta, Evidence W G'.locals o (.dom P D) ∧
            ScopedEvidence W G' o Δ.scope (.vtype .full arg ta) ∧
            ConversionEvidence W G'.locals o D ta)) ∨
      (∃ G' rErr self', s3 = .inr (rErr, self') ∧ EnginePost W G1 Δ self1 self' G' ∧
        ∃ err, rErr = .Err err ∧ FailureIn W G' Δ self' err)) :
    (∃ G2 self2, s3 = .inl (self2, iter1, pi) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
      AllReplies (LegalReply cl own) q3 ∧
      (true = true →
        ∃ D ta, Evidence W G2.locals o (.dom P D) ∧
          ScopedEvidence W G2 o Δ.scope (.vtype .full arg ta) ∧
          ConversionEvidence W G2.locals o D ta)) ∨
    (∃ G2 rErr self2, s3 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
      ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
  dsimp only [spineTypeCheckBody] at hs3
  obtain ⟨⟨r1, self2⟩, q1a, hdom, hs3⟩ := bind_call_ok hs3
  have hq1a := legal_of_call hpre hq1 hdom
  obtain ⟨G2, hp2, hdomOut⟩ := hPiDomain q1 hq1 hp1.inv hpiR_o
    (hp1.sameD ▸ hscP en.d.val (htcBel en.d.val hbel)) hoA (atCursor_of hdom)
  cases r1 with
  | Err e1 =>
    obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
    cases Result.ok_injective hs3'
    exact .inr ⟨G2, .Err e1, self2, rfl, hp2, e1, rfl, hdomOut⟩
  | Ok valD =>
    obtain ⟨D, hDR, hscD, huD, hevD⟩ := hdomOut
    obtain ⟨⟨r2, self3⟩, q1b, hchk, hs3⟩ := bind_call_ok hs3
    have hq1b := legal_of_call hpre hq1a hchk
    have haUs2 : UsableBy o (G2.handles.val a) := by
      rw [hp2.ghost.valOrigin (haR.mono hp1.ext)]; exact haUs1
    obtain ⟨G3, hp3, hchkOut⟩ := hCheckedType q1a hq1a hp2.inv (haR.mono (hp1.ext.trans hp2.ext))
      (hp2.sameD ▸ hp1.sameD ▸ haBel en.d.val hbel) (haUs2 Δ hoA) (atCursor_of hchk)
    have hp23 := hp2.trans hp3
    cases r2 with
    | Err e2 =>
      obtain ⟨hs3', _⟩ := MBody.evalWith_lift_ok hs3
      cases Result.ok_injective hs3'
      exact .inr ⟨G3, .Err e2, self3, rfl, hp23, e2, rfl, hchkOut⟩
    | Ok valTa =>
      obtain ⟨ta, htaR, hscTa, huTa, hevTa⟩ := hchkOut
      obtain ⟨⟨r3, self4⟩, q1c, hconv, hs3⟩ := bind_call_ok hs3
      have hq1c := legal_of_call hpre hq1b hconv
      obtain ⟨hs3', hq3Eq⟩ := MBody.evalWith_lift_ok hs3
      subst hq3Eq
      have hDUs3 : UsableBy o (G3.handles.val valD) := by
        rw [hp3.ghost.valOrigin hDR]; exact huD
      have htaUs3 : UsableBy o (G3.handles.val valTa) := huTa.trans haUs2
      obtain ⟨G4, hp4, hconvOut⟩ := hConvTypes q1b hq1b hp3.inv (hDR.mono hp3.ext) htaR
        (hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸ hscD en.d.val (hscP en.d.val (htcBel en.d.val hbel)))
        (hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸ hscTa en.d.val (haBel en.d.val hbel))
        (hDUs3 Δ hoA) (htaUs3 Δ hoA) (atCursor_of hconv)
      rcases hAfter hp2 hp3 hp4 hevD haUs2 htaR hscTa hevTa hDUs3 htaUs3 hconvOut hs3' with
        ⟨G', self', hs3Eq, hp', hEv⟩ | hErr
      · exact .inl ⟨G', self', hs3Eq, hp', hq1c, hEv⟩
      · exact .inr hErr

-- The large loop tuple is projected through the recursive branch.
/-- `spine_type_loop_step` over the twin's pure member. -/
theorem spine_type_loop_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hTyPi : ∀ q, AllReplies (LegalReply cl own) q →
      TyPiSpec W (fun en t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_pi.index) q (en, t)))
    (hPiDomain : ∀ q, AllReplies (LegalReply cl own) q →
      PiDomainSpec W (fun en pi =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_domain.index) q (en, pi)))
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hConvTypes : ∀ q, AllReplies (LegalReply cl own) q →
      ConvTypesSpec W (fun en a b =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_types.index) q (en, a, b)))
    (hPiApply : ∀ q, AllReplies (LegalReply cl own) q →
      PiApplySpec W (fun en pi a =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_apply.index) q (en, pi, a)))
    (hTyValue : ∀ q, AllReplies (LegalReply cl own) q →
      TyValueSpec W (fun en t =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value.index) q (en, t)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      SpineTypeLoopSpec W (fun iter en h sp check1 t start len start1 len1 ty s s1 dm1 e c e1 c1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type_loop.index) q
          (iter, en, h, sp, check1, t, start, len, start1, len1, ty, s, s1, dm1, e, c, e1, c1))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      SpineTypeLoopSpec W (fun iter en h sp check1 t start len start1 len1 ty s s1 dm1 e c e1 c1 =>
        atCursor (fun arg => (spineTypeLoopMember arg).evalWith cc (spineTypeLoopMember arg).entry) q
          (iter, en, h, sp, check1, t, start, len, start1, len1, ty, s, s1, dm1, e, c, e1, c1)) := by
  intro q hleg G Δ iter en h sp check1 t start len start1 len1 ty s s1 dm1 e c e1 c1
    ch args vs tc o out hinv hh hcls hsp hbvs hspNd hle htyR hbel htcBel hoA hheadUs hheadCh hargUs htyUs htyA hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [spineTypeLoopMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type_loop.member.eq_body] at hcall
  dsimp only at hcall
  obtain ⟨⟨opt, iter1⟩, hnext, hcall⟩ := bind_lift_ok hcall
  obtain ⟨hnextSome, hnextNone⟩ := range_next_usize_spec hnext
  obtain ⟨nd, hnd, hstart, hend⟩ := hspNd
  have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨hoptSome, hiter1Start, hiter1End⟩ := hnextSome hlt
    subst hoptSome
    obtain ⟨i, hi, hcall⟩ := bind_lift_ok hcall
    obtain ⟨a, ha, hcall⟩ := bind_lift_ok hcall
    obtain ⟨⟨r0, self1⟩, q1, htypi, hcall⟩ := bind_call_ok hcall
    have hq1 := legal_of_call hpre hleg htypi
    obtain ⟨_, hposArgs, hiVal, _, haR, haMem, haBel⟩ :=
      spine_arg_read (R := EngineRd en) hbvs hforAll hnd hstart (by omega) hi ha
    obtain ⟨G1, hp1, htypiOut⟩ := hTyPi q hleg hinv htyR (htcBel en.d.val hbel) htyA (atCursor_of htypi)
    have haOrig1 : G1.handles.val a = G.handles.val a := hp1.ghost.valOrigin haR
    have haUs1 : UsableBy o (G1.handles.val a) := haOrig1.symm ▸ hargUs a haMem
    obtain ⟨s2, q2, hs2, hcall⟩ := MBody.evalWith_bind_ok hcall
    cases r0 with
    | Err failure =>
      obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
      cases Result.ok_injective hs2'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      exact ⟨G1, hp1, htypiOut⟩
    | Ok opi =>
    cases opi with
    | none =>
      obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
      obtain ⟨pref, self3, G3, hp3, hpv, hs2'⟩ := spine_prefix_bind_ok hinv hp1 hh hcls hsp hbvs hforAll
        hnd hstart (by omega) hi hiVal hoA hheadUs hheadCh hargUs hbel hs2'
      obtain ⟨e2, -, hs2'⟩ := bind_eq_ok hs2'
      obtain ⟨⟨f, self4⟩, hdiag, hs2'⟩ := bind_eq_ok hs2'
      cases Result.ok_injective hs2'
      obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
      cases Result.ok_injective hcall'
      exact ⟨G3, (hp1.trans hp3).trans (EnginePost.of_diagnostic hp3.inv hdiag),
        diagnostic_failureOK (by simp only [KindAt, ExprAt]; exact hpv) hdiag⟩
    | some pi =>
      obtain ⟨T0, P, hpiR, hscP, htyEv0, hwh0⟩ := htypiOut
      have hpiR_o : PiRep W G1 (EngineRd self1) pi P o := piRep_mono_origin Δ hpiR htyUs
      have htyEv0_o : TyEvalEv W G1.locals o tc T0 := htyEv0.mono_origin htyUs
      have hwh0_o : Evidence W G1.locals o (.whnf T0 P) := fun Δ' hcur hΔ' =>
        hwh0 Δ' hcur (htyUs Δ' hΔ')
      obtain ⟨s3, q3, hs3, hs2⟩ := MBody.evalWith_bind_ok hs2
      have hs3Spec :
          (∃ G2 self2, s3 = .inl (self2, iter1, pi) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            AllReplies (LegalReply cl own) q3 ∧
            (check1 = true →
              ∃ D ta, Evidence W G2.locals o (.dom P D) ∧
                ScopedEvidence W G2 o Δ.scope (.vtype .full (args[iter.start.val]'hposArgs) ta) ∧
                ConversionEvidence W G2.locals o D ta)) ∨
          (∃ G2 rErr self2, s3 = .inr (rErr, self2) ∧ EnginePost W G1 Δ self1 self2 G2 ∧
            ∃ err, rErr = .Err err ∧ FailureIn W G2 Δ self2 err) := by
        cases check1 with
        | false =>
          replace hs3 := (evalWith_dite_neg (p := (false = true)) (by decide)).symm.trans hs3
          obtain ⟨hs3', hq3Eq⟩ := MBody.evalWith_lift_ok hs3
          subst hq3Eq
          cases Result.ok_injective hs3'
          exact .inl ⟨G1, self1, rfl, EnginePost.refl hp1.inv, hq1, fun hc0 => nomatch hc0⟩
        | true =>
          replace hs3 := (evalWith_dite_pos (p := (true = true)) rfl).symm.trans hs3
          dsimp only at hs3
          exact spine_type_check_callsP hpre hPiDomain hCheckedType hConvTypes hq1 hp1
            haR haUs1 hbel htcBel haBel hoA hpiR_o hscP hs3 fun {G2 G3 G4 self2 self3 self4 valD valTa D ta r3} hp2 hp3 hp4 hevD haUs2 htaR hscTa hevTa hDUs3 htaUs3 hconvOut hs3' => by
              obtain ⟨s6, hs6, hs3'⟩ := bind_eq_ok hs3'
              have hp24 := (hp2.trans hp3).trans hp4
              cases r3 with
              | Err e3 =>
                cases Result.ok_injective hs6
                cases Result.ok_injective hs3'
                exact .inr ⟨_, .Err e3, _, rfl, hp24, e3, rfl, hconvOut⟩
              | Ok eqB =>
                cases eqB with
                | true =>
                  simp only [↓reduceIte] at hs6
                  cases Result.ok_injective hs6
                  cases Result.ok_injective hs3'
                  exact .inl (spine_type_conv_true_ok hp2 hp3 hp4 hevD haUs2 hevTa hDUs3 htaUs3 (hconvOut rfl))
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs6
                  have hp14 := hp1.trans hp24
                  obtain ⟨pref, self5, G5, hp5, hpv, hs6⟩ := spine_prefix_bind_ok hinv hp14 hh hcls hsp hbvs hforAll
                    hnd hstart (by omega) hi hiVal hoA hheadUs hheadCh hargUs hbel hs6
                  obtain ⟨⟨f0, self6⟩, hdiag, hs6⟩ := bind_eq_ok hs6
                  cases Result.ok_injective hs6
                  cases Result.ok_injective hs3'
                  have hty5 : TyAt G5 Δ (EngineRd self5) self5.d ty :=
                    TyAt.post (hp14.trans hp5) (TyAt.of_rep htyR (htcBel en.d.val hbel) htyA)
                  have hta5 : ValAt G5 Δ (EngineRd self5) self5.d _ :=
                    ValAt.post (hp4.trans hp5) ⟨_, htaR, hp3.sameD ▸ hp2.sameD ▸ hp1.sameD ▸
                      hscTa en.d.val (haBel en.d.val hbel), htaUs3 Δ hoA⟩
                  exact .inr ⟨G5, .Err f0, self6, rfl,
                    (hp24.trans hp5).trans (EnginePost.of_diagnostic hp5.inv hdiag), f0, rfl,
                    diagnostic_failureOK (by simp only [KindAt, ExprAt]; exact ⟨hpv, hty5, hta5⟩) hdiag⟩
      rcases hs3Spec with ⟨G2, self2, rfl, hp2, hq3, hchkEv⟩ | ⟨G2, rErr, self2, rfl, hp2, err, rfl, hf2⟩
      · have hp12 := hp1.trans hp2
        obtain ⟨s5, q5, hs5, hs2⟩ := MBody.evalWith_bind_ok hs2
        obtain ⟨⟨r1, self3⟩, q4, hpia, hs5⟩ := bind_call_ok hs5
        have hq4 := legal_of_call hpre hq3 hpia
        have hpiR2 : PiRep W G2 (EngineRd self2) pi P o := piRep_mono_post hp2 hpiR_o
        have haUs2 : UsableBy o (G2.handles.val a) := by
          rw [hp12.ghost.valOrigin haR]; exact hargUs a haMem
        obtain ⟨G3, hp3, hpiaOut⟩ := hPiApply q3 hq3 hp2.inv hpiR2 (haR.mono hp12.ext)
          (hp12.sameD ▸ hscP en.d.val (htcBel en.d.val hbel))
          (hp12.sameD ▸ haBel en.d.val hbel) hoA (haUs2 Δ hoA) (atCursor_of hpia)
        have hp13 := hp12.trans hp3
        cases r1 with
        | Err e2 =>
          obtain ⟨hs5', _⟩ := MBody.evalWith_lift_ok hs5
          cases Result.ok_injective hs5'
          obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
          cases Result.ok_injective hs2'
          obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
          cases Result.ok_injective hcall'
          exact ⟨G3, hp13, hpiaOut⟩
        | Ok tyNext =>
          obtain ⟨hs5', hq5Eq⟩ := MBody.evalWith_lift_ok hs5
          subst hq5Eq
          cases Result.ok_injective hs5'
          obtain ⟨hs2', hq2Eq⟩ := MBody.evalWith_lift_ok hs2
          subst hq2Eq
          cases Result.ok_injective hs2'
          dsimp only at hcall
          have hloopCall := MBody.evalWith_call_ok hcall
          exact spine_type_loop_finish_rec
            (fn := fun iter en h sp check1 t start len start1 len1 ty s s1 dm1 e c e1 c1 =>
              atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type_loop.index) q2
                (iter, en, h, sp, check1, t, start, len, start1, len1, ty, s, s1, dm1, e, c, e1, c1))
            (t := t) (start := start) (len := len) (len1 := len1) (s := s) (s1 := s1) (s2 := dm1)
            (e := e) (c := c) (e1 := e1) (c1 := c1)
            (hLoop q2 hq4) hinv hp1 hp2 hp3 hh hcls hsp hbvs hforAll
            hnd hstart hend hlt hiter1Start hiter1End hposArgs hbel htcBel haBel hscP hpiR_o.isPi
            hoA hheadUs hheadCh hargUs haUs2 htyEv0_o hwh0_o hchkEv hpiaOut (atCursor_of hloopCall)
      · obtain ⟨s5, q5, hs5, hs2⟩ := MBody.evalWith_bind_ok hs2
        obtain ⟨hs5', _⟩ := MBody.evalWith_lift_ok hs5
        cases Result.ok_injective hs5'
        obtain ⟨hs2', _⟩ := MBody.evalWith_lift_ok hs2
        cases Result.ok_injective hs2'
        obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
        cases Result.ok_injective hcall'
        exact ⟨G2, hp1.trans hp2, hf2⟩
  · have hge : iter.end.val ≤ iter.start.val := Nat.le_of_not_lt hlt
    have hnone := (hnextNone hge).1
    subst hnone
    obtain ⟨⟨r1, self1⟩, q1, htyv, hcall⟩ := bind_call_ok hcall
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    cases Result.ok_injective hcall'
    obtain ⟨G1, hp1, htyvOut⟩ := hTyValue q hleg hinv htyR (htcBel en.d.val hbel) htyA (atCursor_of htyv)
    obtain ⟨nd', hnd', hvsLen, _⟩ := hbvs
    cases Option.some.inj (hnd'.symm.trans hnd)
    have hargsLen : args.length = iter.end.val := by rw [← hforAll.length_eq, hvsLen, hend]
    exact spine_type_loop_done hp1 htcBel htyUs (by omega) htyvOut

private noncomputable abbrev spineTypeMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type.member

/-- `spine_type_step` over the twin's pure member. -/
theorem spine_type_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCheckedHeadType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedHeadTypeSpec W (fun en h =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_head_type.index) q (en, h)))
    (hHeadType : ∀ q, AllReplies (LegalReply cl own) q →
      HeadTypeSpec W (fun en h =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.head_type.index) q (en, h)))
    (hLoop : ∀ q, AllReplies (LegalReply cl own) q →
      SpineTypeLoopSpec W (fun iter en h sp check1 t start len start1 len1 ty s s1 dm1 e c e1 c1 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type_loop.index) q
          (iter, en, h, sp, check1, t, start, len, start1, len1, ty, s, s1, dm1, e, c, e1, c1))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      SpineTypeSpec W (fun en h sp check1 =>
        atCursor (fun arg => (spineTypeMember arg).evalWith cc (spineTypeMember arg).entry)
          q (en, h, sp, check1)) := by
  intro q hleg G Δ en en' h sp check1 ch args vs o r hinv hh hcls hsp hbvs hbel hoA hheadUs hheadCh hargUs hcall0
  obtain ⟨rest, hcall⟩ := of_atCursor hcall0
  dsimp only [spineTypeMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.spine_type.member.eq_body] at hcall
  obtain ⟨s0, q0, hs0, hcall⟩ := MBody.evalWith_bind_ok hcall
  have hheadBel : (CVal.neutral ch []).Below en.d.val := by
    cases hbel with | neutral h1 _ => exact .neutral h1 (fun _ hm => nomatch hm)
  have hs0Spec :
      (∃ G1 self1 t1 T_hd, s0 = .inl (self1, t1, en.env, en.context) ∧
        EnginePost W G Δ en self1 G1 ∧
        AllReplies (LegalReply cl own) q0 ∧
        ReadsVal (EngineRd self1) t1 T_hd ∧
        ScopedBy (CVal.neutral ch []).Below T_hd ∧
        UsableBy o (G1.handles.val t1) ∧
        (if check1 then ScopedEvidence W G1 o Δ.scope (.headTy .full ch T_hd)
         else Evidence W G1.locals o (.headTy .io ch T_hd))) ∨
      (∃ G1 rErr self1, s0 = .inr (rErr, self1) ∧ EnginePost W G Δ en self1 G1 ∧
        ∃ err, rErr = .Err err ∧ FailureIn W G1 Δ self1 err) := by
    cases check1 with
    | true =>
      rw [evalWith_dite_pos (p := (true = true)) rfl] at hs0
      obtain ⟨⟨r1, self1⟩, q1, hcht, hs0⟩ := bind_call_ok hs0
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hcht; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hchtOut⟩ := hCheckedHeadType q hleg hinv hh hheadBel (hheadUs Δ hoA) hheadCh (atCursor_of hcht)
      obtain ⟨hs0', hq0Eq⟩ := MBody.evalWith_lift_ok hs0
      subst hq0Eq
      cases r1 with
      | Err e1 =>
        cases Result.ok_injective hs0'
        exact .inr ⟨G1, .Err e1, self1, rfl, hp1, e1, rfl, hchtOut⟩
      | Ok t1 =>
        cases Result.ok_injective hs0'
        obtain ⟨T_hd, ht1R, hscT, huT, hevT⟩ := hchtOut
        refine .inl ⟨G1, self1, t1, T_hd, rfl, hp1, hq1, ht1R, hscT, huT.trans hheadUs, ?_⟩
        simp only [↓reduceIte]
        obtain ⟨info, hinfo, hder⟩ := hevT
        exact ⟨info, hinfo, fun Δ' hcur hp' hsc' hu' hpa' hΔ' =>
          hder Δ' hcur hp' hsc' hu' hpa' (hheadUs Δ' hΔ')⟩
    | false =>
      rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs0
      obtain ⟨⟨r1, self1⟩, q1, hht, hs0⟩ := bind_call_ok hs0
      have hq1 : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hht; exact allReplies_suffix hleg
      obtain ⟨G1, hp1, hhtOut⟩ := hHeadType q hleg hinv hh hheadBel (hheadUs Δ hoA) hheadCh (atCursor_of hht)
      obtain ⟨hs0', hq0Eq⟩ := MBody.evalWith_lift_ok hs0
      subst hq0Eq
      cases r1 with
      | Err e1 =>
        cases Result.ok_injective hs0'
        exact .inr ⟨G1, .Err e1, self1, rfl, hp1, e1, rfl, hhtOut⟩
      | Ok t1 =>
        cases Result.ok_injective hs0'
        obtain ⟨T_hd, ht1R, hscT, huT, hevT⟩ := hhtOut
        refine .inl ⟨G1, self1, t1, T_hd, rfl, hp1, hq1, ht1R, hscT, huT.trans hheadUs, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact fun Δ' hcur hΔ' => hevT Δ' hcur (hheadUs Δ' hΔ')
  rcases hs0Spec with ⟨G1, self1, t1, T_hd, rfl, hp1, hq0, ht1R, hscT, huT, hhdEv⟩ |
      ⟨G1, rErr, self1, rfl, hp1, err, rfl, hf1⟩
  · obtain ⟨isp, hisp, hcall⟩ := bind_lift_ok hcall
    obtain ⟨nd, hnd, hcall⟩ := bind_lift_ok hcall
    obtain ⟨ns, hns, hcall⟩ := bind_lift_ok hcall
    obtain ⟨nl, hnl, hcall⟩ := bind_lift_ok hcall
    have hnsVal : ns.val = nd.start.val := by
      rw [← Result.ok_injective hns]; exact cast_u32_usize_val nd.start
    have hnlVal : nl.val = nd.len.val := by
      rw [← Result.ok_injective hnl]; exact cast_u32_usize_val nd.len
    obtain ⟨s2, q2, hloop, hcall⟩ := bind_call_ok hcall
    obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    have hndGet : self1.s.spines.val[sp.val]? = some nd := by
      have hg := vec_index_usize_eq hnd
      rw [← Result.ok_injective hisp, cast_u32_usize_val] at hg; exact hg
    have hforAll : List.Forall₂ (ReadsVal (EngineRd en)) vs args := spine_forall2 hsp hbvs
    obtain ⟨hheadUs1, hheadCh1, hargUs1⟩ := spine_head_arg_us_post hinv hp1 hh hforAll hheadUs hheadCh hargUs
    have htcBel : ∀ k, (CVal.neutral ch args).Below k → (TyCode.val T_hd).Below k := by
      intro k hk
      cases hk with | neutral h1 _ => exact hscT k (.neutral h1 (fun _ hm => nomatch hm))
    have hrec := hLoop q0 hq0 hp1.inv (hh.mono hp1.ext) hcls
      (hsp.mono hp1.ext) (spineHandles_mono hp1.ext hbvs)
      ⟨nd, hndGet, hnsVal, hnlVal⟩
      (Nat.zero_le _) (.val ht1R) (hp1.sameD ▸ hbel) htcBel hoA
      hheadUs1 hheadCh1 hargUs1 huT (huT Δ hoA) (atCursor_of hloop)
    have hrec' : ∃ G2, EnginePost W G1 Δ self1 en' G2 ∧
        match (generalizing := false) r with
        | .Err f => FailureIn W G2 Δ en' f
        | .Ok outV =>
          ∃ τ T0, ReadsVal (EngineRd en') outV τ ∧
            ScopedBy (CVal.neutral ch args).Below τ ∧
            UsableBy o (G2.handles.val outV) ∧
            TyEvalEv W G2.locals o (.val T_hd) T0 ∧
            (if check1 then ScopedEvidence W G2 o Δ.scope (.spine .full (.neutral ch []) T0 args τ)
             else Evidence W G2.locals o (.spine .io (.neutral ch []) T0 args τ)) := by
      cases s2 with
      | inl p =>
        cases Result.ok_injective hcall'
        obtain ⟨G2, hp2, hrecOut⟩ := hrec
        refine ⟨G2, hp2, ?_⟩
        cases r with
        | Err _ => exact hrecOut
        | Ok outV =>
          obtain ⟨τ, T0, h1, h2, h3, h4, h5⟩ := hrecOut
          exact ⟨τ, T0, h1, h2, h3, h4, by simpa [UScalar.ofNatCore_val_eq] using h5⟩
      | inr p =>
        cases Result.ok_injective hcall'
        obtain ⟨G2, hp2, hrecOut⟩ := hrec
        refine ⟨G2, hp2, ?_⟩
        cases r with
        | Err _ => exact hrecOut
        | Ok outV =>
          obtain ⟨τ, T0, h1, h2, h3, h4, h5⟩ := hrecOut
          exact ⟨τ, T0, h1, h2, h3, h4, by simpa [UScalar.ofNatCore_val_eq] using h5⟩
    obtain ⟨G2, hp2, hrecOut⟩ := hrec'
    refine ⟨G2, hp1.trans hp2, ?_⟩
    cases r with
    | Err _ => exact hrecOut
    | Ok outV =>
      obtain ⟨τ, T0, houtR, hscτ, huτ, htyEv0, hspEv⟩ := hrecOut
      change T0 = T_hd at htyEv0
      subst T0
      refine ⟨τ, houtR, hscτ, huτ, ?_⟩
      cases check1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hhdEv hspEv ⊢
        intro Δ' hcur hΔ'
        exact .vNeutral (Evidence.mono_locals hp2.ghost.locals hhdEv Δ' hcur hΔ')
          (by simpa [CHead.bare] using hspEv Δ' hcur hΔ')
      | true =>
        simp only [↓reduceIte] at hhdEv hspEv ⊢
        obtain ⟨info1, hinfo1, hder1⟩ := hhdEv.mono hp2.ghost.locals hp2.ghost.scopes
        obtain ⟨info2, hinfo2, hder2⟩ := hspEv
        have hinfoEq : info1 = info2 := Option.some.inj (hinfo1.symm.trans hinfo2)
        subst info1
        refine ⟨info2, hinfo2, fun Δ' hcur hp' hsc' hu' hpa' hΔ' => ?_⟩
        exact .vNeutral (hder1 Δ' hcur hp' hsc' hu' hpa' hΔ')
          (by simpa [CHead.bare] using hder2 Δ' hcur hp' hsc' hu' hpa' hΔ')
  · obtain ⟨hcall', _⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
    exact ⟨G1, hp1, hf1⟩

end Layered.Nbe.Physical

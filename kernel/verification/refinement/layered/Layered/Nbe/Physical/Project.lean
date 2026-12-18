import Layered.Nbe.Physical.ApplySpine
import SessionTheory.ListLemmas
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L014_0

/-!
# Physical-Gate Proof 3: `project` (`Proof.Core.project`)

Proves `project_step`: under `CoreContract W fs`, the body of `nbe.Engine.project`
in the `Proof.Core` block satisfies `ProjectSpec W`, covering:
- `Val.Str` expansion via `string_constructor` + `whnf` (`Derives.strProj`) or unsupported
  fallback (`Derives.neutralProj`),
- Constructor projection with `never_zero = true` (`Derives.ctorProjNever`) and
  `never_zero = false` via `checked_type` + `projection_type` (`Derives.ctorProjChecked`),
- Stuck neutral projections (`Derives.neutralProj`),
- Non-structure error exit via `projection_error` with uniform `EnginePost.refl`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem field_index_val {params fields arity index offset : Usize}
    (h : lift (Usize.wrapping_add params index) = ok offset)
    (harity : arity.val = params.val + fields.val) (hlt : index.val < fields.val) :
    offset.val = params.val + index.val := by
  rw [← Result.ok_injective h]
  apply Leap.Refinement.Models.usize_wrapping_add_val
  have bound := arity.hBounds
  rw [harity] at bound
  simp only [Usize.max, Usize.numBits]
  omega

private def ProjectResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (s : nbe.V) (n i : U32) (vs : CVal) (r : core.result.Result nbe.V nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok out =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
        UsableBy (G.handles.val s) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr)

private theorem neutral_proj_ok {W G Δ} {en en' : nbe.Engine} {s out : nbe.V} {n i : U32}
    {vs : CVal}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hstuck : ProjStuck W vs n i.val)
    (hnp : nbe.Engine.neutral_proj en s n i = ok (out, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
        UsableBy (G.handles.val s) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr) := by
  obtain ⟨G', hp, hread', hGv'⟩ := hinv.of_neutral_proj hread hnp
  refine ⟨G', hp, .neutral (.proj n i.val vs) [], hread', fun _ hv => CVal.Below.neutral_proj hv,
    by rw [hGv']; exact LocalOrigin.Refines.refl _, fun Δ' _ _ => .neutralProj hstuck⟩

private theorem project_stage2 {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {vs : CVal}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hbel : vs.Below en.d.val)
    (hallow : (G.handles.val s).Allows Δ)
    (h : (do
      let v2 ← nbe.Engine.view en
      let v3 ← nbe.View.val v2 s
      match v3 with
      | nbe.Val.Neutral head sp =>
        match head with
        | nbe.Head.Const c _ c1 =>
          match c1 with
          | nbe.Class.Constructor =>
            let (r, self2) ← nbe.Engine.decl en c
            match r with
            | core.result.Result.Ok val =>
              match val.kind with
              | env.Kind.Constructor induct params fields =>
                if induct = n
                then
                  let i1 ← lift (UScalar.cast .Usize i)
                  if i1 < fields
                  then
                    let v4 ← nbe.Engine.view self2
                    let i2 ← nbe.View.spine_len v4 sp
                    let i3 ← lift (UScalar.cast .Usize i2)
                    let i4 ← nbe.add_arity params fields
                    if i3 = i4
                    then
                      let (r1, self3) ← nbe.Engine.never_zero self2 n
                      match r1 with
                      | core.result.Result.Ok val1 =>
                        if val1
                        then
                          let v5 ← nbe.Engine.view self3
                          let s3 ← nbe.View.args v5 sp
                          let i5 ← lift (UScalar.cast .Usize i)
                          let i6 ← lift (Std.Usize.wrapping_add params i5)
                          let v6 ← Slice.index_usize s3 i6
                          ok (core.result.Result.Ok v6, self3)
                        else
                          let (r2, self4) ← Proof.Core.checked_type fs self3 s
                          match r2 with
                          | core.result.Result.Ok val2 =>
                            let (r3, self5) ←
                              Proof.Core.projection_type fs self4 s val2 n i true
                            match r3 with
                            | core.result.Result.Ok _ =>
                              let v5 ← nbe.Engine.view self5
                              let s3 ← nbe.View.args v5 sp
                              let i5 ← lift (UScalar.cast .Usize i)
                              let i6 ← lift (Std.Usize.wrapping_add params i5)
                              let v6 ← Slice.index_usize s3 i6
                              ok (core.result.Result.Ok v6, self5)
                            | core.result.Result.Err _ => ok (r3, self5)
                          | core.result.Result.Err _ => ok (r2, self4)
                      | core.result.Result.Err e =>
                        ok (core.result.Result.Err e, self3)
                    else
                      let (v5, self3) ← nbe.Engine.neutral_proj self2 s n i
                      ok (core.result.Result.Ok v5, self3)
                  else
                    let (v4, self3) ← nbe.Engine.neutral_proj self2 s n i
                    ok (core.result.Result.Ok v4, self3)
                else
                  let (v4, self3) ← nbe.Engine.neutral_proj self2 s n i
                  ok (core.result.Result.Ok v4, self3)
              | _ =>
                let (v4, self3) ← nbe.Engine.neutral_proj self2 s n i
                ok (core.result.Result.Ok v4, self3)
            | core.result.Result.Err e => ok (core.result.Result.Err e, self2)
          | _ =>
            let (v4, self2) ← nbe.Engine.neutral_proj en s n i
            ok (core.result.Result.Ok v4, self2)
        | _ =>
          let (v4, self2) ← nbe.Engine.neutral_proj en s n i
          ok (core.result.Result.Ok v4, self2)
      | _ =>
        let (f, self2) ←
          nbe.Engine.projection_error en s n i (toStr
            "projection of a non-structure value")
        ok (core.result.Result.Err f, self2)) = ok (r, en')) :
    ProjectResult W G Δ en en' s n i vs r := by
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨vs, hread, hbel, hallow⟩
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  simp only at h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hv2 hv3
  cases v3 with
  | Neutral head sp =>
    cases hread with
    | @neutral _ _ _ _ args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
      have hargUs := (hinv.neuOrigin s head sp bvs hsv hbvs).2
      cases head with
      | Const c lvls c1 =>
        cases hh with
        | @const _ _ _ us hlvls =>
          cases c1 with
          | Constructor =>
            obtain ⟨⟨r0, en2⟩, hr0, h⟩ := bind_eq_ok h
            cases r0 with
            | Err e0 =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, (Inv.of_decl hinv hr0).1, FailureIn.of_plain (engine_decl_err hr0)⟩
            | Ok val =>
              obtain ⟨hen2, di, hdi, _, _, hkind, _, _⟩ := hinv.of_decl_ok hr0
              subst en2
              change (match val.kind with | env.Kind.Constructor _ _ _ => _ | _ => _) = ok (r, en') at h
              cases hk : val.kind with
              | Constructor induct params fields =>
                rw [hk] at hkind h
                dsimp only at h
                have hdiKind : di.kind = .Constructor induct params fields := hkind
                split at h
                · rename_i hindEq
                  subst induct
                  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
                  have hi1Val : i1.val = i.val := by
                    cases Result.ok_injective hi1; exact cast_u32_usize_val i
                  split at h
                  · rename_i hiLt
                    obtain ⟨vw4, hvw4, h⟩ := bind_eq_ok h
                    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
                    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
                    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
                    have hi2Val : i2.val = bvs.length := view_spine_len_spec hvw4 hbvs hi2
                    have hi3Val : i3.val = bvs.length := by
                      cases Result.ok_injective hi3
                      rw [cast_u32_usize_val]; exact hi2Val
                    have hi4Val : i4.val = params.val + fields.val := add_arity_val hi4
                    have hargsLen : args.length = bvs.length := (List.Forall₂.length_eq hforB).symm
                    split at h
                    · rename_i hlenEq
                      have hargsEq : args.length = params.val + fields.val := by
                        rw [hargsLen, ← hi3Val, hlenEq, hi4Val]
                      obtain ⟨⟨r1, self2⟩, hnz, h⟩ := bind_eq_ok h
                      obtain ⟨hpNZ, hnzOut⟩ := hinv.of_never_zero hnz
                      cases r1 with
                      | Err e0 =>
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G, hpNZ, FailureIn.of_plain (never_zero_err hnz)⟩
                      | Ok val1 =>
                        cases val1 with
                        | true =>
                          change (do
                            let v4 ← nbe.Engine.view self2
                            let s3 ← nbe.View.args v4 sp
                            let i5 ← lift (UScalar.cast .Usize i)
                            let i6 ← lift (Usize.wrapping_add params i5)
                            let v5 ← Slice.index_usize s3 i6
                            ok (core.result.Result.Ok v5, self2)) = ok (r, en') at h
                          obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                          obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                          obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                          obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          have hs3Val : s3.val = bvs :=
                            view_args_spec hv4 (hbvs.mono hpNZ.ext) hs3
                          have hi5Val : i5.val = i.val := by
                            cases Result.ok_injective hi5; exact cast_u32_usize_val i
                          have hi6Val : i6.val = params.val + i.val := by
                            rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                          have hgetB : bvs[params.val + i.val]? = some v5 := by
                            have hg := slice_index_usize_eq hv5
                            rw [hs3Val, hi6Val] at hg; exact hg
                          obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                          refine ⟨G, hpNZ, vr, hreadV5.mono hpNZ.ext,
                            fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                            hargUs v5 (List.mem_of_getElem? hgetB),
                            fun Δ' _ _ => .ctorProjNever hdi hdiKind hargsEq hgetA (hnzOut rfl)⟩
                        | false =>
                          change (do
                            let (r2, self3) ← Proof.Core.checked_type fs self2 s
                            match r2 with
                            | core.result.Result.Ok val2 => _
                            | core.result.Result.Err _ => _) = ok (r, en') at h
                          obtain ⟨⟨r2, self3⟩, hct, h⟩ := bind_eq_ok h
                          have hsRead2 : ReadsVal (EngineRd en) s (.neutral (.const c us .Constructor) args) :=
                            Reads.neutral hsv (.const hlvls) hspR
                          obtain ⟨G3, hp2', hctOut⟩ := hc.checked_type
                            hpNZ.inv (hsRead2.mono hpNZ.ext) (hpNZ.sameD.symm ▸ hbel) hallow hct
                          have hp2 := hpNZ.trans hp2'
                          cases r2 with
                          | Err e0 =>
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G3, hp2, hctOut⟩
                          | Ok val2 =>
                            obtain ⟨τA, hval2R, hscA, hval2Us, hscEv⟩ := hctOut
                            have hsOrig3 : G3.handles.val s = G.handles.val s :=
                              hp2.ghost.vals s _ hsv
                            obtain ⟨⟨r3, self4⟩, hpt, h⟩ := bind_eq_ok h
                            obtain ⟨G4, hp3, hptOut⟩ := hc.projection_type
                              hp2.inv (hsRead2.mono hp2.ext) hval2R
                              (hp2.sameD.symm ▸ hbel) (hp2.sameD.symm ▸ hscA _ hbel)
                              (hsOrig3 ▸ hallow) (hval2Us Δ hallow) hpt
                            have hp13 := hp2.trans hp3
                            cases r3 with
                            | Err e0 =>
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G4, hp13, hptOut⟩
                            | Ok tProj =>
                              obtain ⟨τP, _, _, _, hptEv⟩ := hptOut
                              obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                              obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                              obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                              obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                              obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              have hs3Val : s3.val = bvs :=
                                view_args_spec hv4 (hbvs.mono hp13.ext) hs3
                              have hi5Val : i5.val = i.val := by
                                cases Result.ok_injective hi5; exact cast_u32_usize_val i
                              have hi6Val : i6.val = params.val + i.val := by
                                rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                              have hgetB : bvs[params.val + i.val]? = some v5 := by
                                have hg := slice_index_usize_eq hv5
                                rw [hs3Val, hi6Val] at hg; exact hg
                              obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                              have hv5Orig : G4.handles.val v5 = G.handles.val v5 :=
                                hp13.ghost.valOrigin hreadV5
                              have hscEv4 := hscEv.mono hp3.ghost.locals hp3.ghost.scopes
                              obtain ⟨info', hsc', hscDer⟩ := hscEv4
                              simp only [↓reduceIte] at hptEv
                              obtain ⟨info2, hsc2, hptScDer⟩ := hptEv
                              have hinfoEq : info2 = info' := Option.some.inj (hsc2.symm.trans hsc')
                              subst hinfoEq
                              refine ⟨G4, hp13, vr, hreadV5.mono hp13.ext,
                                fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                                by rw [hv5Orig]; exact hargUs v5 (List.mem_of_getElem? hgetB), ?_⟩
                              intro Δ' hcur hΔ'
                              have hvtype : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  (.vtype .full _ τA) :=
                                hscDer (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  hcur rfl rfl rfl rfl (by
                                    cases h : G.handles.val s with
                                    | independent => trivial
                                    | dependent c => rw [h] at hΔ'; exact hΔ')
                              have hjoinAllows : ((G3.handles.val s).join (G3.handles.val val2)).Allows
                                  (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_) := by
                                rw [hsOrig3]
                                exact (LocalOrigin.join_allows_refines
                                  (by cases h : G.handles.val s with
                                      | independent => trivial
                                      | dependent c => rw [h] at hΔ'; exact hΔ')
                                  (hval2Us (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                    (by cases h : G.handles.val s with
                                        | independent => trivial
                                        | dependent c => rw [h] at hΔ'; exact hΔ'))).1
                              have hptDer : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  (.projType .full _ τA n i.val τP) :=
                                hptScDer (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  hcur rfl rfl rfl rfl hjoinAllows
                              exact .ctorProjChecked hdi hdiKind hargsEq hgetA hvtype hptDer
                    · rename_i hlenNe
                      obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                        ⟨di, hdi, fun n' p' f' hk' => by
                          rw [hdiKind] at hk'; cases hk'
                          right; left
                          intro hEq
                          apply hlenNe
                          apply UScalar.eq_of_val_eq
                          omega⟩
                      exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
                  · rename_i hiGe
                    obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                      ⟨di, hdi, fun n' p' f' hk' => by
                        rw [hdiKind] at hk'; cases hk'
                        simp only [UScalar.lt_equiv, hi1Val] at hiGe
                        right; right; omega⟩
                    exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
                · rename_i hindNe
                  obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                    ⟨di, hdi, fun n' p' f' hk' => by
                      rw [hdiKind] at hk'; cases hk'
                      left; exact hindNe⟩
                  exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
              | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ | Opaque =>
                rw [hk] at hkind h
                dsimp only at h
                obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                  ⟨di, hdi, fun _ _ _ hk' => by
                    rw [hkind] at hk'; cases hk'⟩
                exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
          | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
            obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) trivial hnp
      | Var _ _ | Local _ | Proj _ _ _ =>
        obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact neutral_proj_ok hinv (.neutral hsv hh hspR) (by cases hh; trivial) hnp
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨⟨f, self2⟩, hpe, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hpE, hfail⟩ := projection_error_spec hinv hpe
    exact ⟨G, hpE, hfail vs hread hbel hallow⟩

/-- Physical-gate step theorem for `nbe.Engine.project` on `Proof.Core`. -/
theorem project_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjectSpec W (Proof.Core.project (Proof.Core.body fs)) := by
  rw [Proof.Core.project.eq_body]
  intro G Δ en en' s n i vs r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.project.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hvw hv1
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases v1 with
  | Str e =>
    cases hread with
    | str hv =>
      rw [hsv] at hv; cases hv
      obtain ⟨⟨r0, self1⟩, hsc, hs1⟩ := bind_eq_ok hs1
      obtain ⟨G1, hp1, hscOut⟩ := hc.string_constructor hinv (.str hsv) hsc
      cases r0 with
      | Err e0 =>
        cases Result.ok_injective hs1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, hscOut⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨⟨v2, self2⟩, hnp, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.vals s _ hsv
          obtain ⟨G2, hp2, vr, hvr, hbel, hu2, hev2⟩ :=
            neutral_proj_ok hp1.inv ((Reads.str hsv).mono hp1.ext) hscOut hnp
          exact ⟨G2, hp1.trans hp2, vr, hvr, hbel, hsOrig1 ▸ hu2, hsOrig1 ▸ hev2⟩
        | some c =>
          obtain ⟨vc, hcRead, hclC, hGc, hscEv⟩ := hscOut
          obtain ⟨⟨r1, self2⟩, hwh, hs1⟩ := bind_eq_ok hs1
          obtain ⟨G2, hp2, hwhOut⟩ := hc.whnf
            hp1.inv hcRead (hclC _) (by rw [hGc]; trivial) hwh
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e0 =>
            cases Result.ok_injective hs1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G2, hp12, hwhOut⟩
          | Ok val1 =>
            cases Result.ok_injective hs1
            obtain ⟨vc', hval1R, hscW, huW, hwhEv⟩ := hwhOut
            have hval1Allow : (G2.handles.val val1).Allows Δ := by
              rw [hGc] at huW; exact huW Δ trivial
            obtain ⟨G3, hp3, hst2⟩ := project_stage2 hc hp2.inv hval1R (hscW _ (hclC _)) hval1Allow h
            refine ⟨G3, hp12.trans hp3, ?_⟩
            cases r with
            | Err _ => exact hst2
            | Ok out =>
              obtain ⟨vr, hvr, hscP, huP, hpEv⟩ := hst2
              have hclC' : Closed vc' := fun k => hscW k (hclC k)
              have huOut : UsableBy (G.handles.val s) (G3.handles.val out) := by
                rw [hGc] at huW
                exact (huP.trans huW).trans (LocalOrigin.Refines.independent _)
              refine ⟨vr, hvr, fun k _ => hscP k (hclC' k), huOut, ?_⟩
              intro Δ' hcur _
              have hscEv3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hscEv
              have hwhEv3 := Evidence.mono_locals hp3.ghost.locals (hGc ▸ hwhEv)
              exact .strProj (hscEv3 Δ' hcur trivial) (hwhEv3 Δ' hcur trivial)
                (hpEv Δ' hcur (huW Δ' (by rw [hGc]; trivial)))
    | sort hv | nat hv | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    cases Result.ok_injective hs1
    exact project_stage2 hc hinv hread hbel hallow h

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private abbrev ProjectIn := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
private abbrev ProjectOut := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
private abbrev ProjectRunResult := core.result.Result nbe.V nbe.Fail × nbe.Engine

/-- The stage-2 half of `nbe.Engine.project`'s member: the `Sum.inl` branch of the `Sum.casesOn`
in `Body.Kernel.nbe.Engine.project.member.eq_body`, named so the source's `project_stage2`
reasoning can be replayed over it. Proof structure only. -/
private noncomputable def projectStage2 (en : nbe.Engine) (val : nbe.V) (n i : U32) :
    Leap.Host.Occurrence.MBody Twin.signature (Fin 150)
      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
      (core.result.Result nbe.V nbe.Fail × nbe.Engine) :=
(Occurrence.MBody.lift en.view).bind fun a =>
  (Occurrence.MBody.lift (a.val val)).bind fun a =>
    Kernel.nbe.Val.casesOn a
      (fun a a_1 =>
        Kernel.nbe.Head.casesOn a
          (fun _ _ =>
            Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
          (fun _ =>
            Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
          (fun _ _ _ =>
            Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
          fun a _ a_3 =>
          Kernel.nbe.Class.casesOn a_3
            (Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
            (Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
            (Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
            (Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
            (Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
            ((Occurrence.MBody.ofBody (Twin.Body.Kernel.nbe.Engine.decl en a)).bind fun a =>
              Aeneas.Std.core.result.Result.casesOn a.1
                (fun a_4 =>
                  Kernel.env.Kind.casesOn a_4.kind
                    (Occurrence.MBody.lift do
                      let (v4, self3) ← a.2.neutral_proj val n i
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3))
                    (fun _ _ =>
                      Occurrence.MBody.lift do
                        let (v4, self3) ← a.2.neutral_proj val n i
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3))
                    (Occurrence.MBody.lift do
                      let (v4, self3) ← a.2.neutral_proj val n i
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3))
                    (fun _ _ _ _ _ _ _ _ _ =>
                      Occurrence.MBody.lift do
                        let (v4, self3) ← a.2.neutral_proj val n i
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3))
                    (fun a_5 a_6 a_7 =>
                      if _ : a_5 = n then
                        (Occurrence.MBody.lift
                              (Aeneas.Std.lift
                                (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.Usize i))).bind
                          fun a_8 =>
                          if _ : a_8 < a_7 then
                            (Occurrence.MBody.lift a.2.view).bind fun a_9 =>
                              (Occurrence.MBody.lift (a_9.spine_len a_1)).bind fun a_10 =>
                                (Occurrence.MBody.lift
                                      (Aeneas.Std.lift
                                        (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.Usize a_10))).bind
                                  fun a_11 =>
                                  (Occurrence.MBody.lift (Kernel.nbe.add_arity a_6 a_7)).bind fun a_12 =>
                                    if _ : a_11 = a_12 then
                                      (Occurrence.MBody.ofBody
                                            (Twin.Body.Kernel.nbe.Engine.never_zero a.2 n)).bind
                                        fun a =>
                                        Aeneas.Std.core.result.Result.casesOn a.1
                                          (fun a_13 =>
                                            if _ : a_13 = true then
                                              Occurrence.MBody.lift do
                                                let v5 ← a.2.view
                                                let s3 ← v5.args a_1
                                                let i5 ←
                                                  Aeneas.Std.lift
                                                      (Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.Usize
                                                        i)
                                                let i6 ← Aeneas.Std.lift (a_6.wrapping_add i5)
                                                let v6 ← s3.index_usize i6
                                                Aeneas.Std.Result.ok
                                                    (Aeneas.Std.core.result.Result.Ok v6, a.2)
                                            else
                                              (Occurrence.MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index (a.2, val)).bind fun a =>
                                                Aeneas.Std.core.result.Result.casesOn a.1
                                                  (fun a_14 =>
                                                    (Occurrence.MBody.call Twin.Body.Kernel.nbe.Engine.projection_type.index
                                                          (a.2, val, a_14, n, i, true)).bind
                                                      fun a =>
                                                      Occurrence.MBody.lift
                                                        (let (r3, self5) := a
                                                        match r3 with
                                                        | Aeneas.Std.core.result.Result.Ok _ => do
                                                          let v5 ← self5.view
                                                          let s3 ← v5.args a_1
                                                          let i5 ←
                                                            Aeneas.Std.lift
                                                                (Aeneas.Std.UScalar.cast
                                                                  Aeneas.Std.UScalarTy.Usize i)
                                                          let i6 ← Aeneas.Std.lift (a_6.wrapping_add i5)
                                                          let v6 ← s3.index_usize i6
                                                          Aeneas.Std.Result.ok
                                                              (Aeneas.Std.core.result.Result.Ok v6, self5)
                                                        | Aeneas.Std.core.result.Result.Err _ =>
                                                          Aeneas.Std.Result.ok (r3, self5)))
                                                  fun a_14 =>
                                                  Occurrence.MBody.lift
                                                    (Aeneas.Std.Result.ok
                                                      (Aeneas.Std.core.result.Result.Err a_14, a.2)))
                                          fun a_13 =>
                                          Occurrence.MBody.lift
                                            (Aeneas.Std.Result.ok
                                              (Aeneas.Std.core.result.Result.Err a_13, a.2))
                                    else
                                      Occurrence.MBody.lift do
                                        let (v5, self3) ← a.2.neutral_proj val n i
                                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v5, self3)
                          else
                            Occurrence.MBody.lift do
                              let (v4, self3) ← a.2.neutral_proj val n i
                              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3)
                      else
                        Occurrence.MBody.lift do
                          let (v4, self3) ← a.2.neutral_proj val n i
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3))
                    (fun _ _ _ _ _ _ _ =>
                      Occurrence.MBody.lift do
                        let (v4, self3) ← a.2.neutral_proj val n i
                        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3))
                    fun _ =>
                    Occurrence.MBody.lift do
                      let (v4, self3) ← a.2.neutral_proj val n i
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self3))
                fun a_4 =>
                Occurrence.MBody.lift (Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err a_4, a.2)))
            (Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2))
            (Occurrence.MBody.lift do
              let (v4, self2) ← en.neutral_proj val n i
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok v4, self2)))
      (fun _ _ _ =>
        Occurrence.MBody.lift do
          let (f, self2) ←
            en.projection_error val n i
                (Aeneas.Std.toStr "projection of a non-structure value")
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f, self2))
      (fun _ _ _ =>
        Occurrence.MBody.lift do
          let (f, self2) ←
            en.projection_error val n i
                (Aeneas.Std.toStr "projection of a non-structure value")
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f, self2))
      (fun _ _ _ =>
        Occurrence.MBody.lift do
          let (f, self2) ←
            en.projection_error val n i
                (Aeneas.Std.toStr "projection of a non-structure value")
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f, self2))
      (fun _ =>
        Occurrence.MBody.lift do
          let (f, self2) ←
            en.projection_error val n i
                (Aeneas.Std.toStr "projection of a non-structure value")
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f, self2))
      (fun _ =>
        Occurrence.MBody.lift do
          let (f, self2) ←
            en.projection_error val n i
                (Aeneas.Std.toStr "projection of a non-structure value")
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f, self2))
      (fun _ =>
        Occurrence.MBody.lift do
          let (f, self2) ←
            en.projection_error val n i
                (Aeneas.Std.toStr "projection of a non-structure value")
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f, self2))
      (Occurrence.MBody.lift do
        let (f, self2) ←
          en.projection_error val n i
              (Aeneas.Std.toStr "projection of a non-structure value")
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Err f, self2))

/-- The source's `project_stage2` replayed over the twin's `projectStage2` body. -/
private theorem projectStage2_spec {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hChecked : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (x1, x2)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (x1, x2, x3, x4, x5, x6)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.decl en n = ok out)
    (hNeverZero : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.never_zero en n = ok out)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {vs : CVal}
    {r : core.result.Result nbe.V nbe.Fail} {q : Cursor pureSignature}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hbel : vs.Below en.d.val)
    (hallow : (G.handles.val s).Allows Δ)
    (hq : AllReplies (LegalReply cl own) q)
    (h : atCursor (fun (_ : PUnit) => (projectStage2 en s n i).evalWith cc (projectStage2 en s n i).entry)
      q ⟨⟩ = ok (r, en')) :
    ProjectResult W G Δ en en' s n i vs r := by
  obtain ⟨rest, h⟩ := of_atCursor h
  have hsV : ValAt G Δ (EngineRd en) en.d s := ⟨vs, hread, hbel, hallow⟩
  obtain ⟨v2, hv2, h⟩ := bind_lift_ok h
  obtain ⟨v3, hv3, h⟩ := bind_lift_ok h
  obtain ⟨sl, _, _, hsv⟩ := view_val_spec hv2 hv3
  cases v3 with
  | Neutral head sp =>
    cases hread with
    | @neutral _ _ _ _ args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
      have hargUs := (hinv.neuOrigin s head sp bvs hsv hbvs).2
      cases head with
      | Const c lvls c1 =>
        dsimp only at h
        cases hh with
        | @const _ _ _ us hlvls =>
          cases c1 with
          | Constructor =>
            obtain ⟨⟨r0, en2⟩, q2, hr0T, afterDecl⟩ := bind_body_ok h
            have hr0 : nbe.Engine.decl en c = ok (r0, en2) := hDecl hinv hr0T hq
            have hq2 : AllReplies (LegalReply cl own) q2 := by
              obtain ⟨u, cut⟩ := body_prefix _ _ hr0T
              exact allReplies_suffix (cut ▸ hq)
            dsimp only at afterDecl
            cases r0 with
            | Err e0 =>
              dsimp only at afterDecl
              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok afterDecl
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, (Inv.of_decl hinv hr0).1, FailureIn.of_plain (engine_decl_err hr0)⟩
            | Ok val =>
              dsimp only at afterDecl
              obtain ⟨hen2, di, hdi, _, _, hkind, _, _⟩ := hinv.of_decl_ok hr0
              subst hen2
              cases hk : val.kind with
              | Constructor induct params fields =>
                rw [hk] at hkind afterDecl
                have hdiKind : di.kind = .Constructor induct params fields := hkind
                have h := afterDecl
                dsimp only at h
                by_cases hindEq : induct = n
                · replace h := (evalWith_dite_pos hindEq).symm.trans h
                  subst induct
                  obtain ⟨i1, hi1, h⟩ := bind_lift_ok h
                  have hi1Val : i1.val = i.val := by
                    cases Result.ok_injective hi1; exact cast_u32_usize_val i
                  by_cases hiLt : i1 < fields
                  · replace h := (evalWith_dite_pos hiLt).symm.trans h
                    obtain ⟨vw4, hvw4, h⟩ := bind_lift_ok h
                    obtain ⟨i2, hi2, h⟩ := bind_lift_ok h
                    obtain ⟨i3, hi3, h⟩ := bind_lift_ok h
                    obtain ⟨i4, hi4, h⟩ := bind_lift_ok h
                    have hi2Val : i2.val = bvs.length := view_spine_len_spec hvw4 hbvs hi2
                    have hi3Val : i3.val = bvs.length := by
                      cases Result.ok_injective hi3
                      rw [cast_u32_usize_val]; exact hi2Val
                    have hi4Val : i4.val = params.val + fields.val := add_arity_val hi4
                    have hargsLen : args.length = bvs.length := (List.Forall₂.length_eq hforB).symm
                    by_cases hlenEq : i3 = i4
                    · replace h := (evalWith_dite_pos hlenEq).symm.trans h
                      have hargsEq : args.length = params.val + fields.val := by
                        rw [hargsLen, ← hi3Val, hlenEq, hi4Val]
                      obtain ⟨⟨r1, self2⟩, q3, hnzT, h⟩ := bind_body_ok h
                      have hnz : nbe.Engine.never_zero en2 n = ok (r1, self2) := hNeverZero hinv hnzT hq2
                      have hq3 : AllReplies (LegalReply cl own) q3 := by
                        obtain ⟨u, cut⟩ := body_prefix _ _ hnzT
                        exact allReplies_suffix (cut ▸ hq2)
                      obtain ⟨hpNZ, hnzOut⟩ := hinv.of_never_zero hnz
                      dsimp only at h
                      cases r1 with
                      | Err e0 =>
                        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G, hpNZ, FailureIn.of_plain (never_zero_err hnz)⟩
                      | Ok val1 =>
                        dsimp only at h
                        cases val1 with
                        | true =>
                          replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
                          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                          obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                          obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                          obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                          obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                          obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                          have hs3Val : s3.val = bvs :=
                            view_args_spec hv4 (hbvs.mono hpNZ.ext) hs3
                          have hi5Val : i5.val = i.val := by
                            cases Result.ok_injective hi5; exact cast_u32_usize_val i
                          have hi6Val : i6.val = params.val + i.val := by
                            rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                          have hgetB : bvs[params.val + i.val]? = some v5 := by
                            have hg := slice_index_usize_eq hv5
                            rw [hs3Val, hi6Val] at hg; exact hg
                          obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                          refine ⟨G, hpNZ, vr, hreadV5.mono hpNZ.ext,
                            fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                            hargUs v5 (List.mem_of_getElem? hgetB),
                            fun Δ' _ _ => .ctorProjNever hdi hdiKind hargsEq hgetA (hnzOut rfl)⟩
                        | false =>
                          replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
                          obtain ⟨⟨r2, self3⟩, q4, hctT, h⟩ := bind_call_ok h
                          have hq4 : AllReplies (LegalReply cl own) q4 := by
                            obtain ⟨u, cut⟩ := hpre _ _ _ _ _ hctT
                            exact allReplies_suffix (cut ▸ hq3)
                          have hsRead2 : ReadsVal (EngineRd en2) s (.neutral (.const c us .Constructor) args) :=
                            Reads.neutral hsv (.const hlvls) hspR
                          obtain ⟨G3, hp2', hctOut⟩ := (hChecked q3 hq3)
                            hpNZ.inv (hsRead2.mono hpNZ.ext) (hpNZ.sameD.symm ▸ hbel) hallow (atCursor_of hctT)
                          have hp2 := hpNZ.trans hp2'
                          dsimp only at h
                          cases r2 with
                          | Err e0 =>
                            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            exact ⟨G3, hp2, hctOut⟩
                          | Ok val2 =>
                            obtain ⟨τA, hval2R, hscA, hval2Us, hscEv⟩ := hctOut
                            have hsOrig3 : G3.handles.val s = G.handles.val s :=
                              hp2.ghost.vals s _ hsv
                            obtain ⟨⟨r3, self4⟩, q5, hptT, h⟩ := bind_call_ok h
                            obtain ⟨G4, hp3, hptOut⟩ := (hProjType q4 hq4)
                              hp2.inv (hsRead2.mono hp2.ext) hval2R
                              (hp2.sameD.symm ▸ hbel) (hp2.sameD.symm ▸ hscA _ hbel)
                              (hsOrig3 ▸ hallow) (hval2Us Δ hallow) (atCursor_of hptT)
                            have hp13 := hp2.trans hp3
                            dsimp only at h
                            cases r3 with
                            | Err e0 =>
                              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              exact ⟨G4, hp13, hptOut⟩
                            | Ok tProj =>
                              obtain ⟨τP, _, _, _, hptEv⟩ := hptOut
                              obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                              obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                              obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
                              obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                              obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                              obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                              have hs3Val : s3.val = bvs :=
                                view_args_spec hv4 (hbvs.mono hp13.ext) hs3
                              have hi5Val : i5.val = i.val := by
                                cases Result.ok_injective hi5; exact cast_u32_usize_val i
                              have hi6Val : i6.val = params.val + i.val := by
                                rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                              have hgetB : bvs[params.val + i.val]? = some v5 := by
                                have hg := slice_index_usize_eq hv5
                                rw [hs3Val, hi6Val] at hg; exact hg
                              obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                              have hv5Orig : G4.handles.val v5 = G.handles.val v5 :=
                                hp13.ghost.valOrigin hreadV5
                              have hscEv4 := hscEv.mono hp3.ghost.locals hp3.ghost.scopes
                              obtain ⟨info', hsc', hscDer⟩ := hscEv4
                              simp only [↓reduceIte] at hptEv
                              obtain ⟨info2, hsc2, hptScDer⟩ := hptEv
                              have hinfoEq : info2 = info' := Option.some.inj (hsc2.symm.trans hsc')
                              subst hinfoEq
                              refine ⟨G4, hp13, vr, hreadV5.mono hp13.ext,
                                fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                                by rw [hv5Orig]; exact hargUs v5 (List.mem_of_getElem? hgetB), ?_⟩
                              intro Δ' hcur hΔ'
                              have hvtype : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  (.vtype .full _ τA) :=
                                hscDer (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  hcur rfl rfl rfl rfl (by
                                    cases h : G.handles.val s with
                                    | independent => trivial
                                    | dependent c => rw [h] at hΔ'; exact hΔ')
                              have hjoinAllows : ((G3.handles.val s).join (G3.handles.val val2)).Allows
                                  (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_) := by
                                rw [hsOrig3]
                                exact (LocalOrigin.join_allows_refines
                                  (by cases h : G.handles.val s with
                                      | independent => trivial
                                      | dependent c => rw [h] at hΔ'; exact hΔ')
                                  (hval2Us (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                    (by cases h : G.handles.val s with
                                        | independent => trivial
                                        | dependent c => rw [h] at hΔ'; exact hΔ'))).1
                              have hptDer : Derives W (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  (.projType .full _ τA n i.val τP) :=
                                hptScDer (Δ'.rescope info2.params Δ.scope info2.unsafe_ info2.partial_)
                                  hcur rfl rfl rfl rfl hjoinAllows
                              exact .ctorProjChecked hdi hdiKind hargsEq hgetA hvtype hptDer
                    · replace h := (evalWith_dite_neg hlenEq).symm.trans h
                      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                      obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                        ⟨di, hdi, fun n' p' f' hk' => by
                          rw [hdiKind] at hk'; cases hk'
                          right; left
                          intro hEq
                          apply hlenEq
                          apply UScalar.eq_of_val_eq
                          omega⟩
                      exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
                  · replace h := (evalWith_dite_neg hiLt).symm.trans h
                    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                    obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                      ⟨di, hdi, fun n' p' f' hk' => by
                        rw [hdiKind] at hk'; cases hk'
                        simp only [UScalar.lt_equiv, hi1Val] at hiLt
                        right; right; omega⟩
                    exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
                · replace h := (evalWith_dite_neg hindEq).symm.trans h
                  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
                  obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                    ⟨di, hdi, fun n' p' f' hk' => by
                      rw [hdiKind] at hk'; cases hk'
                      left; exact hindEq⟩
                  exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
              | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ | Opaque =>
                rw [hk] at hkind afterDecl
                obtain ⟨h, -⟩ := MBody.evalWith_lift_ok afterDecl
                obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                have hstuck : ProjStuck W (.neutral (.const c us .Constructor) args) n i.val :=
                  ⟨di, hdi, fun _ _ _ hk' => by
                    rw [hkind] at hk'; cases hk'⟩
                exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) hstuck hnp
          | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
            dsimp only at h
            obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
            obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact neutral_proj_ok hinv (.neutral hsv (.const hlvls) hspR) trivial hnp
      | Var _ | Local _ | Proj _ _ _ =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨⟨v4, self2⟩, hnp, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact neutral_proj_ok hinv (.neutral hsv hh hspR) (by cases hh; trivial) hnp
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
    obtain ⟨⟨f, self2⟩, hpe, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hpE, hfail⟩ := projection_error_spec hinv hpe
    exact ⟨G, hpE, hfail vs hread hbel hallow⟩

private noncomputable abbrev projectMember (p : nbe.Engine × nbe.V × U32 × U32) :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.project.member p

private noncomputable abbrev projectClassify (en : nbe.Engine) (val : nbe.V) (n i : U32)
    (value : nbe.Val) : MBody pureSignature _ ProjectIn ProjectOut
      ((nbe.Engine × nbe.V) ⊕ ProjectRunResult) :=
  let default := MBody.lift (ok (Sum.inl (en, val)))
  nbe.Val.casesOn value
    (fun _ _ => default)
    (fun _ _ _ => default)
    (fun _ _ _ => default)
    (fun _ _ _ => default)
    (fun _ => default)
    (fun _ => default)
    (fun _ =>
      (MBody.call Twin.Body.Kernel.nbe.Engine.string_constructor.index (en, val)).bind fun a =>
        core.result.Result.casesOn a.1
          (fun candidate =>
            Option.casesOn candidate
              (MBody.lift do
                let (v, self) ← a.2.neutral_proj val n i
                ok (Sum.inr (.Ok v, self)))
              (fun ctor =>
                (MBody.call Twin.Body.Kernel.nbe.Engine.whnf.index (a.2, ctor)).bind fun a =>
                  MBody.lift
                    (let (r, self) := a
                    match r with
                    | .Ok v => ok (Sum.inl (self, v))
                    | .Err _ => ok (Sum.inr (r, self)))))
          (fun e => MBody.lift (ok (Sum.inr (.Err e, a.2)))))
    default

private noncomputable abbrev projectContinue (n i : U32) :
    (nbe.Engine × nbe.V) ⊕ ProjectRunResult → MBody pureSignature _ ProjectIn ProjectOut ProjectRunResult :=
  fun result => Sum.casesOn result (fun ev => projectStage2 ev.1 ev.2 n i) (fun out => MBody.lift (ok out))

private theorem projectMember_eq (en : nbe.Engine) (v : nbe.V) (n i : U32) :
    projectMember (en, v, n, i) =
      (MBody.lift en.view).bind (fun view =>
        (MBody.lift (view.val v)).bind (fun val =>
          (projectClassify en v n i val).bind (projectContinue n i))) := by
  rw [projectMember, Twin.Body.Kernel.nbe.Engine.project.member.eq_body]
  dsimp only
  refine congrArg (fun next => (MBody.lift en.view).bind next) ?_
  funext view
  refine congrArg (fun next => (MBody.lift (view.val v)).bind next) ?_
  funext val
  refine congrArg₂ MBody.bind ?_ ?_
  · rfl
  · funext result
    cases result with
    | inr out => rfl
    | inl pair =>
      unfold projectContinue projectStage2
      rfl

/-- The project member preserves the physical gate and returns projection evidence on a legal run. -/
theorem project_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hChecked : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun x1 x2 => atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (x1, x2)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun x1 x2 x3 x4 x5 x6 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (x1, x2, x3, x4, x5, x6)))
    (hString : ∀ q, AllReplies (LegalReply cl own) q →
      StringCtorSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.string_constructor.index) q (en, v)))
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.decl en n = ok out)
    (hNeverZero : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.never_zero en n = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjectSpec W (fun en v n i =>
        atCursor (fun p => (projectMember p).evalWith cc (projectMember p).entry) q (en, v, n, i)) := by
  intro q hq G Δ en en' s n i vs r hinv hread hbel hallow run
  obtain ⟨rest, run⟩ := of_atCursor run
  rw [projectMember_eq] at run
  obtain ⟨view, hview, run⟩ := bind_lift_ok (v := en.view) run
  obtain ⟨val, hval, run⟩ := bind_lift_ok (v := view.val s) run
  obtain ⟨slot, _, _, hslot⟩ := view_val_spec hview hval
  have stageSpec := @projectStage2_spec W cl own cc hpre hChecked hProjType hDecl hNeverZero
  cases val with
  | Str text =>
    dsimp only [projectClassify] at run
    cases hread with
    | str hr =>
      rw [hslot] at hr; cases hr
      obtain ⟨stage, mid, stageRun, finish⟩ := MBody.evalWith_bind_ok run
      obtain ⟨⟨result, afterString⟩, q1, ctorRun, afterCtor⟩ := bind_call_ok stageRun
      have legal₁ : AllReplies (LegalReply cl own) q1 := by
        obtain ⟨front, cut⟩ := hpre _ _ _ _ _ ctorRun
        exact allReplies_suffix (cut ▸ hq)
      obtain ⟨G1, hp1, ctor⟩ := hString q hq hinv (.str hslot) (atCursor_of ctorRun)
      cases result with
      | Err e =>
        obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok afterCtor
        cases Result.ok_injective eq
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
        exact ⟨G1, hp1, ctor⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok afterCtor
          obtain ⟨⟨v2, self2⟩, hnp, eq⟩ := bind_eq_ok eq
          cases Result.ok_injective eq
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
          have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.vals s _ hslot
          obtain ⟨G2, hp2, vr, hvr, hbel, hu2, hev2⟩ :=
            neutral_proj_ok hp1.inv ((Reads.str hslot).mono hp1.ext) ctor hnp
          exact ⟨G2, hp1.trans hp2, vr, hvr, hbel, hsOrig1 ▸ hu2, hsOrig1 ▸ hev2⟩
        | some c =>
          obtain ⟨vc, hcRead, hclC, hGc, hscEv⟩ := ctor
          obtain ⟨⟨result, afterWhnf⟩, q2, whnfRun, afterWhnfRun⟩ := bind_call_ok afterCtor
          have legal₂ : AllReplies (LegalReply cl own) q2 := by
            obtain ⟨front, cut⟩ := hpre _ _ _ _ _ whnfRun
            exact allReplies_suffix (cut ▸ legal₁)
          obtain ⟨G2, hp2, hwhOut⟩ := hWhnf q1 legal₁
            hp1.inv hcRead (hclC _) (by rw [hGc]; trivial) (atCursor_of whnfRun)
          have hp12 := hp1.trans hp2
          cases result with
          | Err e =>
            obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok afterWhnfRun
            cases Result.ok_injective eq
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
            exact ⟨G2, hp12, hwhOut⟩
          | Ok val1 =>
            obtain ⟨eq, rfl⟩ := MBody.evalWith_lift_ok afterWhnfRun
            cases Result.ok_injective eq
            obtain ⟨vc', hval1R, hscW, huW, hwhEv⟩ := hwhOut
            have hval1Allow : (G2.handles.val val1).Allows Δ := by
              rw [hGc] at huW; exact huW Δ trivial
            dsimp only [projectContinue] at finish
            obtain ⟨G3, hp3, hst2⟩ := stageSpec hp2.inv hval1R (hscW _ (hclC _)) hval1Allow legal₂
              (atCursor_of (a := PUnit.unit) (fn := fun _ =>
                (projectStage2 afterWhnf val1 n i).evalWith cc (projectStage2 afterWhnf val1 n i).entry) finish)
            refine ⟨G3, hp12.trans hp3, ?_⟩
            cases r with
            | Err _ => exact hst2
            | Ok out =>
              obtain ⟨vr, hvr, hscP, huP, hpEv⟩ := hst2
              have hclC' : Closed vc' := fun k => hscW k (hclC k)
              have huOut : UsableBy (G.handles.val s) (G3.handles.val out) := by
                rw [hGc] at huW
                exact (huP.trans huW).trans (LocalOrigin.Refines.independent _)
              refine ⟨vr, hvr, fun k _ => hscP k (hclC' k), huOut, ?_⟩
              intro Δ' hcur _
              have hscEv3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hscEv
              have hwhEv3 := Evidence.mono_locals hp3.ghost.locals (hGc ▸ hwhEv)
              exact .strProj (hscEv3 Δ' hcur trivial) (hwhEv3 Δ' hcur trivial)
                (hpEv Δ' hcur (huW Δ' (by rw [hGc]; trivial)))
    | sort hv | nat hv | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hslot] at hv; cases hv
  | «Sort» _ | Nat _ | Neutral _ _ | Lam _ _ _ | Pi _ _ _ | LamType _ _ _ | Unused =>
    obtain ⟨stage, eq, finish⟩ := bind_lift_ok run
    cases Result.ok_injective eq
    dsimp only [projectContinue] at finish
    exact stageSpec hinv hread hbel hallow hq
      (atCursor_of (a := PUnit.unit) (fn := fun _ =>
        (projectStage2 en s n i).evalWith cc (projectStage2 en s n i).entry) finish)

end Layered.Nbe.Physical

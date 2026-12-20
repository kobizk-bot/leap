import Layered.Nbe.Physical.ApplySpine
import SessionTheory.ListLemmas
import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0

/-!
# Physical-Gate Proof 3: `try_project`, `project`, `step_proj`

Proves `try_project_step`, `project_step`, `step_proj_step` on `Proof.Core`, and their Twin
replays `try_project_stepP`, `project_stepP`, `step_proj_stepP`:
- `try_project`: `Val.Str` expansion via `string_constructor` + `whnf` (`Derives.strProj`),
  optional opaque `decl` check when `check_opaque = true`, constructor field selection
  (`Derives.ctorProjNever` / `Derives.ctorProjChecked`), internal-value guard on `LamType`/`Unused`,
  and `Ok none` with `ProjStuck` for all stuck receivers.
- `project`: calls `try_project` with `check_opaque = false` and wraps `Ok none` in
  `neutral_proj` (`Derives.neutralProj`).
- `step_proj`: reduces the receiver via `whnf`, optionally checks opaque `decl` if unchanged,
  calls `try_project` with `check_opaque = true`, and applies the spine via `apply_spine`
  (`Derives.stepProj`).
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

private def TryProjectResult (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (s : nbe.V) (n i : U32) (vs : CVal)
    (r : core.result.Result (Option nbe.V) nbe.Fail) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok none => ProjStuck W vs n i.val
    | .Ok (some out) =>
      ∃ vr, ReadsVal (EngineRd en') out vr ∧ ScopedBy vs.Below vr ∧
        UsableBy (G.handles.val s) (G'.handles.val out) ∧
        Evidence W G'.locals (G.handles.val s) (.project vs n i.val vr)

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

private theorem origin_join_refines_pr {a b o : LocalOrigin}
    (ha : a.Refines o) (hb : b.Refines o) : (a.join b).Refines o := by
  intro Δ' hΔ'
  exact (LocalOrigin.join_allows_refines (ha Δ' hΔ') (hb Δ' hΔ')).1

private theorem origin_joinList_refines_pr {os : List LocalOrigin} {o : LocalOrigin}
    (hos : ∀ x ∈ os, x.Refines o) : (LocalOrigin.joinList os).Refines o := by
  induction os with
  | nil => exact LocalOrigin.Refines.independent o
  | cons x xs ih =>
    exact origin_join_refines_pr (hos x (List.mem_cons_self ..))
      (ih (fun y hy => hos y (List.mem_cons_of_mem _ hy)))

private theorem try_project_stage2 {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs)
    {G Δ} {en en' : nbe.Engine} {s : nbe.V} {n i : U32} {checkOpaque : Bool} {vs : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hbel : vs.Below en.d.val)
    (hallow : (G.handles.val s).Allows Δ)
    (h : (do
      let v2 ← nbe.Engine.view en
      let v3 ← nbe.View.val v2 s
      match v3 with
      | nbe.Val.Neutral head sp =>
        let s3 : _root_.Sum nbe.Head ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine) ←
          if checkOpaque
          then
            match head with
            | nbe.Head.Const c l c1 =>
              do
              let s4 : _root_.Sum nbe.Class ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine) ←
                match c1 with
                | nbe.Class.Definition => ok (Sum.inl nbe.Class.Definition)
                | nbe.Class.Recursor => ok (Sum.inl nbe.Class.Recursor)
                | nbe.Class.QuotLift => ok (Sum.inl nbe.Class.QuotLift)
                | nbe.Class.QuotInd => ok (Sum.inl nbe.Class.QuotInd)
                | nbe.Class.QuotMk => ok (Sum.inl nbe.Class.QuotMk)
                | nbe.Class.Constructor => ok (Sum.inl nbe.Class.Constructor)
                | nbe.Class.Inductive => ok (Sum.inl nbe.Class.Inductive)
                | nbe.Class.Opaque =>
                  do
                  let (r0, self2) ← nbe.Engine.decl en c
                  match r0 with
                  | core.result.Result.Ok _ => ok (Sum.inr (core.result.Result.Ok none, self2))
                  | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self2))
              match s4 with
              | Sum.inl c2 => ok (Sum.inl (nbe.Head.Const c l c2))
              | Sum.inr p1 => ok (Sum.inr p1)
            | _ => ok (Sum.inl head)
          else ok (Sum.inl head)
        match s3 with
        | Sum.inl head1 =>
          match head1 with
          | nbe.Head.Const c _ c1 =>
            match c1 with
            | nbe.Class.Constructor =>
              let (r0, self2) ← nbe.Engine.decl en c
              match r0 with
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
                            let s4 ← nbe.View.args v5 sp
                            let i5 ← lift (UScalar.cast .Usize i)
                            let i6 ← lift (Std.Usize.wrapping_add params i5)
                            let v6 ← Slice.index_usize s4 i6
                            ok (core.result.Result.Ok (some v6), self3)
                          else
                            let (r2, self4) ← Proof.Core.checked_type fs self3 s
                            match r2 with
                            | core.result.Result.Ok val2 =>
                              let (r3, self5) ←
                                Proof.Core.projection_type fs self4 s val2 n i true
                              match r3 with
                              | core.result.Result.Ok _ =>
                                let v5 ← nbe.Engine.view self5
                                let s4 ← nbe.View.args v5 sp
                                let i5 ← lift (UScalar.cast .Usize i)
                                let i6 ← lift (Std.Usize.wrapping_add params i5)
                                let v6 ← Slice.index_usize s4 i6
                                ok (core.result.Result.Ok (some v6), self5)
                              | core.result.Result.Err e =>
                                ok (core.result.Result.Err e, self5)
                            | core.result.Result.Err e =>
                              ok (core.result.Result.Err e, self4)
                        | core.result.Result.Err e =>
                          ok (core.result.Result.Err e, self3)
                      else ok (core.result.Result.Ok none, self2)
                    else ok (core.result.Result.Ok none, self2)
                  else ok (core.result.Result.Ok none, self2)
                | _ => ok (core.result.Result.Ok none, self2)
              | core.result.Result.Err e => ok (core.result.Result.Err e, self2)
            | _ => ok (core.result.Result.Ok none, en)
          | _ => ok (core.result.Result.Ok none, en)
        | Sum.inr p1 => ok p1
      | _ =>
        let v4 ← nbe.Engine.view en
        let v5 ← nbe.View.val v4 s
        match v5 with
        | nbe.Val.LamType _ _ _ =>
          let (f, self2) ← nbe.Engine.fail_str en (toStr "projection of an internal value")
          ok (core.result.Result.Err f, self2)
        | nbe.Val.Unused =>
          let (f, self2) ← nbe.Engine.fail_str en (toStr "projection of an internal value")
          ok (core.result.Result.Err f, self2)
        | _ => ok (core.result.Result.Ok none, en)) = ok (r, en')) :
    TryProjectResult W G Δ en en' s n i vs r := by
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  obtain ⟨v3, hv3, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hv2 hv3
  cases v3 with
  | Neutral head sp =>
    cases hread with
    | @neutral _ _ _ _ args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
      have hargUs := (hinv.neuOrigin s head sp bvs hsv hbvs).2.1
      have h_prev := h; clear h
      obtain ⟨s3, hs3, h⟩ := bind_eq_ok h_prev; clear h_prev
      have hs3Cases :
          (s3 = Sum.inl head) ∨
          (∃ c lvls, head = .Const c lvls .Opaque ∧
            ∃ r0 self2, nbe.Engine.decl en c = ok (r0, self2) ∧
              match r0 with
              | .Ok _ => s3 = Sum.inr (.Ok none, self2)
              | .Err e => s3 = Sum.inr (.Err e, self2)) := by
        cases checkOpaque with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs3
          exact Or.inl (Result.ok_injective hs3).symm
        | true =>
          simp only [↓reduceIte] at hs3
          cases head with
          | Const c lvls c1 =>
            obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r0, self2⟩, hdecl, hs4⟩ := bind_eq_ok hs4
              cases r0 with
              | Ok v0 =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Ok v0, self2, hdecl, rfl⟩
              | Err e =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Err e, self2, hdecl, rfl⟩
            | Definition | Recursor | QuotLift | QuotInd | QuotMk | Constructor | Inductive =>
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              exact Or.inl rfl
          | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
            cases Result.ok_injective hs3; exact Or.inl rfl
      rcases hs3Cases with rfl | ⟨c, lvls, rfl, r0, self2, hdecl, hs3Eq⟩
      · cases head with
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
                have h : (match val.kind with
                  | env.Kind.Constructor induct params fields =>
                    if induct = n then
                      do
                      let i1 ← lift (UScalar.cast .Usize i)
                      if i1 < fields then
                        let v4 ← nbe.Engine.view en
                        let i2 ← nbe.View.spine_len v4 sp
                        let i3 ← lift (UScalar.cast .Usize i2)
                        let i4 ← nbe.add_arity params fields
                        if i3 = i4 then
                          let (r1, self3) ← nbe.Engine.never_zero en n
                          match r1 with
                          | core.result.Result.Ok val1 =>
                            if val1 then
                              let v5 ← nbe.Engine.view self3
                              let s4 ← nbe.View.args v5 sp
                              let i5 ← lift (UScalar.cast .Usize i)
                              let i6 ← lift (Std.Usize.wrapping_add params i5)
                              let v6 ← Slice.index_usize s4 i6
                              ok (core.result.Result.Ok (some v6), self3)
                            else
                              let (r2, self4) ← Proof.Core.checked_type fs self3 s
                              match r2 with
                              | core.result.Result.Ok val2 =>
                                let (r3, self5) ← Proof.Core.projection_type fs self4 s val2 n i true
                                match r3 with
                                | core.result.Result.Ok _ =>
                                  let v5 ← nbe.Engine.view self5
                                  let s4 ← nbe.View.args v5 sp
                                  let i5 ← lift (UScalar.cast .Usize i)
                                  let i6 ← lift (Std.Usize.wrapping_add params i5)
                                  let v6 ← Slice.index_usize s4 i6
                                  ok (core.result.Result.Ok (some v6), self5)
                                | core.result.Result.Err e => ok (core.result.Result.Err e, self5)
                              | core.result.Result.Err e => ok (core.result.Result.Err e, self4)
                          | core.result.Result.Err e => ok (core.result.Result.Err e, self3)
                        else ok (core.result.Result.Ok none, en)
                      else ok (core.result.Result.Ok none, en)
                    else ok (core.result.Result.Ok none, en)
                  | _ => ok (core.result.Result.Ok none, en)) = ok (r, en') := h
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
                            obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
                            obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                            obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                            obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                            obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                            have hs4Val : s4.val = bvs :=
                              view_args_spec hv4 (hbvs.mono hpNZ.ext) hs4
                            have hi5Val : i5.val = i.val := by
                              cases Result.ok_injective hi5; exact cast_u32_usize_val i
                            have hi6Val : i6.val = params.val + i.val := by
                              rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                            have hgetB : bvs[params.val + i.val]? = some v5 := by
                              have hg := slice_index_usize_eq hv5
                              rw [hs4Val, hi6Val] at hg; exact hg
                            obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                            refine ⟨G, hpNZ, vr, hreadV5.mono hpNZ.ext,
                              fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                              hargUs v5 (List.mem_of_getElem? hgetB),
                              fun Δ' _ _ => .ctorProjNever hdi hdiKind hargsEq hgetA (hnzOut rfl)⟩
                          | false =>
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
                                obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
                                obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
                                obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
                                obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                                have hs4Val : s4.val = bvs :=
                                  view_args_spec hv4 (hbvs.mono hp13.ext) hs4
                                have hi5Val : i5.val = i.val := by
                                  cases Result.ok_injective hi5; exact cast_u32_usize_val i
                                have hi6Val : i6.val = params.val + i.val := by
                                  rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                                have hgetB : bvs[params.val + i.val]? = some v5 := by
                                  have hg := slice_index_usize_eq hv5
                                  rw [hs4Val, hi6Val] at hg; exact hg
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
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                        exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                          rw [hdiKind] at hk'; cases hk'
                          right; left; intro hEq; apply hlenNe; apply UScalar.eq_of_val_eq; omega⟩
                    · rename_i hiGe
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                      exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                        rw [hdiKind] at hk'; cases hk'
                        simp only [UScalar.lt_equiv, hi1Val] at hiGe; right; right; omega⟩
                  · rename_i hindNe
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                    exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                      rw [hdiKind] at hk'; cases hk'; left; exact hindNe⟩
                | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ | Opaque =>
                  rw [hk] at hkind h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
                  exact ⟨G, EnginePost.refl hinv, di, hdi, fun _ _ _ hk' => by rw [hkind] at hk'; cases hk'⟩
            | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
        | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G, EnginePost.refl hinv, by cases hh; trivial⟩
      · cases hh with
        | const _ =>
          cases r0 with
          | Ok _ =>
            dsimp only at hs3Eq
            rw [hs3Eq] at h
            dsimp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, trivial⟩
          | Err e =>
            dsimp only at hs3Eq
            rw [hs3Eq] at h
            dsimp only at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ =>
    obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
    obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
    rw [hsv] at hsv5; cases hsv5
    have hst : ProjStuck W vs n i.val := by
      cases hread with
      | neutral hv _ _ | lamType hv _ _ | unused hv => rw [hsv] at hv; cases hv
      | _ => trivial
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.refl hinv, hst⟩
  | LamType _ _ _ | Unused =>
    obtain ⟨v4, hv4, h⟩ := bind_eq_ok h
    obtain ⟨v5, hv5, h⟩ := bind_eq_ok h
    obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
    rw [hsv] at hsv5; cases hsv5
    obtain ⟨⟨f, self2⟩, hfs, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩

/-- Physical-gate step theorem for `nbe.Engine.try_project` on `Proof.Core`. -/
theorem try_project_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    TryProjectSpec W (Proof.Core.try_project (Proof.Core.body fs)) := by
  rw [Proof.Core.try_project.eq_body]
  intro G Δ en en' s n i checkOpaque vs r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.try_project.body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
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
          cases Result.ok_injective hs1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, trivial⟩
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
            obtain ⟨G3, hp3, hst2⟩ := try_project_stage2 hc hp2.inv hval1R (hscW _ (hclC _)) hval1Allow h
            refine ⟨G3, hp12.trans hp3, ?_⟩
            cases r with
            | Err _ => exact hst2
            | Ok opt =>
              cases opt with
              | none => trivial
              | some out =>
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
    exact try_project_stage2 hc hinv hread hbel hallow h

/-- Physical-gate step theorem for `nbe.Engine.project` on `Proof.Core`. -/
theorem project_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ProjectSpec W (Proof.Core.project (Proof.Core.body fs)) := by
  rw [Proof.Core.project.eq_body]
  intro G Δ en en' s n i vs r hinv hread hbel hallow h
  core_opaque dsimp only [Proof.Core.project.body] at h
  obtain ⟨⟨r0, self1⟩, htp, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, htpOut⟩ := hc.try_project hinv hread hbel hallow htp
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, htpOut⟩
  | Ok opt =>
    cases opt with
    | some field =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, htpOut⟩
    | none =>
      obtain ⟨⟨v, self2⟩, hnp, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hread
      obtain ⟨G2, hp2, vr, hvr, hsc, hu2, hev2⟩ :=
        neutral_proj_ok hp1.inv (hread.mono hp1.ext) htpOut hnp
      exact ⟨G2, hp1.trans hp2, vr, hvr, hsc, hsOrig1 ▸ hu2, hsOrig1 ▸ hev2⟩

/-- Physical-gate step theorem for `nbe.Engine.step_proj` on `Proof.Core`. -/
theorem step_proj_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    StepProjSpec W (Proof.Core.step_proj (Proof.Core.body fs)) := by
  rw [Proof.Core.step_proj.eq_body]
  intro G Δ en en' n i s sp vs args bvs r hinv hread hspR hbvs hbelS hbelArgs hallowS hallowBvs h
  core_opaque dsimp only [Proof.Core.step_proj.body] at h
  let o := (G.handles.val s).join (LocalOrigin.joinList (bvs.map G.handles.val))
  obtain ⟨hoAllow, hsRef, hargUs⟩ := LocalOrigin.joinList_allows_refines hallowS (fun y hy => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact hallowBvs u hu)
  have hargUs' : ∀ u ∈ bvs, UsableBy o (G.handles.val u) := fun u hu => hargUs _ (List.mem_map_of_mem hu)
  obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
  have hbvsEq : bvs' = bvs := hbvs'.functional hbvs
  subst bvs'
  obtain ⟨⟨r0, self1⟩, hwh, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1, hwhOut⟩ := hc.whnf hinv hread hbelS hallowS hwh
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok val =>
    obtain ⟨vrecv', hvalR, hscW, huW, hwhEv⟩ := hwhOut
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    cases s1 with
    | inr p =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      cases b with
      | false => cases Result.ok_injective hs1
      | true =>
        obtain ⟨vw, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨v1, -, hs1⟩ := bind_eq_ok hs1
        cases v1 with
        | Neutral hd _ =>
          cases hd with
          | Const c _ c1 =>
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r1, self2⟩, hdecl, hs1⟩ := bind_eq_ok hs1
              cases r1 with
              | Ok _ =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, trivial⟩
              | Err e =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
            | _ => cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
          | _ => cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
        | Str _ => cases Result.ok_injective hs1
        | _ => cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
    | inl self2 =>
      have hself2 : self2 = self1 := by
        cases b with
        | false => exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        | true =>
          obtain ⟨vw, -, hs1⟩ := bind_eq_ok hs1
          obtain ⟨v1, -, hs1⟩ := bind_eq_ok hs1
          cases v1 with
          | Str _ => exact (Sum.inl.inj (Result.ok_injective hs1)).symm
          | Neutral hd _ =>
            cases hd with
            | Const c _ c1 =>
              cases c1 with
              | Opaque =>
                obtain ⟨⟨r1, _⟩, _, hs1⟩ := bind_eq_ok hs1
                cases r1 <;> cases Result.ok_injective hs1
              | _ => cases Result.ok_injective hs1
            | _ => cases Result.ok_injective hs1
          | _ => cases Result.ok_injective hs1
      subst self2
      obtain ⟨⟨r1, self3⟩, htp, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, htpOut⟩ := hc.try_project hp1.inv hvalR (hp1.sameD.symm ▸ hscW _ hbelS)
        (huW Δ hallowS) htp
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G2, hp12, htpOut⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G2, hp12, trivial⟩
        | some field =>
          obtain ⟨vg, hfieldR, hscP, huP, hprojEv⟩ := htpOut
          have hfieldUs : UsableBy o (G2.handles.val field) := (huP.trans huW).trans hsRef
          have hargsUs2 : ∀ u ∈ bvs, UsableBy o (G2.handles.val u) := fun u hu => by
            rw [forall₂_valOrigin_eq hp12.ghost hforB u hu]
            exact hargUs' u hu
          obtain ⟨⟨r2, self4⟩, has, h⟩ := bind_eq_ok h
          obtain ⟨r3, hr3, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨G3, hp3, hasOut⟩ := hc.apply_spine hp2.inv hfieldR
            (hspR.mono hp12.ext) (hbvs.mono hp12.ext)
            (hp12.sameD.symm ▸ hscP _ (hscW _ hbelS))
            (fun a ha => hp12.sameD.symm ▸ hbelArgs a ha)
            (hfieldUs Δ hoAllow) (fun u hu => hargsUs2 u hu Δ hoAllow) has
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e =>
            unfold core.result.Result.map at hr3
            cases Result.ok_injective hr3
            exact ⟨G3, hp13, hasOut⟩
          | Ok out =>
            unfold core.result.Result.map
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr3
            simp only [bind_ok] at hr3
            cases Result.ok_injective hr3
            obtain ⟨vr, hvr, hscAS, huAS, hasEv⟩ := hasOut
            have hjoinRef : ((G2.handles.val field).join (LocalOrigin.joinList (bvs.map G2.handles.val))).Refines o :=
              origin_join_refines_pr hfieldUs
                (origin_joinList_refines_pr (fun x hx => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hargsUs2 u hu))
            refine ⟨G3, hp13, vr, hvr, fun k ⟨hsB, hargsB⟩ => hscAS k ⟨hscP k (hscW k hsB), hargsB⟩,
              huAS.trans hjoinRef, fun Δ' hcur hΔ' => ?_⟩
            have hwh3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hwhEv
            have hproj3 := Evidence.mono_locals hp3.ghost.locals hprojEv
            exact .stepProj (hwh3 Δ' hcur (hsRef Δ' hΔ'))
              (hproj3 Δ' hcur ((huW.trans hsRef) Δ' hΔ'))
              (hasEv Δ' hcur (hjoinRef Δ' hΔ'))

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private theorem try_project_stage2P {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en s ty n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (en, s, ty, n, i, chk)))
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
    {q rest : Cursor pureSignature} {G Δ} {en en' : nbe.Engine}
    {s : nbe.V} {n i : U32} {checkOpaque : Bool} {vs : CVal}
    {r : core.result.Result (Option nbe.V) nbe.Fail}
    (hq : AllReplies (LegalReply cl own) q)
    (hinv : Inv W G Δ en) (hread : ReadsVal (EngineRd en) s vs)
    (hbel : vs.Below en.d.val)
    (hallow : (G.handles.val s).Allows Δ)
    (run :
      let m : MBody pureSignature (Fin 150)
          Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
          Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
          ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine) :=
        let nonNeutral : MBody pureSignature (Fin 150)
            Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
            Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
            ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine) :=
          MBody.lift (do
            let v4 ← nbe.Engine.view en
            let v5 ← nbe.View.val v4 s
            match v5 with
            | nbe.Val.LamType _ _ _ =>
              let (f, self2) ← nbe.Engine.fail_str en (toStr "projection of an internal value")
              ok (core.result.Result.Err f, self2)
            | nbe.Val.Unused =>
              let (f, self2) ← nbe.Engine.fail_str en (toStr "projection of an internal value")
              ok (core.result.Result.Err f, self2)
            | _ => ok (core.result.Result.Ok none, en))
        (MBody.lift (nbe.Engine.view en)).bind fun v2 =>
        (MBody.lift (nbe.View.val v2 s)).bind fun v3 =>
        nbe.Val.casesOn v3
          (fun head sp =>
            ((if _ : checkOpaque = true then
              (nbe.Head.casesOn head
                (fun a a_2 => MBody.lift (ok (Sum.inl (nbe.Head.Var a a_2))))
                (fun a => MBody.lift (ok (Sum.inl (nbe.Head.Local a))))
                (fun a a_2 => MBody.lift (ok (Sum.inl (nbe.Head.Let a a_2))))
                (fun a a_2 a_3 => MBody.lift (ok (Sum.inl (nbe.Head.Proj a a_2 a_3))))
                (fun a => MBody.lift (ok (Sum.inl (nbe.Head.Stuck a))))
                (fun c l c1 =>
                  ((nbe.Class.casesOn c1
                    (MBody.lift (ok (Sum.inl nbe.Class.Definition)))
                    (MBody.lift (ok (Sum.inl nbe.Class.Recursor)))
                    (MBody.lift (ok (Sum.inl nbe.Class.QuotLift)))
                    (MBody.lift (ok (Sum.inl nbe.Class.QuotInd)))
                    (MBody.lift (ok (Sum.inl nbe.Class.QuotMk)))
                    (MBody.lift (ok (Sum.inl nbe.Class.Constructor)))
                    (MBody.lift (ok (Sum.inl nbe.Class.Inductive)))
                    ((MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en c)).bind fun x =>
                      MBody.lift (let (r, self2) := x; match r with
                      | core.result.Result.Ok _ => ok (Sum.inr (core.result.Result.Ok none, self2))
                      | core.result.Result.Err e => ok (Sum.inr (core.result.Result.Err e, self2)))) :
                    MBody pureSignature (Fin 150)
                      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
                      Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
                      (_root_.Sum nbe.Class ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine)))).bind
                    fun (s4 : _root_.Sum nbe.Class ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine)) =>
                  MBody.lift (match s4 with
                  | Sum.inl c2 => ok (Sum.inl (nbe.Head.Const c l c2))
                  | Sum.inr p1 => ok (Sum.inr p1))) :
                MBody pureSignature (Fin 150)
                  Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
                  Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
                  (_root_.Sum nbe.Head ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine)))
            else MBody.lift (ok (Sum.inl head))) :
              MBody pureSignature (Fin 150)
                Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
                Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
                (_root_.Sum nbe.Head ((core.result.Result (Option nbe.V) nbe.Fail) × nbe.Engine))).bind fun s3 =>
            Sum.casesOn s3
              (fun head1 =>
                nbe.Head.casesOn head1
                  (fun _ _ => MBody.lift (ok (core.result.Result.Ok none, en)))
                  (fun _ => MBody.lift (ok (core.result.Result.Ok none, en)))
                  (fun _ _ => MBody.lift (ok (core.result.Result.Ok none, en)))
                  (fun _ _ _ => MBody.lift (ok (core.result.Result.Ok none, en)))
                  (fun _ => MBody.lift (ok (core.result.Result.Ok none, en)))
                  (fun c _ c1 =>
                    nbe.Class.casesOn c1
                      (MBody.lift (ok (core.result.Result.Ok none, en)))
                      (MBody.lift (ok (core.result.Result.Ok none, en)))
                      (MBody.lift (ok (core.result.Result.Ok none, en)))
                      (MBody.lift (ok (core.result.Result.Ok none, en)))
                      (MBody.lift (ok (core.result.Result.Ok none, en)))
                      ((MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en c)).bind fun x =>
                        core.result.Result.casesOn x.1
                          (fun val =>
                            env.Kind.casesOn val.kind
                              (MBody.lift (ok (core.result.Result.Ok none, x.2)))
                              (fun _ _ => MBody.lift (ok (core.result.Result.Ok none, x.2)))
                              (MBody.lift (ok (core.result.Result.Ok none, x.2)))
                              (fun _ _ _ _ _ _ _ _ _ => MBody.lift (ok (core.result.Result.Ok none, x.2)))
                              (fun induct params fields =>
                                if _ : induct = n then
                                  (MBody.lift (lift (UScalar.cast .Usize i))).bind fun i1 =>
                                  if _ : i1 < fields then
                                    (MBody.lift (nbe.Engine.view x.2)).bind fun v4 =>
                                    (MBody.lift (nbe.View.spine_len v4 sp)).bind fun i2 =>
                                    (MBody.lift (lift (UScalar.cast .Usize i2))).bind fun i3 =>
                                    (MBody.lift (nbe.add_arity params fields)).bind fun i4 =>
                                    if _ : i3 = i4 then
                                      (MBody.ofBody (Leap.Host.Twin.Body.Kernel.nbe.Engine.never_zero x.2 n)).bind fun x1 =>
                                      core.result.Result.casesOn x1.1
                                        (fun val1 =>
                                          if _ : val1 = true then
                                            MBody.lift (do
                                              let v5 ← nbe.Engine.view x1.2
                                              let s4 ← nbe.View.args v5 sp
                                              let i5 ← lift (UScalar.cast .Usize i)
                                              let i6 ← lift (Std.Usize.wrapping_add params i5)
                                              let v6 ← Slice.index_usize s4 i6
                                              ok (core.result.Result.Ok (some v6), x1.2))
                                          else
                                            (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index (x1.2, s)).bind fun x2 =>
                                            core.result.Result.casesOn x2.1
                                              (fun val2 =>
                                                (MBody.call Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index
                                                  (x2.2, s, val2, n, i, true)).bind fun x3 =>
                                                MBody.lift (let (r3, self5) := x3; match r3 with
                                                | core.result.Result.Ok _ => do
                                                  let v5 ← nbe.Engine.view self5
                                                  let s4 ← nbe.View.args v5 sp
                                                  let i5 ← lift (UScalar.cast .Usize i)
                                                  let i6 ← lift (Std.Usize.wrapping_add params i5)
                                                  let v6 ← Slice.index_usize s4 i6
                                                  ok (core.result.Result.Ok (some v6), self5)
                                                | core.result.Result.Err e =>
                                                  ok (core.result.Result.Err e, self5)))
                                              (fun e => MBody.lift (ok (core.result.Result.Err e, x2.2))))
                                        (fun e => MBody.lift (ok (core.result.Result.Err e, x1.2)))
                                    else MBody.lift (ok (core.result.Result.Ok none, x.2))
                                  else MBody.lift (ok (core.result.Result.Ok none, x.2))
                                else MBody.lift (ok (core.result.Result.Ok none, x.2)))
                              (fun _ _ _ _ _ _ _ => MBody.lift (ok (core.result.Result.Ok none, x.2)))
                              (fun _ => MBody.lift (ok (core.result.Result.Ok none, x.2))))
                          (fun e => MBody.lift (ok (core.result.Result.Err e, x.2))))
                      (MBody.lift (ok (core.result.Result.Ok none, en)))
                      (MBody.lift (ok (core.result.Result.Ok none, en)))))
              (fun p1 => MBody.lift (ok p1)))
          (fun _ _ _ => nonNeutral)
          (fun _ _ _ => nonNeutral)
          (fun _ _ _ => nonNeutral)
          (fun _ => nonNeutral)
          (fun _ => nonNeutral)
          (fun _ => nonNeutral)
          nonNeutral
      m.evalWith cc m.entry q = ok ((r, en'), rest)) :
    TryProjectResult W G Δ en en' s n i vs r := by
  obtain ⟨v2, hv2, run⟩ := bind_lift_ok run
  obtain ⟨v3, hv3, run⟩ := bind_lift_ok run
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hv2 hv3
  cases v3 with
  | Neutral head sp =>
    cases hread with
    | @neutral _ _ _ _ args hv hh hspR =>
      rw [hsv] at hv; cases hv
      obtain ⟨bvs, hbvs, hforB⟩ := SpineHandles.of_reads hspR
      have hargUs := (hinv.neuOrigin s head sp bvs hsv hbvs).2.1
      have run_prev := run; clear run
      obtain ⟨s3, q3, hs3, run⟩ := MBody.evalWith_bind_ok run_prev; clear run_prev
      have hq3 : AllReplies (LegalReply cl own) q3 := by
        obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs3; exact allReplies_suffix hq
      have hs3Cases :
          (s3 = Sum.inl head) ∨
          (∃ c lvls, head = .Const c lvls .Opaque ∧
            ∃ r0 self2, nbe.Engine.decl en c = ok (r0, self2) ∧
              match r0 with
              | .Ok _ => s3 = Sum.inr (.Ok none, self2)
              | .Err e => s3 = Sum.inr (.Err e, self2)) := by
        cases checkOpaque with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs3
          obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok hs3
          exact Or.inl (Result.ok_injective hs3).symm
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hs3
          cases head with
          | Const c lvls c1 =>
            obtain ⟨s4, _, hs4, hs3⟩ := MBody.evalWith_bind_ok hs3
            obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok hs3
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r0, self2⟩, _, hdeclT, hs4⟩ := bind_body_ok hs4
              have hdecl := hDecl hinv hdeclT hq
              obtain ⟨hs4, -⟩ := MBody.evalWith_lift_ok hs4
              cases r0 with
              | Ok _ =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Ok _, self2, hdecl, rfl⟩
              | Err e =>
                cases Result.ok_injective hs4
                cases Result.ok_injective hs3
                exact Or.inr ⟨c, lvls, rfl, .Err e, self2, hdecl, rfl⟩
            | Definition | Recursor | QuotLift | QuotInd | QuotMk | Constructor | Inductive =>
              obtain ⟨hs4, -⟩ := MBody.evalWith_lift_ok hs4
              cases Result.ok_injective hs4
              cases Result.ok_injective hs3
              exact Or.inl rfl
          | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
            obtain ⟨hs3, -⟩ := MBody.evalWith_lift_ok hs3
            exact Or.inl (Result.ok_injective hs3).symm
      rcases hs3Cases with rfl | ⟨c, lvls, rfl, r0, self2, hdecl, hs3Eq⟩
      · cases head with
        | Const c lvls c1 =>
          cases hh with
          | @const _ _ _ us hlvls =>
            cases c1 with
            | Constructor =>
              obtain ⟨⟨r0, en2⟩, qD, hr0T, run⟩ := bind_body_ok run
              have hqD : AllReplies (LegalReply cl own) qD := by
                obtain ⟨u, rfl⟩ := body_prefix _ _ hr0T; exact allReplies_suffix hq3
              have hr0 := hDecl hinv hr0T hq3
              cases r0 with
              | Err e0 =>
                obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                exact ⟨G, (Inv.of_decl hinv hr0).1, FailureIn.of_plain (engine_decl_err hr0)⟩
              | Ok val =>
                obtain ⟨hen2, di, hdi, _, _, hkind, _, _⟩ := hinv.of_decl_ok hr0
                subst en2
                dsimp only at run
                cases hk : val.kind with
                | Constructor induct params fields =>
                  rw [hk] at hkind run
                  dsimp only at run
                  have hdiKind : di.kind = .Constructor induct params fields := hkind
                  by_cases hindEq : induct = n
                  · rw [evalWith_dite_pos hindEq] at run
                    subst induct
                    obtain ⟨i1, hi1, run⟩ := bind_lift_ok run
                    have hi1Val : i1.val = i.val := by
                      cases Result.ok_injective hi1; exact cast_u32_usize_val i
                    by_cases hiLt : i1 < fields
                    · rw [evalWith_dite_pos hiLt] at run
                      obtain ⟨vw4, hvw4, run⟩ := bind_lift_ok run
                      obtain ⟨i2, hi2, run⟩ := bind_lift_ok run
                      obtain ⟨i3, hi3, run⟩ := bind_lift_ok run
                      obtain ⟨i4, hi4, run⟩ := bind_lift_ok run
                      have hi2Val : i2.val = bvs.length := view_spine_len_spec hvw4 hbvs hi2
                      have hi3Val : i3.val = bvs.length := by
                        cases Result.ok_injective hi3
                        rw [cast_u32_usize_val]; exact hi2Val
                      have hi4Val : i4.val = params.val + fields.val := add_arity_val hi4
                      have hargsLen : args.length = bvs.length := (List.Forall₂.length_eq hforB).symm
                      by_cases hlenEq : i3 = i4
                      · rw [evalWith_dite_pos hlenEq] at run
                        have hargsEq : args.length = params.val + fields.val := by
                          rw [hargsLen, ← hi3Val, hlenEq, hi4Val]
                        obtain ⟨⟨r1, self2⟩, qNZ, hnzT, run⟩ := bind_body_ok run
                        have hqNZ : AllReplies (LegalReply cl own) qNZ := by
                          obtain ⟨u, rfl⟩ := body_prefix _ _ hnzT; exact allReplies_suffix hqD
                        have hnz := hNeverZero hinv hnzT hqD
                        obtain ⟨hpNZ, hnzOut⟩ := hinv.of_never_zero hnz
                        cases r1 with
                        | Err e0 =>
                          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                          exact ⟨G, hpNZ, FailureIn.of_plain (never_zero_err hnz)⟩
                        | Ok val1 =>
                          cases val1 with
                          | true =>
                            rw [evalWith_dite_pos (p := (true = true)) rfl] at run
                            obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                            obtain ⟨v4, hv4, run⟩ := bind_eq_ok run
                            obtain ⟨s4, hs4, run⟩ := bind_eq_ok run
                            obtain ⟨i5, hi5, run⟩ := bind_eq_ok run
                            obtain ⟨i6, hi6, run⟩ := bind_eq_ok run
                            obtain ⟨v5, hv5, run⟩ := bind_eq_ok run
                            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                            have hs4Val : s4.val = bvs :=
                              view_args_spec hv4 (hbvs.mono hpNZ.ext) hs4
                            have hi5Val : i5.val = i.val := by
                              cases Result.ok_injective hi5; exact cast_u32_usize_val i
                            have hi6Val : i6.val = params.val + i.val := by
                              rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                            have hgetB : bvs[params.val + i.val]? = some v5 := by
                              have hg := slice_index_usize_eq hv5
                              rw [hs4Val, hi6Val] at hg; exact hg
                            obtain ⟨vr, hgetA, hreadV5⟩ := List.Forall₂.getElem?_left hforB hgetB
                            refine ⟨G, hpNZ, vr, hreadV5.mono hpNZ.ext,
                              fun _ hbel => CVal.Below.neutral_arg hbel hgetA,
                              hargUs v5 (List.mem_of_getElem? hgetB),
                              fun Δ' _ _ => .ctorProjNever hdi hdiKind hargsEq hgetA (hnzOut rfl)⟩
                          | false =>
                            rw [evalWith_dite_neg (p := (false = true)) (by decide)] at run
                            obtain ⟨⟨r2, self3⟩, qCT, hct, run⟩ := bind_call_ok run
                            have hqCT : AllReplies (LegalReply cl own) qCT := by
                              obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hct; exact allReplies_suffix hqNZ
                            have hsRead2 : ReadsVal (EngineRd en) s (.neutral (.const c us .Constructor) args) :=
                              Reads.neutral hsv (.const hlvls) hspR
                            obtain ⟨G3, hp2', hctOut⟩ := hCheckedType qNZ hqNZ
                              hpNZ.inv (hsRead2.mono hpNZ.ext) (hpNZ.sameD.symm ▸ hbel) hallow (atCursor_of hct)
                            have hp2 := hpNZ.trans hp2'
                            cases r2 with
                            | Err e0 =>
                              obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                              exact ⟨G3, hp2, hctOut⟩
                            | Ok val2 =>
                              obtain ⟨τA, hval2R, hscA, hval2Us, hscEv⟩ := hctOut
                              have hsOrig3 : G3.handles.val s = G.handles.val s :=
                                hp2.ghost.vals s _ hsv
                              obtain ⟨⟨r3, self4⟩, _, hpt, run⟩ := bind_call_ok run
                              obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                              obtain ⟨G4, hp3, hptOut⟩ := hProjType qCT hqCT
                                hp2.inv (hsRead2.mono hp2.ext) hval2R
                                (hp2.sameD.symm ▸ hbel) (hp2.sameD.symm ▸ hscA _ hbel)
                                (hsOrig3 ▸ hallow) (hval2Us Δ hallow) (atCursor_of hpt)
                              have hp13 := hp2.trans hp3
                              cases r3 with
                              | Err e0 =>
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                                exact ⟨G4, hp13, hptOut⟩
                              | Ok tProj =>
                                obtain ⟨τP, _, _, _, hptEv⟩ := hptOut
                                obtain ⟨v4, hv4, run⟩ := bind_eq_ok run
                                obtain ⟨s4, hs4, run⟩ := bind_eq_ok run
                                obtain ⟨i5, hi5, run⟩ := bind_eq_ok run
                                obtain ⟨i6, hi6, run⟩ := bind_eq_ok run
                                obtain ⟨v5, hv5, run⟩ := bind_eq_ok run
                                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                                have hs4Val : s4.val = bvs :=
                                  view_args_spec hv4 (hbvs.mono hp13.ext) hs4
                                have hi5Val : i5.val = i.val := by
                                  cases Result.ok_injective hi5; exact cast_u32_usize_val i
                                have hi6Val : i6.val = params.val + i.val := by
                                  rw [field_index_val hi6 hi4Val (by rw [hi5Val, ← hi1Val]; exact hiLt), hi5Val]
                                have hgetB : bvs[params.val + i.val]? = some v5 := by
                                  have hg := slice_index_usize_eq hv5
                                  rw [hs4Val, hi6Val] at hg; exact hg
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
                      · rw [evalWith_dite_neg hlenEq] at run
                        obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                        exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                          rw [hdiKind] at hk'; cases hk'
                          right; left; intro hEq; apply hlenEq; apply UScalar.eq_of_val_eq; omega⟩
                    · rw [evalWith_dite_neg hiLt] at run
                      obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                      exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                        rw [hdiKind] at hk'; cases hk'
                        simp only [UScalar.lt_equiv, hi1Val] at hiLt; right; right; omega⟩
                  · rw [evalWith_dite_neg hindEq] at run
                    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                    exact ⟨G, EnginePost.refl hinv, di, hdi, fun n' p' f' hk' => by
                      rw [hdiKind] at hk'; cases hk'; left; exact hindEq⟩
                | Axiom | Definition _ _ | Inductive _ _ _ _ _ _ _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ | Opaque =>
                  rw [hk] at hkind run
                  obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                  exact ⟨G, EnginePost.refl hinv, di, hdi, fun _ _ _ hk' => by rw [hkind] at hk'; cases hk'⟩
            | Opaque | Definition | Inductive | Recursor | QuotMk | QuotLift | QuotInd =>
              obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
              exact ⟨G, EnginePost.refl hinv, trivial⟩
        | Var _ _ | Local _ | Let _ _ | Proj _ _ _ | Stuck _ =>
          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ⟨G, EnginePost.refl hinv, by cases hh; trivial⟩
      · cases hh with
        | const _ =>
          cases r0 with
          | Ok _ =>
            dsimp only at hs3Eq
            rw [hs3Eq] at run
            dsimp only at run
            obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, trivial⟩
          | Err e =>
            dsimp only at hs3Eq
            rw [hs3Eq] at run
            dsimp only at run
            obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact ⟨G, (Inv.of_decl hinv hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
    | sort hv | nat hv | str hv | lam hv _ | pi hv _ | lamType hv _ _ | unused hv =>
      rw [hsv] at hv; cases hv
  | «Sort» _ | Nat _ | Str _ | Lam _ _ _ | Pi _ _ _ =>
    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨v4, hv4, run⟩ := bind_eq_ok run
    obtain ⟨v5, hv5, run⟩ := bind_eq_ok run
    obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
    rw [hsv] at hsv5; cases hsv5
    have hst : ProjStuck W vs n i.val := by
      cases hread with
      | neutral hv _ _ | lamType hv _ _ | unused hv => rw [hsv] at hv; cases hv
      | _ => trivial
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨G, EnginePost.refl hinv, hst⟩
  | LamType _ _ _ | Unused =>
    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨v4, hv4, run⟩ := bind_eq_ok run
    obtain ⟨v5, hv5, run⟩ := bind_eq_ok run
    obtain ⟨_, _, _, hsv5⟩ := view_val_spec hv4 hv5
    rw [hsv] at hsv5; cases hsv5
    obtain ⟨⟨f, self2⟩, hfs, run⟩ := bind_eq_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨G, EnginePost.of_fail_str hinv hfs, FailureIn.of_plain (fail_str_plain hfs)⟩

/-- Twin replay of `try_project_step` over `Twin.Body.Kernel.nbe.Engine.try_project.member`. -/
theorem try_project_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hCheckedType : ∀ q, AllReplies (LegalReply cl own) q →
      CheckedTypeSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.checked_type.index) q (en, v)))
    (hProjType : ∀ q, AllReplies (LegalReply cl own) q →
      ProjTypeSpec W (fun en s ty n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.projection_type.index) q (en, s, ty, n, i, chk)))
    (hStrCtor : ∀ q, AllReplies (LegalReply cl own) q →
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
      TryProjectSpec W (fun en s n i chk =>
        atCursor (fun p =>
          (Twin.Body.Kernel.nbe.Engine.try_project.member p).evalWith cc
            (Twin.Body.Kernel.nbe.Engine.try_project.member p).entry) q (en, s, n, i, chk)) := by
  intro q hq G Δ en en' s n i checkOpaque vs r hinv hread hbel hallow run
  obtain ⟨rest, run⟩ := of_atCursor run
  rw [Twin.Body.Kernel.nbe.Engine.try_project.member.eq_body] at run
  obtain ⟨vw, hvw, run⟩ := bind_lift_ok run
  obtain ⟨v1, hv1, run⟩ := bind_lift_ok run
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hv1
  obtain ⟨s1, q1, hs1, run⟩ := MBody.evalWith_bind_ok run
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs1; exact allReplies_suffix hq
  cases v1 with
  | Str e =>
    cases hread with
    | str hv =>
      rw [hsv] at hv; cases hv
      obtain ⟨⟨r0, self1⟩, qSc, hsc, hs1⟩ := bind_call_ok hs1
      have hqSc : AllReplies (LegalReply cl own) qSc := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hsc; exact allReplies_suffix hq
      obtain ⟨G1, hp1, hscOut⟩ := hStrCtor q hq hinv (.str hsv) (atCursor_of hsc)
      cases r0 with
      | Err e0 =>
        obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1
        obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨G1, hp1, hscOut⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1
          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ⟨G1, hp1, trivial⟩
        | some c =>
          obtain ⟨vc, hcRead, hclC, hGc, hscEv⟩ := hscOut
          obtain ⟨⟨r1, self2⟩, _, hwh, hs1⟩ := bind_call_ok hs1
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          obtain ⟨G2, hp2, hwhOut⟩ := hWhnf qSc hqSc
            hp1.inv hcRead (hclC _) (by rw [hGc]; trivial) (atCursor_of hwh)
          have hp12 := hp1.trans hp2
          cases r1 with
          | Err e0 =>
            cases Result.ok_injective hs1
            obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact ⟨G2, hp12, hwhOut⟩
          | Ok val1 =>
            cases Result.ok_injective hs1
            obtain ⟨vc', hval1R, hscW, huW, hwhEv⟩ := hwhOut
            have hval1Allow : (G2.handles.val val1).Allows Δ := by
              rw [hGc] at huW; exact huW Δ trivial
            obtain ⟨G3, hp3, hst2⟩ := try_project_stage2P hpre hCheckedType hProjType hDecl hNeverZero
              hq1 hp2.inv hval1R (hscW _ (hclC _)) hval1Allow run
            refine ⟨G3, hp12.trans hp3, ?_⟩
            cases r with
            | Err _ => exact hst2
            | Ok opt =>
              cases opt with
              | none => trivial
              | some out =>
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
    obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
    cases Result.ok_injective hs1
    exact try_project_stage2P hpre hCheckedType hProjType hDecl hNeverZero hq1 hinv hread hbel hallow run

/-- Twin replay of `project_step` over `Twin.Body.Kernel.nbe.Engine.project.member`. -/
theorem project_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hTryProject : ∀ q, AllReplies (LegalReply cl own) q →
      TryProjectSpec W (fun en v n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.try_project.index) q (en, v, n, i, chk))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ProjectSpec W (fun en v n i =>
        atCursor (fun p =>
          (Twin.Body.Kernel.nbe.Engine.project.member p).evalWith cc
            (Twin.Body.Kernel.nbe.Engine.project.member p).entry) q (en, v, n, i)) := by
  intro q hq G Δ en en' s n i vs r hinv hread hbel hallow run
  obtain ⟨rest, run⟩ := of_atCursor run
  rw [Twin.Body.Kernel.nbe.Engine.project.member.eq_body] at run
  obtain ⟨⟨r0, self1⟩, q1, htp, run⟩ := bind_call_ok run
  obtain ⟨G1, hp1, htpOut⟩ := hTryProject q hq hinv hread hbel hallow (atCursor_of htp)
  obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
  cases r0 with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨G1, hp1, htpOut⟩
  | Ok opt =>
    cases opt with
    | some field =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨G1, hp1, htpOut⟩
    | none =>
      obtain ⟨⟨v, self2⟩, hnp, run⟩ := bind_eq_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have hsOrig1 : G1.handles.val s = G.handles.val s := hp1.ghost.valOrigin hread
      obtain ⟨G2, hp2, vr, hvr, hsc, hu2, hev2⟩ :=
        neutral_proj_ok hp1.inv (hread.mono hp1.ext) htpOut hnp
      exact ⟨G2, hp1.trans hp2, vr, hvr, hsc, hsOrig1 ▸ hu2, hsOrig1 ▸ hev2⟩

/-- Twin replay of `step_proj_step` over `Twin.Body.Kernel.nbe.Engine.step_proj.member`. -/
theorem step_proj_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ u, q = u ++ mid)
    (hWhnf : ∀ q, AllReplies (LegalReply cl own) q →
      WhnfSpec W (fun en v =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.whnf.index) q (en, v)))
    (hTryProject : ∀ q, AllReplies (LegalReply cl own) q →
      TryProjectSpec W (fun en v n i chk =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.try_project.index) q (en, v, n, i, chk)))
    (hApplySpine : ∀ q, AllReplies (LegalReply cl own) q →
      ApplySpineSpec W (fun en f sp =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.apply_spine.index) q (en, f, sp)))
    (hDecl : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {n : U32} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.decl en n).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.decl en n = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      StepProjSpec W (fun en n i s sp =>
        atCursor (fun p =>
          (Twin.Body.Kernel.nbe.Engine.step_proj.member p).evalWith cc
            (Twin.Body.Kernel.nbe.Engine.step_proj.member p).entry) q (en, n, i, s, sp)) := by
  intro q hq G Δ en en' n i s sp vs args bvs r hinv hread hspR hbvs hbelS hbelArgs hallowS hallowBvs run
  obtain ⟨rest, run⟩ := of_atCursor run
  rw [Twin.Body.Kernel.nbe.Engine.step_proj.member.eq_body] at run
  let o := (G.handles.val s).join (LocalOrigin.joinList (bvs.map G.handles.val))
  obtain ⟨hoAllow, hsRef, hargUs⟩ := LocalOrigin.joinList_allows_refines hallowS (fun y hy => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact hallowBvs u hu)
  have hargUs' : ∀ u ∈ bvs, UsableBy o (G.handles.val u) := fun u hu => hargUs _ (List.mem_map_of_mem hu)
  obtain ⟨bvs', hbvs', hforB⟩ := SpineHandles.of_reads hspR
  have hbvsEq : bvs' = bvs := hbvs'.functional hbvs
  subst bvs'
  obtain ⟨⟨r0, self1⟩, q1, hwh, run⟩ := bind_call_ok run
  have hq1 : AllReplies (LegalReply cl own) q1 := by
    obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ hwh; exact allReplies_suffix hq
  obtain ⟨G1, hp1, hwhOut⟩ := hWhnf q hq hinv hread hbelS hallowS (atCursor_of hwh)
  cases r0 with
  | Err e =>
    obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨G1, hp1, hwhOut⟩
  | Ok val =>
    obtain ⟨vrecv', hvalR, hscW, huW, hwhEv⟩ := hwhOut
    obtain ⟨b, -, run⟩ := bind_lift_ok run
    obtain ⟨s1, q1b, hs1, run⟩ := MBody.evalWith_bind_ok run
    have hq1b : AllReplies (LegalReply cl own) q1b := by
      obtain ⟨u, rfl⟩ := member_prefix hpre _ _ hs1; exact allReplies_suffix hq1
    cases s1 with
    | inr p =>
      obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      cases b with
      | false =>
        rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
        obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
        cases Result.ok_injective hs1
      | true =>
        rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
        obtain ⟨vw, -, hs1⟩ := bind_lift_ok hs1
        obtain ⟨v1, -, hs1⟩ := bind_lift_ok hs1
        cases v1 with
        | Neutral hd _ =>
          cases hd with
          | Const c _ c1 =>
            cases c1 with
            | Opaque =>
              obtain ⟨⟨r1, self2⟩, _, hdeclT, hs1⟩ := bind_body_ok hs1
              have hdecl := hDecl hp1.inv hdeclT hq1
              obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
              cases r1 with
              | Ok _ =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, trivial⟩
              | Err e =>
                cases Result.ok_injective hs1
                exact ⟨G1, hp1.trans (hp1.inv.of_decl hdecl).1, FailureIn.of_plain (engine_decl_err hdecl)⟩
            | _ =>
              obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
          | _ =>
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
        | Str _ =>
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1
        | _ =>
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective hs1; exact ⟨G1, hp1, trivial⟩
    | inl self2 =>
      have hself2 : self2 = self1 := by
        cases b with
        | false =>
          rw [evalWith_dite_neg (p := (false = true)) (by decide)] at hs1
          obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
          exact (Sum.inl.inj (Result.ok_injective hs1)).symm
        | true =>
          rw [evalWith_dite_pos (p := (true = true)) rfl] at hs1
          obtain ⟨vw, -, hs1⟩ := bind_lift_ok hs1
          obtain ⟨v1, -, hs1⟩ := bind_lift_ok hs1
          cases v1 with
          | Str _ =>
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            exact (Sum.inl.inj (Result.ok_injective hs1)).symm
          | Neutral hd _ =>
            cases hd with
            | Const c _ c1 =>
              cases c1 with
              | Opaque =>
                obtain ⟨⟨r1, _⟩, _, _, hs1⟩ := bind_body_ok hs1
                obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
                cases r1 <;> cases Result.ok_injective hs1
              | _ =>
                obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
                cases Result.ok_injective hs1
            | _ =>
              obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
              cases Result.ok_injective hs1
          | _ =>
            obtain ⟨hs1, -⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective hs1
      subst self2
      obtain ⟨⟨r1, self3⟩, q2, htp, run⟩ := bind_call_ok run
      have hq2 : AllReplies (LegalReply cl own) q2 := by
        obtain ⟨u, rfl⟩ := hpre _ _ _ _ _ htp; exact allReplies_suffix hq1b
      obtain ⟨G2, hp2, htpOut⟩ := hTryProject q1b hq1b hp1.inv hvalR (hp1.sameD.symm ▸ hscW _ hbelS)
        (huW Δ hallowS) (atCursor_of htp)
      have hp12 := hp1.trans hp2
      cases r1 with
      | Err e =>
        obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact ⟨G2, hp12, htpOut⟩
      | Ok opt =>
        cases opt with
        | none =>
          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact ⟨G2, hp12, trivial⟩
        | some field =>
          obtain ⟨vg, hfieldR, hscP, huP, hprojEv⟩ := htpOut
          have hfieldUs : UsableBy o (G2.handles.val field) := (huP.trans huW).trans hsRef
          have hargsUs2 : ∀ u ∈ bvs, UsableBy o (G2.handles.val u) := fun u hu => by
            rw [forall₂_valOrigin_eq hp12.ghost hforB u hu]
            exact hargUs' u hu
          obtain ⟨⟨r2, self4⟩, q3, has, run⟩ := bind_call_ok run
          obtain ⟨run, -⟩ := MBody.evalWith_lift_ok run
          obtain ⟨r3, hr3, run⟩ := bind_eq_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          obtain ⟨G3, hp3, hasOut⟩ := hApplySpine q2 hq2 hp2.inv hfieldR
            (hspR.mono hp12.ext) (hbvs.mono hp12.ext)
            (hp12.sameD.symm ▸ hscP _ (hscW _ hbelS))
            (fun a ha => hp12.sameD.symm ▸ hbelArgs a ha)
            (hfieldUs Δ hoAllow) (fun u hu => hargsUs2 u hu Δ hoAllow) (atCursor_of has)
          have hp13 := hp12.trans hp3
          cases r2 with
          | Err e =>
            unfold core.result.Result.map at hr3
            cases Result.ok_injective hr3
            exact ⟨G3, hp13, hasOut⟩
          | Ok out =>
            unfold core.result.Result.map
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption
              core.option.Option.Some.Insts.CoreOpsFunctionFnOnceTupleTOption.call_once at hr3
            simp only [bind_ok] at hr3
            cases Result.ok_injective hr3
            obtain ⟨vr, hvr, hscAS, huAS, hasEv⟩ := hasOut
            have hjoinRef : ((G2.handles.val field).join (LocalOrigin.joinList (bvs.map G2.handles.val))).Refines o :=
              origin_join_refines_pr hfieldUs
                (origin_joinList_refines_pr (fun x hx => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact hargsUs2 u hu))
            refine ⟨G3, hp13, vr, hvr, fun k ⟨hsB, hargsB⟩ => hscAS k ⟨hscP k (hscW k hsB), hargsB⟩,
              huAS.trans hjoinRef, fun Δ' hcur hΔ' => ?_⟩
            have hwh3 := Evidence.mono_locals (hp2.trans hp3).ghost.locals hwhEv
            have hproj3 := Evidence.mono_locals hp3.ghost.locals hprojEv
            exact .stepProj (hwh3 Δ' hcur (hsRef Δ' hΔ'))
              (hproj3 Δ' hcur ((huW.trans hsRef) Δ' hΔ'))
              (hasEv Δ' hcur (hjoinRef Δ' hΔ'))

end Layered.Nbe.Physical

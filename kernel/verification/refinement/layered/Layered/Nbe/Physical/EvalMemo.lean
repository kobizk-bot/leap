import Layered.Nbe.Physical.RegionBinders
import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Host.PureRun
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.KeyEnv
import SessionTheory.ListLemmas

/-!
# Physical-Gate Proof 2: `eval_memo`, `eval_memo_keyed`, `eval_under_args*`

Proves the 8 evaluation-memoization and pushed-argument evaluation step theorems
on `Proof.Core`:
- `eval_memo_closure_step`, `eval_memo_closure1_step`, `eval_memo_keyed_closure_step`, `eval_memo_keyed_closure1_step`
- `eval_memo_keyed_step` (`ScopedEvalSpec`: `scoped_eval`, `Lam`/`Pi` `probe`+`insert_at`,
  and general `s.eval` cache hit/miss)
- `eval_memo_step` (`EvalPackedSpec`: `has_free` guarded/`local_eval`, `¬ has_free`
  `fast_key_env_inline` → `eval_memo_keyed`)
- `eval_under_args_mut_step` (`EvalUnderArgsMutSpec`: `Bound`, `short_bound = 0`,
  `prune_pushed` → `eval_memo_keyed`, and `eval_under_args_mut_loop` → `eval_memo`)
- `eval_under_args_step` (`EvalUnderArgsSpec`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem packedAt_of_same_packed {en en' : nbe.Engine} {e : U32} {p : scope_backend.PackedNode}
    (hpat : PackedAt en e p) (ht : en'.t = en.t) (hp : en'.packed = en.packed) : PackedAt en' e p := by
  obtain ⟨vw, hvw, hget⟩ := hpat
  refine ⟨{ t := en'.t, s := en'.s, packed := en'.packed, extra := en'.extra,
            decl_meta := en'.decl_meta, env := en'.env, known := en'.known }, rfl, ?_⟩
  unfold nbe.Engine.view at hvw
  have hvwEq := (Result.ok_injective hvw).symm
  subst hvwEq
  unfold nbe.View.impl.packed at hget ⊢
  simpa only [ht, hp] using hget

private theorem usize_wrapping_sub_val' (a b : Usize) (hle : b.val ≤ a.val) :
    (UScalar.wrapping_sub a b).val = a.val - b.val := by
  change (a.bv - b.bv).toNat = a.val - b.val
  rw [BitVec.toNat_sub_of_le (by simpa [BitVec.le_def] using hle)]
  rfl

private theorem packed_meta_has_free_iff {p : scope_backend.PackedNode} {m : scope_backend.PackedMeta}
    {b : Bool} (hm : scope_backend.PackedNode.meta p = ok m)
    (hb : scope_backend.PackedMeta.has_free m = ok b) :
    scope_backend.PackedNode.has_free p = ok b := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hb

private theorem packed_meta_short_bound_iff {p : scope_backend.PackedNode} {m : scope_backend.PackedMeta}
    {sb : U16} (hm : scope_backend.PackedNode.meta p = ok m)
    (hsb : scope_backend.PackedMeta.short_bound m = ok sb) :
    scope_backend.PackedNode.short_bound p = ok sb := by
  unfold scope_backend.PackedNode.meta at hm
  cases Result.ok_injective hm
  exact hsb

private theorem Inv.probeEval {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.V} {k : U64} {p : table.Probe nbe.V}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hprobe : table.Table.probe nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.eval k = ok (p, t')) :
    EnginePost W G Δ en { en with s := { en.s with eval := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with eval := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hsub := (probe_has hprobe).1
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with eval := hinv.clearable.eval.probe hprobe }
      localEvalClearable := hinv.localEvalClearable
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      cache := hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
        (hinv.cache.keyEnv.mono_same hx (.refl _ _) rfl rfl rfl rfl rfl rfl)
        (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
        (fun u b hlk => let ⟨a0, ha0, hev0⟩ := hinv.cache.props u b hlk; ⟨a0, ha0.mono hx, hev0⟩)
        (fun k' v' hk' =>
          let ⟨env0, e0, σ0, a0, h0, henv0, ha0, h1, h2, h3⟩ := hinv.cache.eval k' v' (hsub k' v' hk')
          ⟨env0, e0, σ0, a0, h0, henv0.mono hx, ha0.mono hx, h1, h2, h3⟩)
        (fun k' u hk' =>
          let ⟨sub, e0, f, a0, h0, hsub0, ha0, h1, h2, h3⟩ := hinv.cache.consts k' u hk'
          ⟨sub, e0, f, a0, h0, hx.subst hsub0, ha0.mono hx, h1, h2, h3⟩)
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

private theorem Inv.setEvalAt {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.V} {slot : Usize} {old : table.Slot nbe.V}
    {k : U64} {envId : nbe.EnvId} {e : U32} {v : nbe.V}
    {σ : CEnv} {a : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hvac : en.s.eval.slots.val[slot.val]? = some old)
    (hempty : old.key = table.EMPTY)
    (ht' : table.Table.insert_at nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.eval slot k v = ok t')
    (hkVal : k.val = envId.val * 2 ^ 32 + e.val)
    (henv : EnvRep (EngineRd en) envId σ)
    (hv : ReadsVal (EngineRd en) v a)
    (hsc : ScopedBy σ.Below a)
    (hu : UsableBy (G.handles.env envId) (G.handles.val v))
    (hev : Evidence W G.locals (G.handles.env envId) (.eval σ e a)) :
    EnginePost W G Δ en { en with s := { en.s with eval := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with eval := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have live := table_key_pair_live hkVal (.inl (env_slot_lt_max hinv.clearable henv.node.choose_spec.1))
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with eval := hinv.clearable.eval.insert_at hvac hempty live ht' }
      localEvalClearable := hinv.localEvalClearable
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      cache := hinv.cache.setEval (fun _ _ hk => insert_at_has ht' hk) hkVal henv hv hsc hu hev
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem eval_memo_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosurePackedSpec W
      (Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c e σ r hinv hrep hbel hallow hpat h
  core_opaque dsimp only [Proof.Core.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow hpat h

theorem eval_memo_closure1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosurePackedSpec W
      (Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c e σ r hinv hrep hbel hallow hpat h
  core_opaque dsimp only [Proof.Core.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow hpat h

theorem eval_memo_keyed_closure_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosurePackedSpec W
      (Proof.Core.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c e σ r hinv hrep hbel hallow hpat h
  core_opaque dsimp only [Proof.Core.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow hpat h

theorem eval_memo_keyed_closure1_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalClosurePackedSpec W
      (Proof.Core.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once
        (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.eq_body]
  intro G Δ en en' c e σ r hinv hrep hbel hallow hpat h
  core_opaque dsimp only [Proof.Core.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.body] at h
  exact hc.eval_compound hinv hrep hbel hallow hpat h

private theorem BinderEntry.eval {W G} {Δ : Ctx} {en : nbe.Engine} {key : nbe.EnvId} {e : U32}
    {p : scope_backend.PackedNode} {σ : CEnv} {eval_key : U64} {pi : Bool} {v : nbe.V}
    (entry : BinderEntry W G Δ.context (EngineRd en) (pi, p.a, key, p.b) v)
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) key σ)
    (hnf : ¬ HasFree W e) (hpat : PackedAt en e p)
    (hkey : table.pack key e = ok eval_key) (hlp : p.kind = .Lam ∨ p.kind = .Pi)
    (kind : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq p.kind .Pi = ok pi) :
    EvalEntry W (EngineRd en) G eval_key v := by
  obtain ⟨slot, _, origin⟩ := entry
  obtain ⟨vw, hvw, hpAt⟩ := hpat
  obtain ⟨nd, hndW, _, _, _, _, _, hL, hPi, _, _, _, _⟩ := hinv.world.packed vw e p hvw hpAt
  have node : W.node e = some (.Lam p.a p.b) ∨ W.node e = some (.Pi p.a p.b) :=
    hlp.imp (fun h => hL h ▸ hndW) (fun h => hPi h ▸ hndW)
  have he := evalOrigin_binder (Δ := Δ) (H := G.handles) (e := key) node
  rw [evalOrigin_no_free hnf] at he
  have hu : UsableBy (G.handles.env key) (G.handles.val v) := by
    rw [origin, ← he]
    exact LocalOrigin.Refines.refl _
  rcases hlp with hkd | hkd <;> rw [hkd] at kind <;>
    unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at kind <;>
    cases Result.ok_injective kind
  · have hndEq := hL hkd; subst hndEq
    exact ⟨key, e, σ, .lam p.a σ p.b, pack_val hkey, hrep, .lam slot hrep,
      fun _ hσ => .lam hσ, hu, fun _ _ _ => .lam hndW ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩
  · have hndEq := hPi hkd; subst hndEq
    exact ⟨key, e, σ, .pi p.a σ p.b, pack_val hkey, hrep, .pi slot hrep,
      fun _ hσ => .pi hσ, hu, fun _ _ _ => .pi hndW ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)⟩

private theorem evalEntryResult {W G G' Δ} {en out : nbe.Engine} {key : nbe.EnvId} {e : U32}
    {σ : CEnv} {eval_key : U64} {v : nbe.V}
    (post : EnginePost W G Δ en out G') (hrep : EnvRep (EngineRd en) key σ)
    (hnf : ¬ HasFree W e) (hkey : table.pack key e = ok eval_key)
    (entry : EvalEntry W (EngineRd out) G' eval_key v) : EvalResult W G Δ en out key e σ (.Ok v) := by
  obtain ⟨env0, e0, σ0, a, hkEq, hr0, hv1, hsc0, hu0, hev0⟩ := entry
  obtain ⟨henvEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
  subst henvEq; subst heEq
  have hσEq : σ0 = σ := Reads.functional hr0 (hrep.mono post.ext)
  subst hσEq
  refine ⟨G', post, a, hv1, hsc0, ?_, ?_⟩
  · rw [evalOrigin_no_free hnf]; exact hu0
  · rw [evalOrigin_no_free hnf]; exact hev0

private theorem evalBinderVacancy {W G Δ} {en en' : nbe.Engine}
    {key : nbe.EnvId} {e : U32} {p : scope_backend.PackedNode} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail} {eval_key : U64}
    (hinv : Inv W G Δ en) (idle : en.region = none) (hrep : EnvRep (EngineRd en) key σ)
    (hnf : ¬ HasFree W e) (hallow : (G.handles.env key).Allows Δ) (hpat : PackedAt en e p)
    (hkey : table.pack key e = ok eval_key) (hlp : p.kind = .Lam ∨ p.kind = .Pi)
    {t : table.Table nbe.V} {slot : Usize} {old : table.Slot nbe.V} {b2 : Bool}
    (hpP : EnginePost W G Δ en { en with s := { en.s with eval := t } } G)
    (hvac : t.slots.val[slot.val]? = some old) (hempty : old.key = table.EMPTY)
    (hb2 : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq p.kind .Pi = ok b2)
    (h : (do
      let b3 ← std.collections.hash.map.HashMap.is_empty en.closures
      let s : Sum _ ((core.result.Result nbe.V nbe.Fail) × _) ←
        if b3
        then ok (Sum.inl t)
        else
          do
          let o ←
            std.collections.hash.map.HashMap.get
              (TupleWVUT.Insts.CoreCmpEq Bool.Insts.CoreCmpEq
              core.cmp.EqU32 nbe.EnvId.Insts.CoreCmpEq core.cmp.EqU32)
              (TupleTBCD.Insts.CoreHashHash Bool.Insts.CoreHashHash
              U32.Insts.CoreHashHash nbe.EnvId.Insts.CoreHashHash
              U32.Insts.CoreHashHash)
              rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
              (core.borrow.Borrow.Blanket (Bool × U32 × nbe.EnvId ×
              U32)) (TupleTBCD.Insts.CoreHashHash
              Bool.Insts.CoreHashHash U32.Insts.CoreHashHash
              nbe.EnvId.Insts.CoreHashHash U32.Insts.CoreHashHash)
              (TupleWVUT.Insts.CoreCmpEq Bool.Insts.CoreCmpEq
              core.cmp.EqU32 nbe.EnvId.Insts.CoreCmpEq core.cmp.EqU32)
              en.closures (b2, p.a, key, p.b)
          match o with
          | none => ok (Sum.inl t)
          | some found =>
            let t1 ←
              table.Table.insert_at nbe.V.Insts.CoreMarkerCopy
                nbe.V.Insts.CoreDefaultDefault t slot eval_key found
            ok (Sum.inr (core.result.Result.Ok
              found, { en with s := { en.s with eval := t1 } }))
      match s with
      | Sum.inl t1 =>
        if b2
        then
          let (v, self1) ←
            nbe.Engine.push { en with s := { en.s with eval := t1 } }
              (nbe.Val.Pi p.a key p.b)
          let t2 ←
            table.Table.insert_at nbe.V.Insts.CoreMarkerCopy
              nbe.V.Insts.CoreDefaultDefault self1.s.eval slot eval_key v
          ok (core.result.Result.Ok v,
            { self1 with s := { self1.s with eval := t2 } })
        else
          let (v, self1) ←
            nbe.Engine.push { en with s := { en.s with eval := t1 } }
              (nbe.Val.Lam p.a key p.b)
          let t2 ←
            table.Table.insert_at nbe.V.Insts.CoreMarkerCopy
              nbe.V.Insts.CoreDefaultDefault self1.s.eval slot eval_key v
          ok (core.result.Result.Ok v,
            { self1 with s := { self1.s with eval := t2 } })
      | Sum.inr p2 => ok p2) = ok (r, en')) :
    EvalResult W G Δ en en' key e σ r := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨s, branch, h⟩ := bind_eq_ok h
  cases s with
  | inr out =>
    cases Result.ok_injective h
    split at branch
    · cases Result.ok_injective branch
    obtain ⟨o, hit, branch⟩ := bind_eq_ok branch
    cases o with
    | none => cases Result.ok_injective branch
    | some v =>
      obtain ⟨_, insert, branch⟩ := bind_eq_ok branch
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective branch))
      have entry := (hinv.binders.get hit).eval hinv hrep hnf hpat hkey hlp hb2
      have valid := entry.mono hpP.ext hpP.ghost
      obtain ⟨_, _, _, _, pk, env, val, sc, usable, ev⟩ := valid
      have post := hpP.inv.setEvalAt idle hvac hempty insert pk env val sc usable ev
      exact evalEntryResult (hpP.trans post) hrep hnf hkey (entry.mono (hpP.trans post).ext (hpP.trans post).ghost)
  | inl t1 =>
    have same : t = t1 := by
      split at branch
      · exact Sum.inl.inj (Result.ok_injective branch)
      obtain ⟨o, _, branch⟩ := bind_eq_ok branch
      cases o with
      | none => exact Sum.inl.inj (Result.ok_injective branch)
      | some v =>
        obtain ⟨_, _, branch⟩ := bind_eq_ok branch
        cases Result.ok_injective branch
    subst t1
    dsimp only at h
    obtain ⟨vw, hvw, hpAt⟩ := hpat
    obtain ⟨nd, hndW, _, _, _, _, _, hL, hPi, _, _, _, _⟩ := hinv.world.packed vw e p hvw hpAt
    rcases hlp with hkd | hkd
    · have hLam : b2 = false := by
        rw [hkd] at hb2
        unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb2
        exact (Result.ok_injective hb2).symm
      subst hLam
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hndEq := hL hkd; subst hndEq
      obtain ⟨⟨v, self1⟩, hpush, h⟩ := bind_eq_ok h
      obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hpushEval : self1.s.eval = t := by
        have hEq := (push_spec hpush).2.2.2.1; rw [hEq]
      obtain ⟨G1, hp1, hrV, hGv⟩ := Inv.of_push_lam hpP.inv (hrep.mono hpP.ext) hallow hndW hpush
      have hkeyOrig : G1.handles.env key = G.handles.env key :=
        hp1.ghost.envOrigin (hrep.mono hpP.ext)
      have hGv' : G1.handles.val v = G1.handles.env key := by
        rw [hGv, evalOrigin_no_free hnf, hkeyOrig]
      have hscV : ScopedBy σ.Below (.lam p.a σ p.b) := fun _ hσB => .lam hσB
      have huV : UsableBy (G1.handles.env key) (G1.handles.val v) := by
        rw [hGv']; exact LocalOrigin.Refines.refl _
      have hevV : Evidence W G1.locals (G1.handles.env key) (.eval σ e (.lam p.a σ p.b)) :=
        fun _ _ _ => .lam hndW ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)
      have hp2 := hp1.inv.setEvalAt (hp1.effect.idle idle) (hpushEval.symm ▸ hvac) hempty ht1 (pack_val hkey)
        ((hrep.mono hpP.ext).mono hp1.ext) hrV hscV huV hevV
      refine ⟨G1, (hpP.trans hp1).trans hp2, .lam p.a σ p.b, hrV.mono hp2.ext, hscV, ?_, ?_⟩
      · rw [evalOrigin_no_free hnf]; exact huV
      · rw [evalOrigin_no_free hnf]; exact hevV
    · have hPiKind : b2 = true := by
        rw [hkd] at hb2
        unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb2
        exact (Result.ok_injective hb2).symm
      subst hPiKind
      simp only [↓reduceIte] at h
      have hndEq := hPi hkd; subst hndEq
      obtain ⟨⟨v, self1⟩, hpush, h⟩ := bind_eq_ok h
      obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hpushEval : self1.s.eval = t := by
        have hEq := (push_spec hpush).2.2.2.1; rw [hEq]
      obtain ⟨G1, hp1, hrV, hGv⟩ := Inv.of_push_pi hpP.inv (hrep.mono hpP.ext) hallow hndW hpush
      have hkeyOrig : G1.handles.env key = G.handles.env key :=
        hp1.ghost.envOrigin (hrep.mono hpP.ext)
      have hGv' : G1.handles.val v = G1.handles.env key := by
        rw [hGv, evalOrigin_no_free hnf, hkeyOrig]
      have hscV : ScopedBy σ.Below (.pi p.a σ p.b) := fun _ hσB => .pi hσB
      have huV : UsableBy (G1.handles.env key) (G1.handles.val v) := by
        rw [hGv']; exact LocalOrigin.Refines.refl _
      have hevV : Evidence W G1.locals (G1.handles.env key) (.eval σ e (.pi p.a σ p.b)) :=
        fun _ _ _ => .pi hndW ⟨rfl, fun _ _ => rfl⟩ (CEnv.Restricts.refl σ)
      have hp2 := hp1.inv.setEvalAt (hp1.effect.idle idle) (hpushEval.symm ▸ hvac) hempty ht1 (pack_val hkey)
        ((hrep.mono hpP.ext).mono hp1.ext) hrV hscV huV hevV
      refine ⟨G1, (hpP.trans hp1).trans hp2, .pi p.a σ p.b, hrV.mono hp2.ext, hscV, ?_, ?_⟩
      · rw [evalOrigin_no_free hnf]; exact huV
      · rw [evalOrigin_no_free hnf]; exact hevV

private theorem evalRegionBinder {W G Δ} {en en' : nbe.Engine}
    {key : nbe.EnvId} {e : U32} {p : scope_backend.PackedNode} {σ : CEnv}
    {r : core.result.Result nbe.V nbe.Fail} {eval_key : U64}
    (hinv : Inv W G Δ en) (present : en.region ≠ none) (hrep : EnvRep (EngineRd en) key σ)
    (hnf : ¬ HasFree W e) (hallow : (G.handles.env key).Allows Δ) (hpat : PackedAt en e p)
    (hkey : table.pack key e = ok eval_key) (hlp : p.kind = .Lam ∨ p.kind = .Pi)
    (h : (do
      if en.depth >= en.depth_limit
      then
        let (f, self1) ← nbe.Engine.fail_depth_limit en
        ok (core.result.Result.Err f, self1)
      else
        let (d, b2) ← scope_backend.PackedNode.binary p
        let pk1 ← scope_backend.PackedNode.impl.kind p
        let is_pi ←
          scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq pk1
            scope_backend.PackedKind.Pi
        let o1 ← nbe.region.Engine.lookup_closure en is_pi d key b2
        match o1 with
        | none =>
          if is_pi
          then
            let (v, self1) ← nbe.Engine.push en (nbe.Val.Pi d key b2)
            let self2 ←
              nbe.region.Engine.insert_closure self1 is_pi d key b2 v
            let self3 ←
              nbe.region.Engine.insert_eval_region self2 eval_key v
            ok (core.result.Result.Ok v, self3)
          else
            let (v, self1) ← nbe.Engine.push en (nbe.Val.Lam d key b2)
            let self2 ←
              nbe.region.Engine.insert_closure self1 is_pi d key b2 v
            let self3 ←
              nbe.region.Engine.insert_eval_region self2 eval_key v
            ok (core.result.Result.Ok v, self3)
        | some found =>
          let self1 ←
            nbe.region.Engine.insert_eval_region en eval_key found
          ok (core.result.Result.Ok found, self1)) = ok (r, en')) :
    EvalResult W G Δ en en' key e σ r := by
  change (if en.depth ≥ en.depth_limit then _ else _) = ok (r, en') at h
  split at h
  · obtain ⟨⟨f, self1⟩, hfd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hpF := EnginePost.of_fail_depth_limit hinv hfd
    exact ⟨G, hpF, FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
  · obtain ⟨⟨d, b1⟩, hbin, h⟩ := bind_eq_ok h
    obtain ⟨hdEq, hb1Eq⟩ := Prod.mk.inj (Result.ok_injective hbin)
    subst hdEq; subst hb1Eq
    obtain ⟨pk1, hpk1, h⟩ := bind_eq_ok h
    have hpk1Eq : pk1 = p.kind := (Result.ok_injective hpk1).symm
    subst hpk1Eq
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
    obtain ⟨o, lookup, h⟩ := bind_eq_ok h
    cases o with
    | some found =>
      obtain ⟨_, write, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have entry := (hinv.lookupClosure lookup).eval hinv hrep hnf hpat hkey hlp hb2
      have post := hinv.insertEvalRegion write entry
      exact evalEntryResult post hrep hnf hkey (entry.mono post.ext post.ghost)
    | none =>
      dsimp only at h
      obtain ⟨vw, hvw, hpAt⟩ := hpat
      obtain ⟨nd, hndW, _, _, _, _, _, hL, hPi, _, _, _, _⟩ := hinv.world.packed vw e p hvw hpAt
      rcases hlp with hkd | hkd
      · have hb : b2 = false := by
          rw [hkd] at hb2
          unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb2
          exact (Result.ok_injective hb2).symm
        subst hb
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hndEq := hL hkd; subst hndEq
        obtain ⟨⟨v, self1⟩, push, h⟩ := bind_eq_ok h
        obtain ⟨_, insert, h⟩ := bind_eq_ok h
        obtain ⟨_, write, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G1, hp, read, origin⟩ := hinv.of_push_lam hrep hallow hndW push
        have entry : BinderEntry W G1 Δ.context (EngineRd self1) (false, p.a, key, p.b) v :=
          ⟨(push_spec push).2.2.1, Option.isSome_iff_exists.mpr ⟨_, hp.ext.envs _ _ hrep.node.choose_spec.1⟩,
            by rw [hp.ghost.envOrigin hrep, origin, evalOrigin_binder (.inl hndW)]⟩
        have valid := hp.inv.insertClosure insert entry (by
          intro idle; rw [(push_spec push).2.2.2.1] at idle; exact False.elim (present idle))
        have ev := entry.eval hp.inv (hrep.mono hp.ext) hnf
          (packedAt_of_same_packed (en := en) (p := p) ⟨vw, hvw, hpAt⟩ hp.sameT hp.samePacked) hkey (.inl hkd) hb2
        have store := valid.inv.insertEvalRegion write (ev.mono valid.ext valid.ghost)
        exact evalEntryResult (hp.trans (valid.trans store)) hrep hnf hkey
          (ev.mono (valid.trans store).ext (valid.trans store).ghost)
      · have hb : b2 = true := by
          rw [hkd] at hb2
          unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb2
          exact (Result.ok_injective hb2).symm
        subst hb
        simp only [↓reduceIte] at h
        have hndEq := hPi hkd; subst hndEq
        obtain ⟨⟨v, self1⟩, push, h⟩ := bind_eq_ok h
        obtain ⟨_, insert, h⟩ := bind_eq_ok h
        obtain ⟨_, write, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G1, hp, read, origin⟩ := hinv.of_push_pi hrep hallow hndW push
        have entry : BinderEntry W G1 Δ.context (EngineRd self1) (true, p.a, key, p.b) v :=
          ⟨(push_spec push).2.2.1, Option.isSome_iff_exists.mpr ⟨_, hp.ext.envs _ _ hrep.node.choose_spec.1⟩,
            by rw [hp.ghost.envOrigin hrep, origin, evalOrigin_binder (.inr hndW)]⟩
        have valid := hp.inv.insertClosure insert entry (by
          intro idle; rw [(push_spec push).2.2.2.1] at idle; exact False.elim (present idle))
        have ev := entry.eval hp.inv (hrep.mono hp.ext) hnf
          (packedAt_of_same_packed (en := en) (p := p) ⟨vw, hvw, hpAt⟩ hp.sameT hp.samePacked) hkey (.inr hkd) hb2
        have store := valid.inv.insertEvalRegion write (ev.mono valid.ext valid.ghost)
        exact evalEntryResult (hp.trans (valid.trans store)) hrep hnf hkey
          (ev.mono (valid.trans store).ext (valid.trans store).ghost)

/-- Physical-gate step theorem for `nbe.Engine.eval_memo_keyed` on `Proof.Core`. -/
theorem eval_memo_keyed_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    ScopedEvalSpec W (Proof.Core.eval_memo_keyed (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo_keyed.eq_body]
  intro G Δ en en' key e p σ r hinv hrep hbel hnf hallow hpat h
  core_opaque dsimp only [Proof.Core.eval_memo_keyed.body] at h
  change (if key ≥ en.first_trial_env then _ else _) = ok (r, en') at h
  split at h
  · -- `key >= first_trial_env`: delegate to `scoped_eval`
    exact hc.scoped_eval hinv hrep hbel hnf hallow hpat (Region.trial_key hinv hrep (by assumption)) h
  · -- `key < first_trial_env`: `s.eval` cache (probe fast-path for `Lam`/`Pi`, `get` otherwise)
    obtain ⟨eval_key, hkey, h⟩ := bind_eq_ok h
    obtain ⟨flag, mode, h⟩ := bind_eq_ok h
    by_cases active : flag = true
    · rw [ite_eq_left active] at h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | some v =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact evalEntryResult (.refl hinv) hrep hnf hkey (hinv.lookupEvalRegion ho)
      | none =>
        obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
        have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
        subst hpkEq
        obtain ⟨b, hb, h⟩ := bind_eq_ok h
        by_cases hlp : p.kind = .Lam ∨ p.kind = .Pi
        · have hbTrue : b = true := by
            rcases hlp with hkd | hkd <;> (rw [hkd] at hb; exact (Result.ok_injective hb).symm)
          subst hbTrue
          rw [ite_eq_left (rfl : true = true)] at h
          exact evalRegionBinder hinv (Region.present mode active) hrep hnf hallow hpat hkey hlp h
        · have hbFalse : b = false := by
            cases hkd : p.kind with
            | Lam => exact absurd (.inl hkd) hlp
            | Pi => exact absurd (.inr hkd) hlp
            | _ => rw [hkd] at hb; exact (Result.ok_injective hb).symm
          subst hbFalse
          rw [ite_eq_right Bool.false_ne_true] at h
          obtain ⟨⟨r1, self1⟩, hguard, h⟩ := bind_eq_ok h
          have hres1 : EvalResult W G Δ en self1 key e σ r1 := by
            rcases guarded_spec hinv hguard with ⟨rfl, hp, hf⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
            · exact ⟨G, hp, hf⟩
            · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
                hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
              have hpat1 : PackedAt { en with depth := d1 } e p := packedAt_of_same_packed hpat rfl rfl
              obtain ⟨G1, hpB, hres⟩ := hc.eval_memo_keyed_c hinv1 hrep hbel hallow hpat1 hcall
              have hpC : EnginePost W G1 Δ en2 { en2 with depth := d2 } G1 :=
                hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
              refine ⟨G1, (hpA.trans hpB).trans hpC, ?_⟩
              cases r1 with
              | Err _ => exact hres
              | Ok _ => exact hres
          obtain ⟨G1, hp1, hok1⟩ := hres1
          cases r1 with
          | Err f =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G1, hp1, hok1⟩
          | Ok val1 =>
            obtain ⟨t', ht', h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨a, hvalR, hsc', hu', hev'⟩ := hok1
            rw [evalOrigin_no_free hnf] at hu' hev'
            have hp2 := hp1.inv.insertEvalRegion ht' ⟨key, e, σ, a, pack_val hkey,
              hrep.mono hp1.ext, hvalR, hsc', hu', hev'⟩
            refine ⟨G1, hp1.trans hp2, a, hvalR.mono hp2.ext, hsc', ?_, ?_⟩
            · rw [evalOrigin_no_free hnf]; exact hu'
            · rw [evalOrigin_no_free hnf]; exact hev'
    rw [ite_eq_right active] at h
    have idle := Region.idle mode active
    obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
    have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
    subst hpkEq
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    by_cases hlp : p.kind = .Lam ∨ p.kind = .Pi
    · have hbTrue : b = true := by
        rcases hlp with hkd | hkd <;> (rw [hkd] at hb; exact (Result.ok_injective hb).symm)
      subst hbTrue
      rw [ite_eq_left (rfl : true = true)] at h
      obtain ⟨⟨p1, t⟩, hprobe, h⟩ := bind_eq_ok h
      have hpP := hinv.probeEval idle hprobe
      set enP : nbe.Engine := { en with s := { en.s with eval := t } }
      cases p1 with
      | Found v =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hlive := table_key_pair_live (pack_val hkey)
          (.inl (env_slot_lt_max hinv.clearable hrep.node.choose_spec.1))
        have hhas : TableHas en.s.eval eval_key v :=
          (probe_has hprobe).1 eval_key v ((probe_has hprobe).2 v rfl hlive)
        exact evalEntryResult hpP hrep hnf hkey
          (EvalEntry.mono (hinv.cache.eval eval_key v hhas) hpP.ext hpP.ghost)
      | Vacant slot =>
        obtain ⟨old, hvac, hempty⟩ := probe_vacant hprobe
        change (if en.depth ≥ en.depth_limit then _ else _) = ok (r, en') at h
        by_cases depth : en.depth ≥ en.depth_limit
        · rw [ite_eq_left depth] at h
          obtain ⟨⟨f, self1⟩, hfd, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hpF := EnginePost.of_fail_depth_limit hpP.inv hfd
          exact ⟨G, hpP.trans hpF, FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
        · rw [ite_eq_right depth] at h
          obtain ⟨⟨d, b1⟩, hbin, h⟩ := bind_eq_ok h
          obtain ⟨hdEq, hb1Eq⟩ := Prod.mk.inj (Result.ok_injective hbin)
          subst hdEq; subst hb1Eq
          obtain ⟨pk1, hpk1, h⟩ := bind_eq_ok h
          have hpk1Eq : pk1 = p.kind := (Result.ok_injective hpk1).symm
          subst hpk1Eq
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          exact evalBinderVacancy hinv idle hrep hnf hallow hpat hkey hlp hpP hvac hempty hb2 h
    · have hbFalse : b = false := by
        cases hkd : p.kind with
        | Lam => exact absurd (.inl hkd) hlp
        | Pi => exact absurd (.inr hkd) hlp
        | _ => rw [hkd] at hb; exact (Result.ok_injective hb).symm
      subst hbFalse
      rw [ite_eq_right Bool.false_ne_true] at h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | some v =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact evalEntryResult (.refl hinv) hrep hnf hkey
          (hinv.cache.eval eval_key v (table_get_has' ho))
      | none =>
        obtain ⟨⟨r1, self1⟩, hguard, h⟩ := bind_eq_ok h
        have hres1 : EvalResult W G Δ en self1 key e σ r1 := by
          rcases guarded_spec hinv hguard with ⟨rfl, hp, hf⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
          · exact ⟨G, hp, hf⟩
          · have hpA : EnginePost W G Δ en { en with depth := d1 } G :=
              hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
            have hpat1 : PackedAt { en with depth := d1 } e p := packedAt_of_same_packed hpat rfl rfl
            obtain ⟨G1, hpB, hres⟩ := hc.eval_memo_keyed_c1 hinv1 hrep hbel hallow hpat1 hcall
            have hpC : EnginePost W G1 Δ en2 { en2 with depth := d2 } G1 :=
              hpB.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpB.inv.trialEvals
            refine ⟨G1, (hpA.trans hpB).trans hpC, ?_⟩
            cases r1 with
            | Err _ => exact hres
            | Ok _ => exact hres
        obtain ⟨G1, hp1, hok1⟩ := hres1
        cases r1 with
        | Err f =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, hok1⟩
        | Ok val1 =>
          obtain ⟨t', ht', h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨a, hvalR, hsc', hu', hev'⟩ := hok1
          rw [evalOrigin_no_free hnf] at hu' hev'
          have hp2 := hp1.inv.setEval (hp1.effect.idle idle) ht' (pack_val hkey) (hrep.mono hp1.ext)
            hvalR hsc' hu' hev'
          refine ⟨G1, hp1.trans hp2, a, hvalR.mono hp2.ext, hsc', ?_, ?_⟩
          · rw [evalOrigin_no_free hnf]; exact hu'
          · rw [evalOrigin_no_free hnf]; exact hev'

/-- Physical-gate step theorem for `nbe.Engine.eval_memo` on `Proof.Core`. -/
theorem eval_memo_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalPackedSpec W (Proof.Core.eval_memo (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_memo.eq_body]
  intro G Δ en en' env1 e p σ r hinv hrep hbel hallow hpat h
  core_opaque dsimp only [Proof.Core.eval_memo.body] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨vw0, hvw0, hpAt0⟩ := hpat
  have hphf := packed_meta_has_free_iff hm hb
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    have hhf : HasFree W e := hinv.world.packedHasFreeTrue vw0 e p hvw0 hpAt0 hphf
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    split at h
    · -- `short_bound ≠ 0`: guarded `eval_compound`
      rcases guarded_spec hinv h with ⟨rfl, hp, hf⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
      · exact ⟨G, hp, hf⟩
      · have hp1 : EnginePost W G Δ en { en with depth := d1 } G :=
          hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
        have hpat1 : PackedAt { en with depth := d1 } e p :=
          packedAt_of_same_packed ⟨vw0, hvw0, hpAt0⟩ rfl rfl
        obtain ⟨G2, hp2, hres⟩ := hc.eval_memo_c0 hinv1 hrep hbel hallow hpat1 hcall
        have hp3 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
          hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
        refine ⟨G2, (hp1.trans hp2).trans hp3, ?_⟩
        cases r with
        | Err _ => exact hres
        | Ok _ => exact hres
    · -- `short_bound = 0`: `root_of` + `local_eval` cache
      rename_i hsb0
      have hsbEq : sb = 0#u16 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hsb0)
      subst hsbEq
      have havoid : ∀ i, Avoids W e i :=
        hinv.world.packedShortBoundZero vw0 e p hvw0 hpAt0 (packed_meta_short_bound_iff hm hsb)
      obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
      obtain ⟨root, hroot, h⟩ := bind_eq_ok h
      obtain ⟨hrootRep, hrootOrig⟩ := view_root_of_spec hinv hvw hrep hroot
      have hAgree : Agree W e (.mk σ.substOpt []) σ :=
        ⟨rfl, fun i hna => absurd (havoid i) hna⟩
      have hRestr : (CEnv.mk σ.substOpt []).Restricts σ :=
        ⟨rfl, fun i a ha => by cases ha⟩
      obtain ⟨key, hkey, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      cases o with
      | some v1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨r0, e0, σ0, a, hkEq, hr0, hv1, hsc0, hu0, hev0⟩ :=
          hinv.localEval key v1 (table_get_has' ho)
        obtain ⟨hrEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
        subst hrEq; subst heEq
        have hσEq : σ0 = .mk σ.substOpt [] := Reads.functional hr0 hrootRep
        subst hσEq
        refine ⟨G, EnginePost.refl hinv, a, hv1, fun k _ => hsc0 k CEnv.Below.root,
          by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
        rw [evalOrigin_has_free hhf]
        intro Δ' hcur hΔ'
        exact Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
      | none =>
        obtain ⟨⟨r1, self1⟩, hguard, h⟩ := bind_eq_ok h
        have hres1 : EvalResult W G Δ en self1 root e (.mk σ.substOpt []) r1 := by
          rcases guarded_spec hinv hguard with ⟨rfl, hp, hf⟩ | ⟨d1, d2, en2, hcall, rfl, hinv1⟩
          · exact ⟨G, hp, hf⟩
          · have hp1 : EnginePost W G Δ en { en with depth := d1 } G :=
              hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
            have hpat1 : PackedAt { en with depth := d1 } e p :=
              packedAt_of_same_packed ⟨vw0, hvw0, hpAt0⟩ rfl rfl
            obtain ⟨G2, hp2, hres⟩ := hc.eval_memo_c1 hinv1 hrootRep CEnv.Below.root
              (by rw [hrootOrig]; trivial) hpat1 hcall
            have hp3 : EnginePost W G2 Δ en2 { en2 with depth := d2 } G2 :=
              hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
            refine ⟨G2, (hp1.trans hp2).trans hp3, ?_⟩
            cases r1 with
            | Err _ => exact hres
            | Ok _ => exact hres
        obtain ⟨G1, hp1, hok1⟩ := hres1
        cases r1 with
        | Err f =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, hok1⟩
        | Ok val1 =>
          obtain ⟨a, hvalR, hsc0, hu0, hev0⟩ := hok1
          rw [evalOrigin_has_free hhf] at hu0 hev0
          obtain ⟨_, mode, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            refine ⟨G1, hp1, a, hvalR, fun k _ => hsc0 k CEnv.Below.root,
              by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
            rw [evalOrigin_has_free hhf]
            exact fun Δ' hcur hΔ' => Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
          obtain ⟨t', ht', h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hp2 := hp1.inv.setLocalEval (Region.idle mode (by assumption)) ht' (pack_val hkey) (hrootRep.mono hp1.ext)
            hvalR hsc0 hu0 hev0
          refine ⟨G1, hp1.trans hp2, a, hvalR.mono hp2.ext, fun k _ => hsc0 k CEnv.Below.root,
            by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
          rw [evalOrigin_has_free hhf]
          intro Δ' hcur hΔ'
          exact Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hnf : ¬ HasFree W e := hinv.world.packedHasFreeFalse vw0 e p hvw0 hpAt0 hphf
    obtain ⟨⟨r0, self1⟩, hfk, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hfkOut⟩ := fast_key_env_inline_spec hinv hrep hallow ⟨vw0, hvw0, hpAt0⟩ hm hfk
    cases r0 with
    | Err f =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, hfkOut⟩
    | Ok keyEnv =>
      obtain ⟨σ', hkeyRep, hAgree, hRestr, hBelow, hKeyUsable⟩ := hfkOut
      have hKeyAllow : (G1.handles.env keyEnv).Allows Δ := hKeyUsable Δ hallow
      have hpat1 : PackedAt self1 e p :=
        packedAt_of_same_packed ⟨vw0, hvw0, hpAt0⟩ hp1.sameT hp1.samePacked
      obtain ⟨G2, hp2, hmkOut⟩ := hc.eval_memo_keyed hp1.inv hkeyRep
        (hp1.sameD.symm ▸ hBelow _ hbel) hnf hKeyAllow hpat1 h
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases r with
      | Err _ => exact hmkOut
      | Ok v =>
        obtain ⟨a, hvr, hsc', hu', hev'⟩ := hmkOut
        have hKeyOrigEq : G2.handles.env keyEnv = G1.handles.env keyEnv :=
          hp2.ghost.envOrigin hkeyRep
        have hEnvOrigEq : G2.handles.env env1 = G.handles.env env1 :=
          (hp1.trans hp2).ghost.envOrigin hrep
        rw [evalOrigin_no_free hnf, hKeyOrigEq] at hu' hev'
        refine ⟨a, hvr, fun k hk => hsc' k (hBelow k hk), ?_, ?_⟩
        · rw [evalOrigin_no_free hnf, hEnvOrigEq]
          exact hu'.trans hKeyUsable
        · rw [evalOrigin_no_free hnf, hEnvOrigEq]
          intro Δ' hcur hΔ'
          exact Derives.eval_agree (hev' Δ' hcur (hKeyUsable Δ' hΔ')) rfl hAgree hRestr

/-! ### `eval_under_args_mut` and `eval_under_args` -/

private theorem pushArgs_substOpt' (σ : CEnv) : ∀ (as_ : List CVal), (pushArgs σ as_).substOpt = σ.substOpt
  | [] => rfl
  | a :: as_ => by
    unfold pushArgs
    rw [List.foldl_cons]
    exact pushArgs_substOpt' (σ.push a) as_

private theorem pushArgs_cell' (σ : CEnv) : ∀ (as_ : List CVal) (idx : Nat),
    (pushArgs σ as_).cell idx =
      if h : idx < as_.length then some (as_[as_.length - 1 - idx]'(by omega))
      else σ.cell (idx - as_.length)
  | [], idx => by simp [pushArgs]
  | a :: as_, idx => by
    unfold pushArgs
    rw [List.foldl_cons]
    change (pushArgs (σ.push a) as_).cell idx = _
    rw [pushArgs_cell' (σ.push a) as_ idx]
    by_cases hlt : idx < as_.length
    · have hlt' : idx < (a :: as_).length := by simp; omega
      simp only [hlt, hlt', ↓reduceDIte]
      have heq : (a :: as_).length - 1 - idx = (as_.length - 1 - idx) + 1 := by simp; omega
      simp only [heq, List.getElem_cons_succ]
    · by_cases heq : idx = as_.length
      · subst heq
        have hlt' : as_.length < (a :: as_).length := by simp
        simp only [Nat.lt_irrefl, hlt', ↓reduceDIte, Nat.sub_self]
        have hzero : (a :: as_).length - 1 - as_.length = 0 := by simp
        simp only [hzero, List.getElem_cons_zero]
        rfl
      · have hnot' : ¬ idx < (a :: as_).length := by simp; omega
        simp only [hlt, hnot', ↓reduceDIte]
        have hsub : idx - as_.length = (idx - (a :: as_).length) + 1 := by simp; omega
        rw [hsub]
        rfl

private theorem pushArgs_below {σ : CEnv} {as_ : List CVal} {k : Nat}
    (hσ : σ.Below k) (has : ∀ a ∈ as_, a.Below k) : (pushArgs σ as_).Below k := by
  induction as_ generalizing σ with
  | nil => exact hσ
  | cons a tl ih =>
    unfold pushArgs
    rw [List.foldl_cons]
    exact ih (CEnv.Below.push hσ (has a (List.mem_cons_self ..)))
      (fun b hb => has b (List.mem_cons_of_mem _ hb))

private theorem forall₂_drop {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} (k : Nat),
      List.Forall₂ R xs ys → List.Forall₂ R (xs.drop k) (ys.drop k)
  | xs, ys, 0, h => by simpa using h
  | [], [], _ + 1, .nil => .nil
  | _ :: _, _ :: _, k + 1, .cons _ htl => forall₂_drop k htl

private theorem eval_under_args_mut_loop_spec {W : World} :
    ∀ {G Δ} {iter : core.slice.iter.Iter nbe.V} {en en' : nbe.Engine}
      {env1 env' : nbe.EnvId} {σ : CEnv} {as_ : List CVal} {o : LocalOrigin},
      Inv W G Δ en → EnvRep (EngineRd en) env1 σ →
      List.Forall₂ (ReadsVal (EngineRd en)) (iter.slice.val.drop iter.i) as_ →
      o.Allows Δ → UsableBy o (G.handles.env env1) →
      (∀ u ∈ iter.slice.val.drop iter.i, UsableBy o (G.handles.val u)) →
      nbe.Engine.eval_under_args_mut_loop iter en env1 = ok (en', env') →
      ∃ G', EnginePost W G Δ en en' G' ∧
        EnvRep (EngineRd en') env' (pushArgs σ as_) ∧
        UsableBy o (G'.handles.env env') := by
  partial_induct nbe.Engine.eval_under_args_mut_loop
  intro loop ih G Δ iter en en' env1 env' σ as_ o hinv hrep hargs hallow huEnv huSlice h
  dsimp only at h
  obtain ⟨⟨oItem, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  by_cases hlt : iter.i < iter.slice.val.length
  · have hltl : iter.i < iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop] at hargs
    cases hargs with
    | cons hhd htl =>
      rename_i a asTl
      have hmemHd : iter.slice.val[iter.i] ∈ iter.slice.val.drop iter.i := by
        rw [hdrop]; exact List.mem_cons_self ..
      have huHd : UsableBy o (G.handles.val iter.slice.val[iter.i]) := huSlice _ hmemHd
      obtain ⟨⟨env2, self1⟩, hext, h⟩ := bind_eq_ok h
      obtain ⟨G1, hp1, hrep2, huEnv2J⟩ := Inv.of_extend hinv hrep hhd (huEnv Δ hallow) (huHd Δ hallow) hext
      have huEnv2 : UsableBy o (G1.handles.env env2) := by
        refine huEnv2J.trans ?_
        intro Δ' hΔ'
        exact (LocalOrigin.join_allows_refines (huEnv Δ' hΔ') (huHd Δ' hΔ')).1
      have htl1 : List.Forall₂ (ReadsVal (EngineRd self1)) (iter.slice.val.drop (iter.i + 1)) asTl :=
        htl.imp (fun _ _ hr => hr.mono hp1.ext)
      have huTl : ∀ u ∈ iter.slice.val.drop (iter.i + 1), UsableBy o (G1.handles.val u) := by
        intro u hu
        have hmemU : u ∈ iter.slice.val.drop iter.i := by
          rw [hdrop]; exact List.mem_cons_of_mem _ hu
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hu
        have hreadU : ReadsVal (EngineRd en) u (asTl[k]'(by rw [← htl.length_eq]; exact hk)) :=
          hget ▸ List.Forall₂.getElem htl k hk (by rw [← htl.length_eq]; exact hk)
        rw [hp1.ghost.valOrigin hreadU]
        exact huSlice u hmemU
      obtain ⟨G2, hp2, hrep', hu'⟩ := ih hp1.inv hrep2 htl1 hallow huEnv2 huTl h
      refine ⟨G2, hp1.trans hp2, ?_, hu'⟩
      simpa [pushArgs, List.foldl_cons] using hrep'
  · have hltl : ¬ iter.i < iter.slice.len := by simpa [Slice.len] using hlt
    simp only [hltl, ↓reduceDIte] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hdropNil : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hlt)
    rw [hdropNil] at hargs
    cases hargs
    exact ⟨G, EnginePost.refl hinv, hrep, huEnv⟩

private theorem evalOrigin_refines_of_dep {W : World} {Δ : Ctx} {H : Handles}
    {env1 : nbe.EnvId} {e : U32} {o : LocalOrigin}
    (hallow : o.Allows Δ) (huEnv : UsableBy o (H.env env1))
    (hdep : HasFree W e → ∃ c, o = .dependent c) :
    UsableBy o (evalOrigin W Δ H env1 e) := by
  unfold evalOrigin
  split
  · rename_i hhf
    obtain ⟨c, rfl⟩ := hdep hhf
    intro Δ' hΔ'
    have hc : Δ.context = c := hallow
    exact hc ▸ hΔ'
  · exact huEnv

/-- The loop-and-memo fallback of `eval_under_args_mut`: push the arguments onto `env1` and evaluate
under `eval_memo`. -/
private theorem eval_under_args_mut_fallback {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G Δ} {en en' : nbe.Engine} {env1 env1' : nbe.EnvId}
    {pushed : Slice nbe.V} {n n' : Usize} {body : U32} {σ : CEnv} {as_ : List CVal}
    {o : LocalOrigin} {r : core.result.Result nbe.V nbe.Fail} {bp}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) as_)
    (hargsBel : ∀ a ∈ as_, a.Below en.d.val)
    (hoAllow : o.Allows Δ) (huEnv : UsableBy o (G.handles.env env1))
    (huPushed : ∀ u ∈ pushed.val.take n.val, UsableBy o (G.handles.val u))
    (hdep : HasFree W body → ∃ c, o = .dependent c)
    (hpat : PackedAt en body bp) :
    (do
      let s2 ← core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V) pushed { «end» := n }
      let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s2
      let (e, env3) ← nbe.Engine.eval_under_args_mut_loop iter en env1
      let (r, self1) ← Proof.Core.eval_memo fs e env3 body bp
      ok (r, self1, env3, 0#usize)) = ok (r, en', env1', n') →
    ∃ G', EnginePost W G Δ en en' G' ∧
      ((env1' = env1 ∧ n' = n) ∨
       (n' = 0#usize ∧ EnvRep (EngineRd en') env1' (pushArgs σ as_) ∧ UsableBy o (G'.handles.env env1'))) ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok v =>
        ∃ a, ReadsVal (EngineRd en') v a ∧ ScopedBy (pushArgs σ as_).Below a ∧
          UsableBy o (G'.handles.val v) ∧
          Evidence W G'.locals o (.eval (pushArgs σ as_) body a) := by
  intro hfb
  obtain ⟨s2, hs2, hfb⟩ := bind_eq_ok hfb
  obtain ⟨_, hs2Val⟩ := slice_index_range_to_spec hs2
  obtain ⟨iter, hiter, hfb⟩ := bind_eq_ok hfb
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  have hiterEq : iter = { slice := s2, i := 0 } := (Result.ok_injective hiter).symm
  subst hiterEq
  obtain ⟨⟨eLoop, env3⟩, hloop, hfb⟩ := bind_eq_ok hfb
  obtain ⟨⟨r1, self1⟩, hmemo, hfb⟩ := bind_eq_ok hfb
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfb)
  have hdrop0 : s2.val.drop 0 = pushed.val.take n.val := by simp [hs2Val]
  obtain ⟨G1, hp1, hrep3, huEnv3⟩ :=
    eval_under_args_mut_loop_spec hinv hrep (hdrop0.symm ▸ hargs) hoAllow huEnv
      (hdrop0.symm ▸ huPushed) hloop
  have hpat1 : PackedAt eLoop body bp :=
    packedAt_of_same_packed hpat hp1.sameT hp1.samePacked
  have hbel3 : (pushArgs σ as_).Below eLoop.d.val :=
    hp1.sameD.symm ▸ pushArgs_below hbel hargsBel
  obtain ⟨G2, hp2, hmemoOut⟩ := hc.eval_memo hp1.inv hrep3 hbel3
    (huEnv3 Δ hoAllow) hpat1 hmemo
  have hp12 := hp1.trans hp2
  have hEnv3Orig : G2.handles.env env1' = G1.handles.env env1' := hp2.ghost.envOrigin hrep3
  have huEnv3' : UsableBy o (G2.handles.env env1') := hEnv3Orig.symm ▸ huEnv3
  refine ⟨G2, hp12, .inr ⟨rfl, hrep3.mono hp2.ext, huEnv3'⟩, ?_⟩
  cases r1 with
  | Err _ => exact hmemoOut
  | Ok v =>
    obtain ⟨a, hvr, hsc, huV, hev⟩ := hmemoOut
    have hRef : UsableBy o (evalOrigin W Δ G2.handles env1' body) :=
      evalOrigin_refines_of_dep hoAllow huEnv3' hdep
    exact ⟨a, hvr, hsc, huV.trans hRef, fun Δ' hcur hΔ' => hev Δ' hcur (hRef Δ' hΔ')⟩

/-- The keyed path of `eval_under_args_mut` after `prune_pushed` succeeds: `eval_memo_keyed` under
the pruned key environment, for any `eval_memo_keyed` meeting its contract. -/
private theorem eval_under_args_mut_keyed {W : World} {f} (keyed : ScopedEvalSpec W f) {G Δ} {en self1 self2 : nbe.Engine} {env1 keyEnv : nbe.EnvId}
    {s2 : Slice nbe.V} {body : U32} {σ : CEnv} {as_ : List CVal} {o : LocalOrigin} {mVal : U64}
    {bp} {r1 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) s2.val as_)
    (hargsBel : ∀ a ∈ as_, a.Below en.d.val)
    (hoAllow : o.Allows Δ) (huEnv : UsableBy o (G.handles.env env1))
    (huPushed : ∀ u ∈ s2.val, UsableBy o (G.handles.val u))
    (hnf : ¬ HasFree W body)
    (hMask : ∀ i, (i < 64 ∧ mVal.val.testBit i = true) ↔ ¬ Avoids W body i)
    (hpat : PackedAt en body bp)
    (hpp : nbe.Engine.prune_pushed en env1 s2 mVal = ok (.Ok keyEnv, self1))
    (hmk : f self1 keyEnv body bp = ok (r1, self2)) :
    ∃ G', EnginePost W G Δ en self2 G' ∧
      match (generalizing := false) r1 with
      | .Err f => FailureIn W G' Δ self2 f
      | .Ok v =>
        ∃ a, ReadsVal (EngineRd self2) v a ∧ ScopedBy (pushArgs σ as_).Below a ∧
          UsableBy o (G'.handles.val v) ∧
          Evidence W G'.locals o (.eval (pushArgs σ as_) body a) := by
  obtain ⟨G1, hp1, hppOut⟩ := prune_pushed_spec hinv hrep hargs hoAllow huEnv huPushed hpp
  obtain ⟨σ', hkeyRep, hsubOpt, hRestr, hAgreeM, huKey⟩ := hppOut
  have hAgree : Agree W body σ' (pushArgs σ as_) := by
    refine ⟨by unfold CEnv.subst; rw [hsubOpt, pushArgs_substOpt'], fun i hna => ?_⟩
    obtain ⟨hi64, htb⟩ := (hMask i).mpr hna
    exact hAgreeM i hi64 htb
  have hbel' : σ'.Below self1.d.val :=
    hp1.sameD.symm ▸ CEnv.Below.of_restricts hRestr (pushArgs_below hbel hargsBel)
  have hpat1 : PackedAt self1 body bp :=
    packedAt_of_same_packed hpat hp1.sameT hp1.samePacked
  obtain ⟨G2, hp2, hmkOut⟩ := keyed hp1.inv hkeyRep hbel' hnf (huKey Δ hoAllow) hpat1 hmk
  refine ⟨G2, hp1.trans hp2, ?_⟩
  cases r1 with
  | Err _ => exact hmkOut
  | Ok v =>
    obtain ⟨a, hvr, hsc', hu', hev'⟩ := hmkOut
    have hKeyOrigEq : G2.handles.env keyEnv = G1.handles.env keyEnv :=
      hp2.ghost.envOrigin hkeyRep
    rw [evalOrigin_no_free hnf, hKeyOrigEq] at hu' hev'
    refine ⟨a, hvr, fun k hk => hsc' k (CEnv.Below.of_restricts hRestr hk),
      hu'.trans huKey, ?_⟩
    intro Δ' hcur hΔ'
    exact Derives.eval_agree (hev' Δ' hcur (huKey Δ' hΔ')) rfl hAgree hRestr

/-- `eval_under_args_mut_keyed` for `Proof.Core`. -/
private theorem eval_under_args_mut_keyed_core {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G Δ} {en self1 self2 : nbe.Engine} {env1 keyEnv : nbe.EnvId}
    {s2 : Slice nbe.V} {body : U32} {σ : CEnv} {as_ : List CVal} {o : LocalOrigin} {mVal : U64}
    {bp} {r1 : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) s2.val as_)
    (hargsBel : ∀ a ∈ as_, a.Below en.d.val)
    (hoAllow : o.Allows Δ) (huEnv : UsableBy o (G.handles.env env1))
    (huPushed : ∀ u ∈ s2.val, UsableBy o (G.handles.val u))
    (hnf : ¬ HasFree W body)
    (hMask : ∀ i, (i < 64 ∧ mVal.val.testBit i = true) ↔ ¬ Avoids W body i)
    (hpat : PackedAt en body bp)
    (hpp : nbe.Engine.prune_pushed en env1 s2 mVal = ok (.Ok keyEnv, self1))
    (hmk : Proof.Core.eval_memo_keyed fs self1 keyEnv body bp = ok (r1, self2)) :
    ∃ G', EnginePost W G Δ en self2 G' ∧
      match (generalizing := false) r1 with
      | .Err f => FailureIn W G' Δ self2 f
      | .Ok v =>
        ∃ a, ReadsVal (EngineRd self2) v a ∧ ScopedBy (pushArgs σ as_).Below a ∧
          UsableBy o (G'.handles.val v) ∧
          Evidence W G'.locals o (.eval (pushArgs σ as_) body a) :=
  eval_under_args_mut_keyed hc.eval_memo_keyed hinv hrep hbel hargs hargsBel hoAllow huEnv huPushed hnf hMask hpat
    hpp hmk

/-- The free-mask path of `eval_under_args_mut` (non-bound node, nonzero short bound, no free
variables): prune the pushed arguments under the mask, or fall back to the loop and `eval_memo`. -/
private theorem eval_under_args_mut_step_mask {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) {G Δ} {en en' : nbe.Engine} {env1 env1' : nbe.EnvId} {pushed : Slice nbe.V}
    {n n' : Usize} {body : U32} {σ : CEnv} {as_ : List CVal} {o : LocalOrigin}
    {r : core.result.Result nbe.V nbe.Fail}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) as_)
    (hargsBel : ∀ a ∈ as_, a.Below en.d.val)
    (hoAllow : o.Allows Δ) (huEnv : UsableBy o (G.handles.env env1))
    (huPushed : ∀ u ∈ pushed.val.take n.val, UsableBy o (G.handles.val u))
    (hdep : HasFree W body → ∃ c, o = .dependent c)
    (h : Proof.Core.eval_under_args_mut (Proof.Core.body fs) en env1 pushed n body = ok (r, en', env1', n'))
    {vw bp m sb} (hvw : en.view = ok vw) (hbp : nbe.View.impl.packed vw body = ok bp)
    (hkd : ¬ bp.kind = .Bound) (hm : bp.meta = ok m) (hsb : m.short_bound = ok sb)
    (hsb0 : ¬ sb = 0#u16) (hb1 : m.has_free = ok false) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ((env1' = env1 ∧ n' = n) ∨
       (n' = 0#usize ∧ EnvRep (EngineRd en') env1' (pushArgs σ as_) ∧ UsableBy o (G'.handles.env env1'))) ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok v =>
        ∃ a, ReadsVal (EngineRd en') v a ∧ ScopedBy (pushArgs σ as_).Below a ∧
          UsableBy o (G'.handles.val v) ∧
          Evidence W G'.locals o (.eval (pushArgs σ as_) body a) := by
  rw [Proof.Core.eval_under_args_mut.eq_body] at h
  core_opaque dsimp only [Proof.Core.eval_under_args_mut.body] at h
  obtain ⟨vw', hvw', h⟩ := bind_eq_ok h
  rw [hvw] at hvw'
  cases Result.ok_injective hvw'
  obtain ⟨bp', hbp', h⟩ := bind_eq_ok h
  rw [hbp] at hbp'
  cases Result.ok_injective hbp'
  have hpat : PackedAt en body bp := ⟨vw, hvw, hbp⟩
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  have hpkEq : pk = bp.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  have hbF : b = false := by
    cases hk : bp.kind with
    | Bound => exact absurd hk hkd
    | _ =>
      rw [hk] at hb
      unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb
      exact (Result.ok_injective hb).symm
  subst hbF
  rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
  obtain ⟨m', hm', h⟩ := bind_eq_ok h
  rw [hm] at hm'
  cases Result.ok_injective hm'
  obtain ⟨sb', hsb', h⟩ := bind_eq_ok h
  rw [hsb] at hsb'
  cases Result.ok_injective hsb'
  change (if sb = 0#u16 then _ else _) = ok (r, en', env1', n') at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hsb0)] at h
  obtain ⟨b1, hb1', h⟩ := bind_eq_ok h
  rw [hb1] at hb1'
  cases Result.ok_injective hb1'
  have hfallback := eval_under_args_mut_fallback (r := r) (en' := en') (env1' := env1') (n' := n')
    hc hinv hrep hbel hargs hargsBel hoAllow huEnv huPushed hdep hpat
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs
  have hnf : ¬ HasFree W body :=
    hinv.world.packedHasFreeFalse vw body bp hvw hbp (packed_meta_has_free_iff hm hb1)
  obtain ⟨oMask, hoMask, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨tM, mVal⟩, htm, hs⟩ := bind_eq_ok hs
  have hMaskInfo : tM = en.t ∧
      (mVal ≠ scope_backend.ALL_VARIABLES →
        ∀ i, (i < 64 ∧ mVal.val.testBit i = true) ↔ ¬ Avoids W body i) := by
    cases oMask with
    | some im =>
      obtain ⟨m1, hm1, htm⟩ := bind_eq_ok htm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htm)
      have hm1Eq : m1 = core.convert.num.FromU64U32.from im := by
        simp only [lift] at hm1; exact (Result.ok_injective hm1).symm
      have hvm : nbe.View.mask vw body = ok m1 := by
        unfold nbe.View.mask
        rw [hbp, bind_ok, hoMask, bind_ok, hm1Eq]
      exact ⟨rfl, fun hne => hinv.world.viewMask vw body m1 hvw hvm hne⟩
    | none =>
      obtain ⟨b2, _, htm⟩ := bind_eq_ok htm
      cases b2 with
      | true =>
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at htm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htm)
        exact ⟨rfl, fun hne => absurd rfl hne⟩
      | false =>
        rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at htm
        obtain ⟨m1, hm1, htm⟩ := bind_eq_ok htm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htm)
        exact ⟨rfl, fun hne => hinv.world.packedMask vw body bp m1 hvw hbp hm1 hne⟩
  obtain ⟨htMEq, hMaskSpec⟩ := hMaskInfo
  subst htMEq
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  change (if mVal != scope_backend.ALL_VARIABLES then _ else _) = ok s1 at hs1
  by_cases hneAllB : (mVal != scope_backend.ALL_VARIABLES) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hneAllB)] at hs1
    have hneAll : mVal ≠ scope_backend.ALL_VARIABLES := bne_iff_ne.mp hneAllB
    have hMask := hMaskSpec hneAll
    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
    obtain ⟨cons_hit, _, hs1⟩ := bind_eq_ok hs1
    cases cons_hit with
    | true =>
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
      exact hfallback h
    | false =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs1
      obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, hs2Val⟩ := slice_index_range_to_spec hs2
      obtain ⟨⟨r0, self1⟩, hpp, hs1⟩ := bind_eq_ok hs1
      cases r0 with
      | Err f =>
        obtain ⟨G1, hp1, hppOut⟩ := prune_pushed_spec hinv hrep (hs2Val.symm ▸ hargs)
          hoAllow huEnv (hs2Val.symm ▸ huPushed) hpp
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact ⟨G1, hp1, .inl ⟨rfl, rfl⟩, hppOut⟩
      | Ok keyEnv =>
        obtain ⟨⟨r1, self2⟩, hmk, hs1⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective hs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨G2, hpost, hout⟩ := eval_under_args_mut_keyed_core hc hinv hrep hbel
          (hs2Val.symm ▸ hargs) hargsBel hoAllow huEnv (hs2Val.symm ▸ huPushed) hnf hMask hpat hpp hmk
        exact ⟨G2, hpost, .inl ⟨rfl, rfl⟩, hout⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hneAllB)] at hs1
    cases Result.ok_injective hs1
    cases Result.ok_injective hs
    exact hfallback h

/-- Physical-gate step theorem for `nbe.Engine.eval_under_args_mut` on `Proof.Core`. -/
theorem eval_under_args_mut_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalUnderArgsMutSpec W (Proof.Core.eval_under_args_mut (Proof.Core.body fs)) := by
  intro G Δ en en' env1 env1' pushed n n' body σ as_ o r
    hinv hrep hbel hnLe hargs hargsBel hoAllow huEnv huPushed hdep h
  have h0 := h
  rw [Proof.Core.eval_under_args_mut.eq_body] at h
  core_opaque dsimp only [Proof.Core.eval_under_args_mut.body] at h
  have hlenEq : (pushed.val.take n.val).length = as_.length := hargs.length_eq
  have hlenN : as_.length = n.val := by
    rw [← hlenEq, List.length_take, Nat.min_eq_left hnLe]
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨bp, hbp, h⟩ := bind_eq_ok h
  have hpat : PackedAt en body bp := ⟨vw, hvw, hbp⟩
  obtain ⟨nd, hndW, hB, _, _, _, _, _, _, _, _, _, _⟩ := hinv.world.packed vw body bp hvw hbp
  obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
  have hpkEq : pk = bp.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  by_cases hkd : bp.kind = .Bound
  · have hbT : b = true := by
      rw [hkd] at hb
      unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb
      exact (Result.ok_injective hb).symm
    subst hbT
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h
    have hndEq := hB hkd; subst hndEq
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hiEq : i = bp.a := (Result.ok_injective hi).symm; subst hiEq
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    have hidxVal : idx.val = bp.a.val := by
      simp only [lift] at hidx; rw [← Result.ok_injective hidx]; exact cast_u32_usize_val bp.a
    change (if idx < n then _ else _) = ok (r, en', env1', n') at h
    split at h
    · -- `idx < n`: read directly from `pushed[n - 1 - idx]`
      rename_i hltIdx
      have hltNat : bp.a.val < n.val := by
        have : idx.val < n.val := hltIdx; omega
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hi1Val : i1.val = n.val - 1 := by
        simp only [lift] at hi1; rw [← Result.ok_injective hi1]
        have h1 : (1#usize).val = 1 := rfl
        change (UScalar.wrapping_sub n 1#usize).val = n.val - 1
        rw [usize_wrapping_sub_val' n 1#usize (by omega), h1]
      have hi2Val : i2.val = n.val - 1 - bp.a.val := by
        simp only [lift] at hi2; rw [← Result.ok_injective hi2]
        change (UScalar.wrapping_sub i1 idx).val = n.val - 1 - bp.a.val
        rw [usize_wrapping_sub_val' i1 idx (by omega)]; omega
      have hi2LtN : i2.val < n.val := by omega
      have hi2LtP : i2.val < pushed.val.length := by omega
      have hv1Eq : pushed.val[i2.val]'hi2LtP = v1 := by
        have hsp := Slice.index_usize_spec pushed i2 hi2LtP
        rw [hv1, WP.spec_ok] at hsp
        exact hsp.symm
      have hgetTake : (pushed.val.take n.val)[i2.val]'(by rw [List.length_take, Nat.min_eq_left hnLe]; exact hi2LtN) = v1 := by
        rw [List.getElem_take]; exact hv1Eq
      have hrV1 : ReadsVal (EngineRd en) v1 (as_[i2.val]'(by omega)) :=
        hgetTake ▸ List.Forall₂.getElem hargs i2.val (by rw [List.length_take, Nat.min_eq_left hnLe]; exact hi2LtN) (by omega)
      have hcellEq : (pushArgs σ as_).cell bp.a.val = some (as_[i2.val]'(by omega)) := by
        rw [pushArgs_cell']
        have hltA : bp.a.val < as_.length := by omega
        simp only [hltA, ↓reduceDIte]
        congr 1; congr 1; omega
      have hv1Mem : v1 ∈ pushed.val.take n.val := by
        rw [← hgetTake]; exact List.getElem_mem _
      refine ⟨G, EnginePost.refl hinv, .inl ⟨rfl, rfl⟩,
        as_[i2.val]'(by omega), hrV1,
        fun k hσB => CEnv.Below.cell hσB hcellEq,
        huPushed v1 hv1Mem,
        fun _ _ _ => .bound hndW hcellEq⟩
    · -- `idx ≥ n`: lookup in `env1` at `idx - n`
      rename_i hgeIdx
      have hgeNat : n.val ≤ bp.a.val := by
        have : ¬ idx.val < n.val := hgeIdx; omega
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨⟨r0, self1⟩, hlk, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hi1Val : i1.val = bp.a.val - n.val := by
        simp only [lift] at hi1; rw [← Result.ok_injective hi1]
        change (UScalar.wrapping_sub idx n).val = bp.a.val - n.val
        rw [usize_wrapping_sub_val' idx n (by omega)]; omega
      have hi2Val : i2.val = bp.a.val - n.val := by
        simp only [lift] at hi2; rw [← Result.ok_injective hi2]
        change (BitVec.setWidth 32 i1.bv).toNat = bp.a.val - n.val
        rw [BitVec.toNat_setWidth]
        have : i1.bv.toNat = i1.val := rfl
        have hbpB : bp.a.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using bp.a.hBounds
        rw [this, hi1Val, Nat.mod_eq_of_lt (by omega)]
      unfold nbe.Engine.lookup at hlk
      obtain ⟨vwL, hvwL, hlk⟩ := bind_eq_ok hlk
      obtain ⟨rL, hrL, hlk⟩ := bind_eq_ok hlk
      cases rL with
      | Err errL =>
        obtain ⟨⟨fL, selfL⟩, hfl, hlk⟩ := bind_eq_ok hlk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
        exact ⟨G, EnginePost.of_fail_lookup hinv hfl, .inl ⟨rfl, rfl⟩,
          FailureIn.of_plain (fail_lookup_plain hfl)⟩
      | Ok v =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
        obtain ⟨hcell, a, hσc, hva⟩ := view_lookup_spec hvwL hinv.cache.envChain hrep hrL
        have hcellP : (pushArgs σ as_).cell bp.a.val = some a := by
          rw [pushArgs_cell']
          have hnotA : ¬ bp.a.val < as_.length := by omega
          simp only [hnotA, ↓reduceDIte]
          rwa [show bp.a.val - as_.length = i2.val by omega]
        refine ⟨G, EnginePost.refl hinv, .inl ⟨rfl, rfl⟩, a, hva,
          fun k hσB => CEnv.Below.cell hσB hcellP,
          (hinv.envOrigin env1 σ i2.val v hrep hcell).trans huEnv,
          fun _ _ _ => .bound hndW hcellP⟩
  · have hbF : b = false := by
      cases hk : bp.kind with
      | Bound => exact absurd hk hkd
      | _ =>
        rw [hk] at hb
        unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb
        exact (Result.ok_injective hb).symm
    subst hbF
    rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    obtain ⟨sb, hsb, h⟩ := bind_eq_ok h
    change (if sb = 0#u16 then _ else _) = ok (r, en', env1', n') at h
    split at h
    · -- `short_bound = 0`: evaluate in `root_of env1`
      rename_i hsb0
      subst hsb0
      have havoid : ∀ i, Avoids W body i :=
        hinv.world.packedShortBoundZero vw body bp hvw hbp (packed_meta_short_bound_iff hm hsb)
      obtain ⟨vw1, hvw1, h⟩ := bind_eq_ok h
      obtain ⟨ei, hei, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, self1⟩, hev, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hrootRep, hrootOrig⟩ := view_root_of_spec hinv hvw1 hrep hei
      obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv hrootRep CEnv.Below.root
        (by rw [hrootOrig]; trivial) hev
      refine ⟨G1, hp1, .inl ⟨rfl, rfl⟩, ?_⟩
      cases r1 with
      | Err _ => exact hevOut
      | Ok v =>
        obtain ⟨a, hvr, hsc0, hu0, hev0⟩ := hevOut
        have hrootOrig1 : G1.handles.env ei = .independent := by
          rw [hp1.ghost.envOrigin hrootRep, hrootOrig]
        have huRoot : UsableBy o (G1.handles.env ei) := by
          rw [hrootOrig1]; exact LocalOrigin.Refines.independent _
        have hRef : UsableBy o (evalOrigin W Δ G1.handles ei body) :=
          evalOrigin_refines_of_dep hoAllow huRoot hdep
        have hAgree : Agree W body (.mk σ.substOpt []) (pushArgs σ as_) :=
          ⟨by unfold CEnv.subst; rw [pushArgs_substOpt']; rfl, fun i hna => absurd (havoid i) hna⟩
        have hRestr : (CEnv.mk σ.substOpt []).Restricts (pushArgs σ as_) :=
          ⟨(pushArgs_substOpt' σ as_).symm, fun i a ha => by cases ha⟩
        refine ⟨a, hvr, fun k _ => hsc0 k CEnv.Below.root, hu0.trans hRef, ?_⟩
        intro Δ' hcur hΔ'
        exact Derives.eval_agree (hev0 Δ' hcur (hRef Δ' hΔ')) rfl hAgree hRestr
    · -- `short_bound ≠ 0`: try `prune_pushed` + `eval_memo_keyed`, else extend loop + `eval_memo`
      rename_i hsb0
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      have hfallback := eval_under_args_mut_fallback (r := r) (en' := en') (env1' := env1') (n' := n')
        hc hinv hrep hbel hargs hargsBel hoAllow huEnv huPushed hdep hpat
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs
        cases Result.ok_injective hs
        exact hfallback h
      | false =>
        exact eval_under_args_mut_step_mask hc hinv hrep hbel hargs hargsBel hoAllow huEnv huPushed hdep h0
          hvw hbp hkd hm hsb hsb0 hb1

/-- Physical-gate step theorem for `nbe.Engine.eval_under_args` on `Proof.Core`. -/
theorem eval_under_args_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    EvalUnderArgsSpec W (Proof.Core.eval_under_args (Proof.Core.body fs)) := by
  rw [Proof.Core.eval_under_args.eq_body]
  intro G Δ en en' env1 pushed body σ as_ o r
    hinv hrep hbel hargs hargsBel hoAllow huEnv huPushed hdep h
  core_opaque dsimp only [Proof.Core.eval_under_args.body] at h
  obtain ⟨⟨r1, self1, env1', n'⟩, hmut, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have htake : pushed.val.take (Slice.len pushed).val = pushed.val := by
    simp [Slice.len]
  obtain ⟨G', hp', _, hres⟩ := hc.eval_under_args_mut hinv hrep hbel
    (by simp [Slice.len]) (htake.symm ▸ hargs) hargsBel hoAllow huEnv (htake.symm ▸ huPushed) hdep hmut
  exact ⟨G', hp', hres⟩

/-! ### Twin replay of `eval_memo_step` over the pure member -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

/-- The twin's pure member of `nbe.Engine.eval_memo`. -/
private noncomputable abbrev evalMemoMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.member


private theorem evalMemoGuardedResult {I : Type} {In Out : I → Type}
    {cc : ∀ i, In i → Core pureSignature (Out i)} {q rest : Cursor pureSignature}
    {W : World} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
    {σ : CEnv} {r : core.result.Result nbe.V nbe.Fail}
    {call : U32 → MBody pureSignature I In Out (core.result.Result nbe.V nbe.Fail × nbe.Engine)}
    (hinv : Inv W G Δ en)
    (hcall : ∀ {depth result afterCall tail}, Inv W G Δ { en with depth := depth } →
      (call depth).evalWith cc (call depth).entry q = ok ((result, afterCall), tail) →
        EvalResult W G Δ { en with depth := depth } afterCall env1 e σ result)
    (run : let guarded :=
        (MBody.lift (lift (en.depth.wrapping_add 1#u32))).bind fun depth =>
          if _ : depth > en.depth_limit then
            MBody.lift (do
              let restored ← lift (depth.wrapping_sub 1#u32)
              let (failure, next) ← ({ en with depth := restored } : nbe.Engine).fail_depth_limit
              Result.ok (core.result.Result.Err (T := nbe.V) failure, next))
          else (call depth).bind fun result =>
            MBody.lift (do
              let restored ← lift (result.2.depth.wrapping_sub 1#u32)
              Result.ok (result.1, { result.2 with depth := restored }))
      guarded.evalWith cc guarded.entry q = ok ((r, en'), rest)) :
    EvalResult W G Δ en en' env1 e σ r := by
  obtain ⟨depth, _, run⟩ := bind_lift_ok run
  by_cases limit : depth > en.depth_limit
  · replace run := (evalWith_dite_pos limit).symm.trans run
    obtain ⟨out, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨restored, _, out⟩ := bind_eq_ok out
    obtain ⟨⟨failure, _⟩, failed, out⟩ := bind_eq_ok out
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
    have hp : EnginePost W G Δ en { en with depth := restored } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    exact ⟨G, hp.trans (EnginePost.of_fail_depth_limit hp.inv failed),
      FailureIn.of_plain (fail_depth_limit_plain failed)⟩
  · replace run := (evalWith_dite_neg limit).symm.trans run
    obtain ⟨⟨result, afterCall⟩, _, callRun, run⟩ := MBody.evalWith_bind_ok run
    have hp1 : EnginePost W G Δ en { en with depth := depth } G :=
      hinv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hinv.trialEvals
    obtain ⟨G2, hp2, hres⟩ := hcall hp1.inv callRun
    obtain ⟨out, _⟩ := MBody.evalWith_lift_ok run
    obtain ⟨restored, _, out⟩ := bind_eq_ok out
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
    have hp3 : EnginePost W G2 Δ afterCall { afterCall with depth := restored } G2 :=
      hp2.inv.of_control rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hp2.inv.trialEvals
    exact ⟨G2, (hp1.trans hp2).trans hp3, by cases result <;> exact hres⟩

/-- `eval_memo_step` over the twin's pure member: `guarded` is inlined in the member, with depth-limit failure and restoration of the caller's depth. The closure and keyed evaluations
use their group contracts, and `fast_key_env_inline` uses its source equation. -/
theorem eval_memo_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hC0 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) q (x1, x2)))
    (hC1 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) q (x1, x2)))
    (hKeyed : ∀ q, AllReplies (LegalReply cl own) q →
      ScopedEvalSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.index) q (x1, x2, x3, x4)))
    (hFast : ∀ {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {env1 : nbe.EnvId} {e : U32}
        {m : scope_backend.PackedMeta} {out} {q q' : Cursor pureSignature},
      Inv W G Δ en →
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).eval
          (Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline en env1 e m).entry q = ok (out, q') →
      AllReplies (LegalReply cl own) q → nbe.Engine.fast_key_env_inline en env1 e m = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalPackedSpec W (fun en env1 e p =>
        atCursor (fun x => (evalMemoMember x).evalWith cc (evalMemoMember x).entry) q (en, env1, e, p)) := by
  intro q hq G Δ en en' env1 e p σ r hinv hrep hbel hallow hpat h
  obtain ⟨rest, h⟩ := of_atCursor h
  dsimp only [evalMemoMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.member.eq_body] at h
  obtain ⟨m, hm, h⟩ := bind_lift_ok h
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  obtain ⟨vw0, hvw0, hpAt0⟩ := hpat
  have hphf := packed_meta_has_free_iff hm hb
  cases b with
  | true =>
    replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
    have hhf : HasFree W e := hinv.world.packedHasFreeTrue vw0 e p hvw0 hpAt0 hphf
    obtain ⟨sb, hsb, h⟩ := bind_lift_ok h
    by_cases hsb0 : (sb != 0#u16) = true
    · replace h := (evalWith_dite_pos hsb0).symm.trans h
      refine evalMemoGuardedResult hinv ?_ h
      intro depth result afterCall tail hinv1 callRun
      have hpat1 : PackedAt { en with depth := depth } e p :=
        packedAt_of_same_packed ⟨vw0, hvw0, hpAt0⟩ rfl rfl
      exact hC0 q hq hinv1 hrep hbel hallow hpat1
        (atCursor_of (MBody.evalWith_call_ok callRun))
    · replace h := (evalWith_dite_neg hsb0).symm.trans h
      have hsbEq : sb = 0#u16 := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hsb0)
      subst sb
      have havoid : ∀ i, Avoids W e i :=
        hinv.world.packedShortBoundZero vw0 e p hvw0 hpAt0 (packed_meta_short_bound_iff hm hsb)
      obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
      obtain ⟨root, hroot, h⟩ := bind_lift_ok h
      obtain ⟨hrootRep, hrootOrig⟩ := view_root_of_spec hinv hvw hrep hroot
      have hAgree : Agree W e (.mk σ.substOpt []) σ :=
        ⟨rfl, fun i hna => absurd (havoid i) hna⟩
      have hRestr : (CEnv.mk σ.substOpt []).Restricts σ :=
        ⟨rfl, fun i a ha => by cases ha⟩
      obtain ⟨key, hkey, h⟩ := bind_lift_ok h
      obtain ⟨o, ho, h⟩ := bind_lift_ok h
      cases o with
      | some v1 =>
        obtain ⟨out, _⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
        obtain ⟨r0, e0, σ0, a, hkEq, hr0, hv1, hsc0, hu0, hev0⟩ :=
          hinv.localEval key v1 (table_get_has' ho)
        obtain ⟨hrEq, heEq⟩ := pack_inj (hkEq.symm.trans (pack_val hkey))
        subst hrEq; subst heEq
        have hσEq : σ0 = .mk σ.substOpt [] := Reads.functional hr0 hrootRep
        subst hσEq
        refine ⟨G, EnginePost.refl hinv, a, hv1, fun k _ => hsc0 k CEnv.Below.root,
          by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
        rw [evalOrigin_has_free hhf]
        intro Δ' hcur hΔ'
        exact Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
      | none =>
        obtain ⟨⟨r1, self1⟩, _, guardRun, afterGuard⟩ := MBody.evalWith_bind_ok h
        have hres1 : EvalResult W G Δ en self1 root e (.mk σ.substOpt []) r1 := by
          refine evalMemoGuardedResult hinv ?_ guardRun
          intro depth result afterCall tail hinv1 callRun
          have hpat1 : PackedAt { en with depth := depth } e p :=
            packedAt_of_same_packed ⟨vw0, hvw0, hpAt0⟩ rfl rfl
          exact hC1 q hq hinv1 hrootRep CEnv.Below.root (by rw [hrootOrig]; trivial) hpat1
            (atCursor_of (MBody.evalWith_call_ok callRun))
        obtain ⟨G1, hp1, hok1⟩ := hres1
        cases r1 with
        | Err f =>
          obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterGuard
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
          exact ⟨G1, hp1, hok1⟩
        | Ok val1 =>
          obtain ⟨out, _⟩ := MBody.evalWith_lift_ok afterGuard
          obtain ⟨a, hvalR, hsc0, hu0, hev0⟩ := hok1
          rw [evalOrigin_has_free hhf] at hu0 hev0
          obtain ⟨_, mode, out⟩ := bind_eq_ok out
          split at out
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
            refine ⟨G1, hp1, a, hvalR, fun k _ => hsc0 k CEnv.Below.root,
              by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
            rw [evalOrigin_has_free hhf]
            exact fun Δ' hcur hΔ' => Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
          obtain ⟨t', ht', out⟩ := bind_eq_ok out
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
          have hp2 := hp1.inv.setLocalEval (Region.idle mode (by assumption)) ht' (pack_val hkey) (hrootRep.mono hp1.ext)
            hvalR hsc0 hu0 hev0
          refine ⟨G1, hp1.trans hp2, a, hvalR.mono hp2.ext, fun k _ => hsc0 k CEnv.Below.root,
            by rw [evalOrigin_has_free hhf]; exact hu0, ?_⟩
          rw [evalOrigin_has_free hhf]
          intro Δ' hcur hΔ'
          exact Derives.eval_agree (hev0 Δ' hcur hΔ') rfl hAgree hRestr
  | false =>
    replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
    have hnf : ¬ HasFree W e := hinv.world.packedHasFreeFalse vw0 e p hvw0 hpAt0 hphf
    obtain ⟨⟨r0, self1⟩, q1, keyRun, h⟩ := bind_body_ok h
    have hfk := hFast hinv keyRun hq
    have legal₁ : AllReplies (LegalReply cl own) q1 := by
      obtain ⟨front, rfl⟩ := body_prefix _ _ keyRun
      exact allReplies_suffix hq
    obtain ⟨G1, hp1, hfkOut⟩ := fast_key_env_inline_spec hinv hrep hallow ⟨vw0, hvw0, hpAt0⟩ hm hfk
    cases r0 with
    | Err f =>
      obtain ⟨out, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective out)
      exact ⟨G1, hp1, hfkOut⟩
    | Ok keyEnv =>
      obtain ⟨σ', hkeyRep, hAgree, hRestr, hBelow, hKeyUsable⟩ := hfkOut
      have hKeyAllow : (G1.handles.env keyEnv).Allows Δ := hKeyUsable Δ hallow
      have hpat1 : PackedAt self1 e p :=
        packedAt_of_same_packed ⟨vw0, hvw0, hpAt0⟩ hp1.sameT hp1.samePacked
      obtain ⟨G2, hp2, hmkOut⟩ := (hKeyed q1 legal₁) hp1.inv hkeyRep
        (hp1.sameD.symm ▸ hBelow _ hbel) hnf hKeyAllow hpat1
        (atCursor_of (MBody.evalWith_call_ok h))
      refine ⟨G2, hp1.trans hp2, ?_⟩
      cases r with
      | Err _ => exact hmkOut
      | Ok v =>
        obtain ⟨a, hvr, hsc', hu', hev'⟩ := hmkOut
        have hKeyOrigEq : G2.handles.env keyEnv = G1.handles.env keyEnv :=
          hp2.ghost.envOrigin hkeyRep
        have hEnvOrigEq : G2.handles.env env1 = G.handles.env env1 :=
          (hp1.trans hp2).ghost.envOrigin hrep
        rw [evalOrigin_no_free hnf, hKeyOrigEq] at hu' hev'
        refine ⟨a, hvr, fun k hk => hsc' k (hBelow k hk), ?_, ?_⟩
        · rw [evalOrigin_no_free hnf, hEnvOrigEq]
          exact hu'.trans hKeyUsable
        · rw [evalOrigin_no_free hnf, hEnvOrigEq]
          intro Δ' hcur hΔ'
          exact Derives.eval_agree (hev' Δ' hcur (hKeyUsable Δ' hΔ')) rfl hAgree hRestr


private noncomputable abbrev evalUnderArgsMutMember :=
  Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.member

/-- The fallback extends the environment over the selected arguments before memoizing evaluation. -/
private noncomputable abbrev evalUnderArgsFallback (en : nbe.Engine) (env1 : nbe.EnvId)
    (pushed : Slice nbe.V) (n : Usize) (body : U32) (bp : scope_backend.PackedNode) :
    MBody pureSignature (Fin 150) Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
      Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
      (core.result.Result nbe.V nbe.Fail × nbe.Engine × nbe.EnvId × Usize) :=
  (MBody.lift (core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V) pushed { «end» := n })).bind fun slice =>
    (MBody.lift (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter slice)).bind fun iter =>
      (MBody.lift (nbe.Engine.eval_under_args_mut_loop iter en env1)).bind fun next =>
        (MBody.call
          (In := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In)
          (Out := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out)
          Twin.Body.Kernel.nbe.Engine.eval_memo.index (next.1, next.2, body, bp)).bind fun result =>
          MBody.lift (ok (result.1, result.2, next.2, 0#usize))

/-- The loop-and-memo fallback of the Twin `eval_under_args_mut`. -/
private theorem eval_under_args_mut_fallbackP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hMemo : ∀ q, AllReplies (LegalReply cl own) q →
      EvalPackedSpec W (fun en env1 body bp =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.eval_memo.index) q (en, env1, body, bp)))
    {G Δ} {en en' : nbe.Engine} {env1 env1' : nbe.EnvId}
    {pushed : Slice nbe.V} {n n' : Usize} {body : U32} {σ : CEnv} {as_ : List CVal}
    {o : LocalOrigin} {r : core.result.Result nbe.V nbe.Fail} {bp} {rest : Cursor pureSignature}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ) (hbel : σ.Below en.d.val)
    (hargs : List.Forall₂ (ReadsVal (EngineRd en)) (pushed.val.take n.val) as_)
    (hargsBel : ∀ a ∈ as_, a.Below en.d.val)
    (hoAllow : o.Allows Δ) (huEnv : UsableBy o (G.handles.env env1))
    (huPushed : ∀ u ∈ pushed.val.take n.val, UsableBy o (G.handles.val u))
    (hdep : HasFree W body → ∃ c, o = .dependent c)
    (hpat : PackedAt en body bp)
    {qF : Cursor pureSignature} (legalF : AllReplies (LegalReply cl own) qF)
    (hfb : (evalUnderArgsFallback en env1 pushed n body bp).evalWith cc
      (evalUnderArgsFallback en env1 pushed n body bp).entry qF = ok ((r, en', env1', n'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ((env1' = env1 ∧ n' = n) ∨
       (n' = 0#usize ∧ EnvRep (EngineRd en') env1' (pushArgs σ as_) ∧ UsableBy o (G'.handles.env env1'))) ∧
      match (generalizing := false) r with
      | .Err f => FailureIn W G' Δ en' f
      | .Ok v =>
        ∃ a, ReadsVal (EngineRd en') v a ∧ ScopedBy (pushArgs σ as_).Below a ∧
          UsableBy o (G'.handles.val v) ∧
          Evidence W G'.locals o (.eval (pushArgs σ as_) body a) := by
  dsimp only [evalUnderArgsFallback] at hfb
  obtain ⟨s2, hs2, hfb⟩ := bind_lift_ok hfb
  obtain ⟨_, hs2Val⟩ := slice_index_range_to_spec hs2
  obtain ⟨iter, hiter, hfb⟩ := bind_lift_ok hfb
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  have hiterEq : iter = { slice := s2, i := 0 } := (Result.ok_injective hiter).symm
  subst hiterEq
  obtain ⟨⟨eLoop, env3⟩, hloop, hfb⟩ := bind_lift_ok hfb
  obtain ⟨⟨r1, self1⟩, _, hmemo, hfb⟩ := bind_call_ok hfb
  obtain ⟨hfb, _⟩ := MBody.evalWith_lift_ok hfb
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfb)
  have hdrop0 : s2.val.drop 0 = pushed.val.take n.val := by simp [hs2Val]
  obtain ⟨G1, hp1, hrep3, huEnv3⟩ :=
    eval_under_args_mut_loop_spec hinv hrep (hdrop0.symm ▸ hargs) hoAllow huEnv
      (hdrop0.symm ▸ huPushed) hloop
  have hpat1 : PackedAt eLoop body bp :=
    packedAt_of_same_packed hpat hp1.sameT hp1.samePacked
  have hbel3 : (pushArgs σ as_).Below eLoop.d.val :=
    hp1.sameD.symm ▸ pushArgs_below hbel hargsBel
  obtain ⟨G2, hp2, hmemoOut⟩ := hMemo qF legalF hp1.inv hrep3 hbel3
    (huEnv3 Δ hoAllow) hpat1 (atCursor_of hmemo)
  have hp12 := hp1.trans hp2
  have hEnv3Orig : G2.handles.env env3 = G1.handles.env env3 := hp2.ghost.envOrigin hrep3
  have huEnv3' : UsableBy o (G2.handles.env env3) := hEnv3Orig.symm ▸ huEnv3
  refine ⟨G2, hp12, .inr ⟨rfl, hrep3.mono hp2.ext, huEnv3'⟩, ?_⟩
  cases r1 with
  | Err _ => exact hmemoOut
  | Ok v =>
    obtain ⟨a, hvr, hsc, huV, hev⟩ := hmemoOut
    have hRef : UsableBy o (evalOrigin W Δ G2.handles env3 body) :=
      evalOrigin_refines_of_dep hoAllow huEnv3' hdep
    exact ⟨a, hvr, hsc, huV.trans hRef, fun Δ' hcur hΔ' => hev Δ' hcur (hRef Δ' hΔ')⟩

/-- Replay evaluation under mutable arguments on a legal reply cursor. -/
theorem eval_under_args_mut_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hpre : ∀ i x q w mid, cc i x q = ok (w, mid) → ∃ front, q = front ++ mid)
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun en env1 body => atCursor (cc Twin.Body.Kernel.nbe.Engine.eval.index) q (en, env1, body)))
    (hMemo : ∀ q, AllReplies (LegalReply cl own) q →
      EvalPackedSpec W (fun en env1 body bp =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.eval_memo.index) q (en, env1, body, bp)))
    (hKeyed : ∀ q, AllReplies (LegalReply cl own) q →
      ScopedEvalSpec W (fun en env1 body bp =>
        atCursor (cc Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.index) q (en, env1, body, bp)))
    (hPackedSrc : ∀ {G Δ en vw body q out}, Inv W G Δ en → en.view = ok vw → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.nbe.View.impl.packed vw body) q = ok out →
        nbe.View.impl.packed vw body = ok out)
    (hMaskSrc : ∀ {G Δ en bp q out}, Inv W G Δ en → AllReplies (LegalReply cl own) q →
      bodyAt (Twin.Body.Kernel.scope_backend.Storage.mask_from_packed en.t.scope bp) q = ok out →
        scope_backend.Storage.mask_from_packed en.t.scope bp = ok out) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsMutSpec W (fun en env1 pushed n body =>
        atCursor (fun arg => (evalUnderArgsMutMember arg).evalWith cc (evalUnderArgsMutMember arg).entry)
          q (en, env1, pushed, n, body)) := by
  intro q hq G Δ en en' env1 env1' pushed n n' body σ as_ o r
    hinv hrep hbel hnLe hargs hargsBel hoAllow huEnv huPushed hdep h
  obtain ⟨rest, h⟩ := of_atCursor h
  dsimp only [evalUnderArgsMutMember] at h
  rw [Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.member.eq_body] at h
  have hlenEq : (pushed.val.take n.val).length = as_.length := hargs.length_eq
  have hlenN : as_.length = n.val := by
    rw [← hlenEq, List.length_take, Nat.min_eq_left hnLe]
  obtain ⟨vw, hvw, h⟩ := bind_lift_ok h
  obtain ⟨bp, qP, packedRun, h⟩ := bind_body_ok h
  have hbp := hPackedSrc hinv hvw hq (bodyAt_of packedRun)
  have legalP : AllReplies (LegalReply cl own) qP := by
    obtain ⟨front, rfl⟩ := body_prefix _ _ packedRun
    exact allReplies_suffix hq
  have hpat : PackedAt en body bp := ⟨vw, hvw, hbp⟩
  obtain ⟨nd, hndW, hB, _, _, _, _, _, _, _, _, _, _⟩ := hinv.world.packed vw body bp hvw hbp
  obtain ⟨pk, hpk, h⟩ := bind_lift_ok h
  have hpkEq : pk = bp.kind := (Result.ok_injective hpk).symm
  subst hpkEq
  obtain ⟨b, hb, h⟩ := bind_lift_ok h
  by_cases hkd : bp.kind = .Bound
  · have hbT : b = true := by
      rw [hkd] at hb
      unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb
      exact (Result.ok_injective hb).symm
    replace h := (evalWith_dite_pos hbT).symm.trans h
    obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
    have hndEq := hB hkd; subst hndEq
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    have hiEq : i = bp.a := (Result.ok_injective hi).symm; subst hiEq
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    have hidxVal : idx.val = bp.a.val := by
      simp only [lift] at hidx; rw [← Result.ok_injective hidx]; exact cast_u32_usize_val bp.a
    change (if idx < n then _ else _) = ok (r, en', env1', n') at h
    split at h
    · -- `idx < n`: read directly from `pushed[n - 1 - idx]`
      rename_i hltIdx
      have hltNat : bp.a.val < n.val := by
        have : idx.val < n.val := hltIdx; omega
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hi1Val : i1.val = n.val - 1 := by
        simp only [lift] at hi1; rw [← Result.ok_injective hi1]
        have h1 : (1#usize).val = 1 := rfl
        change (UScalar.wrapping_sub n 1#usize).val = n.val - 1
        rw [usize_wrapping_sub_val' n 1#usize (by omega), h1]
      have hi2Val : i2.val = n.val - 1 - bp.a.val := by
        simp only [lift] at hi2; rw [← Result.ok_injective hi2]
        change (UScalar.wrapping_sub i1 idx).val = n.val - 1 - bp.a.val
        rw [usize_wrapping_sub_val' i1 idx (by omega)]; omega
      have hi2LtN : i2.val < n.val := by omega
      have hi2LtP : i2.val < pushed.val.length := by omega
      have hv1Eq : pushed.val[i2.val]'hi2LtP = v1 := by
        have hsp := Slice.index_usize_spec pushed i2 hi2LtP
        rw [hv1, WP.spec_ok] at hsp
        exact hsp.symm
      have hgetTake : (pushed.val.take n.val)[i2.val]'(by rw [List.length_take, Nat.min_eq_left hnLe]; exact hi2LtN) = v1 := by
        rw [List.getElem_take]; exact hv1Eq
      have hrV1 : ReadsVal (EngineRd en) v1 (as_[i2.val]'(by omega)) :=
        hgetTake ▸ List.Forall₂.getElem hargs i2.val (by rw [List.length_take, Nat.min_eq_left hnLe]; exact hi2LtN) (by omega)
      have hcellEq : (pushArgs σ as_).cell bp.a.val = some (as_[i2.val]'(by omega)) := by
        rw [pushArgs_cell']
        have hltA : bp.a.val < as_.length := by omega
        simp only [hltA, ↓reduceDIte]
        congr 1; congr 1; omega
      have hv1Mem : v1 ∈ pushed.val.take n.val := by
        rw [← hgetTake]; exact List.getElem_mem _
      refine ⟨G, EnginePost.refl hinv, .inl ⟨rfl, rfl⟩,
        as_[i2.val]'(by omega), hrV1,
        fun k hσB => CEnv.Below.cell hσB hcellEq,
        huPushed v1 hv1Mem,
        fun _ _ _ => .bound hndW hcellEq⟩
    · -- `idx ≥ n`: lookup in `env1` at `idx - n`
      rename_i hgeIdx
      have hgeNat : n.val ≤ bp.a.val := by
        have : ¬ idx.val < n.val := hgeIdx; omega
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      obtain ⟨⟨r0, self1⟩, hlk, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hi1Val : i1.val = bp.a.val - n.val := by
        simp only [lift] at hi1; rw [← Result.ok_injective hi1]
        change (UScalar.wrapping_sub idx n).val = bp.a.val - n.val
        rw [usize_wrapping_sub_val' idx n (by omega)]; omega
      have hi2Val : i2.val = bp.a.val - n.val := by
        simp only [lift] at hi2; rw [← Result.ok_injective hi2]
        change (BitVec.setWidth 32 i1.bv).toNat = bp.a.val - n.val
        rw [BitVec.toNat_setWidth]
        have : i1.bv.toNat = i1.val := rfl
        have hbpB : bp.a.val < 2 ^ 32 := by simpa [UScalarTy.U32_numBits_eq] using bp.a.hBounds
        rw [this, hi1Val, Nat.mod_eq_of_lt (by omega)]
      unfold nbe.Engine.lookup at hlk
      obtain ⟨vwL, hvwL, hlk⟩ := bind_eq_ok hlk
      obtain ⟨rL, hrL, hlk⟩ := bind_eq_ok hlk
      cases rL with
      | Err errL =>
        obtain ⟨⟨fL, selfL⟩, hfl, hlk⟩ := bind_eq_ok hlk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
        exact ⟨G, EnginePost.of_fail_lookup hinv hfl, .inl ⟨rfl, rfl⟩,
          FailureIn.of_plain (fail_lookup_plain hfl)⟩
      | Ok v =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
        obtain ⟨hcell, a, hσc, hva⟩ := view_lookup_spec hvwL hinv.cache.envChain hrep hrL
        have hcellP : (pushArgs σ as_).cell bp.a.val = some a := by
          rw [pushArgs_cell']
          have hnotA : ¬ bp.a.val < as_.length := by omega
          simp only [hnotA, ↓reduceDIte]
          rwa [show bp.a.val - as_.length = i2.val by omega]
        refine ⟨G, EnginePost.refl hinv, .inl ⟨rfl, rfl⟩, a, hva,
          fun k hσB => CEnv.Below.cell hσB hcellP,
          (hinv.envOrigin env1 σ i2.val v hrep hcell).trans huEnv,
          fun _ _ _ => .bound hndW hcellP⟩
  · have hbF : b = false := by
      cases hk : bp.kind with
      | Bound => exact absurd hk hkd
      | _ =>
        rw [hk] at hb
        unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at hb
        exact (Result.ok_injective hb).symm
    replace h := (evalWith_dite_neg (show ¬ b = true by simp [hbF])).symm.trans h
    obtain ⟨m, hm, h⟩ := bind_lift_ok h
    obtain ⟨sb, hsb, h⟩ := bind_lift_ok h
    by_cases hsb0 : sb = 0#u16
    · replace h := (evalWith_dite_pos hsb0).symm.trans h
      subst sb
      have havoid : ∀ i, Avoids W body i :=
        hinv.world.packedShortBoundZero vw body bp hvw hbp (packed_meta_short_bound_iff hm hsb)
      obtain ⟨vw1, hvw1, h⟩ := bind_lift_ok h
      obtain ⟨ei, hei, h⟩ := bind_lift_ok h
      obtain ⟨⟨r1, self1⟩, _, hev, h⟩ := bind_call_ok h
      obtain ⟨h, _⟩ := MBody.evalWith_lift_ok h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hrootRep, hrootOrig⟩ := view_root_of_spec hinv hvw1 hrep hei
      obtain ⟨G1, hp1, hevOut⟩ := hEval qP legalP hinv hrootRep CEnv.Below.root
        (by rw [hrootOrig]; trivial) (atCursor_of hev)
      refine ⟨G1, hp1, .inl ⟨rfl, rfl⟩, ?_⟩
      cases r1 with
      | Err _ => exact hevOut
      | Ok v =>
        obtain ⟨a, hvr, hsc0, hu0, hev0⟩ := hevOut
        have hrootOrig1 : G1.handles.env ei = .independent := by
          rw [hp1.ghost.envOrigin hrootRep, hrootOrig]
        have huRoot : UsableBy o (G1.handles.env ei) := by
          rw [hrootOrig1]; exact LocalOrigin.Refines.independent _
        have hRef : UsableBy o (evalOrigin W Δ G1.handles ei body) :=
          evalOrigin_refines_of_dep hoAllow huRoot hdep
        have hAgree : Agree W body (.mk σ.substOpt []) (pushArgs σ as_) :=
          ⟨by unfold CEnv.subst; rw [pushArgs_substOpt']; rfl, fun i hna => absurd (havoid i) hna⟩
        have hRestr : (CEnv.mk σ.substOpt []).Restricts (pushArgs σ as_) :=
          ⟨(pushArgs_substOpt' σ as_).symm, fun i a ha => by cases ha⟩
        refine ⟨a, hvr, fun k _ => hsc0 k CEnv.Below.root, hu0.trans hRef, ?_⟩
        intro Δ' hcur hΔ'
        exact Derives.eval_agree (hev0 Δ' hcur (hRef Δ' hΔ')) rfl hAgree hRestr
    · replace h := (evalWith_dite_neg hsb0).symm.trans h
      obtain ⟨b1, hb1, h⟩ := bind_lift_ok h
      have hfallback {qF : Cursor pureSignature} (legalF : AllReplies (LegalReply cl own) qF) :=
        eval_under_args_mut_fallbackP (cc := cc) hMemo (r := r) (en' := en') (env1' := env1') (n' := n')
          (rest := rest) hinv hrep hbel hargs hargsBel hoAllow huEnv huPushed hdep hpat legalF
      obtain ⟨stage, qStage, hs, finish⟩ := MBody.evalWith_bind_ok h
      have legalStage : AllReplies (LegalReply cl own) qStage := by
        obtain ⟨front, rfl⟩ := member_prefix hpre _ _ hs
        exact allReplies_suffix legalP
      cases b1 with
      | true =>
        replace hs := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hs
        obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs
        cases Result.ok_injective eq
        exact hfallback legalStage finish
      | false =>
        replace hs := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hs
        have hnf : ¬ HasFree W body :=
          hinv.world.packedHasFreeFalse vw body bp hvw hbp (packed_meta_has_free_iff hm hb1)
        obtain ⟨oMask, hoMask, hs⟩ := bind_lift_ok hs
        obtain ⟨⟨tM, mVal⟩, qMask, htm, hs⟩ := MBody.evalWith_bind_ok hs
        have legalMask : AllReplies (LegalReply cl own) qMask := by
          obtain ⟨front, rfl⟩ := member_prefix hpre _ _ htm
          exact allReplies_suffix legalP
        have hMaskInfo : tM = en.t ∧
            (mVal ≠ scope_backend.ALL_VARIABLES →
              ∀ i, (i < 64 ∧ mVal.val.testBit i = true) ↔ ¬ Avoids W body i) := by
          cases oMask with
          | some im =>
            obtain ⟨htm, _⟩ := MBody.evalWith_lift_ok htm
            obtain ⟨m1, hm1, htm⟩ := bind_eq_ok htm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htm)
            have hm1Eq : m1 = core.convert.num.FromU64U32.from im := by
              simp only [lift] at hm1; exact (Result.ok_injective hm1).symm
            have hvm : nbe.View.mask vw body = ok m1 := by
              unfold nbe.View.mask
              rw [hbp, bind_ok, hoMask, bind_ok, hm1Eq]
            exact ⟨rfl, fun hne => hinv.world.viewMask vw body m1 hvw hvm hne⟩
          | none =>
            obtain ⟨b2, _, htm⟩ := bind_lift_ok htm
            cases b2 with
            | true =>
              replace htm := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans htm
              obtain ⟨htm, _⟩ := MBody.evalWith_lift_ok htm
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htm)
              exact ⟨rfl, fun hne => absurd rfl hne⟩
            | false =>
              replace htm := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans htm
              obtain ⟨m1, _, maskRun, htm⟩ := bind_body_ok htm
              have hm1 := hMaskSrc hinv legalP (bodyAt_of maskRun)
              obtain ⟨htm, _⟩ := MBody.evalWith_lift_ok htm
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htm)
              exact ⟨rfl, fun hne => hinv.world.packedMask vw body bp m1 hvw hbp hm1 hne⟩
        obtain ⟨htMEq, hMaskSpec⟩ := hMaskInfo
        subst htMEq
        obtain ⟨s1, _, hs1, hs⟩ := MBody.evalWith_bind_ok hs
        by_cases hneAllB : (mVal != scope_backend.ALL_VARIABLES) = true
        · replace hs1 := (evalWith_dite_pos hneAllB).symm.trans hs1
          have hneAll : mVal ≠ scope_backend.ALL_VARIABLES := bne_iff_ne.mp hneAllB
          have hMask := hMaskSpec hneAll
          obtain ⟨_, _, hs1⟩ := bind_lift_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_lift_ok hs1
          obtain ⟨cons_hit, _, hs1⟩ := bind_lift_ok hs1
          cases cons_hit with
          | true =>
            replace hs1 := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans hs1
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
            cases Result.ok_injective eq
            obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs
            cases Result.ok_injective eq
            exact hfallback legalStage finish
          | false =>
            replace hs1 := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans hs1
            obtain ⟨s2, hs2, hs1⟩ := bind_lift_ok hs1
            obtain ⟨_, hs2Val⟩ := slice_index_range_to_spec hs2
            obtain ⟨⟨r0, self1⟩, hpp, afterPrune⟩ := bind_lift_ok hs1
            cases r0 with
            | Err f =>
              obtain ⟨G1, hp1, hppOut⟩ := prune_pushed_spec hinv hrep (hs2Val.symm ▸ hargs)
                hoAllow huEnv (hs2Val.symm ▸ huPushed) hpp
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok afterPrune
              cases Result.ok_injective eq
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs
              cases Result.ok_injective eq
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
              exact ⟨G1, hp1, .inl ⟨rfl, rfl⟩, hppOut⟩
            | Ok keyEnv =>
              obtain ⟨⟨r1, self2⟩, _, hmk, afterKeyed⟩ := bind_call_ok afterPrune
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok afterKeyed
              cases Result.ok_injective eq
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs
              cases Result.ok_injective eq
              obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok finish
              obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eq)
              obtain ⟨G2, hpost, hout⟩ := eval_under_args_mut_keyed (hKeyed qMask legalMask) hinv hrep
                hbel (hs2Val.symm ▸ hargs) hargsBel hoAllow huEnv (hs2Val.symm ▸ huPushed) hnf hMask hpat hpp
                (atCursor_of hmk)
              exact ⟨G2, hpost, .inl ⟨rfl, rfl⟩, hout⟩
        · replace hs1 := (evalWith_dite_neg hneAllB).symm.trans hs1
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs1
          cases Result.ok_injective eq
          obtain ⟨eq, _⟩ := MBody.evalWith_lift_ok hs
          cases Result.ok_injective eq
          exact hfallback legalStage finish


/-! ### Twin replays of `eval_memo_closure*`, `eval_memo_keyed*`, and `eval_under_args` -/

private noncomputable abbrev evalMemoC0Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member

/-- `eval_memo_closure_step` over the twin's pure member. -/
theorem eval_memo_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalCompound : ∀ q, AllReplies (LegalReply cl own) q →
      EvalCompoundSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_compound.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun c en =>
        atCursor (fun x => (evalMemoC0Member x).evalWith cc (evalMemoC0Member x).entry) q (c, en)) := by
  intro q hleg G Δ en en' c e σ r hinv hrep hbel hallow hpat h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalMemoC0Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member.eq_body] at h
  exact hEvalCompound q hleg hinv hrep hbel hallow hpat (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev evalMemoC1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member

/-- `eval_memo_closure1_step` over the twin's pure member. -/
theorem eval_memo_closure1_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalCompound : ∀ q, AllReplies (LegalReply cl own) q →
      EvalCompoundSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_compound.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun c en =>
        atCursor (fun x => (evalMemoC1Member x).evalWith cc (evalMemoC1Member x).entry) q (c, en)) := by
  intro q hleg G Δ en en' c e σ r hinv hrep hbel hallow hpat h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalMemoC1Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member.eq_body] at h
  exact hEvalCompound q hleg hinv hrep hbel hallow hpat (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev evalMemoKeyedCMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member

/-- `eval_memo_keyed_closure_step` over the twin's pure member. -/
theorem eval_memo_keyed_closure_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalCompound : ∀ q, AllReplies (LegalReply cl own) q →
      EvalCompoundSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_compound.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun c en =>
        atCursor (fun x => (evalMemoKeyedCMember x).evalWith cc (evalMemoKeyedCMember x).entry) q (c, en)) := by
  intro q hleg G Δ en en' c e σ r hinv hrep hbel hallow hpat h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalMemoKeyedCMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member.eq_body] at h
  exact hEvalCompound q hleg hinv hrep hbel hallow hpat (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev evalMemoKeyedC1Member :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member

/-- `eval_memo_keyed_closure1_step` over the twin's pure member. -/
theorem eval_memo_keyed_closure1_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEvalCompound : ∀ q, AllReplies (LegalReply cl own) q →
      EvalCompoundSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_compound.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun c en =>
        atCursor (fun x => (evalMemoKeyedC1Member x).evalWith cc (evalMemoKeyedC1Member x).entry) q (c, en)) := by
  intro q hleg G Δ en en' c e σ r hinv hrep hbel hallow hpat h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalMemoKeyedC1Member] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.member.eq_body] at h
  exact hEvalCompound q hleg hinv hrep hbel hallow hpat (atCursor_of (MBody.evalWith_call_ok h))

private noncomputable abbrev evalMemoKeyedMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.member

/-- `eval_memo_keyed_step` over the twin's pure member. -/
theorem eval_memo_keyed_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hScopedEval : ∀ q, AllReplies (LegalReply cl own) q →
      TrialEvalSpec W (fun x1 x2 x3 x4 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_eval.index) q (x1, x2, x3, x4)))
    (hKeyedC : ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.closure.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) q (x1, x2)))
    (hKeyedC1 : ∀ q, AllReplies (LegalReply cl own) q →
      EvalClosurePackedSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut4EngineResultVFail.call_once.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      ScopedEvalSpec W (fun en key e p =>
        atCursor (fun x => (evalMemoKeyedMember x).evalWith cc (evalMemoKeyedMember x).entry) q (en, key, e, p)) := by
  intro q hleg G Δ en en' key e p σ r hinv hrep hbel hnf hallow hpat h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalMemoKeyedMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_memo_keyed.member.eq_body] at h
  by_cases hge : key ≥ en.first_trial_env
  · replace h := (evalWith_dite_pos hge).symm.trans h
    exact hScopedEval q hleg hinv hrep hbel hnf hallow hpat (Region.trial_key hinv hrep hge) (atCursor_of (MBody.evalWith_call_ok h))
  · replace h := (evalWith_dite_neg hge).symm.trans h
    obtain ⟨eval_key, hkey, h⟩ := bind_lift_ok h
    obtain ⟨flag, mode, h⟩ := bind_lift_ok h
    by_cases active : flag = true
    · replace h := (evalWith_dite_pos active).symm.trans h
      obtain ⟨o, ho, h⟩ := bind_lift_ok h
      cases o with
      | some v =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact evalEntryResult (.refl hinv) hrep hnf hkey (hinv.lookupEvalRegion ho)
      | none =>
        dsimp only at h
        obtain ⟨pk, hpk, h⟩ := bind_lift_ok h
        have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
        subst hpkEq
        obtain ⟨b, hb, h⟩ := bind_lift_ok h
        by_cases hlp : p.kind = .Lam ∨ p.kind = .Pi
        · have hbTrue : b = true := by
            rcases hlp with hkd | hkd <;> (rw [hkd] at hb; exact (Result.ok_injective hb).symm)
          subst hbTrue
          replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          exact evalRegionBinder hinv (Region.present mode active) hrep hnf hallow hpat hkey hlp h
        · have hbFalse : b = false := by
            cases hkd : p.kind with
            | Lam => exact absurd (.inl hkd) hlp
            | Pi => exact absurd (.inr hkd) hlp
            | _ => rw [hkd] at hb; exact (Result.ok_injective hb).symm
          subst hbFalse
          replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
          obtain ⟨⟨r1, self1⟩, q1, hguard, h⟩ := MBody.evalWith_bind_ok h
          have hres1 : EvalResult W G Δ en self1 key e σ r1 :=
            evalMemoGuardedResult hinv (fun hinv1 callRun =>
              hKeyedC q hleg hinv1 hrep hbel hallow (packedAt_of_same_packed hpat rfl rfl)
                (atCursor_of (MBody.evalWith_call_ok callRun))) hguard
          obtain ⟨G1, hp1, hok1⟩ := hres1
          obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
          cases r1 with
          | Err f =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨G1, hp1, hok1⟩
          | Ok val1 =>
            obtain ⟨t', ht', h⟩ := bind_eq_ok h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            obtain ⟨a, hvalR, hsc', hu', hev'⟩ := hok1
            rw [evalOrigin_no_free hnf] at hu' hev'
            have hp2 := hp1.inv.insertEvalRegion ht' ⟨key, e, σ, a, pack_val hkey,
              hrep.mono hp1.ext, hvalR, hsc', hu', hev'⟩
            refine ⟨G1, hp1.trans hp2, a, hvalR.mono hp2.ext, hsc', ?_, ?_⟩
            · rw [evalOrigin_no_free hnf]; exact hu'
            · rw [evalOrigin_no_free hnf]; exact hev'
    replace h := (evalWith_dite_neg active).symm.trans h
    have idle := Region.idle mode active
    obtain ⟨pk, hpk, h⟩ := bind_lift_ok h
    have hpkEq : pk = p.kind := (Result.ok_injective hpk).symm
    subst hpkEq
    obtain ⟨b, hb, h⟩ := bind_lift_ok h
    by_cases hlp : p.kind = .Lam ∨ p.kind = .Pi
    · have hbTrue : b = true := by
        rcases hlp with hkd | hkd <;> (rw [hkd] at hb; exact (Result.ok_injective hb).symm)
      subst hbTrue
      replace h := (evalWith_dite_pos (p := ((true : Bool) = true)) rfl).symm.trans h
      obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
      obtain ⟨⟨p1, t⟩, hprobe, h⟩ := bind_eq_ok h
      have hpP := hinv.probeEval idle hprobe
      set enP : nbe.Engine := { en with s := { en.s with eval := t } }
      cases p1 with
      | Found v =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hlive := table_key_pair_live (pack_val hkey)
          (.inl (env_slot_lt_max hinv.clearable hrep.node.choose_spec.1))
        have hhas : TableHas en.s.eval eval_key v :=
          (probe_has hprobe).1 eval_key v ((probe_has hprobe).2 v rfl hlive)
        exact evalEntryResult hpP hrep hnf hkey
          (EvalEntry.mono (hinv.cache.eval eval_key v hhas) hpP.ext hpP.ghost)
      | Vacant slot =>
        obtain ⟨old, hvac, hempty⟩ := probe_vacant hprobe
        change (if en.depth ≥ en.depth_limit then _ else _) = ok (r, en') at h
        split at h
        · obtain ⟨⟨f, self1⟩, hfd, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          have hpF := EnginePost.of_fail_depth_limit hpP.inv hfd
          exact ⟨G, hpP.trans hpF, FailureIn.of_plain (fail_depth_limit_plain hfd)⟩
        · obtain ⟨⟨d, b1⟩, hbin, h⟩ := bind_eq_ok h
          obtain ⟨hdEq, hb1Eq⟩ := Prod.mk.inj (Result.ok_injective hbin)
          subst hdEq; subst hb1Eq
          obtain ⟨pk1, hpk1, h⟩ := bind_eq_ok h
          have hpk1Eq : pk1 = p.kind := (Result.ok_injective hpk1).symm
          subst hpk1Eq
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          exact evalBinderVacancy hinv idle hrep hnf hallow hpat hkey hlp hpP hvac hempty hb2 h
    · have hbFalse : b = false := by
        cases hkd : p.kind with
        | Lam => exact absurd (.inl hkd) hlp
        | Pi => exact absurd (.inr hkd) hlp
        | _ => rw [hkd] at hb; exact (Result.ok_injective hb).symm
      subst hbFalse
      replace h := (evalWith_dite_neg (p := ((false : Bool) = true)) Bool.false_ne_true).symm.trans h
      obtain ⟨o, ho, h⟩ := bind_lift_ok h
      cases o with
      | some v =>
        dsimp only at h
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact evalEntryResult (.refl hinv) hrep hnf hkey
          (hinv.cache.eval eval_key v (table_get_has' ho))
      | none =>
        dsimp only at h
        obtain ⟨⟨r1, self1⟩, q1, hguard, h⟩ := MBody.evalWith_bind_ok h
        have hres1 : EvalResult W G Δ en self1 key e σ r1 :=
          evalMemoGuardedResult hinv (fun hinv1 callRun =>
            hKeyedC1 q hleg hinv1 hrep hbel hallow (packedAt_of_same_packed hpat rfl rfl)
              (atCursor_of (MBody.evalWith_call_ok callRun))) hguard
        obtain ⟨G1, hp1, hok1⟩ := hres1
        obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
        cases r1 with
        | Err f =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G1, hp1, hok1⟩
        | Ok val1 =>
          obtain ⟨t', ht', h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨a, hvalR, hsc', hu', hev'⟩ := hok1
          rw [evalOrigin_no_free hnf] at hu' hev'
          have hp2 := hp1.inv.setEval (hp1.effect.idle idle) ht' (pack_val hkey) (hrep.mono hp1.ext)
            hvalR hsc' hu' hev'
          refine ⟨G1, hp1.trans hp2, a, hvalR.mono hp2.ext, hsc', ?_, ?_⟩
          · rw [evalOrigin_no_free hnf]; exact hu'
          · rw [evalOrigin_no_free hnf]; exact hev'

private noncomputable abbrev evalUnderArgsMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.member

/-- `eval_under_args_step` over the twin's pure member. -/
theorem eval_under_args_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hMut : ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsMutSpec W (fun x1 x2 x3 x4 x5 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args_mut.index) q (x1, x2, x3, x4, x5))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      EvalUnderArgsSpec W (fun en env1 pushed body =>
        atCursor (fun x => (evalUnderArgsMember x).evalWith cc (evalUnderArgsMember x).entry) q (en, env1, pushed, body)) := by
  intro q hleg G Δ en en' env1 pushed body σ as_ o r
    hinv hrep hbel hargs hargsBel hoAllow huEnv huPushed hdep h0
  obtain ⟨rest, h⟩ := of_atCursor h0
  dsimp only [evalUnderArgsMember] at h
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_under_args.member.eq_body] at h
  obtain ⟨⟨r1, self1, env1', n'⟩, _, hmutT, h⟩ := bind_call_ok h
  obtain ⟨h, -⟩ := MBody.evalWith_lift_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have htake : pushed.val.take (Slice.len pushed).val = pushed.val := by
    simp [Slice.len]
  obtain ⟨G', hp', _, hres⟩ := hMut q hleg hinv hrep hbel
    (by simp [Slice.len]) (htake.symm ▸ hargs) hargsBel hoAllow huEnv (htake.symm ▸ huPushed) hdep
    (atCursor_of hmutT)
  exact ⟨G', hp', hres⟩

end Layered.Nbe.Physical

import Layered.Nbe.Physical.Checkpoint

/-! # Binder and evaluation caches

Closure coalescing uses the binder children as its key. A hit identifies
a concrete slot and its origin, even when two expression IDs supply the
same pair of children. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

private theorem eqSpec_binder :
    KernelModel.EqSpec (TupleWVUT.Insts.CoreCmpEq Bool.Insts.CoreCmpEq core.cmp.EqU32
      nbe.EnvId.Insts.CoreCmpEq core.cmp.EqU32) := by
  intro ⟨p, d, e, b⟩ ⟨q, i, f, j⟩
  by_cases hp : p = q <;> by_cases hd : d = i <;> by_cases he : e = f <;> by_cases hb : b = j <;>
    simp [TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq, core.cmp.impls.PartialEqBool.eq,
      core.cmp.impls.PartialEqU32.eq, nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq, liftFun2, hp, hd, he, hb]

theorem Binders.get {W G ctx R} {m : BinderTable} {k : BinderKey} {v : nbe.V}
    (valid : Binders W G ctx R m)
    (read : std.collections.hash.map.HashMap.get
      (TupleWVUT.Insts.CoreCmpEq Bool.Insts.CoreCmpEq core.cmp.EqU32 nbe.EnvId.Insts.CoreCmpEq core.cmp.EqU32)
      (TupleTBCD.Insts.CoreHashHash Bool.Insts.CoreHashHash U32.Insts.CoreHashHash
        nbe.EnvId.Insts.CoreHashHash U32.Insts.CoreHashHash)
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket BinderKey)
      (TupleTBCD.Insts.CoreHashHash Bool.Insts.CoreHashHash U32.Insts.CoreHashHash
        nbe.EnvId.Insts.CoreHashHash U32.Insts.CoreHashHash)
      (TupleWVUT.Insts.CoreCmpEq Bool.Insts.CoreCmpEq core.cmp.EqU32 nbe.EnvId.Insts.CoreCmpEq core.cmp.EqU32)
      m k = ok (some v)) : BinderEntry W G ctx R k v := by
  obtain ⟨_, rfl, mem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eqSpec_binder⟩ read
  exact valid _ _ mem

theorem Inv.lookupClosure {W G Δ} {en : nbe.Engine} {pi d e b v}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.lookup_closure en pi d e b = ok (some v)) :
    BinderEntry W G Δ.context (EngineRd en) (pi, d, e, b) v := by
  unfold nbe.region.Engine.lookup_closure at get
  obtain ⟨_, _, get⟩ := bind_eq_ok get
  obtain ⟨s, base, get⟩ := bind_eq_ok get
  cases s with
  | inl _ =>
    dsimp only at get
    split at get
    · cases Result.ok_injective get
    · rename_i f active
      obtain ⟨o, hit, get⟩ := bind_eq_ok get
      cases o with
      | none => cases Result.ok_injective get
      | some _ =>
        cases Result.ok_injective get
        exact (hinv.intern f active).closures.get hit
  | inr o =>
    cases Result.ok_injective get
    split at base
    · cases Result.ok_injective base
    obtain ⟨o, hit, base⟩ := bind_eq_ok base
    cases o with
    | none => cases Result.ok_injective base
    | some _ =>
      cases Result.ok_injective base
      exact hinv.binders.get hit

private theorem Inv.of_base_binders {W G Δ} {en : nbe.Engine} {m : BinderTable}
    (hinv : Inv W G Δ en)
    (idle : en.region = none) (outside : en.first_trial_env = nbe.NONE)
    (valid : Binders W G Δ.context (EngineRd en) m) :
    EnginePost W G Δ en { en with region := none, closures := m } G := by
  refine ⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, .base idle rfl (trial := fun _ h => False.elim (h outside))⟩
  exact {
    world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
    intern := fun _ h => nomatch h
    binders := valid
    reverseKeys := fun _ h => nomatch h
    levels := hinv.levels
    clearable := hinv.clearable
    localEvalClearable := hinv.localEvalClearable
    cache := hinv.cache
    valsRead := hinv.valsRead
    envsRead := hinv.envsRead
    envOrigin := hinv.envOrigin
    valsClass := hinv.valsClass
    closureOrigin := hinv.closureOrigin
    neuOrigin := hinv.neuOrigin
    localHead := hinv.localHead
    frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
    localEval := localEval_mono hinv.localEval (.refl _) (.refl _ _) rfl
    trialEvals := trialEvals_mono hinv.trialEvals (.refl _) (.refl _ _) rfl
    spinesPos := hinv.spinesPos
    extra := hinv.extra.mono (.refl _) (.refl _ _) }

theorem Inv.insertClosure {W G Δ} {en out : nbe.Engine} {pi d e b v}
    (hinv : Inv W G Δ en) (write : nbe.region.Engine.insert_closure en pi d e b v = ok out)
    (entry : BinderEntry W G Δ.context (EngineRd en) (pi, d, e, b) v)
    (publish : en.region = none → en.first_trial_env = nbe.NONE) :
    EnginePost W G Δ en out G := by
  cases active : en.region <;>
    simp only [nbe.region.Engine.insert_closure, core.option.Option.as_mut, active, bind_ok] at write
  · obtain ⟨⟨_, _⟩, ins, write⟩ := bind_eq_ok write
    cases Result.ok_injective write
    apply hinv.of_base_binders active (publish active)
    intro k w hit
    rcases hashmap_insert_entries_mem eqSpec_binder ins k w hit with ⟨rfl, rfl⟩ | keep
    · exact entry
    exact hinv.binders k w keep
  · rename_i f
    obtain ⟨⟨_, _⟩, ins, write⟩ := bind_eq_ok write
    cases Result.ok_injective write
    apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    refine { old with ready := { (old).ready with }, closures := ?_ }
    intro k w hit
    rcases hashmap_insert_entries_mem eqSpec_binder ins k w hit with ⟨rfl, rfl⟩ | keep
    · exact entry
    exact old.closures k w keep

theorem Inv.insertEvalRegion {W G Δ} {en out : nbe.Engine} {k v}
    (hinv : Inv W G Δ en) (write : nbe.region.Engine.insert_eval_region en k v = ok out)
    (entry : EvalEntry W (EngineRd en) G k v) : EnginePost W G Δ en out G := by
  unfold nbe.region.Engine.insert_eval_region at write
  split at write
  · cases Result.ok_injective write
    exact .refl hinv
  · rename_i f active
    obtain ⟨_, ins, write⟩ := bind_eq_ok write
    cases Result.ok_injective write
    apply hinv.of_scratch (by rw [active]; exact ⟨_, rfl, trivial⟩)
    intro g hg
    cases hg
    have old := hinv.intern f active
    have live : k ≠ core.num.U64.MAX := by
      obtain ⟨_, _, _, _, key, read, _⟩ := entry
      exact table_key_pair_live key (.inl (env_slot_lt_max hinv.clearable read.node.choose_spec.1))
    refine { old with
      ready := { old.ready with eval := old.ready.eval.insert live ins }
      eval := ?_ }
    intro key val hit
    rcases table_insert_has ins hit with ⟨rfl, rfl⟩ | keep
    · exact entry
    exact old.eval key val keep

theorem Inv.lookupEvalRegion {W G Δ} {en : nbe.Engine} {k v}
    (hinv : Inv W G Δ en) (get : nbe.region.Engine.lookup_eval_region en k = ok (some v)) :
    EvalEntry W (EngineRd en) G k v := by
  simp only [nbe.region.Engine.lookup_eval_region, core.option.Option.as_ref, bind_ok, lift] at get
  obtain ⟨s, first, get⟩ := bind_eq_ok get
  cases s with
  | inl _ =>
    obtain ⟨o, hit, get⟩ := bind_eq_ok get
    cases o with
    | some _ =>
      cases Result.ok_injective get
      exact hinv.cache.eval _ _ (table_get_has' hit)
    | none =>
      dsimp only at get
      split at get
      · cases Result.ok_injective get
      · rename_i f active
        obtain ⟨o, hit, get⟩ := bind_eq_ok get
        cases o with
        | none => cases Result.ok_injective get
        | some _ =>
          cases Result.ok_injective get
          exact (hinv.intern f active).eval _ _ (table_get_has' hit)
  | inr _ =>
    cases Result.ok_injective get
    split at first
    · cases Result.ok_injective first
    · rename_i f active
      split at first
      · obtain ⟨o, hit, first⟩ := bind_eq_ok first
        cases Result.ok_injective first
        exact (hinv.intern f active).eval _ _ (table_get_has' hit)
      · cases Result.ok_injective first

end Layered.Nbe.Physical

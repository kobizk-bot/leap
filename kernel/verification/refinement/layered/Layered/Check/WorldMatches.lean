import Layered.Check.StringSchema
import Layered.Check.WorldMeta

/-!
# The Engine World Matches Its Engine

An engine whose term store is well formed, whose packed and extra overlays agree with the store,
whose declaration metadata classifies as its environment does, and whose environment and known
constants satisfy `EnvOK` and `KnownOK` matches `engineWorld en`.
The `hNat` premise supplies safe rows for the zero and successor named by an authorized operation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem engineWorld_matches_with_authorization {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hdm : DeclMetaAgrees en.decl_meta en.env)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (authorization : U32 → Prop)
    (hNat : ∀ (n : U32), authorization n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches { engineWorld en with authorized := authorization } en where
  srcLevels := engineWorld_srcLevels hlw.mem
  packed := engineWorld_packed hok.terms hnb
  universeArgs := engineWorld_universeArgs hok.terms hnb
  nodeBound h := (termCell_some_lt hok.terms.store.packed h).trans_le hok.terms.store.packedBound
  decl := engineWorld_decl
  cls := engineWorld_cls hE.table hdm
  declMetaClass := hdm.classEq
  known := rfl
  packedHasFreeFalse := world_packedHasFreeFalse (fun _ _ h => h) hok.terms hnb.1
  packedHasFreeTrue := world_packedHasFreeTrue (fun _ _ h => h) hok.terms hnb.1
  packedShortBoundZero := world_packedShortBoundZero (fun _ _ h => h) hok.terms hnb.1
  packedPolymorphic := world_packedPolymorphic (fun _ _ h => h) hok.terms hnb.1
    (fun _ _ => engineWorld_level.mpr) (fun _ _ h => h)
  viewMask := world_viewMask (fun _ _ h => h) hok.terms hnb.1
  packedMask := world_packedMask (fun _ _ h => h) hok.terms hnb.1
  packedShortBoundLe := world_packedShortBoundLe (fun _ _ h => h) hok.terms hnb.1
  levelZero := engineWorld_levelZero hlw
  levelDefined := engineWorld_levelDefined hok hlw
  argsDefined := engineWorld_argsDefined hok hlw
  indResLevel := engineWorld_indResLevel hE hlw
  declNoFree := by
    have closed {e : U32} (hc : TermClosed en.t e) :
        ¬ HasFree { engineWorld en with authorized := authorization } e := by
      obtain ⟨raw, read, bound⟩ := hc
      intro free
      have := hasFree_raw (nodes := termCell en.t.scope) (fun _ _ h => h) free read
      omega
    intro n d hd
    obtain ⟨row, hr, rfl⟩ := engineWorld_decl_some hE.table hd
    exact ⟨closed (hE.tyClosed n row hr),
      fun v hints hk => closed (hE.valueClosed n row v hints hr hk).toTermClosed,
      fun np ni nm nmin rules k ind r hk hm => closed (hE.rhsClosed n row np ni nm nmin rules k ind r hr hk hm)⟩
  knownReserved := engineWorld_knownReserved hE hK
  reservedPresentSafe k n d hkind hk hd := by
    obtain ⟨row, hr, _⟩ := engineWorld_decl_some hE.table hd
    rcases hkind with rfl | rfl
    · have hres := hK en.known.nat_zero (toStr "Nat.zero") (by simp [knownSlots])
      rw [hk] at hres
      exact ⟨hk, declInfo row, by rw [engineWorld_decl_rows hE.table, hr]; rfl,
        hE.reservedResolved (by simp [reservedTexts]) hres hr⟩
    · have hres := hK en.known.nat_succ (toStr "Nat.succ") (by simp [knownSlots])
      rw [hk] at hres
      exact ⟨hk, declInfo row, by rw [engineWorld_decl_rows hE.table, hr]; rfl,
        hE.reservedResolved (by simp [reservedTexts]) hres hr⟩
  knownDecl := engineWorld_knownDecl hE.table hK
  natOpMatch := engineWorld_natOp
  authorizedNatReserved := hNat
  stringSchemaSupported hs W₀ ext :=
    stringSchemaSupported_of_check (fun _ _ hx => ext.node _ _ hx)
      (fun _ _ hu => ext.level _ _ (engineWorld_level.mpr hu)) hE.table hok.terms.store
      (fun n d hr => ext.decl _ _ (by change (engineWorld en).decl n = _; rw [engineWorld_decl_rows hE.table, hr]; rfl))
      ext.known hs
  nonrecStructure := engineWorld_nonrecStructure hE.table hdm
  ctorFieldsFitU32 := engineWorld_ctorFieldsFitU32 hE
  srcLevelCell := fun _ _ h => h
  srcLevelArenaWF := hlw
  nodeAvoids e n hn := by
    obtain ⟨raw, hraw⟩ := hok.terms.decodes e (termCell_some_lt hok.terms.store.packed hn)
    exact ⟨raw.looseBound, avoids_of_raw (fun _ _ h => h) hraw _
      (fun ho => Nat.lt_irrefl _ (RawTerm.occurs_lt raw _ ho))⟩
  storeWF := hok.terms.store
  namesWF := hE.namesWF
  declsFlat := hE.declsFlat
  nameMapFlat := hE.nameMapFlat

theorem engineWorld_matches {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hok : StoreOK en.t.u.levels en.t.scope) (hlw : LevelArenaWF en.t.u.levels)
    (hnb : NodeOverlayOK en) (hdm : DeclMetaAgrees en.decl_meta en.env)
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (hNat : ∀ (n : U32), (engineWorld en).authorized n →
      (∀ z, (engineWorld en).known.nat_zero = some z →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_zero z) ∧
      (∀ s, (engineWorld en).known.nat_succ = some s →
        (engineWorld en).ReservedSafe (engineWorld en).known.nat_succ s)) :
    WorldMatches (engineWorld en) en :=
  engineWorld_matches_with_authorization hok hlw hnb hdm hE hK _ hNat


/-- Engine construction reads its packed and extra overlays from the frozen store it is given and its
declaration metadata from the environment's checking cache, and keeps native entries exactly on a
matching verdict key. -/
theorem engine_new_overlay_fields {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {frozen : Option term.Frozen} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine}
    (h : nbe.Engine.new cfg t frozen ev ctx s params unsafe_ partial_ = Result.ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok en.known ∧
      en.packed.val = frozen.elim ([] : List _) (fun f => (alloc.sync.Arc.deref f.packed).values.val) ∧
      en.extra.val = frozen.elim ([] : List _) (fun f => (alloc.sync.Arc.deref f.extra).values.val) ∧
      en.locals.val = [] ∧ en.d = 0#u32 ∧
      en.s.verdict_known = en.known ∧
      (s.verdict_known = en.known → en.s.native = s.native) ∧
      (s.verdict_known ≠ en.known → en.s.native.contents.entries = []) ∧
      en.decl_meta.val = ((ev.checking_cache.bind fun c => (alloc.sync.Arc.deref c).decl_meta).elim ([] : List _)
        fun v => v.val) := by
  unfold nbe.Engine.new at h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  obtain ⟨⟨frozen1, env2, context1, s2, scope1⟩, hfr, hk⟩ := bind_eq_ok h
  have hfs : frozen1 = frozen ∧ env2 = ev ∧ context1 = ctx ∧ s2.verdict_known = s.verdict_known ∧
      s2.native = s.native := by
    cases s1 with
    | inl _ =>
      iterate 8 obtain ⟨_, _, hfr⟩ := bind_eq_ok hfr
      cases Result.ok_injective hfr
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | inr t1 =>
      cases Result.ok_injective hfr
      split at hs1
      · obtain ⟨s2', hs2', hs1⟩ := bind_eq_ok hs1
        cases s2' with
        | inl _ => cases Result.ok_injective hs1
        | inr y =>
          cases Result.ok_injective hs1
          split at hs2'
          · obtain ⟨s3', hs3', hs2'⟩ := bind_eq_ok hs2'
            cases s3' with
            | inl _ => cases Result.ok_injective hs2'
            | inr z =>
              cases Result.ok_injective hs2'
              split at hs3'
              · obtain ⟨b2, _, hs3'⟩ := bind_eq_ok hs3'
                split at hs3'
                · cases Result.ok_injective hs3'
                  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · cases Result.ok_injective hs3'
              · cases Result.ok_injective hs3'
          · cases Result.ok_injective hs2'
      · cases Result.ok_injective hs1
  obtain ⟨hf1, he2, hc2, hvk, hnat⟩ := hfs
  obtain ⟨known, hknown, hk⟩ := bind_eq_ok hk
  obtain ⟨s3, hs3, hk⟩ := bind_eq_ok hk
  obtain ⟨s4, hs4, hk⟩ := bind_eq_ok hk
  obtain ⟨s5, hs5, hk⟩ := bind_eq_ok hk
  obtain ⟨s6, hs6, hk⟩ := bind_eq_ok hk
  obtain ⟨s7, hs7, hk⟩ := bind_eq_ok hk
  obtain ⟨o, ho, hk⟩ := bind_eq_ok hk
  obtain ⟨o1, ho1, hk⟩ := bind_eq_ok hk
  obtain ⟨s8, hs8, hk⟩ := bind_eq_ok hk
  obtain ⟨s9, hs9, hk⟩ := bind_eq_ok hk
  iterate 7 obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  cases Result.ok_injective hk
  subst hf1 he2 hc2
  simp only [lift] at hs4 hs6 hs8 hs9
  cases Result.ok_injective hs4
  cases Result.ok_injective hs6
  cases Result.ok_injective hs8
  cases Result.ok_injective hs9
  have hverd : s3.verdict_known = known ∧ (s.verdict_known = known → s3.native = s.native) ∧
      (s.verdict_known ≠ known → s3.native.contents.entries = []) := by
    rw [keep_verdicts_for_spec] at hs3
    split at hs3
    · rename_i heq
      cases Result.ok_injective hs3
      exact ⟨heq, fun _ => hnat, fun hne => absurd (hvk.symm.trans heq) hne⟩
    · rename_i hne
      obtain ⟨vs, hvs, hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs3
      refine ⟨rfl, fun heq => absurd (hvk.trans heq) hne, fun _ => ?_⟩
      simp only [std.collections.hash.map.HashMap.clear] at hvs
      cases Result.ok_injective hvs
      rfl
  refine ⟨rfl, rfl, rfl, hknown, ?_, ?_, rfl, rfl, hverd.1, hverd.2.1, hverd.2.2, ?_⟩
  · cases frozen1 with
    | none =>
      simp only [core.option.Option.map_or] at hs5
      cases Result.ok_injective hs5
      rfl
    | some fz =>
      simp only [core.option.Option.map_or,
        nbe.Engine.new.closure.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SlicePackedNode.call_once,
        term.Frozen.impl.packed, storage.Base.contiguous, bind_ok] at hs5
      cases Result.ok_injective hs5
      simp [alloc.vec.Vec.deref]
  · cases frozen1 with
    | none =>
      simp only [core.option.Option.map_or] at hs7
      cases Result.ok_injective hs7
      rfl
    | some fz =>
      simp only [core.option.Option.map_or,
        nbe.Engine.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FrozenShared2SliceArrayU322.call_once,
        term.Frozen.impl.extra, storage.Base.contiguous, bind_ok] at hs7
      cases Result.ok_injective hs7
      simp [alloc.vec.Vec.deref]
  · unfold env.Environment.impl.checking_cache at ho
    cases hcc : env2.checking_cache with
    | none =>
      simp only [hcc, core.option.Option.as_deref] at ho
      cases Result.ok_injective ho
      simp only [core.option.Option.and_then] at ho1
      cases Result.ok_injective ho1
      rfl
    | some c =>
      simp only [hcc, core.option.Option.as_deref, bind_ok] at ho
      cases Result.ok_injective ho
      simp only [core.option.Option.and_then,
        nbe.Engine.new.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1CheckingCacheOptionShared2SliceDeclMeta.call_once,
        core.option.Option.as_deref, alloc.sync.Arc.deref, bind_ok] at ho1
      cases hdm : c.decl_meta with
      | none =>
        simp only [hdm] at ho1
        cases Result.ok_injective ho1
        simp [hdm, alloc.sync.Arc.deref, core.option.Option.unwrap_or]
        rfl
      | some v =>
        simp only [hdm] at ho1
        cases Result.ok_injective ho1
        simp [hdm, alloc.sync.Arc.deref, core.option.Option.unwrap_or, alloc.vec.Vec.deref]

/-- The declaration metadata read by `Engine::new` agrees with the environment's declaration map. -/
theorem engine_new_declMetaAgrees {cfg : limits.Config} {t : term.Terms} {frozen : Option term.Frozen} {ev : env.Environment}
    {ctx : synthetic.Context} {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool}
    {en : nbe.Engine} {rows : U32 → Option env.Decl} (hrows : EnvRows ev rows)
    (hquot : ∀ n d q, rows n = some d → d.kind = .Quot q → ∃ x, StdModel.strOfString q = Result.ok x)
    (hnew : nbe.Engine.new cfg t frozen ev ctx s params unsafe_ partial_ = Result.ok en) :
    DeclMetaAgrees en.decl_meta en.env := by
  have fields := engine_new_overlay_fields hnew
  have envEq := fields.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, metadata⟩ := fields
  have agrees : ∀ vw1 : nbe.View, vw1.decl_meta = en.decl_meta → vw1.decl_meta.val = [] ∨ ∃ c v, ev.checking_cache = some c ∧
      c.decl_meta = some v ∧ vw1.decl_meta.val = v.val := by
    intro vw1 read
    rw [read, metadata]
    cases cache : ev.checking_cache with
    | none => exact .inl rfl
    | some c =>
      cases data : c.decl_meta with
      | none => exact .inl (by simp [data, alloc.sync.Arc.deref])
      | some v => exact .inr ⟨c, v, rfl, data, by simp [data, alloc.sync.Arc.deref]⟩
  constructor
  · intro vw1 vw2 n env1 read env2 empty
    rw [view_class_with_rows hrows n (hquot n) (env1.trans envEq) (agrees vw1 read),
      view_class_with_rows hrows n (hquot n) (env2.trans envEq) (.inl empty)]
  · intro vw1 vw2 n env1 read env2 empty
    rw [view_nonrec_with_rows hrows (env1.trans envEq) (agrees vw1 read),
      view_nonrec_with_rows hrows (env2.trans envEq) (.inl empty)]

end Layered.Check

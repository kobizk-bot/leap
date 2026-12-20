import LeapRefinement.Host.PureRun
import LeapRefinement.Host.Twin.Bodies.L015_0
import Layered.Nbe.Physical.Contracts
import Layered.Nbe.Physical.CoreBodiesC1

/-!
# Batch C1 (`Locals`): `local` and `make_local`

Proves the `Proof.Core` step theorems for:
- `make_local` (1 component)
- `local` (1 component)

Also provides the standalone `Inv.of_alloc_local` lemma showing that allocating a fresh
`LocalInfo` at `id := en.s.locals.len`, pushing `Val.Neutral (Head.Local id) 0#u32`,
recording it in `s.local_ids`, and extending `G.locals Δ.context` at the fresh slot `id.val` with
`⟨i.val, T, value⟩` preserves the full `Inv` (including `LocalHeadOK`, `LocalIdsOK`,
`LocalsBackedOK`, `OpenLocalsOK`, `NeuOriginOK`, `ValsReadOK`, and `CacheOK`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Standalone Fresh Local Allocation (`Inv.of_alloc_local`) -/

private theorem vec_push_ok_val {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') :
    v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp [List.concat_eq_append, alloc.vec.Vec.from_val]
  · simp at h

private theorem eq_spec_tuple4_loc :
    KernelModel.EqSpec (TupleWVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32
      (core.option.Option.Insts.CoreCmpEq core.cmp.EqU32)) := by
  intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩
  simp only [TupleWVUT.Insts.CoreCmpPartialEqTupleWVUT.eq]
  by_cases ha : a1 = a2
  · subst ha
    by_cases hb : b1 = b2
    · subst hb
      by_cases hc : c1 = c2
      · subst hc
        cases d1 <;> cases d2
        · simp [liftFun2, core.cmp.impls.PartialEqU32.eq,
            core.option.Option.Insts.CoreCmpPartialEqOption.eq]
        · simp [liftFun2, core.cmp.impls.PartialEqU32.eq,
            core.option.Option.Insts.CoreCmpPartialEqOption.eq]
        · simp [liftFun2, core.cmp.impls.PartialEqU32.eq,
            core.option.Option.Insts.CoreCmpPartialEqOption.eq]
        · rename_i x y
          by_cases hd : x = y <;>
            simp [liftFun2, core.cmp.impls.PartialEqU32.eq,
              core.option.Option.Insts.CoreCmpPartialEqOption.eq, hd]
      · simp [liftFun2, core.cmp.impls.PartialEqU32.eq, hc]
    · simp [liftFun2, core.cmp.impls.PartialEqU32.eq, hb]
  · simp [liftFun2, core.cmp.impls.PartialEqU32.eq, ha]

private theorem hashmap_insert_entries_tuple4 {α : Type}
    {m m' : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) α
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32 × U32 × U32 × Option U32} {v : α} {old : Option α}
    (h : std.collections.hash.map.HashMap.insert
      (TupleWVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32
        (core.option.Option.Insts.CoreCmpEq core.cmp.EqU32))
      (TupleTBCD.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash
        U32.Insts.CoreHashHash (core.option.Option.Insts.CoreHashHash U32.Insts.CoreHashHash))
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok (old, m')) :
    ∀ k' v', (k', v') ∈ m'.contents.entries → (k' = k ∧ v' = v) ∨ (k', v') ∈ m.contents.entries :=
  hashmap_insert_entries_mem eq_spec_tuple4_loc h

private theorem slice_get_usize_eq {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

/-- The engine `make_local` leaves after a fresh local allocation. -/
private def allocLocalEngine (self2 : nbe.Engine) (v1 : alloc.vec.Vec nbe.LocalInfo)
  (hm : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V
    rustc_hash.FxBuildHasher alloc.alloc.Global) : nbe.Engine :=
  { self2 with s := { self2.s with locals := v1, local_ids := hm } }

/-- The caches survive a fresh local allocation: one blank value slot, one local, one local id. -/
private theorem alloc_local_cache {W G G' Δ} {en self2 : nbe.Engine} {slot : nbe.Slot}
  {v1 : alloc.vec.Vec nbe.LocalInfo}
  {hm : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V
    rustc_hash.FxBuildHasher alloc.alloc.Global}
  (hinv : Inv W G Δ en)
  (heq : self2 = { en with s := { en.s with vals := self2.s.vals } })
  (hvalsEq : self2.s.vals.val = en.s.vals.val ++ [slot])
  (hblankW : slot.whnfMemo = nbe.NONE) (hblankD : slot.domainMemo = nbe.NONE)
  (hblankR : slot.red = nbe.NONE)
  (hx : StoreExtends (EngineRd en) (EngineRd (allocLocalEngine self2 v1 hm)))
  (hg : GhostExtends G G' (EngineRd en)) :
  CacheOK W G' (EngineRd (allocLocalEngine self2 v1 hm)) :=
  hinv.cache.of_growth hx hg (by dsimp only [allocLocalEngine]; rw [heq])
    (whnf_memo_push_blank hinv.cache hx hg hvalsEq hblankW)
    (dom_memo_push_blank hinv.cache hx hg hvalsEq hblankD)
    (red_memo_push_blank hinv.cache hx hg hvalsEq hblankR)
    (by dsimp only [allocLocalEngine]; rw [heq])
    (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)
    (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)
    (by dsimp only [allocLocalEngine]; rw [heq])
    (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)
    (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)
    (by dsimp only [allocLocalEngine]; rw [heq]) (by dsimp only [allocLocalEngine]; rw [heq])
    (by dsimp only [allocLocalEngine]; rw [heq])
    (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)
    ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk),
      hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)⟩
    ⟨hinv.cache.vars.mono hx (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk),
      hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)⟩
    ⟨hinv.cache.heads.mono hx (by dsimp only [allocLocalEngine]; rw [heq])
        (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk),
      hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)⟩
    ⟨hinv.cache.literals.mono hx (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk),
      hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)⟩
    ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk),
      hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)⟩
    (hinv.cache.listTables.mono hx
      (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)
      (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)
      (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk))
    (hinv.cache.imported.mono hx (by dsimp only [allocLocalEngine]; rw [heq]))
    (hinv.cache.constLists.mono hx (by dsimp only [allocLocalEngine]; rw [heq]))
    (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk))
    (hinv.cache.substLevels.mono hx (by dsimp only [allocLocalEngine]; rw [heq]))
    (hinv.cache.substLists.mono hx (by dsimp only [allocLocalEngine]; rw [heq]))
    ⟨hinv.cache.extended.mono hx (fun _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk),
      hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk)⟩
    (hinv.cache.envChain.mono_same_envs (by dsimp only [allocLocalEngine]; rw [heq]))
    (hinv.cache.substRoots_mono hx hg (by dsimp only [allocLocalEngine]; rw [heq]))
    (by dsimp only [allocLocalEngine]; rw [heq])
    (hinv.cache.keyEnv.mono_same hx hg
      (by dsimp only [allocLocalEngine]; rw [heq]) (by dsimp only [allocLocalEngine]; rw [heq])
      (by dsimp only [allocLocalEngine]; rw [heq]) (by dsimp only [allocLocalEngine]; rw [heq])
      (by dsimp only [allocLocalEngine]; rw [heq]) (by dsimp only [allocLocalEngine]; rw [heq]))
    (by dsimp only [allocLocalEngine]; rw [heq])
    (hinv.cache.substIds.mono hx (fun _ _ hk => by dsimp only [allocLocalEngine] at hk; rw [heq] at hk; exact hk))

private theorem alloc_local_neuOrigin {W G G' Δ} {en self2 en' : nbe.Engine}
    {id : U32} {v : nbe.V} {info : nbe.LocalInfo}
    (hinv : Inv W G Δ en)
    (heqSp : self2.s.spines = en.s.spines ∧ self2.s.spine_args = en.s.spine_args)
    (hvalsEq : self2.s.vals.val = en.s.vals.val ++ [{ val := .Neutral (.Local id) 0#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE }])
    (hvLen : v.val = en.s.vals.val.length)
    (hen'Vals : en'.s.vals = self2.s.vals)
    (hen'Spines : en'.s.spines = self2.s.spines)
    (hen'SpineArgs : en'.s.spine_args = self2.s.spine_args)
    (hx : StoreExtends (EngineRd en) (EngineRd en'))
    (hg : GhostExtends G G' (EngineRd en))
    (hLocId : (EngineRd en').s.locals.val[id.val]? = some info)
    (hInfoHead : info.head = v)
    (hSp0H : SpineHandles (EngineRd en') 0#u32 [])
    (hGv : G'.handles.val v = .dependent Δ.context) :
    NeuOriginOK G' (EngineRd en') := by
  intro u hd sp vs hsv hsp
  change Option.map nbe.Slot.val (en'.s.vals.val[u.val]?) = some (.Neutral hd sp) at hsv
  rw [hen'Vals, hvalsEq] at hsv
  by_cases hlt : u.val < en.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hsv
    change (EngineRd en).slotVal u = some (.Neutral hd sp) at hsv
    have hsp0' : SpineHandles (EngineRd en) sp vs := by
      obtain ⟨nd, hnd, hlen, hargs⟩ := hsp
      change en'.s.spines.val[sp.val]? = some nd at hnd
      rw [hen'Spines, heqSp.1] at hnd
      exact ⟨nd, hnd, hlen, fun k hk => by
        have := hargs k hk
        change en'.s.spine_args.val[_]? = some _ at this
        rw [hen'SpineArgs, heqSp.2] at this; exact this⟩
    have huOld := hinv.neuOrigin u hd sp vs hsv hsp0'
    have hGu : G'.handles.val u = G.handles.val u := hg.vals u _ hsv
    have ⟨sl0, hsl0⟩ : ∃ sl0, en.s.vals.val[u.val]? = some sl0 := by
      cases hg0 : en.s.vals.val[u.val]? with
      | none => simp [Rd.slotVal, hg0] at hsv
      | some sl0 => exact ⟨sl0, rfl⟩
    obtain ⟨a0, ha0⟩ := hinv.valsRead u sl0 hsl0
    have hHdEq : headOrigin G' (EngineRd en') hd = headOrigin G (EngineRd en) hd := by
      cases ha0 with
      | neutral hsv0 hhd0 _ =>
        rw [hsv0] at hsv; cases hsv
        cases hhd0 with
        | const _ => rfl
        | rigid hdR => exact hg.valOrigin hdR
        | loc hli0 _ =>
          have hli1 : (EngineRd en').s.locals.val[_]? = some _ := hx.locals _ _ hli0
          obtain ⟨_, _, _, _, _, hsvH, _, _⟩ := hinv.localHead _ _ hli0
          simp only [headOrigin, hli1, hli0]
          exact hg.vals _ _ hsvH
        | proj hrecR => exact hg.valOrigin hrecR
        | stuck hfnR _ => exact hg.valOrigin hfnR
        | letVal hvR htvR => simp only [headOrigin, hg.valOrigin hvR, hg.valOrigin htvR]
      | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
        rw [hsv0] at hsv; cases hsv
    have hGwAll : ∀ w ∈ vs, G'.handles.val w = G.handles.val w := by
      intro w hw
      cases ha0 with
      | neutral hsv0 _ hspR =>
        rw [hsv0] at hsv; cases hsv
        obtain ⟨vs0, hvs0, hfa⟩ := SpineHandles.of_reads hspR
        have hvsEq : vs = vs0 := hsp0'.functional hvs0
        subst hvsEq
        exact forall₂_valOrigin_eq hg hfa w hw
      | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
        rw [hsv0] at hsv; cases hsv
    have hMapEq : vs.map G'.handles.val = vs.map G.handles.val :=
      List.map_congr_left (fun w hw => hGwAll w hw)
    have hhc : HeadChildrenUsable G' (EngineRd en') hd (headOrigin G' (EngineRd en') hd) := by
      rw [hHdEq]
      cases ha0 with
      | neutral hsv0 hhd0 _ =>
        rw [hsv0] at hsv; cases hsv
        exact headChildrenUsable_mono hg hhd0 huOld.2.2
      | sort hsv0 | nat hsv0 | str hsv0 | lam hsv0 | pi hsv0 | lamType hsv0 | unused hsv0 =>
        rw [hsv0] at hsv; cases hsv
    refine ⟨by rw [hGu, hHdEq, hMapEq]; exact huOld.1, fun w hw => ?_, hhc⟩
    rw [hGu, hGwAll w hw]; exact huOld.2.1 w hw
  · have huLen : u.val = en.s.vals.val.length := by
      cases hgu : (en.s.vals.val ++ [{ val := .Neutral (.Local id) 0#u32, whnf_or_domain := nbe.NONE, red := nbe.NONE }])[u.val]? with
      | none => simp [hgu] at hsv
      | some sl =>
        have := (List.getElem?_eq_some_iff.mp hgu).1
        simp only [List.length_append, List.length_singleton] at this; omega
    have huEq : u = v := UScalar.eq_of_val_eq (huLen.trans hvLen.symm)
    subst huEq
    rw [hvLen, List.getElem?_concat_length] at hsv
    simp only [Option.map_some, Option.some.injEq, nbe.Val.Neutral.injEq] at hsv
    obtain ⟨rfl, rfl⟩ := hsv
    have hvsNil : vs = [] := hsp.functional hSp0H
    subst hvsNil
    refine ⟨?_, (fun _ hw => by cases hw), trivial⟩
    simp only [headOrigin, hLocId, hInfoHead, hGv]
    exact .refl _

/-- Standalone preservation of `Inv` under fresh local allocation (as performed by
`nbe.Engine.make_local` on a `local_ids` miss): pushes `Val.Neutral (Head.Local id) 0#u32`,
appends `{ index := i, ty := val1, value, head := v }` to `s.locals`, records it in
`s.local_ids`, and extends `G.locals Δ.context` at the fresh slot `id.val` with
`⟨i.val, T, value⟩`. -/
theorem Inv.of_alloc_local {W G Δ} {en self2 : nbe.Engine}
    {i ty : U32} {value : Option U32} {val1 v : nbe.V} {id : U32}
    {v1 : alloc.vec.Vec nbe.LocalInfo}
    {hm : std.collections.hash.map.HashMap (U32 × U32 × U32 × Option U32) nbe.V
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {old : Option nbe.V} {T : CVal}
    (hinv : Inv W G Δ en)
    (hLocSlot : en.locals.val[i.val]? = some (ty, value))
    (hTyEv : Evidence W G.locals (.dependent Δ.context) (.eval CEnv.empty ty T))
    (hTyR : ReadsVal (EngineRd en) val1 T)
    (hTyCl : Closed T)
    (hTyUs : UsableBy (.dependent Δ.context) (G.handles.val val1))
    (hid : nbe.id (alloc.vec.Vec.len en.s.locals) = ok id)
    (hpush : nbe.Engine.push en (nbe.Val.Neutral (nbe.Head.Local id) 0#u32) = ok (v, self2))
    (hv1 : alloc.vec.Vec.push self2.s.locals ({ index := i, ty := val1, value, head := v } : nbe.LocalInfo) = ok v1)
    (hhm : std.collections.hash.map.HashMap.insert
      (TupleWVUT.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32 core.cmp.EqU32
        (core.option.Option.Insts.CoreCmpEq core.cmp.EqU32))
      (TupleTBCD.Insts.CoreHashHash U32.Insts.CoreHashHash U32.Insts.CoreHashHash
        U32.Insts.CoreHashHash (core.option.Option.Insts.CoreHashHash U32.Insts.CoreHashHash))
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      self2.s.local_ids (en.s.context, i, ty, value) v = ok (old, hm)) :
    let en' : nbe.Engine := { self2 with s := { self2.s with locals := v1, local_ids := hm } }
    let l : LocalCode := ⟨i.val, T, value⟩
    ∃ G', EnginePost W G Δ en en' G' ∧
      G'.locals Δ.context id.val = some l ∧
      ReadsVal (EngineRd en') v (l.code id.val) ∧
      Closed (l.code id.val) ∧
      G'.handles.val v = .dependent Δ.context := by
  intro en' l
  obtain ⟨hvLen, hvalsEq, _, heq, hxPush, hclPush⟩ := push_spec hpush
  have hidVal : id.val = en.s.locals.val.length := by
    simpa [alloc.vec.Vec.len] using (nbe_id_spec hid).1
  have hNone : G.locals Δ.context id.val = none := by
    cases h0 : G.locals Δ.context id.val with
    | none => rfl
    | some l0 =>
      obtain ⟨_, _, _, hget, _⟩ := hinv.extra.localsBacked Δ.context id.val l0 h0
      change en.s.locals.val[id.val]? = _ at hget
      have := (List.getElem?_eq_some_iff.mp hget).1
      omega
  let info : nbe.LocalInfo := { index := i, ty := val1, value, head := v }
  have hv1Val : v1.val = en.s.locals.val ++ [info] := by
    have := vec_push_ok_val hv1
    rw [heq] at this; exact this
  have hx : StoreExtends (EngineRd en) (EngineRd en') :=
    { levels := hxPush.levels
      vals := hxPush.vals
      envs := hxPush.envs
      spines := hxPush.spines
      spine_args := hxPush.spine_args
      frame_values := hxPush.frame_values
      lists := hxPush.lists
      nats := hxPush.nats
      substs := hxPush.substs
      locals := fun k li hli => by
        change v1.val[k]? = some li
        rw [hv1Val]
        have hlt : k < en.s.locals.val.length := (List.getElem?_eq_some_iff.mp hli).1
        rw [List.getElem?_append_left hlt]; exact hli }
  let G' : Ghost :=
    { locals := fun c j => if c = Δ.context ∧ j = id.val then some l else G.locals c j
      scopes := G.scopes
      handles := { val := fun u => if u = v then .dependent Δ.context else G.handles.val u
                   env := G.handles.env
                   spine := G.handles.spine } }
  have hg : GhostExtends G G' (EngineRd en) :=
    { scopes := fun sc sc0 h0 => h0
      locals := fun c j l0 h0 => by
        change (if c = Δ.context ∧ j = id.val then some l else G.locals c j) = some l0
        have hne : ¬ (c = Δ.context ∧ j = id.val) := by
          rintro ⟨rfl, rfl⟩; rw [hNone] at h0; cases h0
        rw [ite_eq_right hne]; exact h0
      vals := fun u val hu => by
        change (if u = v then .dependent Δ.context else G.handles.val u) = G.handles.val u
        have hne : u ≠ v := by
          intro hequ; subst hequ
          have hnone : en.s.vals.val[u.val]? = none :=
            List.getElem?_eq_none (Nat.le_of_eq hvLen.symm)
          simp [Rd.slotVal, hnone] at hu
        rw [ite_eq_right hne]
      envs := fun _ _ _ => rfl
      spines := fun _ _ _ => rfl }
  have hGv : G'.handles.val v = .dependent Δ.context := by simp [G']
  have hGlNew : G'.locals Δ.context id.val = some l := by simp [G']
  have hSlotV : (EngineRd en').slotVal v = some (.Neutral (.Local id) 0#u32) := by
    change Option.map nbe.Slot.val (self2.s.vals.val[v.val]?) = _
    rw [hvalsEq, hvLen, List.getElem?_concat_length]
    rfl
  have hLocId : (EngineRd en').s.locals.val[id.val]? = some info := by
    change v1.val[id.val]? = some info
    rw [hv1Val, hidVal, List.getElem?_concat_length]
  have hSp0 : Reads (EngineRd en') .spine 0#u32 [] :=
    Reads.spine_zero (hx.spines 0 _ hinv.cache.spines0)
  have hSp0H : SpineHandles (EngineRd en') 0#u32 [] :=
    SpineHandles.zero (hx.spines 0 _ hinv.cache.spines0)
  have hReadV : ReadsVal (EngineRd en') v (l.code id.val) :=
    .neutral hSlotV (.loc hLocId (hTyR.mono hx)) hSp0
  have hClV : Closed (l.code id.val) := fun k => .neutral (.loc (hTyCl k)) (by simp)
  have hc' : CacheOK W G' (EngineRd en') :=
    alloc_local_cache hinv heq hvalsEq rfl rfl rfl hx hg
  have hLocalHead' : LocalHeadOK G' (EngineRd en') := by
    intro lid li hli
    change v1.val[lid.val]? = some li at hli
    rw [hv1Val] at hli
    by_cases hlt : lid.val < en.s.locals.val.length
    · rw [List.getElem?_append_left hlt] at hli
      obtain ⟨c0, ty0, hty0, hcl0, hus0, hsv0, hhd0, hgl0⟩ := hinv.localHead lid li hli
      exact ⟨c0, ty0, hty0.mono hx, hcl0, by rw [hg.valOrigin hty0]; exact hus0,
        hx.vals _ _ hsv0, (hg.vals _ _ hsv0).trans hhd0, hg.locals _ _ _ hgl0⟩
    · have heqLen : lid.val = en.s.locals.val.length := by
        have := (List.getElem?_eq_some_iff.mp hli).1
        simp only [List.length_append, List.length_singleton] at this; omega
      have hlidEq : lid = id := UScalar.eq_of_val_eq (heqLen.trans hidVal.symm)
      subst hlidEq
      rw [hidVal, List.getElem?_concat_length] at hli
      cases hli
      exact ⟨Δ.context, T, hTyR.mono hx, hTyCl, by rw [hg.valOrigin hTyR]; exact hTyUs,
        hSlotV, hGv, hGlNew⟩
  have hNeuOrigin' : NeuOriginOK G' (EngineRd en') :=
    alloc_local_neuOrigin hinv ⟨by rw [heq], by rw [heq]⟩ hvalsEq hvLen rfl rfl rfl hx hg hLocId rfl hSp0H hGv
  have hExtra' : LocalsAndExtraOK W G' Δ en' :=
    { localIds := fun ctx idx ty' val' u hmem => by
        change ((ctx, idx, ty', val'), u) ∈ hm.contents.entries at hmem
        rcases hashmap_insert_entries_tuple4 hhm _ _ hmem with ⟨hkEq, rfl⟩ | hmemOld
        · cases hkEq
          exact ⟨id, info, T, hLocId, rfl, rfl, rfl, hSlotV, hTyR.mono hx, hTyCl,
            by rw [hinv.frame.context]; exact hGlNew, by rw [hinv.frame.context]; exact hGv⟩
        · rw [heq] at hmemOld
          obtain ⟨lid, li, T0, hli, h1, h2, h3, hsv, hT0, hcl0, hgl0, hGu⟩ :=
            hinv.extra.localIds ctx idx ty' val' u hmemOld
          exact ⟨lid, li, T0, hx.locals _ _ hli, h1, h2, h3, hx.vals _ _ hsv, hT0.mono hx, hcl0,
            hg.locals _ _ _ hgl0, (hg.vals _ _ hsv).trans hGu⟩
      localsBacked := fun c j l0 hgl0 => by
        change (if c = Δ.context ∧ j = id.val then some l else G.locals c j) = some l0 at hgl0
        split at hgl0
        · rename_i hcj
          obtain ⟨rfl, rfl⟩ := hcj
          cases hgl0
          exact ⟨id, info, rfl, hLocId, rfl, hTyR.mono hx, rfl, hSlotV, hGv⟩
        · obtain ⟨lid, li, hlid, hli, hidx, hty, hval, hsv, hhd⟩ := hinv.extra.localsBacked c j l0 hgl0
          exact ⟨lid, li, hlid, hx.locals _ _ hli, hidx, hty.mono hx, hval, hx.vals _ _ hsv,
            (hg.vals _ _ hsv).trans hhd⟩
      localValues := fun idx u hget => by
        dsimp only [en'] at hget; rw [heq] at hget
        obtain ⟨lid, l0, hgl0, hidx, hr, hcl, hGu⟩ := hinv.extra.localValues idx u hget
        exact ⟨lid, l0, hg.locals _ _ _ hgl0, hidx, hr.mono hx, hcl, (hg.valOrigin hr).trans hGu⟩
      openLocals := fun lid l0 hgl0 => by
        have hlocEq : en'.locals = en.locals := by dsimp only [en']; rw [heq]
        change (if Δ.context = Δ.context ∧ lid = id.val then some l else G.locals Δ.context lid)
          = some l0 at hgl0
        split at hgl0
        · cases hgl0
          exact ⟨ty, by rw [hlocEq]; exact hLocSlot, Evidence.mono_locals hg.locals hTyEv⟩
        · obtain ⟨t0, h1, h2⟩ := hinv.extra.openLocals lid l0 hgl0
          exact ⟨t0, by rw [hlocEq]; exact h1, Evidence.mono_locals hg.locals h2⟩
      native := fun n yes hmem ht => hinv.extra.native n yes (by dsimp only [en'] at hmem; rw [heq] at hmem; exact hmem) ht
      rules := fun n rhs lv u hmem => by
        dsimp only [en'] at hmem; rw [heq] at hmem
        obtain ⟨d, us, σ₀, a, hd, hl, hlen, hroot, ha, hcl, hGu, hev⟩ := hinv.extra.rules n rhs lv u hmem
        exact ⟨d, us, σ₀, a, hd, hx.lvls hl, hlen, hroot, ha.mono hx, hcl,
          (hg.valOrigin ha).trans hGu, Evidence.mono_locals hg.locals hev⟩
      strSupported := fun hsup => hinv.extra.strSupported (by dsimp only [en'] at hsup; rw [heq] at hsup; exact hsup)
      valsStr := valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h')
      localInferClearable := by dsimp only [en']; rw [heq]; exact hinv.extra.localInferClearable
      localInfer := fun k v0 hk => by
        dsimp only [en'] at hk; rw [heq] at hk
        obtain ⟨root, e0, σ, τ, hkVal, hroot, hτ, hsc, hu, hev⟩ := hinv.extra.localInfer k v0 hk
        exact ⟨root, e0, σ, τ, hkVal, hroot.mono hx, hτ.mono hx, hsc,
          by rw [hg.valOrigin hτ]; exact hu, ScopedEvidence.mono hg.locals hg.scopes hev⟩
      constInfer := fun k entry hk => by
        dsimp only [en'] at hk; rw [heq] at hk
        obtain ⟨sub, e0, n0, us, ls, f, d, τ, hkVal, hnd, hargs, hsub, hlvls, hsrc, hd, hlen, hτ, hcl, ho, hev, hchk⟩ :=
          hinv.extra.constInfer k entry hk
        exact ⟨sub, e0, n0, us, ls, f, d, τ, hkVal, hnd, hargs, hx.subst hsub, hx.lvls hlvls,
          fun hs => (hsrc hs).mono hx, hd, hlen, hτ.mono hx, hcl,
          (hg.valOrigin hτ).trans ho, Evidence.mono_locals hg.locals hev,
          fun hne => by
            obtain ⟨info, hsc, hsaf, hall, hsrcU⟩ := hchk hne
            exact ⟨info, hg.scopes _ _ hsc, hsaf, hall, hsrcU⟩⟩
      closed := fun v0 hv0 => by
        dsimp only [en'] at hv0; rw [heq] at hv0
        obtain ⟨a0, ha0, hcl0⟩ := hinv.extra.closed v0 hv0
        exact ⟨a0, ha0.mono hx, hcl0⟩
      unused0 := ⟨hx.vals _ _ hinv.extra.unused0.1, (hg.vals _ _ hinv.extra.unused0.1).trans hinv.extra.unused0.2⟩
      signatures := fun n sig hmem => by
        dsimp only [en'] at hmem; rw [heq] at hmem
        obtain ⟨hp, ha⟩ := hinv.extra.signatures n sig hmem
        exact ⟨fun i hi hb => Evidence.mono_locals hg.locals (hp i hi hb), ha⟩
      scopeStore :=
        { scopesValid := fun key sc hm => by
            change (key, sc) ∈ self2.s.scopes.contents.entries at hm
            rw [heq] at hm
            exact hinv.extra.scopeStore.scopesValid key sc hm
          scopesBound := fun sc info hsc => by
            change sc ≤ self2.s.scopes.contents.entries.length
            rw [heq]
            exact hinv.extra.scopeStore.scopesBound sc info hsc
          lastScopeValid := fun hne => by
            change self2.s.last_scope.2.2.2 ≠ 0#u32 at hne
            change self2.s.last_scope.2.2.2 ≠ nbe.ANY_SCOPE ∧
              G.scopes self2.s.last_scope.2.2.2.val =
                some ⟨self2.s.last_scope.1.val, self2.s.last_scope.2.1, self2.s.last_scope.2.2.1⟩
            rw [heq] at hne ⊢
            exact hinv.extra.scopeStore.lastScopeValid hne
          localsContextBound := fun c j hc => by
            change self2.s.context.val < c at hc
            rw [heq] at hc
            change en.s.context.val < c at hc
            change (if c = Δ.context ∧ j = id.val then some l else G.locals c j) = none
            have hne : ¬ (c = Δ.context ∧ j = id.val) := fun h0 => by
              have := hinv.frame.context
              omega
            rw [ite_eq_right hne]
            exact hinv.extra.scopeStore.localsContextBound c j hc } }
  have hcl' : StoreClearable en'.s := by
    have hcl2 := hclPush hinv.clearable
    exact ⟨hcl2.imported, hcl2.frame_ids, hcl2.sparse_keys, hcl2.complete_envs, hcl2.list1,
      hcl2.list2, hcl2.neus, hcl2.heads, hcl2.vars, hcl2.insts, hcl2.sorts, hcl2.extended,
      hcl2.subst_ids, hcl2.subst_levels, hcl2.subst_lists, hcl2.eval, hcl2.consts,
      hcl2.const_infer, hcl2.const_lists, hcl2.const_subst_lists, hcl2.infer, hcl2.checked,
      hcl2.equal0, hcl2.equal1, hcl2.unequal0, hcl2.unequal1, hcl2.incongruent0, hcl2.incongruent1,
      hcl2.valsBound, hcl2.envsBound, hcl2.listsBound, hcl2.substsBound, hcl2.initialized, hcl2.uFlat⟩
  refine ⟨G', ⟨?_, hx, hg,
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by dsimp only [en']; rw [heq], by dsimp only [en']; rw [heq],
    by
      dsimp only [en'] at hx ⊢
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx
        (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
        (fresh := .other hvalsEq (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
        (localIds := by
          intro same
          change v1.val.length = en.s.locals.val.length at same
          rw [hv1Val, List.length_append, List.length_singleton] at same
          omega)⟩,
    hGlNew, hReadV, hClV, hGv⟩
  exact
    { world := hinv.world.of_same_static
        (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq])
        (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq])
        (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq])
        (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq])
      levels := by dsimp only [en']; rw [heq]; exact hinv.levels
      clearable := hcl'
      localEvalClearable := by dsimp only [en']; rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      intern := hinv.intern.same hx hg (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq])
      binders := hinv.binders.mono hx hg (by dsimp only [en']; rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by dsimp only [en']; rw [heq])
        (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq]; rfl)
      valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hReadV
      envsRead := envsRead_same_envs hinv.envsRead hx (by dsimp only [en']; rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by dsimp only [en']; rw [heq])
      valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun _ _ _ _ h' => by cases h')
      closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq
        (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen (fun _ _ _ h' => by cases h')
        (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h')
      neuOrigin := hNeuOrigin'
      localHead := hLocalHead'
      frame := frame_mono hinv.frame hg
        (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq])
        (by dsimp only [en']; rw [heq]) (by dsimp only [en']; rw [heq])
      localEval := localEval_mono hinv.localEval hx hg (by dsimp only [en']; rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx hg (by dsimp only [en']; rw [heq])
      spinesPos := by dsimp only [en']; rw [heq]; exact hinv.spinesPos
      extra := hExtra' }

/-! ### 2. `make_local_step` and `local_step` -/

theorem make_local_step {W : World} {fs : Proof.Core.Functions}
    (hc : CoreContract W fs) :
    LocalSpec W (Proof.Core.make_local (Proof.Core.body fs)) := by
  rw [Proof.Core.make_local.eq_body]
  intro G Δ en en' i r hinv hcall
  core_opaque dsimp only [Proof.Core.make_local.body] at hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  have hget := slice_get_usize_eq ho
  rw [cast_u32_usize_val] at hget
  cases o with
  | none =>
    obtain ⟨⟨f, en1⟩, hf, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.of_fail_str hinv hf, FailureIn.of_plain (fail_str_plain hf)⟩
  | some p =>
    obtain ⟨ty, value⟩ := p
    have hslot : en.locals.val[i.val]? = some (ty, value) := by
      simpa [alloc.vec.Vec.deref, Slice.from_val] using hget.symm
    obtain ⟨o1, ho1, hcall⟩ := bind_eq_ok hcall
    have hSp0 : Reads (EngineRd en) .spine 0#u32 [] := Reads.spine_zero hinv.cache.spines0
    cases o1 with
    | some v =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_tuple4_loc⟩ ho1
      cases hk0
      obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl, hgl, hGv⟩ :=
        hinv.extra.localIds _ _ _ _ _ hmem
      rw [hinv.frame.context] at hgl hGv
      subst h3
      have hR : ReadsVal (EngineRd en) info.head
          (LocalCode.code ⟨info.index.val, T, info.value⟩ lid.val) := .neutral hsv (.loc hinf hT) hSp0
      rw [h1, h2] at hR
      exact ⟨G, EnginePost.refl hinv, lid.val, ⟨i.val, T, value⟩, hgl, rfl, hR,
        fun k => .neutral (.loc (hcl k)) (by simp), hGv⟩
    | none =>
      obtain ⟨⟨r1, self1⟩, hev, hcall⟩ := bind_eq_ok hcall
      obtain ⟨G1, hp1, hevOut⟩ := hc.eval hinv (envRep_root_id hinv.cache.substRoots)
        CEnv.Below.root (by rw [hinv.cache.substRootsOrigin.1]; trivial) hev
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨a, haR, haSc, haUs, haEv⟩ := hevOut
        obtain ⟨id, hid, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨v, self2⟩, hpush, hcall⟩ := bind_eq_ok hcall
        obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨old, hm⟩, hhm, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        have hctx : self1.s.context = en.s.context :=
          UScalar.eq_of_val_eq (hp1.inv.frame.context.trans hinv.frame.context.symm)
        have hslot1 : self1.locals.val[i.val]? = some (ty, value) := by
          rw [hp1.sameLocalsVec]; exact hslot
        have hRef : (evalOrigin W Δ G1.handles nbe.ROOT ty).Refines (.dependent Δ.context) := by
          unfold evalOrigin
          split
          · exact LocalOrigin.Refines.refl _
          · rw [hp1.inv.cache.substRootsOrigin.1]; exact LocalOrigin.Refines.independent _
        obtain ⟨G', hp2, hgl, hR, hCl, hGv⟩ := Inv.of_alloc_local hp1.inv hslot1
          (fun Δ' hcur hal => haEv Δ' hcur (hRef Δ' hal)) haR (fun k => haSc k CEnv.Below.root)
          (LocalOrigin.Refines.trans haUs hRef) hid hpush hv1 (by rw [hctx]; exact hhm)
        exact ⟨G', hp1.trans hp2, id.val, _, hgl, rfl, hR, hCl, hGv⟩

private theorem vec_resize_option_get
    {v v' : alloc.vec.Vec (Option nbe.V)} {n : Usize}
    (h : alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
      nbe.V.Insts.CoreCloneClone) v n none = ok v') :
    ∀ (k : Nat) (x : nbe.V), v'.val[k]? = some (some x) → v.val[k]? = some (some x) := by
  intro k x hk
  have hv' : v'.val = v.val.resize n.val none := by
    unfold alloc.vec.Vec.resize at h
    split at h
    · cases Result.ok_injective h
      exact alloc.vec.Vec.from_val _ _
    · obtain ⟨val, hval, h⟩ := bind_eq_ok h
      have hnone : val = none := by
        simp [core.option.Option.Insts.CoreCloneClone.clone] at hval
        exact hval.symm
      subst hnone
      cases Result.ok_injective h
      exact alloc.vec.Vec.from_val _ _
  rw [hv', List.resize] at hk
  simp only [ge_iff_le, Nat.zero_le, ↓reduceIte] at hk
  by_cases hle : n.val ≤ v.val.length
  · have hlt : k < n.val := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_append, List.length_take, List.length_replicate] at this
      omega
    rw [List.getElem?_append_left (by simp only [List.length_take]; omega),
      List.getElem?_take_of_lt hlt] at hk
    exact hk
  · by_cases hlt : k < v.val.length
    · rw [List.getElem?_append_left (by simp only [List.length_take]; omega),
        List.getElem?_take_of_lt (by omega)] at hk
      exact hk
    · rw [List.getElem?_append_right (by simp only [List.length_take]; omega)] at hk
      simp [List.getElem?_replicate] at hk

private theorem vec_index_mut_option_set {α : Type}
    {v : alloc.vec.Vec (Option α)} {idx : Usize} {cur : Option α}
    {back : Option α → alloc.vec.Vec (Option α)} {val : α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option α)) v idx = ok (cur, back)) :
    ∀ k x, (back (some val)).val[k]? = some (some x) →
      (k = idx.val ∧ x = val) ∨ v.val[k]? = some (some x) := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  intro k x hk
  have hset : (v.set idx (some val)).val = v.val.set idx.val (some val) :=
    alloc.vec.Vec.set_val_eq v idx (some val)
  rw [hset] at hk
  by_cases hki : k = idx.val
  · subst hki
    have hlt : idx.val < v.val.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.length_set] at this; omega
    rw [List.getElem?_set_self hlt] at hk
    cases hk; exact .inl ⟨rfl, rfl⟩
  · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
    exact .inr hk

theorem local_step {W : World} {fs : Proof.Core.Functions}
    (h : CoreContract W fs) :
    LocalSpec W (Proof.Core.local (Proof.Core.body fs)) := by
  rw [Proof.Core.local.eq_body]
  intro G Δ en en' i r hinv hcall
  core_opaque dsimp only [Proof.Core.local.body] at hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := bind_eq_ok hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
  have hgetSpec : ∀ v, o = some (some v) → en.local_values.val[i.val]? = some (some v) := by
    intro v hov
    have hget := slice_get_usize_eq ho
    rw [hov] at hget
    have hcast : (UScalar.cast .Usize i).val = i.val := cast_u32_usize_val i
    simpa [alloc.vec.Vec.deref, Slice.from_val, hcast] using hget.symm
  cases s1 with
  | inr p =>
    obtain ⟨rfl⟩ := Result.ok_injective hcall
    cases o with
    | none => simp at hs1
    | some o1 =>
      cases o1 with
      | none => simp at hs1
      | some v =>
        cases Result.ok_injective hs1
        obtain ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩ := hinv.extra.localValues i.val v (hgetSpec v rfl)
        exact ⟨G, EnginePost.refl hinv, lid, l, hgl, hidx, hr, hcl, hGv⟩
  | inl u =>
    obtain ⟨⟨r1, self1⟩, hml, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G1, hp1, hmlPost⟩ := h.make_local hinv hml
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩ := hmlPost
      obtain ⟨_, frameMode, hcall⟩ := bind_eq_ok hcall
      split at hcall
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, lid, l, hgl, hidx, hr, hcl, hGv⟩
      have hcall' : (if self1.local_values.len ≤ UScalar.cast .Usize i then do
          let i2 := Usize.wrapping_add (UScalar.cast .Usize i) 1#usize
          let v ← alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
            nbe.V.Insts.CoreCloneClone) self1.local_values i2 none
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice (Option nbe.V)) v (UScalar.cast .Usize i)
          ok (core.result.Result.Ok val, { self1 with local_values := index_mut_back (some val) })
        else do
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice (Option nbe.V)) self1.local_values (UScalar.cast .Usize i)
          ok (core.result.Result.Ok val, { self1 with local_values := index_mut_back (some val) })) = ok (r, en') := hcall
      split at hcall'
      · obtain ⟨vRes, hvRes, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨⟨cur, back⟩, hmut, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        have hlv' : LocalValuesOK G1 Δ { self1 with local_values := back (some val) } := by
          intro k x hk
          rcases vec_index_mut_option_set hmut k x hk with ⟨rfl, rfl⟩ | hkOld
          · rw [cast_u32_usize_val]
            exact ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩
          · exact hp1.inv.extra.localValues k x (vec_resize_option_get hvRes k x hkOld)
        have hp2 := Inv.setLocalValues hp1.inv (Region.idle frameMode (by assumption)) hlv'
        exact ⟨G1, hp1.trans hp2, lid, l, hgl, hidx, hr, hcl, hGv⟩
      · obtain ⟨⟨cur, back⟩, hmut, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        have hlv' : LocalValuesOK G1 Δ { self1 with local_values := back (some val) } := by
          intro k x hk
          rcases vec_index_mut_option_set hmut k x hk with ⟨rfl, rfl⟩ | hkOld
          · rw [cast_u32_usize_val]
            exact ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩
          · exact hp1.inv.extra.localValues k x hkOld
        have hp2 := Inv.setLocalValues hp1.inv (Region.idle frameMode (by assumption)) hlv'
        exact ⟨G1, hp1.trans hp2, lid, l, hgl, hidx, hr, hcl, hGv⟩


/-! ### Twin replays of `make_local_step` and `local_step` -/

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

private noncomputable abbrev makeLocalMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.make_local.member

/-- `make_local_step` over the twin's pure member. -/
theorem make_local_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hEval : ∀ q, AllReplies (LegalReply cl own) q →
      EvalFnSpec W (fun x1 x2 x3 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.eval.index) q (x1, x2, x3))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      LocalSpec W (fun en i =>
        atCursor (fun x => (makeLocalMember x).evalWith cc (makeLocalMember x).entry) q (en, i)) := by
  intro q hleg G Δ en en' i r hinv h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [makeLocalMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.make_local.member.eq_body] at hcall
  obtain ⟨i1, hi1, hcall⟩ := bind_lift_ok hcall
  have hi1Eq : i1 = UScalar.cast .Usize i := (Result.ok_injective hi1).symm
  subst hi1Eq
  obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
  have hget := slice_get_usize_eq ho
  rw [cast_u32_usize_val] at hget
  cases o with
  | none =>
    dsimp only at hcall
    obtain ⟨hcall, -⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨⟨f, en1⟩, hf, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
    exact ⟨G, EnginePost.of_fail_str hinv hf, FailureIn.of_plain (fail_str_plain hf)⟩
  | some p =>
    dsimp only at hcall
    obtain ⟨ty, value⟩ := p
    have hslot : en.locals.val[i.val]? = some (ty, value) := by
      simpa [alloc.vec.Vec.deref, Slice.from_val] using hget.symm
    obtain ⟨o1, ho1, hcall⟩ := bind_lift_ok hcall
    have hSp0 : Reads (EngineRd en) .spine 0#u32 [] := Reads.spine_zero hinv.cache.spines0
    cases o1 with
    | some v =>
      dsimp only at hcall
      obtain ⟨hcall, -⟩ := MBody.evalWith_lift_ok hcall
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      obtain ⟨k0, hk0, hmem⟩ := hashmap_get_some_mem ⟨fun _ => rfl, eq_spec_tuple4_loc⟩ ho1
      cases hk0
      obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl, hgl, hGv⟩ :=
        hinv.extra.localIds _ _ _ _ _ hmem
      rw [hinv.frame.context] at hgl hGv
      subst h3
      have hR : ReadsVal (EngineRd en) info.head
          (LocalCode.code ⟨info.index.val, T, info.value⟩ lid.val) := .neutral hsv (.loc hinf hT) hSp0
      rw [h1, h2] at hR
      exact ⟨G, EnginePost.refl hinv, lid.val, ⟨i.val, T, value⟩, hgl, rfl, hR,
        fun k => .neutral (.loc (hcl k)) (by simp), hGv⟩
    | none =>
      dsimp only at hcall
      obtain ⟨⟨r1, self1⟩, _, hevT, hcall⟩ := bind_call_ok hcall
      obtain ⟨G1, hp1, hevOut⟩ := hEval q hleg hinv (envRep_root_id hinv.cache.substRoots)
        CEnv.Below.root (by rw [hinv.cache.substRootsOrigin.1]; trivial) (atCursor_of hevT)
      obtain ⟨hcall, -⟩ := MBody.evalWith_lift_ok hcall
      cases r1 with
      | Err e =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, (by receipt)⟩
      | Ok val1 =>
        obtain ⟨a, haR, haSc, haUs, haEv⟩ := hevOut
        obtain ⟨id, hid, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨v, self2⟩, hpush, hcall⟩ := bind_eq_ok hcall
        obtain ⟨v1, hv1, hcall⟩ := bind_eq_ok hcall
        obtain ⟨⟨old, hm⟩, hhm, hcall⟩ := bind_eq_ok hcall
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        have hctx : self1.s.context = en.s.context :=
          UScalar.eq_of_val_eq (hp1.inv.frame.context.trans hinv.frame.context.symm)
        have hslot1 : self1.locals.val[i.val]? = some (ty, value) := by
          rw [hp1.sameLocalsVec]; exact hslot
        have hRef : (evalOrigin W Δ G1.handles nbe.ROOT ty).Refines (.dependent Δ.context) := by
          unfold evalOrigin
          split
          · exact LocalOrigin.Refines.refl _
          · rw [hp1.inv.cache.substRootsOrigin.1]; exact LocalOrigin.Refines.independent _
        obtain ⟨G', hp2, hgl, hR, hCl, hGv⟩ := Inv.of_alloc_local hp1.inv hslot1
          (fun Δ' hcur hal => haEv Δ' hcur (hRef Δ' hal)) haR (fun k => haSc k CEnv.Below.root)
          (LocalOrigin.Refines.trans haUs hRef) hid hpush hv1 (by rw [hctx]; exact hhm)
        exact ⟨G', hp1.trans hp2, id.val, _, hgl, rfl, hR, hCl, hGv⟩

private noncomputable abbrev localMember :=
  Leap.Host.Twin.Body.Kernel.nbe.Engine.local.member

/-- `local_step` over the twin's pure member. -/
theorem local_stepP {W : World} {cl : PureClosures} {own : Option InputId}
    {cc : ∀ i, Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In i →
      Core pureSignature (Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out i)}
    (hMakeLocal : ∀ q, AllReplies (LegalReply cl own) q →
      LocalSpec W (fun x1 x2 =>
        atCursor (cc Leap.Host.Twin.Body.Kernel.nbe.Engine.make_local.index) q (x1, x2))) :
    ∀ q, AllReplies (LegalReply cl own) q →
      LocalSpec W (fun en i =>
        atCursor (fun x => (localMember x).evalWith cc (localMember x).entry) q (en, i)) := by
  intro q hleg G Δ en en' i r hinv h0
  obtain ⟨rest, hcall⟩ := of_atCursor h0
  dsimp only [localMember] at hcall
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.local.member.eq_body] at hcall
  obtain ⟨i1, hi1, hcall⟩ := bind_lift_ok hcall
  have hi1Eq : i1 = UScalar.cast .Usize i := (Result.ok_injective hi1).symm
  subst hi1Eq
  obtain ⟨o, ho, hcall⟩ := bind_lift_ok hcall
  obtain ⟨s1, hs1, hcall⟩ := bind_lift_ok hcall
  have hgetSpec : ∀ v, o = some (some v) → en.local_values.val[i.val]? = some (some v) := by
    intro v hov
    have hget := slice_get_usize_eq ho
    rw [hov] at hget
    have hcast : (UScalar.cast .Usize i).val = i.val := cast_u32_usize_val i
    simpa [alloc.vec.Vec.deref, Slice.from_val, hcast] using hget.symm
  cases s1 with
  | inr p =>
    dsimp only at hcall
    obtain ⟨hcall, -⟩ := MBody.evalWith_lift_ok hcall
    obtain ⟨rfl⟩ := Result.ok_injective hcall
    cases o with
    | none => simp at hs1
    | some o1 =>
      cases o1 with
      | none => simp at hs1
      | some v =>
        cases Result.ok_injective hs1
        obtain ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩ := hinv.extra.localValues i.val v (hgetSpec v rfl)
        exact ⟨G, EnginePost.refl hinv, lid, l, hgl, hidx, hr, hcl, hGv⟩
  | inl u =>
    dsimp only at hcall
    obtain ⟨⟨r1, self1⟩, _, hmlT, hcall⟩ := bind_call_ok hcall
    obtain ⟨G1, hp1, hmlPost⟩ := hMakeLocal q hleg hinv (atCursor_of hmlT)
    obtain ⟨hcall, -⟩ := MBody.evalWith_lift_ok hcall
    cases r1 with
    | Err e =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨G1, hp1, (by receipt)⟩
    | Ok val =>
      obtain ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩ := hmlPost
      obtain ⟨_, frameMode, hcall⟩ := bind_eq_ok hcall
      split at hcall
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
        exact ⟨G1, hp1, lid, l, hgl, hidx, hr, hcl, hGv⟩
      have hcall' : (if self1.local_values.len ≤ UScalar.cast .Usize i then do
          let i2 ← lift (Usize.wrapping_add (UScalar.cast .Usize i) 1#usize)
          let v ← alloc.vec.Vec.resize (core.option.Option.Insts.CoreCloneClone
            nbe.V.Insts.CoreCloneClone) self1.local_values i2 none
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice (Option nbe.V)) v (UScalar.cast .Usize i)
          ok (core.result.Result.Ok val, { self1 with local_values := index_mut_back (some val) })
        else do
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice (Option nbe.V)) self1.local_values (UScalar.cast .Usize i)
          ok (core.result.Result.Ok val, { self1 with local_values := index_mut_back (some val) })) = ok (r, en') := hcall
      split at hcall'
      · simp only [lift, bind_ok] at hcall'
        obtain ⟨vRes, hvRes, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨⟨cur, back⟩, hmut, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        have hlv' : LocalValuesOK G1 Δ { self1 with local_values := back (some val) } := by
          intro k x hk
          rcases vec_index_mut_option_set hmut k x hk with ⟨rfl, rfl⟩ | hkOld
          · rw [cast_u32_usize_val]
            exact ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩
          · exact hp1.inv.extra.localValues k x (vec_resize_option_get hvRes k x hkOld)
        have hp2 := Inv.setLocalValues hp1.inv (Region.idle frameMode (by assumption)) hlv'
        exact ⟨G1, hp1.trans hp2, lid, l, hgl, hidx, hr, hcl, hGv⟩
      · obtain ⟨⟨cur, back⟩, hmut, hcall'⟩ := bind_eq_ok hcall'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall')
        have hlv' : LocalValuesOK G1 Δ { self1 with local_values := back (some val) } := by
          intro k x hk
          rcases vec_index_mut_option_set hmut k x hk with ⟨rfl, rfl⟩ | hkOld
          · rw [cast_u32_usize_val]
            exact ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩
          · exact hp1.inv.extra.localValues k x hkOld
        have hp2 := Inv.setLocalValues hp1.inv (Region.idle frameMode (by assumption)) hlv'
        exact ⟨G1, hp1.trans hp2, lid, l, hgl, hidx, hr, hcl, hGv⟩

end Layered.Nbe.Physical

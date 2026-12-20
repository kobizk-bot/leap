module

public import LeapRefinement.Host.Twin.Bodies.L000_0
public import LeapRefinement.Host.Twin.Bodies.L000_4
public import LeapRefinement.Host.Twin.Bodies.L000_6
public import LeapRefinement.Host.Twin.Bodies.L003_6
public import LeapRefinement.Host.Twin.Bodies.L047_0
public import LeapRefinement.Host.Twin.Recovers.L047_0
public import LeapRefinement.Terms.Store
public import LeapRefinement.Transfer.AgreePost
public import LeapRefinement.Transfer.Twin.StorageNodeReplay
public import LeapRefinement.Host.Twin.Bodies.L046_0
public import LeapRefinement.Host.Twin.Recovers.L046_0
meta import LeapRefinement.Transfer.Derive

/-! Legal-reply source transfer for `parse.artifact.encode` and its callees. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

/-! ### 1. Leaf transfers derived via `derive_transfer_source` -/

-- Reads `input.env.names.base` to check whether a relocated display name is fixed.
derive_transfer_source Leap.Host.Transfer.parse.artifact.decls.check_relocation_src
  from Leap.Host.Twin.Body.Kernel.parse.artifact.decls.check_relocation
  with "0.1.1.0"

-- Reads `env.name_keys.base`.
derive_transfer_source Leap.Host.Transfer.env.Environment.name_key_encode_src
  from Leap.Host.Twin.Body.Kernel.env.Environment.name_key
  with "0.3.0"

-- Reads `env.decls` and `env.names.base`.
derive_transfer_source Leap.Host.Transfer.storage.Map.get_base_decls_L000_0_encode_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get_base.i668714140.LeapRefinement.Host.Twin.Bodies.L000_0
  with "0"

derive_transfer_source Leap.Host.Transfer.storage.Map.get_decls_L000_0_encode_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Twin.Bodies.L000_0
  with "0"

derive_transfer_source Leap.Host.Transfer.env.Environment.get_opt_encode_src
  from Leap.Host.Twin.Body.Kernel.env.Environment.get_opt
  with "0.0"

derive_transfer_source Leap.Host.Transfer.env.Environment.get_encode_src
  from Leap.Host.Twin.Body.Kernel.env.Environment.get
  with "0.0" "0.1.0"

-- Unpacks leaf nodes from the term store when computing deduplication keys.
derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.unpack_packed_encode_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack_packed
  with "0.0.0" "0.1.0" "0.2.0" "0.3.0" "0.4.0" "0.5.0"

derive_transfer_source Leap.Host.Transfer.scope_backend.Storage.unpack_encode_src
  from Leap.Host.Twin.Body.Kernel.scope_backend.Storage.unpack
  with "0.0.0" "0.1.0" "0.2.0" "0.3.0" "0.4.0" "0.5.0"

derive_transfer_source Leap.Host.Transfer.parse.artifact.arena.Encoder.term_key_src
  from Leap.Host.Twin.Body.Kernel.parse.artifact.arena.Encoder.term_key
  with "0.0.0.0.0.0" "0.0.0.0.1.0" "0.0.0.0.2.0" "0.0.0.0.3.0" "0.0.0.0.4.0" "0.0.0.0.5.0"

-- Reads `u.levels.base`.
derive_transfer_source Leap.Host.Transfer.verified_arena.Arena.get_univ_encode_src
  from Leap.Host.Twin.Body.Kernel.verified_arena.Arena.get.i821694334.LeapRefinement.Host.Twin.Bodies.L000_4
  with "0.0"

-- Reads `decls` (guarded flat map).
derive_transfer_source Leap.Host.Transfer.storage.Map.get_base_decls_L000_6_encode_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get_base.i668714140.LeapRefinement.Host.Twin.Bodies.L000_6
  with "0"

derive_transfer_source Leap.Host.Transfer.storage.Map.get_decls_L000_6_encode_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Twin.Bodies.L000_6
  with "0"

derive_transfer_source Leap.Host.Transfer.storage.Map.contains_key_decls_L000_6_encode_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_6
  with "0"

-- Reads `views.native_indices` (guarded flat map, discharged by `flat = none`).
derive_transfer_source Leap.Host.Transfer.parse.views.Input.native_module_index_encode_src
  from Leap.Host.Twin.Body.Kernel.parse.views.Input.native_module_index
  with "0.31.8"

/-! ### 2b. `PureReplyAgreement` for `storage.Map.get` on `Arc Str → U32` (`env.name_map`) -/

private theorem baseIndex_agree_PairArcStrU32 {own : Option InputId}
    {b : storage.Base (alloc.sync.Arc Str × U32)} {i : Usize}
    (hb : FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord b) :
    PureReplyAgreement own
      ((Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32 b i).eval
        (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32 b i).entry) := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_Arc_Str_U32_PairArcStrU32.eq_body]
  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
  change PureReplyAgreement own
    ((Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32 b i).eval
      (Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32 b i).entry)
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_Arc_Str_U32_PairArcStrU32.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
  cases vo with
  | some _ => exact PrefixAgreement.lift
  | none =>
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
    exact PrefixAgreement.packed .PairArcStrU32 hb

private theorem mapGet_agree_PairArcStrU32 {own : Option InputId}
    {m : storage.Map (alloc.sync.Arc Str) U32} {key : Str}
    (hfm : ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).eval
        (Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).entry) := by
  have hloop : ∀ m key val slots hash s remaining b slots1,
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord val.deref.entries →
      PureReplyAgreement own
        ((Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_BorrowArc_PairArcStrU32
            m key val slots hash s remaining b slots1).eval
          (Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_BorrowArc_PairArcStrU32
            m key val slots hash s remaining b slots1).entry) := by
    intro m key val slots hash s remaining b slots1 hb
    apply AgreePost.agree (P := fun _ => True)
    rw [Twin.Body.Kernel.storage.Map.get_base_loop.Arc_Str_U32_Global_BorrowArc_PairArcStrU32.eq_body]
    refine AgreePost.mutualUnit (fun p => p.2.2.1 = val) ?_ rfl
    intro state calls oracle hval
    have hbSt : FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord state.2.2.1.deref.entries := hval ▸ hb
    refine AgreePost.mdite (fun _ => ?_) (fun _ => AgreePost.mlift fun _ _ => trivial)
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun entry _ => ?_
    refine AgreePost.mbind (P := fun step =>
      match step with
      | .inl _ => True
      | .inr next => next.2.2.1 = val) ?_ fun step hstep => ?_
    · refine AgreePost.mdite
        (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; trivial)
        fun _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (P := fun _ => True) ?_ fun _ _ =>
        AgreePost.mlift fun _ hv => by
          split at hv
          · obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            cases Result.ok_injective hv; exact hval
          · cases Result.ok_injective hv; trivial
      refine AgreePost.mdite (fun _ => ?_) (fun _ => AgreePost.mlift fun _ _ => trivial)
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ hv => hv) fun a ha => ?_
      have haEq : a = state.2.2.1.deref := by
        simp only [lift] at ha; exact (Result.ok_injective ha).symm
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree (baseIndex_agree_PairArcStrU32 (haEq.symm ▸ hbSt))))
        fun _ _ => AgreePost.mlift fun _ _ => trivial
    · cases step with
      | inl _ => exact AgreePost.mlift fun _ _ => trivial
      | inr next => exact AgreePost.mcall (oracle next) hstep
  have hbase : ∀ m key,
      (∀ fm, m.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
      PureReplyAgreement own
        ((Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).eval
          (Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32 m key).entry) := by
    intro m key hfm0
    rw [Twin.Body.Kernel.storage.Map.get_base.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun fo _ _ hfo => ?_
    have hfoEq : fo = m.flat := by
      have hv := (body_lift_ok hfo).1
      unfold core.option.Option.as_ref at hv
      exact (Result.ok_injective hv).symm
    cases fo with
    | none => exact PrefixAgreement.lift
    | some val =>
      have hbVal : FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord val.deref.entries :=
        hfm0 val hfoEq.symm
      refine PrefixAgreement.bind PrefixAgreement.lift fun fm _ _ hfmVal => ?_
      cases fm.lookup with
      | MappedHash slots =>
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.bind (hloop _ _ _ _ _ _ _ _ _ hbVal) fun _ _ _ _ => PrefixAgreement.lift
      | MappedDense index =>
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.bind PrefixAgreement.lift fun d _ _ _ => ?_
        cases d with
        | none => exact PrefixAgreement.lift
        | some _ =>
          refine PrefixAgreement.bind PrefixAgreement.lift fun g _ _ _ => ?_
          cases g with
          | none => exact PrefixAgreement.lift
          | some _ =>
            refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
            refine PrefixAgreement.bind PrefixAgreement.lift fun a _ _ ha => ?_
            have haEq : a = val.deref := by
              have hv := (body_lift_ok ha).1
              simp only [lift] at hv
              exact (Result.ok_injective hv).symm
            refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
            refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
            exact PrefixAgreement.bind (baseIndex_agree_PairArcStrU32 (haEq.symm ▸ hbVal))
              fun _ _ _ _ => PrefixAgreement.lift
  rw [Twin.Body.Kernel.storage.Map.get.Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun lo _ _ _ => ?_
  cases lo with
  | some _ => exact PrefixAgreement.lift
  | none =>
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => hbase _ _ hfm

/-! ### 3. Unconditional `PrefixAgreement` for panic-decoded view maps (`PairU32U32`, `PairU32ArcInstalled`) -/

private theorem packed_agree_of_panic_core (k : PageRecordKind) {own : Option InputId}
    {base : storage.Base k.Elem} {index : Usize}
    (hpanic : ∀ img i, k.record.decode img i = .fail .panic)
    {tail : storage.Flat k.Elem → Result (Option k.Elem)}
    {b : Body pureSignature (Option k.Elem)}
    (hb : b =
      (Body.lift (core.option.Option.as_ref base.flat)).bind fun a =>
        Option.casesOn a (Body.lift (ok none)) fun val =>
          if _ : index ≥ val.sealed_len then
            Body.lift
              (have s := val.tail.deref;
              do
              let i1 ← lift (index.wrapping_sub val.sealed_len)
              core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice k.Elem) s i1)
          else
            if _ : index < val.prefix_len then
              (Body.lift (core.option.Option.as_ref val.pages)).bind fun a =>
                Option.casesOn a (Body.lift (ok none)) fun val =>
                  (Body.read (σ := pureSignature) (PureSite.pagesGet k) (val, index)).bind fun a =>
                    Body.lift (ok (some a))
            else
              Body.lift (tail val)) :
    PureReplyAgreement own (b.eval b.entry) := by
  subst hb
  intro q v rest h hq
  obtain ⟨fo, _, h⟩ := body_bind_lift_ok h
  cases fo with
  | none => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
  | some fl =>
    dsimp only at h
    by_cases hs : index ≥ fl.sealed_len
    · replace h := (body_dite_pos hs).symm.trans h
      exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
    · replace h := (body_dite_neg hs).symm.trans h
      by_cases hp : index < fl.prefix_len
      · replace h := (body_dite_pos hp).symm.trans h
        obtain ⟨po, _, h⟩ := body_bind_lift_ok h
        cases po with
        | none => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
        | some pg =>
          dsimp only at h
          obtain ⟨(v : k.Elem), _, hr, _⟩ := body_bind_ok h
          obtain ⟨_, hqe⟩ := body_read_ok hr
          have hdec := Leap.Host.Accessors.pagesGet_decode (hq _ (by rw [hqe]; exact List.mem_cons_self))
          rw [hpanic] at hdec
          exact absurd hdec (by simp)
      · replace h := (body_dite_neg hp).symm.trans h
        exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩

private theorem baseIndex_agree_of_panic_PairU32ArcInstalled {own : Option InputId}
    {b : storage.Base (U32 × alloc.sync.Arc parse.artifact.Installed)} {i : Usize} :
    PureReplyAgreement own
      ((Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled b i).eval
        (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled b i).entry) := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body]
  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
  change PureReplyAgreement own
    ((Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled b i).eval
      (Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled b i).entry)
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
  cases vo with
  | some _ => exact PrefixAgreement.lift
  | none =>
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
    exact packed_agree_of_panic_core .PairU32ArcInstalled (fun _ _ => rfl)
      (Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Prod_U32_Arc_Installed_PairU32ArcInstalled.eq_body b i)

private theorem mapGet_agree_PairU32ArcInstalled {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {key : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).eval
        (Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled m key).entry) := by
  prove_mapGet_agree_panic baseIndex_agree_of_panic_PairU32ArcInstalled
    Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled
    Twin.Body.Kernel.storage.Map.get_base_loop.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body
    Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled
    Twin.Body.Kernel.storage.Map.get_base.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body
    Twin.Body.Kernel.storage.Map.get.U32_Arc_Installed_EqU32_Blanket_PairU32ArcInstalled.eq_body

private theorem baseIndex_agree_of_panic_VecU64 {own : Option InputId}
    {b : storage.Base (alloc.vec.Vec U64)} {i : Usize} :
    PureReplyAgreement own
      ((Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U64_VecU64 b i).eval
        (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U64_VecU64 b i).entry) := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Vec_U64_VecU64.eq_body]
  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
  change PureReplyAgreement own
    ((Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64 b i).eval
      (Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64 b i).entry)
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Vec_U64_VecU64.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
  cases vo with
  | some _ => exact PrefixAgreement.lift
  | none =>
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
    exact packed_agree_of_panic_core .VecU64 (fun _ _ => rfl)
      (Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Vec_U64_VecU64.eq_body b i)

private theorem baseIndex_agree_of_panic_OptionArcStr {own : Option InputId}
    {b : storage.Base (Option (alloc.sync.Arc Str))} {i : Usize} :
    PureReplyAgreement own
      ((Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Option_Arc_Str_OptionArcStr b i).eval
        (Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Option_Arc_Str_OptionArcStr b i).entry) := by
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.Option_Arc_Str_OptionArcStr.eq_body]
  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
  change PureReplyAgreement own
    ((Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr b i).eval
      (Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr b i).entry)
  rw [Leap.Host.Twin.Body.Kernel.storage.Base.get.Option_Arc_Str_OptionArcStr.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
  cases vo with
  | some _ => exact PrefixAgreement.lift
  | none =>
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
    exact packed_agree_of_panic_core .OptionArcStr (fun _ _ => rfl)
      (Leap.Host.Twin.Body.Kernel.storage.Base.get_packed.Option_Arc_Str_OptionArcStr.eq_body b i)

private theorem mapGet_agree_PairU32U32_L000_6 {own : Option InputId}
    {m : storage.Map U32 U32} {key : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_6 m key).eval
        (Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_6 m key).entry) := by
  prove_mapGet_agree_panic baseIndex_PairU32U32_agree
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_6
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_6
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body

private theorem includes_agree {own : Option InputId}
    {self : parse.views.ModuleViews} {current owner : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).eval
        (Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).entry) := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.includes.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.bind baseIndex_agree_of_panic_VecU64 fun _ _ _ _ => PrefixAgreement.lift

/-- A returning legal-reply Twin run of `parse.views.ModuleViews.includes` agrees with the source
closure lookup without a flat-base premise (`VecU64.decode` panics on `pagesGet`). -/
theorem parse.views.ModuleViews.includes_encode_src {own : Option InputId}
    {self : parse.views.ModuleViews} {current owner : U32}
    {q rest : Cursor pureSignature} {res : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.includes self current owner).entry q = ok (res, rest)) :
    parse.views.ModuleViews.includes self current owner = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.views.ModuleViews.includes.recovers self current owner)
    includes_agree hrun hq

private theorem declaration_identity_agree {own : Option InputId}
    {self : parse.Input} {nm : U32}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.declaration_identity self nm).eval
        (Twin.Body.Kernel.parse.views.Input.declaration_identity self nm).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.declaration_identity.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun o _ _ _ => ?_
  cases o with
  | none =>
    refine PrefixAgreement.bind PrefixAgreement.lift fun o1 _ _ _ => ?_
    refine PrefixAgreement.bind (by cases o1 with
      | none => exact PrefixAgreement.lift
      | some _ => exact PrefixAgreement.lift) fun s _ _ _ => ?_
    cases s with
    | inl _ =>
      refine PrefixAgreement.bind PrefixAgreement.lift fun m _ _ hm => ?_
      have hmEq : m = self.env.decls := by
        have hv := (body_lift_ok hm).1
        unfold env.Environment.impl.decls at hv
        exact (Result.ok_injective hv).symm
      refine PrefixAgreement.bind
        (storage.Map.contains_key_decls_L000_6_encode_src.agreement (hmEq ▸ hdecls))
        fun _ _ _ _ => PrefixAgreement.lift
    | inr _ => exact PrefixAgreement.lift
  | some _ =>
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind baseIndex_agree_of_panic_OptionArcStr fun _ _ _ _ => PrefixAgreement.lift

/-- A returning legal-reply Twin run of `parse.views.Input.declaration_identity` agrees with the
source under only the guarded declaration-map backing invariant (`OptionArcStr.decode` panics on
`pagesGet`). -/
theorem parse.views.Input.declaration_identity_encode_src {own : Option InputId}
    {self : parse.Input} {nm : U32} {q rest : Cursor pureSignature}
    {res : Option parse.DeclarationIdentity}
    (hdecls : ∀ fm, self.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.declaration_identity self nm).eval
      (Twin.Body.Kernel.parse.views.Input.declaration_identity self nm).entry q = ok (res, rest)) :
    parse.views.Input.declaration_identity self nm = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.views.Input.declaration_identity.recovers self nm)
    (declaration_identity_agree hdecls) hrun hq

private theorem committed_display_name_agree {own : Option InputId}
    {self : parse.Input} {nm : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.committed_display_name self nm).eval
        (Twin.Body.Kernel.parse.views.Input.committed_display_name self nm).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.committed_display_name.eq_body]
  exact PrefixAgreement.bind mapGet_agree_PairU32U32_L000_6 fun _ _ _ _ => PrefixAgreement.lift

/-- A returning legal-reply Twin run of `parse.views.Input.committed_display_name` agrees with the
source without a flat-base premise (`PairU32U32.decode` panics on `pagesGet`). -/
theorem parse.views.Input.committed_display_name_encode_src {own : Option InputId}
    {self : parse.Input} {nm : U32} {q rest : Cursor pureSignature} {res : U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.committed_display_name self nm).eval
      (Twin.Body.Kernel.parse.views.Input.committed_display_name self nm).entry q = ok (res, rest)) :
    parse.views.Input.committed_display_name self nm = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.views.Input.committed_display_name.recovers self nm)
    committed_display_name_agree hrun hq

/-! ### 4. Compositional `AgreePost` chain and source transfers up to `parse.artifact.encode` -/

private theorem literal_dependency_names_agree {own : Option InputId}
    {env1 : env.Environment}
    (hnm : ∀ fm, env1.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.nbe.literal_dependency_names env1).eval
        (Twin.Body.Kernel.nbe.literal_dependency_names env1).entry) := by
  rw [Twin.Body.Kernel.nbe.literal_dependency_names.eq_body]
  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
  rw [Twin.Body.Kernel.nbe.Known.new.eq_body, Twin.Body.Kernel.synthetic.known.eq_body]
  refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
  rw [Twin.Body.Kernel.nbe.Known.resolved.i4227437266.LeapRefinement.Host.Twin.Bodies.L003_6.eq_body]
  have hcl : ∀ s, PureReplyAgreement own
      ((Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env1 s).eval
        (Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env1 s).entry) := by
    intro s
    rw [Twin.Body.Kernel.synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun m _ _ hm => ?_
    have hmEq : m = env1.name_map := by
      have hv := (body_lift_ok hm).1
      unfold env.Environment.impl.name_map at hv
      exact (Result.ok_injective hv).symm
    exact PrefixAgreement.bind (hmEq ▸ mapGet_agree_PairArcStrU32 hnm) fun _ _ _ _ => PrefixAgreement.lift
  iterate 14
    refine PrefixAgreement.bind (hcl _) fun _ _ _ _ => ?_
  exact PrefixAgreement.lift

/-- A returning legal-reply Twin run of `nbe.literal_dependency_names` agrees with the source lookup
under the guarded flat-map invariant on `env1.name_map`. -/
theorem nbe.literal_dependency_names_src {own : Option InputId}
    {env1 : env.Environment} {q rest : Cursor pureSignature}
    {res : Array (Option U32) 3#usize × Array (Option U32) 10#usize}
    (hnm : ∀ fm, env1.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.nbe.literal_dependency_names env1).eval
      (Twin.Body.Kernel.nbe.literal_dependency_names env1).entry q = ok (res, rest)) :
    nbe.literal_dependency_names env1 = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.nbe.literal_dependency_names.recovers env1)
    (literal_dependency_names_agree hnm) hrun hq

private theorem artifact_imports_agree {own : Option InputId}
    {s : parse.Input} {mod dep : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.artifact_imports s mod dep).eval
        (Twin.Body.Kernel.parse.views.Input.artifact_imports s mod dep).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.artifact_imports.eq_body]
  refine PrefixAgreement.bind mapGet_PairU32U32_agree fun o _ _ _ => ?_
  cases o with
  | none => exact PrefixAgreement.lift
  | some m1 =>
    refine PrefixAgreement.bind mapGet_PairU32U32_agree fun o1 _ _ _ => ?_
    cases o1 with
    | none => exact PrefixAgreement.lift
    | some d1 =>
      refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
      exact includes_agree

/-- A returning legal-reply Twin run of `parse.views.Input.artifact_imports` agrees with the source
without flat-base premises (`PairU32U32` and `VecU64` both panic on `pagesGet`). -/
theorem parse.views.Input.artifact_imports_src {own : Option InputId}
    {s : parse.Input} {mod dep : U32} {q rest : Cursor pureSignature} {res : Bool}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.views.Input.artifact_imports s mod dep).eval
      (Twin.Body.Kernel.parse.views.Input.artifact_imports s mod dep).entry q = ok (res, rest)) :
    parse.views.Input.artifact_imports s mod dep = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.views.Input.artifact_imports.recovers s mod dep)
    artifact_imports_agree hrun hq

private theorem imported_declaration_agree {own : Option InputId}
    {s : parse.Input} {importing nm : U32}
    (hdecls : ∀ fm, s.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, s.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.imported_declaration s importing nm).eval
        (Twin.Body.Kernel.parse.artifact.imported_declaration s importing nm).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.imported_declaration.eq_body]
  refine PrefixAgreement.bind (declaration_identity_agree hdecls) fun o _ _ _ => ?_
  cases o with
  | none => exact PrefixAgreement.lift
  | some val =>
    dsimp only
    cases val.module with
    | Local => exact PrefixAgreement.lift
    | Native a =>
      dsimp only
      refine PrefixAgreement.bind
        (parse.views.Input.native_module_index_encode_src.agreement hnative)
        fun o1 _ _ _ => ?_
      cases o1 with
      | none => exact PrefixAgreement.lift
      | some v1 =>
        dsimp only
        refine PrefixAgreement.bind artifact_imports_agree fun b _ _ _ => ?_
        refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
        refine PrefixAgreement.bind mapGet_agree_PairU32ArcInstalled fun _ _ _ _ => PrefixAgreement.lift

/-- A returning legal-reply Twin run of `parse.artifact.imported_declaration` agrees with the source
resolution under the declaration and native-index backing invariants. -/
theorem parse.artifact.imported_declaration_src {own : Option InputId}
    {s : parse.Input} {importing nm : U32} {q rest : Cursor pureSignature}
    {res : Option (U32 × U32 × alloc.sync.Arc parse.artifact.Installed)}
    (hdecls : ∀ fm, s.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, s.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.imported_declaration s importing nm).eval
      (Twin.Body.Kernel.parse.artifact.imported_declaration s importing nm).entry q = ok (res, rest)) :
    parse.artifact.imported_declaration s importing nm = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.artifact.imported_declaration.recovers s importing nm)
    (imported_declaration_agree hdecls hnative) hrun hq

private theorem Encoder.name_loop0_agree {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root root1 : U32} {pending : alloc.vec.Vec U32}
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop0 e root root1 pending).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop0 e root root1 pending).entry)
      (fun res => res.1.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop0.eq_body]
  refine AgreePost.mutualUnit (fun p => p.1.input = e.input) ?_ rfl
  intro state calls oracle hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun b _ => ?_
  refine AgreePost.mbind (P := fun s =>
    match s with
    | .inl p => p.1 = e.input
    | .inr nxt => nxt.1.input = e.input) ?_ fun step hstep => ?_
  · refine AgreePost.mdite
      (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hst)
      fun _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind
      (AgreePost.membed (AgreePost.of_agree (env.Environment.name_key_encode_src.agreement (hst ▸ hnameKeys))))
      fun nk _ => ?_
    exact AgreePost.mlift fun _ hv => by cases nk <;> (cases Result.ok_injective hv; exact hst)
  · cases step with
    | inl p => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hstep
    | inr nxt => exact AgreePost.mcall (oracle _) hstep

/-- A returning legal-reply Twin run of `Encoder::name_loop0` agrees with the source loop under the
name-keys backing invariant. -/
theorem parse.artifact.arena.Encoder.name_loop0_src {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root root1 : U32} {pending : alloc.vec.Vec U32}
    {q rest : Cursor pureSignature} {res : parse.artifact.arena.Encoder × alloc.vec.Vec U32}
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop0 e root root1 pending).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop0 e root root1 pending).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.name_loop0 e root root1 pending = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop0.recovers e root root1 pending)
    (Encoder.name_loop0_agree hnameKeys).agree hrun hq

private theorem Encoder.name_loop1_agree {own : Option InputId}
    {pending : alloc.vec.Vec U32} {e : parse.artifact.arena.Encoder} {root : U32}
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop1 pending e root).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop1 pending e root).entry)
      (fun res => res.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop1.eq_body]
  refine AgreePost.mutualUnit (fun p => p.2.1.input = e.input) ?_ rfl
  intro state calls oracle hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun pop _ => ?_
  cases pop.1 with
  | none =>
    exact AgreePost.mlift fun _ hv => by
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv; exact hst
  | some nm =>
    refine AgreePost.mbind
      (AgreePost.membed (AgreePost.of_agree (env.Environment.name_key_encode_src.agreement (hst ▸ hnameKeys))))
      fun nk _ => ?_
    refine AgreePost.mbind
      (AgreePost.mlift (P := fun s =>
        match s with
        | .inl _ => True
        | .inr r => r.2.input = e.input) fun s hs => by
        cases nk with
        | Root =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs; trivial
        | Str _ _ =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨r1, _⟩, _, hs⟩ := bind_eq_ok hs
          cases r1 <;> (cases Result.ok_injective hs; first | exact hst | trivial)
        | Num _ _ =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨r1, _⟩, _, hs⟩ := bind_eq_ok hs
          cases r1 <;> (cases Result.ok_injective hs; first | exact hst | trivial))
      fun step hstep => ?_
    cases step with
    | inr r =>
      exact AgreePost.mlift fun _ hv => by
        cases Result.ok_injective hv; exact hstep
    | inl w =>
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r1 _ => ?_
      cases r1 with
      | Err _ =>
        exact AgreePost.mlift fun _ hv => by
          cases Result.ok_injective hv; exact hst
      | Ok _ =>
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        exact AgreePost.mcall (oracle _) hst

/-- A returning legal-reply Twin run of `Encoder::name_loop1` agrees with the source loop under the
name-keys backing invariant. -/
theorem parse.artifact.arena.Encoder.name_loop1_src {own : Option InputId}
    {pending : alloc.vec.Vec U32} {e : parse.artifact.arena.Encoder} {root : U32}
    {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop1 pending e root).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop1 pending e root).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.name_loop1 pending e root = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.name_loop1.recovers pending e root)
    (Encoder.name_loop1_agree hnameKeys).agree hrun hq

private theorem Encoder.name_agree {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root : U32}
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.name e root).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.name e root).entry)
      (fun res => res.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.name.eq_body]
  refine AgreePost.bind (Encoder.name_loop0_agree hnameKeys) fun p hp => ?_
  exact AgreePost.mono (Encoder.name_loop1_agree (hp ▸ hnameKeys)) fun _ h2 => h2.trans hp

/-- A returning legal-reply Twin run of `Encoder::name` agrees with the source encoder under the
name-keys backing invariant. -/
theorem parse.artifact.arena.Encoder.name_src {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root : U32} {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.name e root).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.name e root).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.name e root = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.artifact.arena.Encoder.name.recovers e root)
    (Encoder.name_agree hnameKeys).agree hrun hq

private theorem Encoder.level_loop_agree {own : Option InputId}
    {ret : alloc.vec.Vec (U32 × Bool)} {e : parse.artifact.arena.Encoder} {root : U32}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.level_loop ret e root).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.level_loop ret e root).entry)
      (fun res => res.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.level_loop.eq_body]
  refine AgreePost.mutualUnit (fun p => p.2.1.input = e.input) ?_ rfl
  intro state calls oracle hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun pop _ => ?_
  cases pop.1 with
  | none =>
    exact AgreePost.mlift fun _ hv => by
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv; exact hst
  | some val =>
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun seen _ => ?_
    refine AgreePost.mdite
      (fun _ => AgreePost.mcall (oracle _) hst)
      fun _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind
      (AgreePost.membed (AgreePost.of_agree (by
        rw [Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i432752367.LeapRefinement.Host.Twin.Bodies.L000_4.eq_body]
        exact verified_arena.Arena.get_univ_encode_src.agreement (hst ▸ hlevels))))
      fun node _ => ?_
    refine AgreePost.mdite (fun _ => ?_) fun _ => ?_
    · refine AgreePost.mbind (P := fun x =>
        match x with
        | .inl _ => True
        | .inr (.inl p1) => p1.1.input = e.input
        | .inr (.inr r1) => r1.2.input = e.input) ?_ fun step hstep => ?_
      · cases node with
        | Zero =>
          exact AgreePost.mlift fun _ hv => by
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            cases Result.ok_injective hv; exact hst
        | Param nm =>
          refine AgreePost.mbind (AgreePost.membed (Encoder.name_agree (hst ▸ hnameKeys))) fun a5 ha5 => ?_
          exact AgreePost.mlift fun _ hv => by
            rcases a5 with ⟨r5, e5⟩
            cases r5 with
            | Err _ => cases Result.ok_injective hv; exact ha5.trans hst
            | Ok _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              cases Result.ok_injective hv; exact ha5.trans hst
        | Succ _ =>
          exact AgreePost.mlift fun _ hv => by
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            cases Result.ok_injective hv; exact hst
        | Max _ _ =>
          exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; trivial
        | IMax _ _ =>
          exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; trivial
      · refine AgreePost.mbind (P := fun x =>
          match x with
          | .inl p1 => p1.1.input = e.input
          | .inr r1 => r1.2.input = e.input)
          (AgreePost.mlift fun _ hv => by
            cases step with
            | inl t =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              cases Result.ok_injective hv; exact hst
            | inr s2 =>
              cases s2 <;> (cases Result.ok_injective hv; exact hstep))
          fun s2 hs2 => ?_
        cases s2 with
        | inr r1 =>
          exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hs2
        | inl val1 =>
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun idx _ => ?_
          cases idx with
          | Err _ =>
            exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hs2
          | Ok _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            exact AgreePost.mcall (oracle _) hs2
    · refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      exact AgreePost.mcall (oracle _) hst

/-- A returning legal-reply Twin run of `Encoder::level_loop` agrees with the source loop under the
levels and name-keys backing invariants. -/
theorem parse.artifact.arena.Encoder.level_loop_src {own : Option InputId}
    {ret : alloc.vec.Vec (U32 × Bool)} {e : parse.artifact.arena.Encoder} {root : U32}
    {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.level_loop ret e root).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.level_loop ret e root).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.level_loop ret e root = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.level_loop.recovers ret e root)
    (Encoder.level_loop_agree hlevels hnameKeys).agree hrun hq

private theorem Encoder.level_agree {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root : U32}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.level e root).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.level e root).entry)
      (fun res => res.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.level.eq_body]
  exact AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => Encoder.level_loop_agree hlevels hnameKeys

/-- A returning legal-reply Twin run of `Encoder::level` agrees with the source encoder under the
levels and name-keys backing invariants. -/
theorem parse.artifact.arena.Encoder.level_src {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root : U32} {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.level e root).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.level e root).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.level e root = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.artifact.arena.Encoder.level.recovers e root)
    (Encoder.level_agree hlevels hnameKeys).agree hrun hq

private theorem Encoder.declaration_agree {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {nm : U32}
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.declaration e nm).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.declaration e nm).entry)
      (fun res => res.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.declaration.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun o _ => ?_
  cases o with
  | some _ =>
    exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; rfl
  | none =>
    cases e.addresses with
    | none =>
      refine AgreePost.bind
        (AgreePost.of_agree (imported_declaration_agree hdecls hnative)) fun _ _ => ?_
      exact AgreePost.lift fun _ hv => by
        obtain ⟨r0, _, hv⟩ := bind_eq_ok hv
        cases r0 with
        | Err _ =>
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          cases Result.ok_injective hv; rfl
        | Ok t =>
          obtain ⟨o2, _, hv⟩ := bind_eq_ok hv
          cases o2 with
          | none =>
            obtain ⟨r1, _, hv⟩ := bind_eq_ok hv
            cases r1 with
            | Err _ => cases Result.ok_injective hv; rfl
            | Ok _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              cases Result.ok_injective hv; rfl
          | some _ =>
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            cases Result.ok_injective hv; rfl
    | some _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun o1 _ => ?_
      refine AgreePost.bind (P := fun s =>
        match s with
        | .inl _ => True
        | .inr p => p.2.input = e.input) ?_ fun s hs => ?_
      · cases o1 with
        | some _ =>
          exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; trivial
        | none =>
          refine AgreePost.bind
            (AgreePost.of_agree (imported_declaration_agree hdecls hnative)) fun _ _ => ?_
          exact AgreePost.lift fun _ hv => by
            obtain ⟨r0, _, hv⟩ := bind_eq_ok hv
            cases r0 with
            | Err _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              cases Result.ok_injective hv; rfl
            | Ok _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨r1, _, hv⟩ := bind_eq_ok hv
              cases r1 with
              | Ok _ => cases Result.ok_injective hv; trivial
              | Err _ =>
                obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                cases Result.ok_injective hv; rfl
      · cases s with
        | inr p =>
          exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hs
        | inl _ =>
          exact AgreePost.lift fun _ hv => by
            obtain ⟨r0, _, hv⟩ := bind_eq_ok hv
            cases r0 with
            | Err _ => cases Result.ok_injective hv; rfl
            | Ok _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              cases Result.ok_injective hv; rfl

/-- A returning legal-reply Twin run of `Encoder::declaration` agrees with the source encoder under
the declaration and native-index backing invariants. -/
theorem parse.artifact.arena.Encoder.declaration_src {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {nm : U32} {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.declaration e nm).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.declaration e nm).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.declaration e nm = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.artifact.arena.Encoder.declaration.recovers e nm)
    (Encoder.declaration_agree hdecls hnative).agree hrun hq

private theorem Encoder.write_term_loop_agree {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {nm : U32}
    {levels : expr_ast.universe_args.UniverseArgs} {val : parse.artifact.wire.Row}
    {args : Slice U32} {i : Usize} {i1 i2 : parse.Input}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term_loop e nm levels val args i i1 i2).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term_loop e nm levels val args i i1 i2).entry)
      (fun res =>
        match res with
        | .inl p => p.2.input = e.input
        | .inr e' => e'.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term_loop.eq_body]
  refine AgreePost.mutualUnit (fun p => p.1.input = e.input) ?_ rfl
  intro state calls oracle hst
  refine AgreePost.mdite (fun _ => ?_)
    (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hst)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.mbind (AgreePost.membed (Encoder.level_agree (hst ▸ hlevels) (hst ▸ hnameKeys))) fun a ha => ?_
  cases a.1 with
  | Err _ =>
    exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact ha.trans hst
  | Ok _ =>
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    exact AgreePost.mcall (oracle _) (ha.trans hst)

/-- A returning legal-reply Twin run of `Encoder::write_term_loop` agrees with the source loop under
the levels and name-keys backing invariants. -/
theorem parse.artifact.arena.Encoder.write_term_loop_src {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {nm : U32}
    {levels : expr_ast.universe_args.UniverseArgs} {val : parse.artifact.wire.Row}
    {args : Slice U32} {i : Usize} {i1 i2 : parse.Input}
    {q rest : Cursor pureSignature}
    {res : Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder)
      parse.artifact.arena.Encoder}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term_loop e nm levels val args i i1 i2).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term_loop e nm levels val args i i1 i2).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.write_term_loop e nm levels val args i i1 i2 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term_loop.recovers e nm levels val args i i1 i2)
    (Encoder.write_term_loop_agree hlevels hnameKeys).agree hrun hq

private theorem Encoder.address_literal_support_loop_agree {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {string : Bool}
    {nat : Array (Option U32) 3#usize} {text : Array (Option U32) 10#usize}
    {names : Slice (Option U32)} {i : Usize}
    {t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2}
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support_loop
          self string nat text names i t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support_loop
          self string nat text names i t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2).entry)
      (fun res =>
        match res with
        | .inl r => r.2.input = self.input
        | .inr e' => e'.input = self.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support_loop.eq_body]
  refine AgreePost.mutualUnit (fun st => st.1.input = self.input) ?_ rfl
  intro st calls oracle hst
  refine AgreePost.mdite (fun _ => ?_)
    (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hst)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun ro _ => ?_
  refine AgreePost.mbind (P := fun s =>
    match s with
    | .inl r => r.2.input = self.input
    | .inr nxt => nxt.1.input = self.input) ?_ fun step hstep => ?_
  · cases ro with
    | Err _ =>
      exact AgreePost.mlift fun _ hv => by
        obtain ⟨_, _, hv⟩ := bind_eq_ok hv
        cases Result.ok_injective hv; exact hst
    | Ok nm =>
      refine AgreePost.mbind
        (AgreePost.membed (Encoder.declaration_agree (hst ▸ hdecls) (hst ▸ hnative)))
        fun d hd => ?_
      exact AgreePost.mlift fun _ hv => by
        rcases d with ⟨rd, ed⟩
        cases rd with
        | Err _ => cases Result.ok_injective hv; exact hd.trans hst
        | Ok _ =>
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          cases Result.ok_injective hv; exact hd.trans hst
  · cases step with
    | inl r => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hstep
    | inr nxt => exact AgreePost.mcall (oracle _) hstep

/-- A returning legal-reply Twin run of `Encoder::address_literal_support_loop` agrees with the
source loop under the declaration and native-index backing invariants. -/
theorem parse.artifact.arena.Encoder.address_literal_support_loop_src {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {string : Bool}
    {nat : Array (Option U32) 3#usize} {text : Array (Option U32) 10#usize}
    {names : Slice (Option U32)} {i : Usize}
    {t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2}
    {q rest : Cursor pureSignature}
    {res : Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder)
      parse.artifact.arena.Encoder}
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support_loop
        self string nat text names i t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support_loop
        self string nat text names i t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.address_literal_support_loop
      self string nat text names i t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support_loop.recovers
      self string nat text names i t e1 im im1 im2 i1 nz c v b b1 sm b2 v1 p p1 a i2 nm v2 hm nm1 v3 hm1 nm2 v4 o v5 b3 b4 o1 mv f b5 o2)
    (Encoder.address_literal_support_loop_agree hdecls hnative).agree hrun hq

private theorem Encoder.address_literal_support_agree {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {string : Bool}
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, self.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support self string).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support self string).entry)
      (fun res => res.2.input = self.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support.eq_body]
  refine AgreePost.dite
    (fun _ => AgreePost.lift fun _ hv => by cases Result.ok_injective hv; rfl)
    fun _ => ?_
  refine AgreePost.bind (AgreePost.of_agree (literal_dependency_names_agree hnm)) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (Encoder.address_literal_support_loop_agree hdecls hnative) fun res hres => ?_
  exact AgreePost.lift fun _ hv => by
    cases res with
    | inl _ => cases Result.ok_injective hv; exact hres
    | inr _ => cases Result.ok_injective hv; exact hres

/-- A returning legal-reply Twin run of `Encoder::address_literal_support` agrees with the source
encoder under the declaration, name-map, and native-index backing invariants. -/
theorem parse.artifact.arena.Encoder.address_literal_support_src {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {string : Bool} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, self.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support self string).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support self string).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.address_literal_support self string = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.address_literal_support.recovers self string)
    (Encoder.address_literal_support_agree hdecls hnm hnative).agree hrun hq

private theorem Encoder.write_term_agree {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {node : expr_ast.Node}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.input.t.u.levels.base)
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, self.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.input.env.name_keys.base)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term self node).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term self node).entry)
      (fun res => res.2.input = self.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term.eq_body]
  refine AgreePost.bind (P := fun s =>
    match s with
    | .inl _ => True
    | .inr r => r.2.input = self.input) ?_ fun step hstep => ?_
  · cases node with
    | Bound _ =>
      exact AgreePost.lift fun _ hv => by
        obtain ⟨_, _, hv⟩ := bind_eq_ok hv
        obtain ⟨_, _, hv⟩ := bind_eq_ok hv
        cases Result.ok_injective hv; rfl
    | Free _ =>
      exact AgreePost.lift fun _ hv => by
        obtain ⟨_, _, hv⟩ := bind_eq_ok hv
        cases Result.ok_injective hv; rfl
    | «Sort» lvl =>
      refine AgreePost.bind (Encoder.level_agree hlevels hnameKeys) fun a ha => ?_
      exact AgreePost.lift fun _ hv => by
        rcases a with ⟨ra, ea⟩
        cases ra with
        | Err _ => cases Result.ok_injective hv; exact ha
        | Ok _ =>
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          cases Result.ok_injective hv; exact ha
    | Const nm lvls =>
      refine AgreePost.bind (Encoder.declaration_agree hdecls hnative) fun a2 ha2 => ?_
      cases a2.1 with
      | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2
      | Ok _ =>
        refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun a7 _ => ?_
        cases a7.1 with
        | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2
        | Ok _ =>
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.bind (Encoder.write_term_loop_agree (ha2 ▸ hlevels) (ha2 ▸ hnameKeys)) fun res hres => ?_
          exact AgreePost.lift fun _ hv => by
            cases res with
            | inl _ => cases Result.ok_injective hv; exact hres.trans ha2
            | inr _ => cases Result.ok_injective hv; exact hres.trans ha2
    | App _ _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; trivial
    | Lam _ _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; trivial
    | Pi _ _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; trivial
    | Let _ _ _ =>
      exact AgreePost.lift fun _ hv => by
        iterate 7 obtain ⟨_, _, hv⟩ := bind_eq_ok hv
        cases Result.ok_injective hv; rfl
    | Proj nm _ _ =>
      refine AgreePost.bind (Encoder.declaration_agree hdecls hnative) fun a ha => ?_
      exact AgreePost.lift fun _ hv => by
        rcases a with ⟨ra, ea⟩
        cases ra with
        | Err _ => cases Result.ok_injective hv; exact ha
        | Ok _ =>
          iterate 5 obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          cases Result.ok_injective hv; exact ha
    | Nat _ =>
      refine AgreePost.bind (Encoder.address_literal_support_agree hdecls hnm hnative) fun a1 ha1 => ?_
      exact AgreePost.lift fun _ hv => by
        rcases a1 with ⟨ra1, ea1⟩
        cases ra1 with
        | Err _ => cases Result.ok_injective hv; exact ha1
        | Ok _ =>
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨⟨r1, _⟩, _, hv⟩ := bind_eq_ok hv
          cases r1 <;> (cases Result.ok_injective hv; exact ha1)
    | Str _ =>
      refine AgreePost.bind (Encoder.address_literal_support_agree hdecls hnm hnative) fun a1 ha1 => ?_
      exact AgreePost.lift fun _ hv => by
        rcases a1 with ⟨ra1, ea1⟩
        cases ra1 with
        | Err _ => cases Result.ok_injective hv; exact ha1
        | Ok _ =>
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨⟨r1, _⟩, _, hv⟩ := bind_eq_ok hv
          cases r1 <;> (cases Result.ok_injective hv; exact ha1)
  · cases step with
    | inr p => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hstep
    | inl t =>
      exact AgreePost.lift fun _ hv => by
        rcases t with ⟨nd, a, b⟩
        cases nd <;>
          (iterate 5 obtain ⟨_, _, hv⟩ := bind_eq_ok hv;
           cases Result.ok_injective hv; rfl)

/-- A returning legal-reply Twin run of `Encoder::write_term` agrees with the source encoder under
the level, declaration, name-map, name-keys, and native-index backing invariants. -/
theorem parse.artifact.arena.Encoder.write_term_src {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {node : expr_ast.Node} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.input.t.u.levels.base)
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, self.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.input.env.name_keys.base)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term self node).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term self node).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.write_term self node = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.write_term.recovers self node)
    (Encoder.write_term_agree hlevels hdecls hnm hnameKeys hnative).agree hrun hq

private theorem Encoder.record_term_agree {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {expr : U32} {key : expr_ast.Node}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.input.t.u.levels.base)
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, self.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.input.env.name_keys.base)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.record_term self expr key).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.record_term self expr key).entry)
      (fun res => res.2.input = self.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.record_term.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun o _ => ?_
  cases o with
  | some _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; rfl
  | none =>
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun idx _ => ?_
    cases idx with
    | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; rfl
    | Ok _ =>
      refine AgreePost.bind
        (Encoder.write_term_agree hlevels hdecls hnm hnameKeys hnative) fun a1 ha1 => ?_
      exact AgreePost.lift fun _ hv => by
        rcases a1 with ⟨ra1, ea1⟩
        cases ra1 with
        | Err _ => cases Result.ok_injective hv; exact ha1
        | Ok _ =>
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          cases Result.ok_injective hv; exact ha1

/-- A returning legal-reply Twin run of `Encoder::record_term` agrees with the source encoder under
the level, declaration, name-map, name-keys, and native-index backing invariants. -/
theorem parse.artifact.arena.Encoder.record_term_src {own : Option InputId}
    {self : parse.artifact.arena.Encoder} {expr : U32} {key : expr_ast.Node}
    {q rest : Cursor pureSignature}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.input.t.u.levels.base)
    (hdecls : ∀ fm, self.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, self.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.input.env.name_keys.base)
    (hnative : ∀ fm, self.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.record_term self expr key).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.record_term self expr key).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.record_term self expr key = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.record_term.recovers self expr key)
    (Encoder.record_term_agree hlevels hdecls hnm hnameKeys hnative).agree hrun hq

private theorem Encoder.term_loop_agree {own : Option InputId}
    {ret : alloc.vec.Vec (U32 × Bool)} {e : parse.artifact.arena.Encoder} {root : U32}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord e.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord e.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord e.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord e.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord e.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord e.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, e.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.term_loop ret e root).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.term_loop ret e root).entry)
      (fun res => res.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.term_loop.eq_body]
  refine AgreePost.mutualUnit (fun p => p.2.1.input = e.input) ?_ rfl
  intro state calls oracle hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun pop _ => ?_
  cases pop.1 with
  | none =>
    exact AgreePost.mlift fun _ hv => by
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv; exact hst
  | some val =>
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun seen _ => ?_
    refine AgreePost.mbind (P := fun s =>
      match s with
      | .inl p1 => p1.1 = e.input
      | .inr (.inl p2) => p2.1.input = e.input
      | .inr (.inr r1) => r1.2.input = e.input) ?_ fun step hstep => ?_
    · refine AgreePost.mdite
        (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hst)
        fun _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ hv => hv) fun st hstDeref => ?_
      have hstEq : st = state.2.1.input.t.scope := by
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hstDeref
        exact (Result.ok_injective hstDeref).symm
      refine AgreePost.mbind
        (AgreePost.membed (AgreePost.of_agree (hstEq ▸
          scope_backend.Storage.view_node_flat_src.agreement (hst ▸ hpacked) (hst ▸ hextra))))
        fun nv _ => ?_
      refine AgreePost.mdite (fun _ => ?_) fun _ => ?_
      · refine AgreePost.mbind
          (AgreePost.membed (AgreePost.of_agree
            (parse.artifact.arena.Encoder.term_key_src.agreement
              (show FlatBaseOK _ state.2.1.input.t.scope.packed.base from hst ▸ hpacked)
              (show FlatBaseOK _ state.2.1.input.t.scope.extra.base from hst ▸ hextra)
              (show FlatBaseOK _ state.2.1.input.t.scope.level_args.base from hst ▸ hlevelArgs)
              (show FlatBaseOK _ state.2.1.input.t.scope.wide_masks.base from hst ▸ hwideMasks)
              (show FlatBaseOK _ state.2.1.input.t.scope.nats.base from hst ▸ hnats)
              (show FlatBaseOK _ state.2.1.input.t.scope.strs.base from hst ▸ hstrs))))
          fun key _ => ?_
        refine AgreePost.mbind
          (AgreePost.membed (Encoder.record_term_agree (hst ▸ hlevels) (hst ▸ hdecls) (hst ▸ hnm)
            (hst ▸ hnameKeys) (hst ▸ hnative)))
          fun a5 ha5 => ?_
        exact AgreePost.mlift fun _ hv => by
          rcases a5 with ⟨ra5, ea5⟩
          cases ra5 with
          | Err _ => cases Result.ok_injective hv; exact ha5.trans hst
          | Ok _ =>
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            cases Result.ok_injective hv; exact ha5.trans hst
      · exact AgreePost.mlift fun _ hv => by
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨s2, hs2, hv⟩ := bind_eq_ok hv
          obtain ⟨s3, hs3, hv⟩ := bind_eq_ok hv
          have hs2OK : match s2 with
              | .inl _ => True
              | .inr (.inl _) => True
              | .inr (.inr r1) => r1.2.input = e.input := by
            cases nv with
            | Free _ =>
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2; exact hst
            | Let _ _ _ =>
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2; trivial
            | Proj _ _ _ =>
              obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
              cases Result.ok_injective hs2; trivial
            | _ => cases Result.ok_injective hs2; trivial
          have hs3OK : match s3 with
              | .inl _ => True
              | .inr r1 => r1.2.input = e.input := by
            cases s2 with
            | inl _ =>
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
              cases Result.ok_injective hs3; trivial
            | inr s4 =>
              cases s4 <;> (cases Result.ok_injective hs3; exact hs2OK)
          cases s3 with
          | inl _ => cases Result.ok_injective hv; exact hst
          | inr _ => cases Result.ok_injective hv; exact hs3OK
    · cases step with
      | inl p1 => exact AgreePost.mcall (oracle _) hstep
      | inr s2 =>
        cases s2 with
        | inl p2 => exact AgreePost.mcall (oracle _) hstep
        | inr r1 => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hstep

/-- A returning legal-reply Twin run of `Encoder::term_loop` agrees with the source loop under the
term-store, level, environment, and view backing invariants read by term encoding. -/
theorem parse.artifact.arena.Encoder.term_loop_src {own : Option InputId}
    {ret : alloc.vec.Vec (U32 × Bool)} {e : parse.artifact.arena.Encoder} {root : U32}
    {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord e.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord e.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord e.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord e.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord e.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord e.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, e.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.term_loop ret e root).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.term_loop ret e root).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.term_loop ret e root = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.arena.Encoder.term_loop.recovers ret e root)
    (Encoder.term_loop_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnm hnameKeys hnative).agree hrun hq

private theorem Encoder.term_agree {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root : U32}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord e.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord e.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord e.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord e.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord e.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord e.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, e.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.arena.Encoder.term e root).eval
        (Twin.Body.Kernel.parse.artifact.arena.Encoder.term e root).entry)
      (fun res => res.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.arena.Encoder.term.eq_body]
  exact AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ =>
    Encoder.term_loop_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnm hnameKeys hnative

/-- A returning legal-reply Twin run of `Encoder::term` agrees with the source encoder under the
term-store, level, environment, and view backing invariants read by term encoding. -/
theorem parse.artifact.arena.Encoder.term_src {own : Option InputId}
    {e : parse.artifact.arena.Encoder} {root : U32} {q rest : Cursor pureSignature}
    {res : core.result.Result parse.artifact.wire.Row (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord e.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord e.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord e.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord e.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord e.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord e.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord e.input.t.u.levels.base)
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, e.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.arena.Encoder.term e root).eval
      (Twin.Body.Kernel.parse.artifact.arena.Encoder.term e root).entry q = ok (res, rest)) :
    parse.artifact.arena.Encoder.term e root = ok res :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.artifact.arena.Encoder.term.recovers e root)
    (Encoder.term_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnm hnameKeys hnative).agree hrun hq

private theorem decls.write_names_loop_agree {own : Option InputId}
    {list : Slice U32} {writer : parse.artifact.wire.Writer} {e : parse.artifact.arena.Encoder}
    {declarations : Bool} {i : Usize} {i1 : parse.Input}
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.decls.write_names_loop list writer e declarations i i1).eval
        (Twin.Body.Kernel.parse.artifact.decls.write_names_loop list writer e declarations i i1).entry)
      (fun res =>
        match res with
        | .inl t => t.2.2.input = e.input
        | .inr p => p.2.input = e.input) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.write_names_loop.eq_body]
  refine AgreePost.mutualUnit (fun st => st.2.2.1.input = e.input) ?_ rfl
  intro st calls oracle hst
  refine AgreePost.mdite (fun _ => ?_)
    (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hst)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun nm _ => ?_
  refine AgreePost.mbind (P := fun s =>
    match s with
    | .inl p1 => p1.1.input = e.input
    | .inr r1 => r1.2.input = e.input) ?_ fun step hstep => ?_
  · refine AgreePost.mdite (fun _ => ?_) (fun _ => ?_)
    · refine AgreePost.mbind
        (AgreePost.membed (Encoder.declaration_agree (hst ▸ hdecls) (hst ▸ hnative)))
        fun a ha => ?_
      exact AgreePost.mlift fun _ hv => by rcases a with ⟨ra, ea⟩; cases ra <;> (cases Result.ok_injective hv; exact ha.trans hst)
    · refine AgreePost.mbind (AgreePost.membed (Encoder.name_agree (hst ▸ hnameKeys))) fun a ha => ?_
      exact AgreePost.mlift fun _ hv => by rcases a with ⟨ra, ea⟩; cases ra <;> (cases Result.ok_injective hv; exact ha.trans hst)
  · refine AgreePost.mbind (P := fun s =>
      match s with
      | .inl r1 => r1.2.input = e.input
      | .inr nxt => nxt.2.1.input = e.input)
      (AgreePost.mlift fun _ hv => by
        cases step with
        | inr _ => cases Result.ok_injective hv; exact hstep
        | inl _ =>
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
          cases Result.ok_injective hv; exact hstep)
      fun s2 hs2 => ?_
    cases s2 with
    | inl _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hs2
    | inr _ => exact AgreePost.mcall (oracle _) hs2

/-- A returning legal-reply Twin run of `decls.write_names_loop` agrees with the source loop under
the declaration, name-keys, and native-index backing invariants. -/
theorem parse.artifact.decls.write_names_loop_src {own : Option InputId}
    {list : Slice U32} {writer : parse.artifact.wire.Writer} {e : parse.artifact.arena.Encoder}
    {declarations : Bool} {i : Usize} {i1 : parse.Input} {q rest : Cursor pureSignature}
    {res : Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.wire.Writer ×
        parse.artifact.arena.Encoder)
      (parse.artifact.wire.Writer × parse.artifact.arena.Encoder)}
    (hdecls : ∀ fm, e.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord e.input.env.name_keys.base)
    (hnative : ∀ fm, e.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.write_names_loop list writer e declarations i i1).eval
      (Twin.Body.Kernel.parse.artifact.decls.write_names_loop list writer e declarations i i1).entry q = ok (res, rest)) :
    parse.artifact.decls.write_names_loop list writer e declarations i i1 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.write_names_loop.recovers list writer e declarations i i1)
    (decls.write_names_loop_agree hdecls hnameKeys hnative).agree hrun hq

private theorem decls.write_names_agree {own : Option InputId}
    {writer : parse.artifact.wire.Writer} {list : Slice U32}
    {encoder : parse.artifact.arena.Encoder} {declarations : Bool}
    (hdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.decls.write_names writer list encoder declarations).eval
        (Twin.Body.Kernel.parse.artifact.decls.write_names writer list encoder declarations).entry)
      (fun res => res.2.2.input = encoder.input) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.write_names.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun a _ => ?_
  cases a.1 with
  | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; rfl
  | Ok _ =>
    refine AgreePost.bind (decls.write_names_loop_agree hdecls hnameKeys hnative) fun res hres => ?_
    exact AgreePost.lift fun _ hv => by
      cases res <;> (cases Result.ok_injective hv; exact hres)

/-- A returning legal-reply Twin run of `decls.write_names` agrees with the source encoder under the
declaration, name-keys, and native-index backing invariants. -/
theorem parse.artifact.decls.write_names_src {own : Option InputId}
    {writer : parse.artifact.wire.Writer} {list : Slice U32}
    {encoder : parse.artifact.arena.Encoder} {declarations : Bool} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.wire.Writer ×
      parse.artifact.arena.Encoder}
    (hdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.write_names writer list encoder declarations).eval
      (Twin.Body.Kernel.parse.artifact.decls.write_names writer list encoder declarations).entry q = ok (res, rest)) :
    parse.artifact.decls.write_names writer list encoder declarations = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.write_names.recovers writer list encoder declarations)
    (decls.write_names_agree hdecls hnameKeys hnative).agree hrun hq

private theorem decls.write_decl_loop_agree {own : Option InputId}
    {encoder : parse.artifact.arena.Encoder} {writer : parse.artifact.wire.Writer}
    {i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.decls.write_decl_loop
          encoder writer i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4).eval
        (Twin.Body.Kernel.parse.artifact.decls.write_decl_loop
          encoder writer i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4).entry)
      (fun res =>
        match res with
        | .inl t => t.2.1.input = encoder.input
        | .inr p => p.1.input = encoder.input) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.write_decl_loop.eq_body]
  refine AgreePost.mutualUnit (fun st => st.1.input = encoder.input) ?_ rfl
  intro st calls oracle hst
  refine AgreePost.mdite (fun _ => ?_)
    (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hst)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.mbind
    (AgreePost.membed (Encoder.declaration_agree (hst ▸ hdecls) (hst ▸ hnative)))
    fun a1 ha1 => ?_
  have ha1' : a1.2.input = encoder.input := ha1.trans hst
  refine AgreePost.mbind (P := fun s =>
    match s with
    | .inl t => t.2.1.input = encoder.input
    | .inr nxt => nxt.1.input = encoder.input) ?_ fun step hstep => ?_
  · cases a1.1 with
    | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact ha1'
    | Ok _ =>
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a4 _ => ?_
      cases a4.1 with
      | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact ha1'
      | Ok _ =>
        refine AgreePost.mbind
          (AgreePost.membed (Encoder.term_agree (ha1' ▸ hpacked) (ha1' ▸ hextra) (ha1' ▸ hlevelArgs)
            (ha1' ▸ hwideMasks) (ha1' ▸ hnats) (ha1' ▸ hstrs) (ha1' ▸ hlevels)
            (ha1' ▸ hdecls) (ha1' ▸ hnm) (ha1' ▸ hnameKeys) (ha1' ▸ hnative)))
          fun a5 ha5 => ?_
        exact AgreePost.mlift fun _ hv => by
          rcases a5 with ⟨ra5, ea5⟩
          cases ra5 with
          | Err _ => cases Result.ok_injective hv; exact ha5.trans ha1'
          | Ok _ =>
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            cases Result.ok_injective hv; exact ha5.trans ha1'
  · cases step with
    | inl _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hstep
    | inr _ => exact AgreePost.mcall (oracle _) hstep

/-- A returning legal-reply Twin run of `decls.write_decl_loop` agrees with the source loop under
the term-store, level, environment, and view backing invariants read by declaration encoding. -/
theorem parse.artifact.decls.write_decl_loop_src {own : Option InputId}
    {encoder : parse.artifact.arena.Encoder} {writer : parse.artifact.wire.Writer}
    {i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4}
    {q rest : Cursor pureSignature}
    {res : Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder ×
        parse.artifact.wire.Writer)
      (parse.artifact.arena.Encoder × parse.artifact.wire.Writer)}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.write_decl_loop
        encoder writer i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4).eval
      (Twin.Body.Kernel.parse.artifact.decls.write_decl_loop
        encoder writer i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4).entry q = ok (res, rest)) :
    parse.artifact.decls.write_decl_loop
      encoder writer i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.write_decl_loop.recovers
      encoder writer i v i1 params indices motives minors rules k induct b b1 o i2 i3 i4)
    (decls.write_decl_loop_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnm hnameKeys hnative).agree hrun hq

private theorem decls.write_decl_agree {own : Option InputId}
    {encoder : parse.artifact.arena.Encoder} {writer : parse.artifact.wire.Writer}
    {decl : env.Decl}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.decls.write_decl encoder writer decl).eval
        (Twin.Body.Kernel.parse.artifact.decls.write_decl encoder writer decl).entry)
      (fun res => res.2.1.input = encoder.input) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.write_decl.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (decls.write_names_agree hdecls hnameKeys hnative) fun a ha => ?_
  cases a.1 with
  | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha
  | Ok _ =>
    refine AgreePost.bind
      (Encoder.term_agree (ha ▸ hpacked) (ha ▸ hextra) (ha ▸ hlevelArgs) (ha ▸ hwideMasks)
        (ha ▸ hnats) (ha ▸ hstrs) (ha ▸ hlevels) (ha ▸ hdecls) (ha ▸ hnm)
        (ha ▸ hnameKeys) (ha ▸ hnative))
      fun a2 ha2 => ?_
    have ha2' : a2.2.input = encoder.input := ha2.trans ha
    cases a2.1 with
    | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2'
    | Ok _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (P := fun s =>
        match s with
        | .inl p => p.1.input = encoder.input
        | .inr t => t.2.1.input = encoder.input) ?_ fun step hstep => ?_
      · cases decl.kind with
        | Axiom =>
          exact AgreePost.lift fun _ hv => by
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact ha2'
        | Definition _ hints =>
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.bind
            (Encoder.term_agree (ha2' ▸ hpacked) (ha2' ▸ hextra) (ha2' ▸ hlevelArgs) (ha2' ▸ hwideMasks)
              (ha2' ▸ hnats) (ha2' ▸ hstrs) (ha2' ▸ hlevels) (ha2' ▸ hdecls) (ha2' ▸ hnm)
              (ha2' ▸ hnameKeys) (ha2' ▸ hnative))
            fun a3 ha3 => ?_
          exact AgreePost.lift fun _ hv => by
            rcases a3 with ⟨ra3, ea3⟩
            cases ra3 with
            | Err _ => cases Result.ok_injective hv; exact ha3.trans ha2'
            | Ok _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              cases hints with
              | Opaque => obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact ha3.trans ha2'
              | Abbrev => obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact ha3.trans ha2'
              | Regular _ =>
                obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                cases Result.ok_injective hv; exact ha3.trans ha2'
        | Opaque =>
          exact AgreePost.lift fun _ hv => by
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact ha2'
        | Inductive _ _ _ _ _ _ _ _ _ =>
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r2 _ => ?_
          cases r2.1 with
          | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2'
          | Ok _ =>
            refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r3 _ => ?_
            cases r3.1 with
            | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2'
            | Ok _ =>
              refine AgreePost.bind
                (decls.write_names_agree (ha2' ▸ hdecls) (ha2' ▸ hnameKeys) (ha2' ▸ hnative))
                fun r4 hr4 => ?_
              have hr4' : r4.2.2.input = encoder.input := hr4.trans ha2'
              cases r4.1 with
              | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hr4'
              | Ok _ =>
                refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r5 _ => ?_
                cases r5.1 with
                | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hr4'
                | Ok _ =>
                  refine AgreePost.bind
                    (decls.write_names_agree (hr4' ▸ hdecls) (hr4' ▸ hnameKeys) (hr4' ▸ hnative))
                    fun r6 hr6 => ?_
                  have hr6' : r6.2.2.input = encoder.input := hr6.trans hr4'
                  cases r6.1 with
                  | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hr6'
                  | Ok _ =>
                    refine AgreePost.bind (Encoder.level_agree (hr6' ▸ hlevels) (hr6' ▸ hnameKeys)) fun r7 hr7 => ?_
                    have hr7' : r7.2.input = encoder.input := hr7.trans hr6'
                    cases r7.1 with
                    | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hr7'
                    | Ok _ =>
                      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
                      refine AgreePost.bind (Encoder.level_agree (hr7' ▸ hlevels) (hr7' ▸ hnameKeys)) fun r8 hr8 => ?_
                      exact AgreePost.lift fun _ hv => by
                        rcases r8 with ⟨rr8, er8⟩
                        cases rr8 with
                        | Err _ => cases Result.ok_injective hv; exact hr8.trans hr7'
                        | Ok _ =>
                          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                          cases Result.ok_injective hv; exact hr8.trans hr7'
        | Constructor _ _ _ =>
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.bind
            (Encoder.declaration_agree (ha2' ▸ hdecls) (ha2' ▸ hnative))
            fun r2 hr2 => ?_
          exact AgreePost.lift fun _ hv => by
            rcases r2 with ⟨rr2, er2⟩
            cases rr2 with
            | Err _ => cases Result.ok_injective hv; exact hr2.trans ha2'
            | Ok _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              obtain ⟨⟨r3, _⟩, _, hv⟩ := bind_eq_ok hv
              cases r3 with
              | Err _ => cases Result.ok_injective hv; exact hr2.trans ha2'
              | Ok _ =>
                obtain ⟨⟨r4, _⟩, _, hv⟩ := bind_eq_ok hv
                cases r4 <;> (cases Result.ok_injective hv; exact hr2.trans ha2')
        | Recursor _ _ _ _ _ _ _ =>
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r2 _ => ?_
          cases r2.1 with
          | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2'
          | Ok _ =>
            refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r3 _ => ?_
            cases r3.1 with
            | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2'
            | Ok _ =>
              refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r4 _ => ?_
              cases r4.1 with
              | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2'
              | Ok _ =>
                refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r5 _ => ?_
                cases r5.1 with
                | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact ha2'
                | Ok _ =>
                  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
                  refine AgreePost.bind
                    (Encoder.declaration_agree (ha2' ▸ hdecls) (ha2' ▸ hnative))
                    fun r6 hr6 => ?_
                  have hr6' : r6.2.input = encoder.input := hr6.trans ha2'
                  cases r6.1 with
                  | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hr6'
                  | Ok _ =>
                    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
                    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r7 _ => ?_
                    cases r7.1 with
                    | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hr6'
                    | Ok _ =>
                      refine AgreePost.bind
                        (decls.write_decl_loop_agree (hr6' ▸ hpacked) (hr6' ▸ hextra) (hr6' ▸ hlevelArgs)
                          (hr6' ▸ hwideMasks) (hr6' ▸ hnats) (hr6' ▸ hstrs) (hr6' ▸ hlevels)
                          (hr6' ▸ hdecls) (hr6' ▸ hnm) (hr6' ▸ hnameKeys) (hr6' ▸ hnative))
                        fun res hres => ?_
                      exact AgreePost.lift fun _ hv => by
                        cases res <;> (cases Result.ok_injective hv; exact hres.trans hr6')
        | Quot _ =>
          exact AgreePost.lift fun _ hv => by
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            obtain ⟨⟨r2, _⟩, _, hv⟩ := bind_eq_ok hv
            cases r2 <;> (cases Result.ok_injective hv; exact ha2')
      · cases step with
        | inr _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hstep
        | inl val =>
          refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun o _ => ?_
          cases o with
          | none =>
            exact AgreePost.lift fun _ hv => by
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact hstep
          | some idv =>
            cases idv with
            | Body _ isThm =>
              refine AgreePost.dite
                (fun _ => AgreePost.lift fun _ hv => by
                  obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact hstep)
                fun _ => ?_
              refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.bind
                (Encoder.term_agree (hstep ▸ hpacked) (hstep ▸ hextra) (hstep ▸ hlevelArgs)
                  (hstep ▸ hwideMasks) (hstep ▸ hnats) (hstep ▸ hstrs) (hstep ▸ hlevels)
                  (hstep ▸ hdecls) (hstep ▸ hnm) (hstep ▸ hnameKeys) (hstep ▸ hnative))
                fun a3 ha3 => ?_
              exact AgreePost.lift fun _ hv => by
                rcases a3 with ⟨ra3, ea3⟩
                cases ra3 with
                | Err _ => cases Result.ok_injective hv; exact ha3.trans hstep
                | Ok _ =>
                  obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                  cases Result.ok_injective hv; exact ha3.trans hstep
            | Theorem _ =>
              exact AgreePost.lift fun _ hv => by
                iterate 4 obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                cases Result.ok_injective hv; exact hstep
            | Inductive _ _ _ _ _ _ _ _ =>
              refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r1 _ => ?_
              cases r1.1 with
              | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hstep
              | Ok _ =>
                refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r2 _ => ?_
                cases r2.1 with
                | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hstep
                | Ok _ =>
                  refine AgreePost.bind
                    (decls.write_names_agree (hstep ▸ hdecls) (hstep ▸ hnameKeys) (hstep ▸ hnative))
                    fun r3 hr3 => ?_
                  have hr3' : r3.2.2.input = encoder.input := hr3.trans hstep
                  cases r3.1 with
                  | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; exact hr3'
                  | Ok _ =>
                    refine AgreePost.bind
                      (decls.write_names_agree (hr3' ▸ hdecls) (hr3' ▸ hnameKeys) (hr3' ▸ hnative))
                      fun r4 hr4 => ?_
                    exact AgreePost.lift fun _ hv => by
                      rcases r4 with ⟨rr4, w4, e4⟩
                      cases rr4 with
                      | Err _ => cases Result.ok_injective hv; exact hr4.trans hr3'
                      | Ok _ =>
                        obtain ⟨⟨r6, _⟩, _, hv⟩ := bind_eq_ok hv
                        cases r6 with
                        | Err _ => cases Result.ok_injective hv; exact hr4.trans hr3'
                        | Ok _ =>
                          iterate 3 obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                          cases Result.ok_injective hv; exact hr4.trans hr3'
            | Constructor _ _ _ _ =>
              refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.bind
                (Encoder.declaration_agree (hstep ▸ hdecls) (hstep ▸ hnative))
                fun r2 hr2 => ?_
              exact AgreePost.lift fun _ hv => by
                rcases r2 with ⟨rr2, er2⟩
                cases rr2 with
                | Err _ => cases Result.ok_injective hv; exact hr2.trans hstep
                | Ok _ =>
                  obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                  obtain ⟨⟨r3, _⟩, _, hv⟩ := bind_eq_ok hv
                  cases r3 with
                  | Err _ => cases Result.ok_injective hv; exact hr2.trans hstep
                  | Ok _ =>
                    obtain ⟨⟨r4, _⟩, _, hv⟩ := bind_eq_ok hv
                    cases r4 with
                    | Err _ => cases Result.ok_injective hv; exact hr2.trans hstep
                    | Ok _ =>
                      obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                      cases Result.ok_injective hv; exact hr2.trans hstep

/-- A returning legal-reply Twin run of `decls.write_decl` agrees with the source encoder under the
term-store, level, environment, and view backing invariants read by declaration encoding. -/
theorem parse.artifact.decls.write_decl_src {own : Option InputId}
    {encoder : parse.artifact.arena.Encoder} {writer : parse.artifact.wire.Writer}
    {decl : env.Decl} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder ×
      parse.artifact.wire.Writer}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.write_decl encoder writer decl).eval
      (Twin.Body.Kernel.parse.artifact.decls.write_decl encoder writer decl).entry q = ok (res, rest)) :
    parse.artifact.decls.write_decl encoder writer decl = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.write_decl.recovers encoder writer decl)
    (decls.write_decl_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnm hnameKeys hnative).agree hrun hq

private theorem decls.write_block_loop_agree {own : Option InputId}
    {names : Slice U32} {inp : parse.Input} {encoder : parse.artifact.arena.Encoder}
    {directory payload : parse.artifact.wire.Writer} {d : env.Decl}
    {group : parse.artifact.decls.Group}
    {earlier : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {i1 : Usize} {i2 : U32} {i3 : parse.Input}
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.decls.write_block_loop
          names inp encoder directory payload d group earlier i1 i2 i3).eval
        (Twin.Body.Kernel.parse.artifact.decls.write_block_loop
          names inp encoder directory payload d group earlier i1 i2 i3).entry)
      (fun res =>
        match res with
        | .inl t => t.2.1.input = encoder.input
        | .inr t => t.1.input = encoder.input) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.write_block_loop.eq_body]
  refine AgreePost.mutualUnit (fun st => st.2.1 = inp ∧ st.2.2.1.input = encoder.input) ?_ ⟨rfl, rfl⟩
  intro st calls oracle ⟨hstEq, heqSt⟩
  refine AgreePost.mdite (fun _ => ?_)
    (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact heqSt)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun nm _ => ?_
  refine AgreePost.mbind
    (AgreePost.membed (AgreePost.of_agree (env.Environment.get_encode_src.agreement (hstEq ▸ hdecls) (hstEq ▸ hnames))))
    fun rdecl _ => ?_
  refine AgreePost.mbind (P := fun s =>
    match s with
    | .inl t => t.2.1.input = encoder.input
    | .inr nxt => nxt.1 = inp ∧ nxt.2.1.input = encoder.input) ?_ fun step hstep => ?_
  · cases rdecl with
    | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact heqSt
    | Ok decl =>
      refine AgreePost.mbind
        (AgreePost.membed (AgreePost.of_agree committed_display_name_agree))
        fun disp _ => ?_
      refine AgreePost.mbind
        (AgreePost.membed (AgreePost.of_agree
          (parse.artifact.decls.check_relocation_src.agreement (hstEq ▸ hnames))))
        fun rrel _ => ?_
      refine AgreePost.mbind (P := fun s =>
        match s with
        | .inl t => t.2.1.input = encoder.input
        | .inr nxt => nxt.1 = inp ∧ nxt.2.1.input = encoder.input) ?_ fun s1 hs1 => ?_
      · cases rrel with
        | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact heqSt
        | Ok _ =>
          refine AgreePost.mbind (AgreePost.membed (Encoder.name_agree (heqSt ▸ hEnameKeys))) fun a6 ha6 => ?_
          have ha6' : a6.2.input = encoder.input := ha6.trans heqSt
          cases a6.1 with
          | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact ha6'
          | Ok _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a9 _ => ?_
            refine AgreePost.mbind (P := fun s =>
              match s with
              | .inl _ => True
              | .inr t => t.2.1.input = encoder.input) ?_ fun a10 ha10 => ?_
            · refine AgreePost.mdite (fun _ => ?_)
                (fun _ => AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; trivial)
              refine AgreePost.mbind
                (AgreePost.membed (AgreePost.of_agree (env.Environment.name_key_encode_src.agreement (hstEq ▸ hnameKeys))))
                fun nk _ => ?_
              exact AgreePost.mlift fun _ hv => by
                cases nk with
                | Str _ _ =>
                  obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                  obtain ⟨r3, _, hv⟩ := bind_eq_ok hv
                  cases r3 with
                  | Ok _ => cases Result.ok_injective hv; trivial
                  | Err _ => obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact ha6'
                | Root => obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact ha6'
                | Num _ _ => obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; exact ha6'
            · refine AgreePost.mbind (P := fun s =>
                match s with
                | .inl t => t.2.1.input = encoder.input
                | .inr nxt => nxt.1 = inp ∧ nxt.2.1.input = encoder.input) ?_ fun s3 hs3 => ?_
              · cases a10 with
                | inr _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact ha10
                | inl par =>
                  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                  refine AgreePost.mbind (P := fun s =>
                    match s with
                    | .inl _ => True
                    | .inr t => t.2.1.input = encoder.input)
                    (AgreePost.mlift fun _ hv => by
                      cases par with
                      | none => cases Result.ok_injective hv; trivial
                      | some _ =>
                        obtain ⟨r3, _, hv⟩ := bind_eq_ok hv
                        cases r3 with
                        | Err _ => cases Result.ok_injective hv; exact ha6'
                        | Ok _ => obtain ⟨_, _, hv⟩ := bind_eq_ok hv; cases Result.ok_injective hv; trivial)
                    fun a12 ha12 => ?_
                  cases a12 with
                  | inr _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact ha12
                  | inl _ =>
                    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a13 _ => ?_
                    cases a13.1 with
                    | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact ha6'
                    | Ok _ =>
                      refine AgreePost.mbind
                        (AgreePost.membed (decls.write_decl_agree
                          (ha6' ▸ hEpacked) (ha6' ▸ hEextra) (ha6' ▸ hElevelArgs) (ha6' ▸ hEwideMasks)
                          (ha6' ▸ hEnats) (ha6' ▸ hEstrs) (ha6' ▸ hElevels) (ha6' ▸ hEdecls)
                          (ha6' ▸ hEnm) (ha6' ▸ hEnameKeys) (ha6' ▸ hEnative)))
                        fun a15 ha15 => ?_
                      exact AgreePost.mlift fun _ hv => by
                        rcases a15 with ⟨ra15, ea15, pa15⟩
                        cases ra15 with
                        | Err _ => cases Result.ok_injective hv; exact ha15.trans ha6'
                        | Ok _ =>
                          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                          obtain ⟨_, _, hv⟩ := bind_eq_ok hv
                          cases Result.ok_injective hv
                          exact ⟨hstEq, ha15.trans ha6'⟩
              · exact AgreePost.mlift fun _ hv => by cases s3 <;> (cases Result.ok_injective hv; exact hs3)
      · exact AgreePost.mlift fun _ hv => by cases s1 <;> (cases Result.ok_injective hv; exact hs1)
  · cases step with
    | inl _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; exact hstep
    | inr _ => exact AgreePost.mcall (oracle _) hstep

/-- A returning legal-reply Twin run of `decls.write_block_loop` agrees with the source loop under
separate backing invariants on the explicit input `inp` and on `encoder.input`. -/
theorem parse.artifact.decls.write_block_loop_src {own : Option InputId}
    {names : Slice U32} {inp : parse.Input} {encoder : parse.artifact.arena.Encoder}
    {directory payload : parse.artifact.wire.Writer} {d : env.Decl}
    {group : parse.artifact.decls.Group}
    {earlier : std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global}
    {i1 : Usize} {i2 : U32} {i3 : parse.Input} {q rest : Cursor pureSignature}
    {res : Sum (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder ×
        parse.artifact.wire.Writer × parse.artifact.wire.Writer)
      (parse.artifact.arena.Encoder × parse.artifact.wire.Writer × parse.artifact.wire.Writer)}
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.write_block_loop
        names inp encoder directory payload d group earlier i1 i2 i3).eval
      (Twin.Body.Kernel.parse.artifact.decls.write_block_loop
        names inp encoder directory payload d group earlier i1 i2 i3).entry q = ok (res, rest)) :
    parse.artifact.decls.write_block_loop
      names inp encoder directory payload d group earlier i1 i2 i3 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.write_block_loop.recovers
      names inp encoder directory payload d group earlier i1 i2 i3)
    (decls.write_block_loop_agree hdecls hnames hnameKeys
      hEpacked hEextra hElevelArgs hEwideMasks hEnats hEstrs hElevels
      hEdecls hEnm hEnameKeys hEnative).agree hrun hq

private theorem decls.write_block_agree {own : Option InputId}
    {inp : parse.Input} {names : Slice U32} {address : Array Std.U8 32#usize}
    {encoder : parse.artifact.arena.Encoder} {directory payload : parse.artifact.wire.Writer}
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.decls.write_block inp names address encoder directory payload).eval
        (Twin.Body.Kernel.parse.artifact.decls.write_block inp names address encoder directory payload).entry)
      (fun res => res.2.1.input = encoder.input) := by
  rw [Twin.Body.Kernel.parse.artifact.decls.write_block.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.of_agree (env.Environment.get_encode_src.agreement hdecls hnames)) fun r0 _ => ?_
  cases r0 with
  | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; rfl
  | Ok _ =>
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun a8 _ => ?_
    cases a8.1 with
    | Err _ => exact AgreePost.lift fun _ hv => by cases Result.ok_injective hv; rfl
    | Ok _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind
        (decls.write_block_loop_agree hdecls hnames hnameKeys
          hEpacked hEextra hElevelArgs hEwideMasks hEnats hEstrs hElevels
          hEdecls hEnm hEnameKeys hEnative)
        fun res hres => ?_
      exact AgreePost.lift fun _ hv => by
        cases res <;> (cases Result.ok_injective hv; exact hres)

/-- A returning legal-reply Twin run of `decls.write_block` agrees with the source encoder under
separate backing invariants on the explicit input `inp` and on `encoder.input`. -/
theorem parse.artifact.decls.write_block_src {own : Option InputId}
    {inp : parse.Input} {names : Slice U32} {address : Array Std.U8 32#usize}
    {encoder : parse.artifact.arena.Encoder} {directory payload : parse.artifact.wire.Writer}
    {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.artifact.arena.Encoder ×
      parse.artifact.wire.Writer × parse.artifact.wire.Writer}
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.decls.write_block inp names address encoder directory payload).eval
      (Twin.Body.Kernel.parse.artifact.decls.write_block inp names address encoder directory payload).entry q = ok (res, rest)) :
    parse.artifact.decls.write_block inp names address encoder directory payload = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.decls.write_block.recovers inp names address encoder directory payload)
    (decls.write_block_agree hdecls hnames hnameKeys
      hEpacked hEextra hElevelArgs hEwideMasks hEnats hEstrs hElevels
      hEdecls hEnm hEnameKeys hEnative).agree hrun hq

private theorem block_address_loop0_loop0_agree {own : Option InputId}
    {block : Slice U32} {inp : parse.Input} {i : U32} {a : Array Std.U8 32#usize} {all : Bool}
    {hasher : parse.artifact.io.Blake3} {row : Usize}
    {encoder : parse.artifact.arena.Encoder} {declarations : parse.artifact.wire.Writer}
    {i1 : parse.Input}
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.block_address_loop0_loop0.i3642003788.LeapRefinement.Host.Twin.Bodies.L047_0
          block inp i a all hasher row encoder declarations i1).eval
        (Twin.Body.Kernel.parse.artifact.block_address_loop0_loop0.i3642003788.LeapRefinement.Host.Twin.Bodies.L047_0
          block inp i a all hasher row encoder declarations i1).entry) := by
  apply AgreePost.agree (P := fun _ => True)
  rw [Twin.Body.Kernel.parse.artifact.block_address_loop0_loop0.i3642003788.LeapRefinement.Host.Twin.Bodies.L047_0.eq_body]
  refine AgreePost.mutualUnit (fun st => st.2.1 = inp ∧ st.2.2.2.2.2.2.2.1.input = encoder.input) ?_ ⟨rfl, rfl⟩
  intro st calls oracle ⟨hstEq, heqSt⟩
  refine AgreePost.mdite (fun _ => ?_) (fun _ => AgreePost.mlift fun _ _ => trivial)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun nm _ => ?_
  refine AgreePost.mbind
    (AgreePost.membed (AgreePost.of_agree committed_display_name_agree))
    fun disp _ => ?_
  refine AgreePost.mbind (AgreePost.membed (Encoder.name_agree (heqSt ▸ hEnameKeys))) fun a2 ha2 => ?_
  have ha2' : a2.2.input = encoder.input := ha2.trans heqSt
  refine AgreePost.mbind (P := fun s =>
    match s with
    | .inl _ => True
    | .inr nxt => nxt.1 = inp ∧ nxt.2.2.2.2.2.2.1.input = encoder.input) ?_ fun step hstep => ?_
  · cases a2.1 with
    | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; trivial
    | Ok _ =>
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind
        (AgreePost.membed (AgreePost.of_agree (env.Environment.get_encode_src.agreement (hstEq ▸ hdecls) (hstEq ▸ hnames))))
        fun rdecl _ => ?_
      refine AgreePost.mbind (P := fun s =>
        match s with
        | .inl _ => True
        | .inr nxt => nxt.1 = inp ∧ nxt.2.2.2.2.2.2.1.input = encoder.input) ?_ fun s1 hs1 => ?_
      · cases rdecl with
        | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; trivial
        | Ok decl =>
          refine AgreePost.mbind
            (AgreePost.membed (decls.write_decl_agree
              (ha2' ▸ hEpacked) (ha2' ▸ hEextra) (ha2' ▸ hElevelArgs) (ha2' ▸ hEwideMasks)
              (ha2' ▸ hEnats) (ha2' ▸ hEstrs) (ha2' ▸ hElevels) (ha2' ▸ hEdecls)
              (ha2' ▸ hEnm) (ha2' ▸ hEnameKeys) (ha2' ▸ hEnative)))
            fun a5 ha5 => ?_
          exact AgreePost.mlift fun _ hv => by
            rcases a5 with ⟨ra5, ea5, da5⟩
            cases ra5 with
            | Err _ => cases Result.ok_injective hv; trivial
            | Ok _ =>
              obtain ⟨_, _, hv⟩ := bind_eq_ok hv
              cases Result.ok_injective hv
              exact ⟨hstEq, ha5.trans ha2'⟩
      · exact AgreePost.mlift fun _ hv => by cases s1 <;> (cases Result.ok_injective hv; exact hs1)
  · cases step with
    | inl _ => exact AgreePost.mlift fun _ _ => trivial
    | inr _ => exact AgreePost.mcall (oracle _) hstep

/-- A returning legal-reply Twin run of `block_address_loop0_loop0` agrees with the source loop under
separate backing invariants on the explicit input `inp` and on `encoder.input`. -/
theorem parse.artifact.block_address_loop0_loop0.i3642003788_src {own : Option InputId}
    {block : Slice U32} {inp : parse.Input} {i : U32} {a : Array Std.U8 32#usize} {all : Bool}
    {hasher : parse.artifact.io.Blake3} {row : Usize}
    {encoder : parse.artifact.arena.Encoder} {declarations : parse.artifact.wire.Writer}
    {i1 : parse.Input} {q rest : Cursor pureSignature}
    {res : Sum (core.result.Result (Array Std.U8 32#usize) (error_ast.Error error.Diagnostic))
      (Array Std.U8 32#usize)}
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.block_address_loop0_loop0.i3642003788.LeapRefinement.Host.Twin.Bodies.L047_0
        block inp i a all hasher row encoder declarations i1).eval
      (Twin.Body.Kernel.parse.artifact.block_address_loop0_loop0.i3642003788.LeapRefinement.Host.Twin.Bodies.L047_0
        block inp i a all hasher row encoder declarations i1).entry q = ok (res, rest)) :
    parse.artifact.block_address_loop0_loop0 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
      block inp i a all hasher row encoder declarations i1 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.block_address_loop0_loop0.i3642003788.LeapRefinement.Host.Twin.Bodies.L047_0.recovers
      block inp i a all hasher row encoder declarations i1)
    (block_address_loop0_loop0_agree hdecls hnames
      hEpacked hEextra hElevelArgs hEwideMasks hEnats hEstrs hElevels
      hEdecls hEnm hEnameKeys hEnative) hrun hq

private theorem block_address_loop0_agree {own : Option InputId}
    {block : Slice U32}
    {known : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {inp : parse.Input} {i : U32} {a : Array Std.U8 32#usize} {all : Bool} {hasher : parse.artifact.io.Blake3}
    {members : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global}
    {row : Usize}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.block_address_loop0.i4131862669.LeapRefinement.Host.Twin.Bodies.L047_0
          block known inp i a all hasher members row).eval
        (Twin.Body.Kernel.parse.artifact.block_address_loop0.i4131862669.LeapRefinement.Host.Twin.Bodies.L047_0
          block known inp i a all hasher members row).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.block_address_loop0.i4131862669.LeapRefinement.Host.Twin.Bodies.L047_0.eq_body]
  refine PrefixAgreement.mutual (fun _ st => st.2.2.1 = inp) ?_ rfl
  intro idx st; cases idx; intro calls oracle
  refine MemberAgreement.introCore fun hst => ?_
  refine PrefixAgreement.mdite (fun _ => ?_) fun _ => ?_
  · refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun r1 _ _ _ _ => ?_
    cases r1 with
    | Err _ => exact PrefixAgreement.mlift
    | Ok _ =>
      refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
      refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
      exact PrefixAgreement.mcall (oracle () _) hst
  · refine PrefixAgreement.mbind PrefixAgreement.mlift fun enc _ _ hEnc _ => ?_
    have hEncInput : enc.input = inp := by
      have hv := (MBody.evalWith_lift_ok hEnc).1
      unfold parse.artifact.arena.Encoder.for_address at hv
      obtain ⟨e0, he0, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv
      unfold parse.artifact.arena.Encoder.new at he0
      iterate 9 obtain ⟨_, _, he0⟩ := bind_eq_ok he0
      cases Result.ok_injective he0; exact hst
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun a2 _ _ _ _ => ?_
    cases a2.1 with
    | Err _ => exact PrefixAgreement.mlift
    | Ok _ =>
      refine PrefixAgreement.mbind
        (PrefixAgreement.membed (block_address_loop0_loop0_agree
          (hst ▸ hdecls) (hst ▸ hnames)
          (hEncInput ▸ hpacked) (hEncInput ▸ hextra) (hEncInput ▸ hlevelArgs)
          (hEncInput ▸ hwideMasks) (hEncInput ▸ hnats) (hEncInput ▸ hstrs)
          (hEncInput ▸ hlevels) (hEncInput ▸ hdecls) (hEncInput ▸ hnm)
          (hEncInput ▸ hnameKeys) (hEncInput ▸ hnative)))
        fun _ _ _ _ _ => PrefixAgreement.mlift

/-- A returning legal-reply Twin run of `block_address_loop0` agrees with the source loop under the
backing invariants read by artifact block addressing. -/
theorem parse.artifact.block_address_loop0.i4131862669_src {own : Option InputId}
    {block : Slice U32}
    {known : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {inp : parse.Input} {i : U32} {a : Array Std.U8 32#usize} {all : Bool} {hasher : parse.artifact.io.Blake3}
    {members : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global}
    {row : Usize} {q rest : Cursor pureSignature}
    {res : core.result.Result (Array Std.U8 32#usize) (error_ast.Error error.Diagnostic)}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.block_address_loop0.i4131862669.LeapRefinement.Host.Twin.Bodies.L047_0
        block known inp i a all hasher members row).eval
      (Twin.Body.Kernel.parse.artifact.block_address_loop0.i4131862669.LeapRefinement.Host.Twin.Bodies.L047_0
        block known inp i a all hasher members row).entry q = ok (res, rest)) :
    parse.artifact.block_address_loop0 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
      block known inp i a all hasher members row = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.block_address_loop0.i4131862669.LeapRefinement.Host.Twin.Bodies.L047_0.recovers
      block known inp i a all hasher members row)
    (block_address_loop0_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnames hnm hnameKeys hnative) hrun hq

private theorem block_address_agree {own : Option InputId}
    {inp : parse.Input} {module : parse.artifact.Module} {block : Slice U32}
    {known : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {hasher : parse.artifact.io.Blake3}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.block_address.i3308205512.LeapRefinement.Host.Twin.Bodies.L047_0
          inp module block known hasher).eval
        (Twin.Body.Kernel.parse.artifact.block_address.i3308205512.LeapRefinement.Host.Twin.Bodies.L047_0
          inp module block known hasher).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.block_address.i3308205512.LeapRefinement.Host.Twin.Bodies.L047_0.eq_body]
  exact PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ =>
    block_address_loop0_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnames hnm hnameKeys hnative

/-- A returning legal-reply Twin run of `block_address` agrees with the source address computation
under the backing invariants read by artifact block addressing. -/
theorem parse.artifact.block_address.i3308205512_src {own : Option InputId}
    {inp : parse.Input} {module : parse.artifact.Module} {block : Slice U32}
    {known : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {hasher : parse.artifact.io.Blake3} {q rest : Cursor pureSignature}
    {res : core.result.Result (Array Std.U8 32#usize) (error_ast.Error error.Diagnostic)}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.block_address.i3308205512.LeapRefinement.Host.Twin.Bodies.L047_0
        inp module block known hasher).eval
      (Twin.Body.Kernel.parse.artifact.block_address.i3308205512.LeapRefinement.Host.Twin.Bodies.L047_0
        inp module block known hasher).entry q = ok (res, rest)) :
    parse.artifact.block_address parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
      inp module block known hasher = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.block_address.i3308205512.LeapRefinement.Host.Twin.Bodies.L047_0.recovers
      inp module block known hasher)
    (block_address_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnames hnm hnameKeys hnative) hrun hq

private theorem encode_loop0_loop0_agree {own : Option InputId}
    {module : parse.artifact.Module} {blocks : Slice (alloc.vec.Vec U32)} {inp : parse.Input}
    {i : U32} {a : Array Std.U8 32#usize} {all : Bool} {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports} {hasher : parse.artifact.io.Blake3}
    {known_addresses : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {names : alloc.vec.Vec U32} {i1 : Usize}
    {encoder : parse.artifact.arena.Encoder} {directory payload : parse.artifact.wire.Writer}
    {addresses : alloc.vec.Vec (Array Std.U8 32#usize × U32)} {i2 : parse.Input}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.encode_loop0_loop0.i2869485258.LeapRefinement.Host.Twin.Bodies.L047_0
          module blocks inp i a all provenance imports hasher known_addresses names i1 encoder directory payload addresses i2).eval
        (Twin.Body.Kernel.parse.artifact.encode_loop0_loop0.i2869485258.LeapRefinement.Host.Twin.Bodies.L047_0
          module blocks inp i a all provenance imports hasher known_addresses names i1 encoder directory payload addresses i2).entry) := by
  apply AgreePost.agree (P := fun _ => True)
  rw [Twin.Body.Kernel.parse.artifact.encode_loop0_loop0.i2869485258.LeapRefinement.Host.Twin.Bodies.L047_0.eq_body]
  refine AgreePost.mutualUnit (fun st => st.2.2.1 = inp ∧ st.2.2.2.2.2.2.2.2.2.2.2.2.1.input = encoder.input) ?_ ⟨rfl, rfl⟩
  intro st calls oracle ⟨hstEq, heqSt⟩
  refine AgreePost.mdite (fun _ => ?_) (fun _ => AgreePost.mlift fun _ _ => trivial)
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun blk _ => ?_
  refine AgreePost.mbind
    (AgreePost.membed (AgreePost.of_agree (block_address_agree
      (hstEq ▸ hpacked) (hstEq ▸ hextra) (hstEq ▸ hlevelArgs) (hstEq ▸ hwideMasks)
      (hstEq ▸ hnats) (hstEq ▸ hstrs) (hstEq ▸ hlevels) (hstEq ▸ hdecls)
      (hstEq ▸ hnames) (hstEq ▸ hnm) (hstEq ▸ hnameKeys) (hstEq ▸ hnative))))
    fun raddr _ => ?_
  refine AgreePost.mbind (P := fun s =>
    match s with
    | .inl _ => True
    | .inr nxt => nxt.1 = inp ∧ nxt.2.2.2.2.2.2.2.2.2.2.1.input = encoder.input) ?_ fun step hstep => ?_
  · cases raddr with
    | Err _ => exact AgreePost.mlift fun _ hv => by cases Result.ok_injective hv; trivial
    | Ok addr =>
      refine AgreePost.mbind
        (AgreePost.membed (decls.write_block_agree
          (hstEq ▸ hdecls) (hstEq ▸ hnames) (hstEq ▸ hnameKeys)
          (heqSt ▸ hEpacked) (heqSt ▸ hEextra) (heqSt ▸ hElevelArgs) (heqSt ▸ hEwideMasks)
          (heqSt ▸ hEnats) (heqSt ▸ hEstrs) (heqSt ▸ hElevels) (heqSt ▸ hEdecls)
          (heqSt ▸ hEnm) (heqSt ▸ hEnameKeys) (heqSt ▸ hEnative)))
        fun a3 ha3 => ?_
      exact AgreePost.mlift fun _ hv => by
        rcases a3 with ⟨ra3, ea3, da3, pa3⟩
        cases ra3 with
        | Err _ => cases Result.ok_injective hv; trivial
        | Ok _ =>
          obtain ⟨⟨r2, _, _⟩, _, hv⟩ := bind_eq_ok hv
          cases r2 with
          | Err _ => cases Result.ok_injective hv; trivial
          | Ok _ =>
            obtain ⟨_, _, hv⟩ := bind_eq_ok hv
            cases Result.ok_injective hv
            exact ⟨hstEq, ha3.trans heqSt⟩
  · cases step with
    | inl _ => exact AgreePost.mlift fun _ _ => trivial
    | inr _ => exact AgreePost.mcall (oracle _) hstep

/-- A returning legal-reply Twin run of `encode_loop0_loop0` agrees with the source loop under
separate backing invariants on the explicit input `inp` and on `encoder.input`. -/
theorem parse.artifact.encode_loop0_loop0.i2869485258_src {own : Option InputId}
    {module : parse.artifact.Module} {blocks : Slice (alloc.vec.Vec U32)} {inp : parse.Input}
    {i : U32} {a : Array Std.U8 32#usize} {all : Bool} {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports} {hasher : parse.artifact.io.Blake3}
    {known_addresses : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {names : alloc.vec.Vec U32} {i1 : Usize}
    {encoder : parse.artifact.arena.Encoder} {directory payload : parse.artifact.wire.Writer}
    {addresses : alloc.vec.Vec (Array Std.U8 32#usize × U32)} {i2 : parse.Input}
    {q rest : Cursor pureSignature}
    {res : Sum (core.result.Result (parse.artifact.Section × parse.artifact.arena.Rows ×
        alloc.vec.Vec (Array Std.U8 32#usize × U32)) (error_ast.Error error.Diagnostic))
      (parse.artifact.Section × parse.artifact.arena.Rows × alloc.vec.Vec (Array Std.U8 32#usize × U32))}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.packed.base)
    (hEextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.extra.base)
    (hElevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.level_args.base)
    (hEwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.wide_masks.base)
    (hEnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.nats.base)
    (hEstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord encoder.input.t.scope.strs.base)
    (hElevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord encoder.input.t.u.levels.base)
    (hEdecls : ∀ fm, encoder.input.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnm : ∀ fm, encoder.input.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hEnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord encoder.input.env.name_keys.base)
    (hEnative : ∀ fm, encoder.input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.encode_loop0_loop0.i2869485258.LeapRefinement.Host.Twin.Bodies.L047_0
        module blocks inp i a all provenance imports hasher known_addresses names i1 encoder directory payload addresses i2).eval
      (Twin.Body.Kernel.parse.artifact.encode_loop0_loop0.i2869485258.LeapRefinement.Host.Twin.Bodies.L047_0
        module blocks inp i a all provenance imports hasher known_addresses names i1 encoder directory payload addresses i2).entry q = ok (res, rest)) :
    parse.artifact.encode_loop0_loop0 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
      module blocks inp i a all provenance imports hasher known_addresses names i1 encoder directory payload addresses i2 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.encode_loop0_loop0.i2869485258.LeapRefinement.Host.Twin.Bodies.L047_0.recovers
      module blocks inp i a all provenance imports hasher known_addresses names i1 encoder directory payload addresses i2)
    (encode_loop0_loop0_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnames hnm hnameKeys hnative
      hEpacked hEextra hElevelArgs hEwideMasks hEnats hEstrs hElevels
      hEdecls hEnm hEnameKeys hEnative) hrun hq

private theorem encode_loop0_agree {own : Option InputId}
    {module : parse.artifact.Module} {blocks : Slice (alloc.vec.Vec U32)} {inp : parse.Input}
    {i : U32} {a : Array Std.U8 32#usize} {all : Bool} {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports} {hasher : parse.artifact.io.Blake3}
    {references : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global}
    {known_addresses : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {names : alloc.vec.Vec U32} {i1 : Usize}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.encode_loop0.i2540487936.LeapRefinement.Host.Twin.Bodies.L047_0
          module blocks inp i a all provenance imports hasher references known_addresses names i1).eval
        (Twin.Body.Kernel.parse.artifact.encode_loop0.i2540487936.LeapRefinement.Host.Twin.Bodies.L047_0
          module blocks inp i a all provenance imports hasher references known_addresses names i1).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.encode_loop0.i2540487936.LeapRefinement.Host.Twin.Bodies.L047_0.eq_body]
  refine PrefixAgreement.mutual (fun _ st => st.2.2.1 = inp) ?_ rfl
  intro idx st; cases idx; intro calls oracle
  refine MemberAgreement.introCore fun hst => ?_
  refine PrefixAgreement.mdite (fun _ => ?_) fun _ => ?_
  · refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun a _ _ _ _ => ?_
    cases a.1 with
    | Err _ => exact PrefixAgreement.mlift
    | Ok _ =>
      refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
      exact PrefixAgreement.mcall (oracle () _) hst
  · refine PrefixAgreement.mbind PrefixAgreement.mlift fun enc _ _ hEnc _ => ?_
    have hEncInput : enc.input = inp := by
      have hv := (MBody.evalWith_lift_ok hEnc).1
      unfold parse.artifact.arena.Encoder.new at hv
      iterate 9 obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      cases Result.ok_injective hv; exact hst
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun _ _ _ _ _ => ?_
    refine PrefixAgreement.mbind PrefixAgreement.mlift fun a3 _ _ _ _ => ?_
    cases a3.1 with
    | Err _ => exact PrefixAgreement.mlift
    | Ok _ =>
      refine PrefixAgreement.mbind
        (PrefixAgreement.membed (encode_loop0_loop0_agree
          (hst ▸ hpacked) (hst ▸ hextra) (hst ▸ hlevelArgs) (hst ▸ hwideMasks)
          (hst ▸ hnats) (hst ▸ hstrs) (hst ▸ hlevels) (hst ▸ hdecls)
          (hst ▸ hnames) (hst ▸ hnm) (hst ▸ hnameKeys) (hst ▸ hnative)
          (hEncInput ▸ hpacked) (hEncInput ▸ hextra) (hEncInput ▸ hlevelArgs)
          (hEncInput ▸ hwideMasks) (hEncInput ▸ hnats) (hEncInput ▸ hstrs)
          (hEncInput ▸ hlevels) (hEncInput ▸ hdecls) (hEncInput ▸ hnm)
          (hEncInput ▸ hnameKeys) (hEncInput ▸ hnative)))
        fun _ _ _ _ _ => PrefixAgreement.mlift

/-- A returning legal-reply Twin run of `encode_loop0` agrees with the source loop under the
backing invariants read by artifact encoding. -/
theorem parse.artifact.encode_loop0.i2540487936_src {own : Option InputId}
    {module : parse.artifact.Module} {blocks : Slice (alloc.vec.Vec U32)} {inp : parse.Input}
    {i : U32} {a : Array Std.U8 32#usize} {all : Bool} {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports} {hasher : parse.artifact.io.Blake3}
    {references : std.collections.hash.map.HashMap U32 parse.artifact.wire.Row rustc_hash.FxBuildHasher alloc.alloc.Global}
    {known_addresses : std.collections.hash.map.HashMap U32 (Array Std.U8 32#usize × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {names : alloc.vec.Vec U32} {i1 : Usize} {q rest : Cursor pureSignature}
    {res : core.result.Result
      (parse.artifact.Section × parse.artifact.arena.Rows ×
        alloc.vec.Vec (Array Std.U8 32#usize × U32))
      (error_ast.Error error.Diagnostic)}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.encode_loop0.i2540487936.LeapRefinement.Host.Twin.Bodies.L047_0
        module blocks inp i a all provenance imports hasher references known_addresses names i1).eval
      (Twin.Body.Kernel.parse.artifact.encode_loop0.i2540487936.LeapRefinement.Host.Twin.Bodies.L047_0
        module blocks inp i a all provenance imports hasher references known_addresses names i1).entry q = ok (res, rest)) :
    parse.artifact.encode_loop0 parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
      module blocks inp i a all provenance imports hasher references known_addresses names i1 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.encode_loop0.i2540487936.LeapRefinement.Host.Twin.Bodies.L047_0.recovers
      module blocks inp i a all provenance imports hasher references known_addresses names i1)
    (encode_loop0_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnames hnm hnameKeys hnative) hrun hq

/-- A returning legal-reply Twin run of `parse.artifact.encode` on a pre-publish input state
agrees with the source `parse.artifact.encode` under its direct backing invariants. -/
theorem parse.artifact.encode_src
    {own : Option InputId} {q rest : Cursor pureSignature}
    {inp : parse.Input} {module : parse.artifact.Module}
    {provenance : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)} {hasher : parse.artifact.io.Blake3}
    {res : core.result.Result
      (parse.artifact.Section × parse.artifact.arena.Rows ×
        alloc.vec.Vec (Array Std.U8 32#usize × U32))
      (error_ast.Error error.Diagnostic)}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord inp.t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord inp.t.scope.extra.base)
    (hlevelArgs : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord inp.t.scope.level_args.base)
    (hwideMasks : FlatBaseOK U64.Insts.Leap_kernelStoragePageRecord inp.t.scope.wide_masks.base)
    (hnats : FlatBaseOK alloc.sync.ArcBigUint.Insts.Leap_kernelStoragePageRecord inp.t.scope.nats.base)
    (hstrs : FlatBaseOK alloc.sync.ArcString.Insts.Leap_kernelStoragePageRecord inp.t.scope.strs.base)
    (hlevels : FlatBaseOK level_ast.Univ.Insts.Leap_kernelStoragePageRecord inp.t.u.levels.base)
    (hdecls : ∀ fm, inp.env.decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord inp.env.names.base)
    (hnm : ∀ fm, inp.env.name_map.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hnameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base)
    (hnative : ∀ fm, inp.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun :
      (Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0
        inp module provenance imports blocks hasher).eval
      (Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0
        inp module provenance imports blocks hasher).entry q = ok (res, rest)) :
    parse.artifact.encode parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
      inp module provenance imports blocks hasher = ok res := by
  have hAgree : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0
        inp module provenance imports blocks hasher).eval
       (Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0
        inp module provenance imports blocks hasher).entry) := by
    rw [Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    exact encode_loop0_agree hpacked hextra hlevelArgs hwideMasks hnats hstrs hlevels
      hdecls hnames hnm hnameKeys hnative
  exact PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0.recovers
      inp module provenance imports blocks hasher)
    hAgree hrun hq

/-- A returning pure run of `InstalledRows::from_owned_loop` on a cursor of legal replies gives the source
equation without a flat-base premise (`PairU32U32.decode` panics on `pagesGet`). -/
theorem parse.artifact.InstalledRows.from_owned_loop_src {input : parse.Input}
    {r : parse.artifact.arena.Rows} {display_names : alloc.vec.Vec U32} {i : Usize}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : alloc.vec.Vec U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned_loop input r display_names i).eval
      (Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned_loop input r display_names i).entry q = ok (out, rest)) :
    parse.artifact.InstalledRows.from_owned_loop input r display_names i = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : parse.Input × parse.artifact.arena.Rows × alloc.vec.Vec U32 × Usize)
      (q' : Cursor pureSignature) (w : alloc.vec.Vec U32) (_ : Cursor pureSignature) =>
      AllReplies (LegalReply pureClosures own) q' →
      parse.artifact.InstalledRows.from_owned_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)
    _ ?_ () (input, r, display_names, i) q out rest h hq
  intro _ ⟨inp, rows, names, idx⟩ _ ih q' w' mid' hrun hq'
  dsimp only at hrun ⊢
  by_cases hlt : idx < rows.declarations.len
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    obtain ⟨i2, h1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i3, mid1, hcd, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hcd
    have hq1 := allReplies_suffix (hu1 ▸ hq')
    have hcd' : parse.views.Input.committed_display_name inp i2 = ok i3 :=
      parse.views.Input.committed_display_name_encode_src hq' hcd
    obtain ⟨names1, hpush, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i4, hinc, hrun⟩ := bind_lift_ok hrun
    rw [parse.artifact.InstalledRows.from_owned_loop.eq_def, ite_eq_left hlt, h1, bind_ok, hcd', bind_ok,
      hpush, bind_ok, hinc, bind_ok]
    exact ih () (inp, rows, names1, i4) mid1 w' mid' (MBody.evalWith_call_ok hrun) hq1
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    rw [parse.artifact.InstalledRows.from_owned_loop.eq_def, ite_eq_right hlt]
    exact (MBody.evalWith_lift_ok hrun).1

/-- A returning pure run of `InstalledRows::from_owned` on a cursor of legal replies gives the source
equation without a flat-base premise (`PairU32U32.decode` panics on `pagesGet`). -/
theorem parse.artifact.InstalledRows.from_owned_src {input : parse.Input}
    {rows : parse.artifact.arena.Rows} {addresses : Slice (Array U8 32#usize × U32)}
    {own : Option InputId} {q rest : Cursor pureSignature} {out : parse.artifact.InstalledRows}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned input rows addresses).eval
      (Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned input rows addresses).entry q = ok (out, rest)) :
    parse.artifact.InstalledRows.from_owned input rows addresses = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.parse.artifact.InstalledRows.from_owned.eq_body] at h
  unfold parse.artifact.InstalledRows.from_owned
  obtain ⟨display_names1, mid, hloop, h⟩ := body_bind_ok h
  dsimp only
  rw [parse.artifact.InstalledRows.from_owned_loop_src hq hloop, bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer

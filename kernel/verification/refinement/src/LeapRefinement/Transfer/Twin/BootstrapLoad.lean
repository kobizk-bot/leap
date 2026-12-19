module

public import LeapRefinement.Transfer.AgreePost
public import LeapRefinement.Transfer.Twin.ParseViewNames
public import LeapRefinement.Transfer.Twin.ReadOnlyLoopReplay
public import LeapRefinement.Host.Twin.Bodies.L000_1
public import LeapRefinement.Host.Twin.Bodies.L000_10
public import LeapRefinement.Host.Twin.Bodies.L000_3
public import LeapRefinement.Host.Twin.Bodies.L000_5
public import LeapRefinement.Host.Twin.Bodies.L000_6
public import LeapRefinement.Host.Twin.Bodies.L000_7
public import LeapRefinement.Host.Twin.Bodies.L000_9
public import LeapRefinement.Host.Twin.Bodies.L002_4
public import LeapRefinement.Host.Twin.Bodies.L006_3
public import LeapRefinement.Host.Twin.Bodies.L007_3
public import LeapRefinement.Host.Twin.Bodies.L008_2
public import LeapRefinement.Host.Twin.Recovers.L000_1
public import LeapRefinement.Host.Twin.Recovers.L000_10
public import LeapRefinement.Host.Twin.Recovers.L000_3
public import LeapRefinement.Host.Twin.Recovers.L000_5
public import LeapRefinement.Host.Twin.Recovers.L000_6
public import LeapRefinement.Host.Twin.Recovers.L000_7
public import LeapRefinement.Host.Twin.Recovers.L000_9
public import LeapRefinement.Host.Twin.Recovers.L001_4
public import LeapRefinement.Host.Twin.Recovers.L002_4
public import LeapRefinement.Host.Twin.Recovers.L003_4
public import LeapRefinement.Host.Twin.Recovers.L004_5
public import LeapRefinement.Host.Twin.Recovers.L006_3
public import LeapRefinement.Host.Twin.Recovers.L007_3
public import LeapRefinement.Host.Twin.Recovers.L008_2
meta import LeapRefinement.Transfer.Derive

/-! Legal-reply source transfer for `parse.artifact.io.bootstrap` module and registry decoding. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Generated

namespace Leap.Host.Transfer

/-! ### Bootstrap module and registry decoding (`parse.artifact.io.bootstrap`) -/

private def ViewsBootOK (v : parse.views.ModuleViews) : Prop :=
  (∀ fm, v.ordinals_by_name.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  (∀ fm, v.native_indices.flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

-- Map.get specialization for `env.name_map` in `parse.views.Input.spelling`.
derive_transfer_source Leap.Host.Transfer.storage.Map.get.i1040473751_L000_11_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6
  with "0"

-- Map.get_base and Map.get specializations for `env.decls` in `L000_1` (used by `contains_key` below).
derive_transfer_source Leap.Host.Transfer.storage.Map.get_base.i668714140_L000_1_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get_base.i668714140.LeapRefinement.Host.Twin.Bodies.L000_1
  with "0"

derive_transfer_source Leap.Host.Transfer.storage.Map.get.i1676951880_L000_1_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1676951880.LeapRefinement.Host.Twin.Bodies.L000_1
  with "0"

-- Map.contains_key specialization for `env.decls` in `parse.views.Input.spelling`.
derive_transfer_source Leap.Host.Transfer.storage.Map.contains_key.i2632023131_L000_1_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_1
  with "0"

private theorem baseIndex_L000_6_PairU32ArcStr {own : Option InputId}
    {b : storage.Base (U32 × alloc.sync.Arc Str)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_6 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_6 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i239373526.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.get.i1577913806.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body

private theorem baseIndex_L000_7_PairU32ArcStr {own : Option InputId}
    {b : storage.Base (U32 × alloc.sync.Arc Str)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_6 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_6 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i239373526.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.get.i1577913806.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i1796253244.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body

private theorem baseIndex_L000_6_PairU32U32 {own : Option InputId}
    {b : storage.Base (U32 × U32)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i1869615108.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.get.i240141980.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem baseIndex_L000_7_PairU32U32 {own : Option InputId}
    {b : storage.Base (U32 × U32)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i1869615108.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.get.i240141980.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3745720670.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem baseIndex_L000_7_PairU32VecU32 {own : Option InputId}
    {b : storage.Base (U32 × alloc.vec.Vec U32)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3372449248.LeapRefinement.Host.Twin.Bodies.L000_6 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3372449248.LeapRefinement.Host.Twin.Bodies.L000_6 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i585718858.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.get.i2465324706.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3372449248.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body

private theorem baseIndex_L000_5_PairU32ArcInstalled {own : Option InputId}
    {b : storage.Base (U32 × alloc.sync.Arc parse.artifact.Installed)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i821467607.LeapRefinement.Host.Twin.Bodies.L000_5 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i821467607.LeapRefinement.Host.Twin.Bodies.L000_5 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i2505431021.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
    Twin.Body.Kernel.storage.Base.get.i2470926645.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i821467607.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body

private theorem baseIndex_vecU64_L000_7_agree {own : Option InputId}
    {b : storage.Base (alloc.vec.Vec U64)} {i : Usize} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3691625185.LeapRefinement.Host.Twin.Bodies.L000_6 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3691625185.LeapRefinement.Host.Twin.Bodies.L000_6 b i).entry) := by
  prove_baseIndex_agree_panic i
    Twin.Body.Kernel.storage.Base.get_packed.i2254490571.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.get.i1637874003.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3691625185.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body

private theorem mapGet_i2580547887_L000_6_agree {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_9 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_9 m k).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_6_PairU32U32
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_9
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_9
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body
    Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body

private theorem mapGet_i2580547887_L000_7_agree {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_9 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_9 m k).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_7_PairU32U32
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_9
    Twin.Body.Kernel.storage.Map.get_base_loop.i4057340134.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_9
    Twin.Body.Kernel.storage.Map.get_base.i3639011747.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body
    Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body

private theorem mapGet_i2329875610_L000_6_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_6_PairU32ArcStr
    Twin.Body.Kernel.storage.Map.get_base_loop.i3128946715.LeapRefinement.Host.Twin.Bodies.L000_7
    Twin.Body.Kernel.storage.Map.get_base_loop.i3128946715.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i2124819790.LeapRefinement.Host.Twin.Bodies.L000_6
    Twin.Body.Kernel.storage.Map.get_base.i2124819790.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem mapGet_i2329875610_L000_7_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_7_PairU32ArcStr
    Twin.Body.Kernel.storage.Map.get_base_loop.i3128946715.LeapRefinement.Host.Twin.Bodies.L000_7
    Twin.Body.Kernel.storage.Map.get_base_loop.i3128946715.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i2124819790.LeapRefinement.Host.Twin.Bodies.L000_6
    Twin.Body.Kernel.storage.Map.get_base.i2124819790.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Map.get.i2329875610.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body

private theorem mapGet_i3752543803_L000_7_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.vec.Vec U32)} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i3752543803.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i3752543803.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_7_PairU32VecU32
    Twin.Body.Kernel.storage.Map.get_base_loop.i3261090930.LeapRefinement.Host.Twin.Bodies.L000_6
    Twin.Body.Kernel.storage.Map.get_base_loop.i3261090930.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i4110251375.LeapRefinement.Host.Twin.Bodies.L000_7
    Twin.Body.Kernel.storage.Map.get_base.i4110251375.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    Twin.Body.Kernel.storage.Map.get.i3752543803.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body

private theorem mapGet_i3282431651_L000_5_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i3282431651.LeapRefinement.Host.Twin.Bodies.L000_5 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i3282431651.LeapRefinement.Host.Twin.Bodies.L000_5 m k).entry) := by
  prove_mapGet_agree_panic baseIndex_L000_5_PairU32ArcInstalled
    Twin.Body.Kernel.storage.Map.get_base_loop.i1930568146.LeapRefinement.Host.Twin.Bodies.L000_5
    Twin.Body.Kernel.storage.Map.get_base_loop.i1930568146.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
    Twin.Body.Kernel.storage.Map.get_base.i3637677487.LeapRefinement.Host.Twin.Bodies.L000_5
    Twin.Body.Kernel.storage.Map.get_base.i3637677487.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body
    Twin.Body.Kernel.storage.Map.get.i3282431651.LeapRefinement.Host.Twin.Bodies.L000_5.eq_body

private theorem mapContains_i2134027708_L000_6_agree {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_9 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_9 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body]
  exact PrefixAgreement.bind mapGet_i2580547887_L000_6_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i2134027708_L000_7_agree {own : Option InputId}
    {m : storage.Map U32 U32} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_9 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_9 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2134027708.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body]
  exact PrefixAgreement.bind mapGet_i2580547887_L000_7_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i3697110665_L000_6_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i3697110665.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
  exact PrefixAgreement.bind mapGet_i2329875610_L000_6_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i2242172520_L000_7_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.vec.Vec U32)} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i2242172520.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i2242172520.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2242172520.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body]
  exact PrefixAgreement.bind mapGet_i3752543803_L000_7_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i1197088208_L006_3_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {k : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i1197088208.LeapRefinement.Host.Twin.Bodies.L006_3 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i1197088208.LeapRefinement.Host.Twin.Bodies.L006_3 m k).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.i1197088208.LeapRefinement.Host.Twin.Bodies.L006_3.eq_body]
  exact PrefixAgreement.bind mapGet_i3282431651_L000_5_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem baseIndex_L000_6_PairArcStrU32 {own : Option InputId}
    {b : storage.Base (alloc.sync.Arc Str × U32)} {i : Usize}
    (hb : FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord b) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3476440801.LeapRefinement.Host.Twin.Bodies.L000_1 b i).eval
       (Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3476440801.LeapRefinement.Host.Twin.Bodies.L000_1 b i).entry) := by
  rw [Twin.Body.Kernel.storage.Base.Insts.CoreOpsIndexIndexUsizeT.index.i3476440801.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body]
  refine PrefixAgreement.bind ?_ fun _ _ _ _ => PrefixAgreement.lift
  rw [Twin.Body.Kernel.storage.Base.get.i2674132947.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun vo _ _ _ => ?_
  cases vo with
  | some _ => exact PrefixAgreement.lift
  | none =>
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
    have heq : Twin.Body.Kernel.storage.Base.get_packed.i2088556507.LeapRefinement.Host.Twin.Bodies.L000_1 b i =
        Leap.Host.Accessors.twinGetPacked .PairArcStrU32 b i := by
      rw [Twin.Body.Kernel.storage.Base.get_packed.i2088556507.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body]
      exact (Twin.Body.Kernel.storage.Base.get_packed.Prod_Arc_Str_U32_PairArcStrU32.eq_body b i).symm
    rw [heq]
    exact PrefixAgreement.packed .PairArcStrU32 hb

private theorem mapContains_i2818844284_L000_6_agree {own : Option InputId}
    {m : storage.Map (alloc.sync.Arc Str) U32} {k : Str}
    (hflat : ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
  have hloop : ∀ m key val slots hash s remaining b slots1,
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord val.deref.entries →
      PureReplyAgreement own
        ((Twin.Body.Kernel.storage.Map.get_base_loop.i393015248.LeapRefinement.Host.Twin.Bodies.L000_3
            m key val slots hash s remaining b slots1).eval
         (Twin.Body.Kernel.storage.Map.get_base_loop.i393015248.LeapRefinement.Host.Twin.Bodies.L000_3
            m key val slots hash s remaining b slots1).entry) := by
    intro m key val slots hash s remaining b slots1 hb
    apply AgreePost.agree (P := fun _ => True)
    rw [Twin.Body.Kernel.storage.Map.get_base_loop.i393015248.LeapRefinement.Host.Twin.Bodies.L000_3.eq_body]
    refine AgreePost.mutualUnit (fun p => p.2.2.1 = val) ?_ rfl
    intro state calls oracle hval
    have hbSt : FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord state.2.2.1.deref.entries :=
      hval ▸ hb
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
      refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree (baseIndex_L000_6_PairArcStrU32 (haEq.symm ▸ hbSt))))
        fun _ _ => AgreePost.mlift fun _ _ => trivial
    · cases step with
      | inl _ => exact AgreePost.mlift fun _ _ => trivial
      | inr next => exact AgreePost.mcall (oracle next) hstep
  have hbase : ∀ m key,
      (∀ fm, m.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
      PureReplyAgreement own
        ((Twin.Body.Kernel.storage.Map.get_base.i3667450835.LeapRefinement.Host.Twin.Bodies.L000_3 m key).eval
         (Twin.Body.Kernel.storage.Map.get_base.i3667450835.LeapRefinement.Host.Twin.Bodies.L000_3 m key).entry) := by
    intro m key hfm0
    rw [Twin.Body.Kernel.storage.Map.get_base.i3667450835.LeapRefinement.Host.Twin.Bodies.L000_3.eq_body]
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
      refine PrefixAgreement.bind PrefixAgreement.lift fun fm _ _ _ => ?_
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
            exact PrefixAgreement.bind (baseIndex_L000_6_PairArcStrU32 (haEq.symm ▸ hbVal))
              fun _ _ _ _ => PrefixAgreement.lift
  have hget : PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6 m k).entry) := by
    rw [Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun lo _ _ _ => ?_
    cases lo with
    | some _ => exact PrefixAgreement.lift
    | none =>
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => hbase _ _ hflat
  rw [Twin.Body.Kernel.storage.Map.contains_key.i2818844284.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
  exact PrefixAgreement.bind hget fun _ _ _ _ => PrefixAgreement.lift

private theorem mapContains_i3539161803_L000_6_agree {own : Option InputId}
    {m : storage.Map (alloc.sync.Arc Str) U32} {k : alloc.sync.Arc Str}
    (hflat : ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.i3539161803.LeapRefinement.Host.Twin.Bodies.L000_7 m k).eval
       (Twin.Body.Kernel.storage.Map.contains_key.i3539161803.LeapRefinement.Host.Twin.Bodies.L000_7 m k).entry) := by
  have hloop : ∀ m key val slots hash s remaining b slots1,
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord val.deref.entries →
      PureReplyAgreement own
        ((Twin.Body.Kernel.storage.Map.get_base_loop.i4037151730.LeapRefinement.Host.Twin.Bodies.L000_1
            m key val slots hash s remaining b slots1).eval
         (Twin.Body.Kernel.storage.Map.get_base_loop.i4037151730.LeapRefinement.Host.Twin.Bodies.L000_1
            m key val slots hash s remaining b slots1).entry) := by
    intro m key val slots hash s remaining b slots1 hb
    apply AgreePost.agree (P := fun _ => True)
    rw [Twin.Body.Kernel.storage.Map.get_base_loop.i4037151730.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body]
    refine AgreePost.mutualUnit (fun p => p.2.2.1 = val) ?_ rfl
    intro state calls oracle hval
    have hbSt : FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord state.2.2.1.deref.entries :=
      hval ▸ hb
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
      refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree (baseIndex_L000_6_PairArcStrU32 (haEq.symm ▸ hbSt))))
        fun _ _ => AgreePost.mlift fun _ _ => trivial
    · cases step with
      | inl _ => exact AgreePost.mlift fun _ _ => trivial
      | inr next => exact AgreePost.mcall (oracle next) hstep
  have hbase : ∀ m key,
      (∀ fm, m.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
      PureReplyAgreement own
        ((Twin.Body.Kernel.storage.Map.get_base.i1279976124.LeapRefinement.Host.Twin.Bodies.L000_6 m key).eval
         (Twin.Body.Kernel.storage.Map.get_base.i1279976124.LeapRefinement.Host.Twin.Bodies.L000_6 m key).entry) := by
    intro m key hfm0
    rw [Twin.Body.Kernel.storage.Map.get_base.i1279976124.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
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
      refine PrefixAgreement.bind PrefixAgreement.lift fun fm _ _ _ => ?_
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
            exact PrefixAgreement.bind (baseIndex_L000_6_PairArcStrU32 (haEq.symm ▸ hbVal))
              fun _ _ _ _ => PrefixAgreement.lift
  have hget : PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.get.i1158712760.LeapRefinement.Host.Twin.Bodies.L000_1 m k).eval
       (Twin.Body.Kernel.storage.Map.get.i1158712760.LeapRefinement.Host.Twin.Bodies.L000_1 m k).entry) := by
    rw [Twin.Body.Kernel.storage.Map.get.i1158712760.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun lo _ _ _ => ?_
    cases lo with
    | some _ => exact PrefixAgreement.lift
    | none =>
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      exact PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => hbase _ _ hflat
  rw [Twin.Body.Kernel.storage.Map.contains_key.i3539161803.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body]
  exact PrefixAgreement.bind hget fun _ _ _ _ => PrefixAgreement.lift

local macro "panic_map_insert_agree" eqName:ident containsAgree:ident : tactic =>
  `(tactic| (
    rw [$eqName:ident]
    refine PrefixAgreement.bind PrefixAgreement.lift fun a _ _ _ => ?_
    cases a with
    | inr _ => exact PrefixAgreement.lift
    | inl _ =>
      refine PrefixAgreement.bind
        (PrefixAgreement.dite
          (fun _ => PrefixAgreement.bind $containsAgree fun _ _ _ _ => PrefixAgreement.lift)
          (fun _ => PrefixAgreement.lift))
        fun _ _ _ _ => PrefixAgreement.lift))

private theorem mapInsert_i98388396_L000_6_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc Str)} {k : U32} {v : alloc.sync.Arc Str} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.insert.i98388396.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i98388396.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).entry) := by
  panic_map_insert_agree
    Twin.Body.Kernel.storage.Map.insert.i98388396.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body
    mapContains_i3697110665_L000_6_agree

private theorem mapInsert_i3266835177_L000_7_agree {own : Option InputId}
    {m : storage.Map U32 U32} {k v : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).entry) := by
  panic_map_insert_agree
    Twin.Body.Kernel.storage.Map.insert.i3266835177.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    mapContains_i2134027708_L000_7_agree

private theorem mapInsert_i1433144149_L000_7_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.vec.Vec U32)} {k : U32} {v : alloc.vec.Vec U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.insert.i1433144149.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i1433144149.LeapRefinement.Host.Twin.Bodies.L000_7 m k v).entry) := by
  panic_map_insert_agree
    Twin.Body.Kernel.storage.Map.insert.i1433144149.LeapRefinement.Host.Twin.Bodies.L000_7.eq_body
    mapContains_i2242172520_L000_7_agree

private theorem mapInsert_i4233408301_L006_3_agree {own : Option InputId}
    {m : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)} {k : U32}
    {v : alloc.sync.Arc parse.artifact.Installed} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3 m k v).entry) := by
  panic_map_insert_agree
    Twin.Body.Kernel.storage.Map.insert.i4233408301.LeapRefinement.Host.Twin.Bodies.L006_3.eq_body
    mapContains_i1197088208_L006_3_agree

private theorem mapInsert_i3505436252_L000_6_post {own : Option InputId}
    {m : storage.Map (alloc.sync.Arc Str) U32} {k : alloc.sync.Arc Str} {v : U32}
    (hflat : ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    AgreePost own
      ((Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).eval
       (Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6 m k v).entry)
      (fun m' => m'.flat = m.flat) := by
  rw [Twin.Body.Kernel.storage.Map.insert.i3505436252.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body]
  refine AgreePost.bind (P := fun a => a = Sum.inl () ∨ ∃ m', a = Sum.inr m' ∧ m'.flat = m.flat)
    (AgreePost.lift fun a ha => ?_) fun a ha => ?_
  · by_cases h1 : core.option.Option.is_none m.flat = true
    · rw [ite_eq_left h1] at ha
      dsimp only at ha
      by_cases h2 : core.option.Option.is_none m.undo = true
      · rw [ite_eq_left h2] at ha
        obtain ⟨_, _, ha⟩ := bind_eq_ok ha
        cases Result.ok_injective ha
        exact .inr ⟨_, rfl, rfl⟩
      · rw [ite_eq_right h2] at ha
        cases Result.ok_injective ha
        exact .inl rfl
    · rw [ite_eq_right h1] at ha
      cases Result.ok_injective ha
      exact .inl rfl
  · cases a with
    | inr m' =>
      rcases ha with h | ⟨m'', hm'', hmFlat⟩
      · cases h
      · cases Sum.inr.inj hm''
        exact AgreePost.lift fun r hr => by cases Result.ok_injective hr; exact hmFlat
    | inl _ =>
      refine AgreePost.bind (P := fun _ => True)
        (AgreePost.dite
          (fun _ => AgreePost.of_agree
            (PrefixAgreement.bind (mapContains_i3539161803_L000_6_agree hflat)
              fun _ _ _ _ => PrefixAgreement.lift))
          fun _ => AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun uk _ => ?_
      exact AgreePost.lift fun r hr => by
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        obtain ⟨_, _, hr⟩ := bind_eq_ok hr
        cases uk with
        | none => cases Result.ok_injective hr; rfl
        | some _ =>
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          cases Result.ok_injective hr; rfl

private theorem visible_agree {own : Option InputId} {v : parse.views.ModuleViews} {n : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.ModuleViews.visible v n).eval
       (Twin.Body.Kernel.parse.views.ModuleViews.visible v n).entry) := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.visible.eq_body]
  cases v.current with
  | none => exact PrefixAgreement.lift
  | some _ =>
    refine PrefixAgreement.bind PrefixAgreement.lift fun oo _ _ _ => ?_
    cases oo with
    | none => exact PrefixAgreement.lift
    | some _ =>
      dsimp only
      rw [Twin.Body.Kernel.parse.views.ModuleViews.includes.eq_body]
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      exact PrefixAgreement.bind baseIndex_vecU64_L000_7_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem spelling_agree {own : Option InputId} {self : parse.Input} {text : Str}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.spelling self text).eval
       (Twin.Body.Kernel.parse.views.Input.spelling self text).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.spelling.eq_body]
  refine (AgreePost.bind (P := fun m => m = alloc.sync.Arc.deref self.env.name_map) (Q := fun _ => True)
    (AgreePost.lift fun m hm => by
      unfold env.Environment.impl.name_map at hm; exact (Result.ok_injective hm).symm) fun m hm => ?_).agree
  subst hm
  refine AgreePost.bind (AgreePost.of_agree (storage.Map.get.i1040473751_L000_11_src.agreement hnameMap))
    fun o _ => ?_
  cases o with
  | none => exact AgreePost.lift fun _ _ => trivial
  | some val =>
    have hvc : PureReplyAgreement own
        ((Twin.Body.Kernel.parse.views.Input.visible_constant self val).eval
         (Twin.Body.Kernel.parse.views.Input.visible_constant self val).entry) := by
      rw [Twin.Body.Kernel.parse.views.Input.visible_constant.eq_body]
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      exact PrefixAgreement.bind mapGet_i2580547887_L000_6_agree fun _ _ _ _ => PrefixAgreement.lift
    refine AgreePost.bind (AgreePost.of_agree hvc) fun _ _ => ?_
    refine AgreePost.dite (fun _ => ?_) (fun _ => AgreePost.lift fun _ _ => trivial)
    refine AgreePost.bind (P := fun d => d = alloc.sync.Arc.deref self.env.decls)
      (AgreePost.lift fun d hd => by
        unfold env.Environment.impl.decls at hd; exact (Result.ok_injective hd).symm) fun d hd => ?_
    subst hd
    refine AgreePost.bind (AgreePost.of_agree (storage.Map.contains_key.i2632023131_L000_1_src.agreement hdecls))
      fun _ _ => ?_
    refine AgreePost.dite (fun _ => ?_) (fun _ => AgreePost.lift fun _ _ => trivial)
    exact AgreePost.bind (AgreePost.of_agree visible_agree)
      fun _ _ => AgreePost.lift fun _ _ => trivial

private theorem refresh_context_post {own : Option InputId} {self : parse.Input} {force : Bool}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.Input.refresh_context self force).eval
       (Twin.Body.Kernel.parse.views.Input.refresh_context self force).entry)
      (fun out => out.views = self.views ∧ out.env = self.env ∧ out.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.Input.refresh_context.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun iter _ => ?_
  have hLoop : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter self (Array.repeat 25#usize none)).eval
       (Twin.Body.Kernel.parse.views.Input.refresh_context_loop iter self (Array.repeat 25#usize none)).entry) := by
    rw [Twin.Body.Kernel.parse.views.Input.refresh_context_loop.eq_body]
    refine (AgreePost.mutual (Inv := fun _ st => st.2.1 = self) (Post := fun _ _ _ => True) ?_ rfl).agree
    intro idx st calls oracle hst; cases idx; subst hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none => exact AgreePost.mlift fun _ _ => trivial
    | some _ =>
      refine AgreePost.mbind
        (AgreePost.membed (AgreePost.of_agree (spelling_agree hdecls hnameMap)))
        fun _ _ => AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => AgreePost.mcall (oracle () _) rfl
  refine AgreePost.bind (AgreePost.of_agree hLoop) fun _ _ => ?_
  exact AgreePost.lift fun out hout => by
    split at hout
    · obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      cases Result.ok_injective hout; exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      obtain ⟨_, _, hout⟩ := bind_eq_ok hout
      split at hout
      · cases Result.ok_injective hout; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        obtain ⟨_, _, hout⟩ := bind_eq_ok hout
        cases Result.ok_injective hout; exact ⟨rfl, rfl, rfl⟩

private theorem finish_bootstrap_declarations_post {own : Option InputId} {self : parse.Input}
    {owners : storage.packed.OwnerMap}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hv : ViewsBootOK self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations self owners).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations self owners).entry)
      (fun out => ViewsBootOK out.views ∧ out.env = self.env ∧ out.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.finish_bootstrap_declarations.eq_body]
  refine AgreePost.bind (P := fun mid => ViewsBootOK mid.views ∧ mid.env = self.env ∧ mid.t = self.t)
    (AgreePost.lift fun mid hmid => by
      unfold declaration.identical.Input.forget_fingerprints at hmid
      obtain ⟨_, _, hmid⟩ := bind_eq_ok hmid
      cases Result.ok_injective hmid
      exact ⟨hv, rfl, rfl⟩) fun mid ⟨hv', henv', ht'⟩ => ?_
  exact (refresh_context_post (henv' ▸ hdecls) (henv' ▸ hnameMap)).mono
    fun _ ⟨hvOut, henvOut, htOut⟩ => ⟨hvOut ▸ hv', henvOut.trans henv', htOut.trans ht'⟩

private theorem bootstrap_layout_matches_agree {own : Option InputId} {self : parse.Input}
    {sections : Slice (U32 × Array U8 32#usize)} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_matches self sections).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_matches self sections).entry) := by
  have hAll1 : ∀ iter, PureReplyAgreement own
      ((Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_4 iter self).eval
       (Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_4 iter self).entry) := by
    intro iter
    rw [Twin.Body.StdModel.all.i827400028.LeapRefinement.Host.Twin.Bodies.L002_4.eq_body]
    refine (AgreePost.mutual (Inv := fun _ st => st.2 = self) (Post := fun _ _ _ => True) ?_ rfl).agree
    intro idx st calls oracle hst; cases idx; subst hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none => exact AgreePost.mlift fun _ _ => trivial
    | some val =>
      have hcl : AgreePost own
          ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
              st.2 val).eval
           (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut
              st.2 val).entry) (fun r => r.2 = st.2) := by
        rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairU32ArrayU832Bool.call_mut.eq_body]
        exact AgreePost.bind (AgreePost.of_agree mapContains_i3697110665_L000_6_agree)
          fun _ _ => AgreePost.lift fun r hr => by cases Result.ok_injective hr; rfl
      refine AgreePost.mbind (AgreePost.membed hcl) fun a1 ha1 => ?_
      refine AgreePost.mdite (fun _ => AgreePost.mcall (oracle () _) ha1)
        (fun _ => AgreePost.mlift fun _ _ => trivial)
  have hAll2 : ∀ iter, PureReplyAgreement own
      ((Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_4 iter self).eval
       (Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_4 iter self).entry) := by
    intro iter
    rw [Twin.Body.StdModel.all.i2302669535.LeapRefinement.Host.Twin.Bodies.L002_4.eq_body]
    refine (AgreePost.mutual (Inv := fun _ st => st.2 = self) (Post := fun _ _ _ => True) ?_ rfl).agree
    intro idx st calls oracle hst; cases idx; subst hst
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
    cases a.1 with
    | none => exact AgreePost.mlift fun _ _ => trivial
    | some val =>
      have hcl : AgreePost own
          ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
              st.2 val).eval
           (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut
              st.2 val).entry) (fun r => r.2 = st.2) := by
        rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.closure_1.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0PairU32ArrayU832Bool.call_mut.eq_body]
        exact AgreePost.bind (AgreePost.of_agree mapGet_i2580547887_L000_6_agree)
          fun _ _ => AgreePost.lift fun r hr => by
            obtain ⟨_, _, hr⟩ := bind_eq_ok hr
            cases Result.ok_injective hr; rfl
      refine AgreePost.mbind (AgreePost.membed hcl) fun a1 ha1 => ?_
      refine AgreePost.mdite (fun _ => AgreePost.mcall (oracle () _) ha1)
        (fun _ => AgreePost.mlift fun _ _ => trivial)
  have hWritable : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable self sections).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable self sections).entry) := by
    rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_writable.eq_body]
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun iter _ _ _ => ?_
    refine PrefixAgreement.bind (hAll1 iter) fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) (fun _ => ?_)
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun iter2 _ _ _ => ?_
    exact PrefixAgreement.bind (hAll2 iter2) fun _ _ _ _ => PrefixAgreement.lift
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.bootstrap_layout_matches.eq_body]
  exact PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ =>
    PrefixAgreement.dite (fun _ => hWritable) (fun _ => PrefixAgreement.lift)

private theorem name_native_module_post {own : Option InputId} {self : parse.Input}
    {modIdx : U32} {modName : Str} (hv : ViewsBootOK self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.Input.name_native_module self modIdx modName).eval
       (Twin.Body.Kernel.parse.views.Input.name_native_module self modIdx modName).entry)
      (fun out => ViewsBootOK out.2.views ∧ out.2.env = self.env ∧ out.2.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.Input.name_native_module.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun r0 _ => ?_
  cases r0 with
  | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩
  | Ok _ =>
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.of_agree mapContains_i2134027708_L000_6_agree) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.of_agree mapContains_i3697110665_L000_6_agree) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.of_agree (mapContains_i2818844284_L000_6_agree hv.2)) fun _ _ => ?_
    refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩) fun _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.of_agree mapInsert_i98388396_L000_6_agree) fun _ _ => ?_
    refine AgreePost.bind (mapInsert_i3505436252_L000_6_post hv.2) fun _ hni => ?_
    exact AgreePost.lift fun out h => by
      cases Result.ok_injective h
      exact ⟨⟨hv.1, fun fm hfm => hv.2 fm (hni ▸ hfm)⟩, rfl, rfl⟩

private theorem add_module_post {own : Option InputId} {v : parse.views.ModuleViews}
    {modIdx : U32} {modName : Str} {direct : Slice U32} (hv : ViewsBootOK v) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.ModuleViews.add_module v modIdx modName direct).eval
       (Twin.Body.Kernel.parse.views.ModuleViews.add_module v modIdx modName direct).entry)
      (fun out => ViewsBootOK out.2) := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.add_module.eq_body]
  refine AgreePost.bind (AgreePost.of_agree mapContains_i2134027708_L000_7_agree) fun _ _ => ?_
  refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hv) fun _ => ?_
  refine AgreePost.bind (AgreePost.of_agree (mapContains_i2818844284_L000_6_agree hv.1)) fun _ _ => ?_
  refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hv) fun _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun rOrd _ => ?_
  cases rOrd with
  | Err _ =>
    exact AgreePost.lift fun out h => by
      obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact hv
  | Ok _ =>
    iterate 10 refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    have hAddLoop : ∀ imports (mv : parse.views.ModuleViews) modU closure parents idx0,
        ViewsBootOK mv →
        AgreePost own
          ((Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop imports mv modU closure parents idx0).eval
           (Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop imports mv modU closure parents idx0).entry)
          (fun out => match out with | Sum.inl p => ViewsBootOK p.2 | Sum.inr t => ViewsBootOK t.1) := by
      intro imports mv modU closure parents idx0 hmv
      rw [Twin.Body.Kernel.parse.views.ModuleViews.add_module_loop.eq_body]
      refine AgreePost.mutualUnit (fun st => st.2.1 = mv) ?_ rfl
      intro st calls oracle hmvEq
      refine AgreePost.mdite (fun _ => ?_) (fun _ => AgreePost.mlift fun out h => by
          cases Result.ok_injective h; exact hmvEq ▸ hmv)
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree mapGet_i2580547887_L000_7_agree))
        fun o _ => ?_
      cases o with
      | none =>
        exact AgreePost.mlift fun out h => by
          iterate 6 obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; exact hmvEq ▸ hmv
      | some _ =>
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree baseIndex_vecU64_L000_7_agree))
          fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        exact AgreePost.mcall (oracle _) hmvEq
    refine AgreePost.bind (hAddLoop _ _ _ _ _ _ hv) fun a ha => ?_
    cases a with
    | inl _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ha
    | inr _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.of_agree mapGet_i2329875610_L000_7_agree) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.of_agree mapInsert_i3266835177_L000_7_agree) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (mapInsert_i3505436252_L000_6_post ha.1) fun _ hord => ?_
      exact AgreePost.lift fun out h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨fun fm hfm => ha.1 fm (hord ▸ hfm), ha.2⟩

private theorem restore_bootstrap_module_post {own : Option InputId} {self : parse.Input}
    {modIdx : U32} {modName : Str} {direct : Slice U32} (hv : ViewsBootOK self.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_module self modIdx modName direct).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_module self modIdx modName direct).entry)
      (fun out => ViewsBootOK out.2.views ∧ out.2.env = self.env ∧ out.2.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_module.eq_body]
  refine AgreePost.bind (name_native_module_post hv) fun a ⟨hv1, henv1, ht1⟩ => ?_
  cases a.1 with
  | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1, ht1⟩
  | Ok _ =>
    refine AgreePost.bind (add_module_post hv1) fun _ hb => ?_
    exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hb, henv1, ht1⟩

private theorem restore_bootstrap_copy_post {own : Option InputId} {self : parse.Input}
    {nm display : U32} {seen : Bool} :
    AgreePost own
      ((Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy self nm display seen).eval
       (Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy self nm display seen).entry)
      (fun out => out.views.ordinals_by_name = self.views.ordinals_by_name ∧
        out.views.native_indices = self.views.native_indices ∧
        out.env = self.env ∧ out.t = self.t) := by
  rw [Twin.Body.Kernel.parse.views.bootstrap.Input.restore_bootstrap_copy.eq_body]
  refine AgreePost.dite (fun _ => ?_) (fun _ => ?_)
  · refine AgreePost.bind (AgreePost.of_agree mapGet_i3752543803_L000_7_agree) fun o _ => ?_
    cases o with
    | none =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.dite (fun _ => ?_) (fun _ => ?_)
      · refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.of_agree mapInsert_i1433144149_L000_7_agree) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.of_agree mapInsert_i3266835177_L000_7_agree) fun _ _ => ?_
        exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
      · refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.of_agree mapInsert_i1433144149_L000_7_agree) fun _ _ => ?_
        refine AgreePost.bind (AgreePost.of_agree mapInsert_i3266835177_L000_7_agree) fun _ _ => ?_
        exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.of_agree mapInsert_i1433144149_L000_7_agree) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.of_agree mapInsert_i3266835177_L000_7_agree) fun _ _ => ?_
      exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
  · refine AgreePost.bind (AgreePost.of_agree mapGet_i3752543803_L000_7_agree) fun o _ => ?_
    cases o with
    | none => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ =>
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.dite (fun _ => AgreePost.lift fun out h => by
          cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩) fun _ => ?_
      refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.bind (AgreePost.of_agree mapInsert_i1433144149_L000_7_agree) fun _ _ => ?_
      exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem read_module_loop0_loop0_post {own : Option InputId}
    {mapped_owners : Slice U32} {iter : core.ops.range.Range Usize} {inp : parse.Input}
    {image : flat.Image} {reader : parse.artifact.wire.Reader} {seen : Slice U64}
    {seen_count : Usize} {modIdx : U32} {hash toolchain : Array U8 32#usize}
    {prov : parse.artifact.manifest.Provenance} {nm : alloc.sync.Arc Str} {count : Usize}
    {direct : alloc.vec.Vec U32} {ordinal : U32} {length : Usize}
    {names levels terms : core.ops.range.Range Usize} {name_bound count1 start : Usize}
    {declIdx : Slice U32} {i i1 : Usize} {s s1 s2 s3 s4 s5 : Slice U8} :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0 mapped_owners iter inp
          image reader seen seen_count modIdx hash toolchain prov nm count direct ordinal length
          names levels terms name_bound count1 start declIdx i i1 s s1 s2 s3 s4 s5).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0 mapped_owners iter inp
          image reader seen seen_count modIdx hash toolchain prov nm count direct ordinal length
          names levels terms name_bound count1 start declIdx i i1 s s1 s2 s3 s4 s5).entry)
      (fun out => match out with
        | Sum.inl p => p.2.1.views.ordinals_by_name = inp.views.ordinals_by_name ∧
            p.2.1.views.native_indices = inp.views.native_indices ∧ p.2.1.env = inp.env ∧ p.2.1.t = inp.t
        | Sum.inr p => p.2.1.views.ordinals_by_name = inp.views.ordinals_by_name ∧
            p.2.1.views.native_indices = inp.views.native_indices ∧ p.2.1.env = inp.env ∧ p.2.1.t = inp.t) := by
  let Keeps := fun (x : parse.Input) =>
    x.views.ordinals_by_name = inp.views.ordinals_by_name ∧
    x.views.native_indices = inp.views.native_indices ∧ x.env = inp.env ∧ x.t = inp.t
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0.eq_body]
  refine AgreePost.mutualUnit (fun st => Keeps st.2.2.1) ?_ ⟨rfl, rfl, rfl, rfl⟩
  intro st calls oracle hst
  obtain ⟨hordSt, hniSt, henvSt, htSt⟩ := hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
  cases a.1 with
  | none =>
    exact AgreePost.mlift fun out h => by
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact ⟨hordSt, hniSt, henvSt, htSt⟩
  | some _ =>
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a1 _ => ?_
    refine AgreePost.mbind (P := fun s => match s with
        | Sum.inl p => Keeps p.2.1
        | Sum.inr p => Keeps p.1) ?_ fun s hs => ?_
    · cases a1.1 with
      | Err _ =>
        exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hordSt, hniSt, henvSt, htSt⟩
      | Ok _ =>
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a3 _ => ?_
        refine AgreePost.mbind (P := fun s => match s with
            | Sum.inl p => Keeps p.2.1
            | Sum.inr p => Keeps p.1) ?_
          fun s hs => AgreePost.mlift fun out h => by
            cases s <;> cases Result.ok_injective h <;> exact hs
        cases a3.1 with
        | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hordSt, hniSt, henvSt, htSt⟩
        | Ok _ =>
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a7 _ => ?_
          cases a7 with
          | none =>
            exact AgreePost.mlift fun out h => by
              obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hordSt, hniSt, henvSt, htSt⟩
          | some _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
            refine AgreePost.mdite
              (fun _ => AgreePost.mlift fun out h => by
                obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact ⟨hordSt, hniSt, henvSt, htSt⟩)
              fun _ => ?_
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun rRow _ => ?_
            refine AgreePost.mbind (P := fun s => match s with
                | Sum.inl p => Keeps p.2.1
                | Sum.inr p => Keeps p.1) ?_
              fun s hs => AgreePost.mlift fun out h => by
                cases s <;> cases Result.ok_injective h <;> exact hs
            cases rRow with
            | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hordSt, hniSt, henvSt, htSt⟩
            | Ok _ =>
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mbind (P := fun s => match s with
                  | Sum.inl _ => True
                  | Sum.inr s10 => match s10 with
                    | Sum.inl t => Keeps t.1
                    | Sum.inr t => Keeps t.2.1) ?_
                fun s hs => AgreePost.mlift fun out h => by
                  cases s with
                  | inl _ =>
                    obtain ⟨_, _, h⟩ := bind_eq_ok h
                    cases Result.ok_injective h; exact ⟨hordSt, hniSt, henvSt, htSt⟩
                  | inr s10 =>
                    cases s10 with
                    | inl _ => cases Result.ok_injective h; exact hs
                    | inr _ => cases Result.ok_injective h; exact hs
              refine AgreePost.mdite
                (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial)
                fun _ => ?_
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mdite
                (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial)
                fun _ => ?_
              iterate 12 refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mbind (AgreePost.membed restore_bootstrap_copy_post)
                fun _ ⟨hord1, hni1, henv1, ht1⟩ => ?_
              exact AgreePost.mlift fun out h => by
                obtain ⟨⟨r3, reader3⟩, _, h⟩ := bind_eq_ok h
                cases r3 <;> cases Result.ok_injective h <;>
                  exact ⟨hord1.trans hordSt, hni1.trans hniSt, henv1.trans henvSt, ht1.trans htSt⟩
    · cases s with
      | inl _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact hs
      | inr _ => exact AgreePost.mcall (oracle _) hs

/-- A returning legal-reply Twin run of `parse.artifact.io.bootstrap.read_module_loop0_loop0`
agrees with the extracted source equation. -/
theorem parse.artifact.io.bootstrap.read_module_loop0_loop0_src
    {mapped_owners : Slice U32} {iter : core.ops.range.Range Usize} {input : parse.Input}
    {image : flat.Image} {reader : parse.artifact.wire.Reader} {seen : Slice U64}
    {seen_count : Usize} {module : U32} {hash toolchain : Array U8 32#usize}
    {provenance : parse.artifact.manifest.Provenance} {nm : alloc.sync.Arc Str} {count : Usize}
    {direct : alloc.vec.Vec U32} {ordinal : U32} {length : Usize}
    {names levels terms : core.ops.range.Range Usize} {name_bound count1 start : Usize}
    {declaration_index : Slice U32} {i i1 : Usize} {s s1 s2 s3 s4 s5 : Slice U8}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : _root_.Sum
      (parse.artifact.Installed × parse.Input × parse.artifact.wire.Reader × Slice U64 × Usize)
      ((core.result.Result parse.artifact.Installed (error_ast.Error error.Diagnostic)) ×
        parse.Input × parse.artifact.wire.Reader × Slice U64 × Usize)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0
        mapped_owners iter input image reader seen seen_count module hash toolchain provenance nm
        count direct ordinal length names levels terms name_bound count1 start declaration_index
        i i1 s s1 s2 s3 s4 s5).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0
        mapped_owners iter input image reader seen seen_count module hash toolchain provenance nm
        count direct ordinal length names levels terms name_bound count1 start declaration_index
        i i1 s s1 s2 s3 s4 s5).entry q = ok (res, rest)) :
    parse.artifact.io.bootstrap.read_module_loop0_loop0
      mapped_owners iter input image reader seen seen_count module hash toolchain provenance nm
      count direct ordinal length names levels terms name_bound count1 start declaration_index
      i i1 s s1 s2 s3 s4 s5 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0_loop0.recovers
      mapped_owners iter input image reader seen seen_count module hash toolchain provenance nm
      count direct ordinal length names levels terms name_bound count1 start declaration_index
      i i1 s s1 s2 s3 s4 s5)
    read_module_loop0_loop0_post.agree hrun hq

private theorem read_module_loop0_post {own : Option InputId}
    {mapped_owners : Slice U32} {input : parse.Input} {image : flat.Image}
    {reader : parse.artifact.wire.Reader} {seen : Slice U64} {seen_count : Usize}
    {module : U32} {hash toolchain : Array U8 32#usize}
    {provenance : parse.artifact.manifest.Provenance} {nm : alloc.sync.Arc Str}
    {count : Usize} {direct : alloc.vec.Vec U32} {iter : core.ops.range.Range Usize}
    {s : Slice U8} (hv : ViewsBootOK input.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0
          mapped_owners input image reader seen seen_count module hash toolchain provenance nm
          count direct iter s).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0
          mapped_owners input image reader seen seen_count module hash toolchain provenance nm
          count direct iter s).entry)
      (fun out => match out with
        | Sum.inl t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
        | Sum.inr t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0.eq_body]
  refine AgreePost.mutualUnit (fun st => st.2.1 = input) ?_ rfl
  intro st calls oracle hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
  refine AgreePost.mbind (P := fun s => match s with
      | Sum.inl t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
      | Sum.inr s2 => match s2 with
        | Sum.inl t => t.1 = input
        | Sum.inr t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
    fun s hs => ?_
  · cases a.1 with
    | some _ =>
      exact AgreePost.mlift fun out h => by
        obtain ⟨⟨r, reader1⟩, _, h⟩ := bind_eq_ok h
        cases r with
        | Err _ => cases Result.ok_injective h; exact ⟨hst ▸ hv, by rw [hst], by rw [hst]⟩
        | Ok _ =>
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h; exact hst
    | none =>
      refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
      refine AgreePost.mbind (AgreePost.membed (restore_bootstrap_module_post (hst ▸ hv)))
        fun aMod ⟨hv1, henv1, ht1⟩ => ?_
      have henv1' : aMod.2.env = input.env := henv1.trans (by rw [hst])
      have ht1' : aMod.2.t = input.t := ht1.trans (by rw [hst])
      refine AgreePost.mbind (P := fun s => match s with
          | Sum.inl t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
          | Sum.inr t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
        fun s hs => AgreePost.mlift fun out h => by
          cases s <;> (cases Result.ok_injective h; exact hs)
      cases aMod.1 with
      | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
      | Ok _ =>
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r1 _ => ?_
        refine AgreePost.mbind (P := fun s => match s with
            | Sum.inl t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
            | Sum.inr t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
          fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
        cases r1.1 with
        | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
        | Ok _ =>
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r2 _ => ?_
          refine AgreePost.mbind (P := fun s => match s with
              | Sum.inl t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
              | Sum.inr t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
            fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
          cases r2.1 with
          | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
          | Ok _ =>
            refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r3 _ => ?_
            refine AgreePost.mbind (P := fun s => match s with
                | Sum.inl t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
                | Sum.inr t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
              fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
            cases r3.1 with
            | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
            | Ok _ =>
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun r4 _ => ?_
              refine AgreePost.mbind (P := fun s => match s with
                  | Sum.inl t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t
                  | Sum.inr t => ViewsBootOK t.2.1.views ∧ t.2.1.env = input.env ∧ t.2.1.t = input.t) ?_
                fun s hs => AgreePost.mlift fun out h => by cases s <;> (cases Result.ok_injective h; exact hs)
              cases r4.1 with
              | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact ⟨hv1, henv1', ht1'⟩
              | Ok _ =>
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.membed read_module_loop0_loop0_post) fun s hs => ?_
                exact AgreePost.mlift fun out h => by
                  cases s with
                  | inl _ =>
                    cases Result.ok_injective h
                    exact ⟨⟨hs.1.symm ▸ hv1.1, hs.2.1.symm ▸ hv1.2⟩,
                      hs.2.2.1.trans henv1', hs.2.2.2.trans ht1'⟩
                  | inr _ =>
                    cases Result.ok_injective h
                    exact ⟨⟨hs.1.symm ▸ hv1.1, hs.2.1.symm ▸ hv1.2⟩,
                      hs.2.2.1.trans henv1', hs.2.2.2.trans ht1'⟩
  · cases s with
    | inl _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact hs
    | inr s2 =>
      cases s2 with
      | inl _ => exact AgreePost.mcall (oracle _) hs
      | inr _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; exact hs

/-- A returning legal-reply Twin run of `parse.artifact.io.bootstrap.read_module_loop0` agrees with
the extracted source equation. -/
theorem parse.artifact.io.bootstrap.read_module_loop0_src
    {mapped_owners : Slice U32} {input : parse.Input} {image : flat.Image}
    {reader : parse.artifact.wire.Reader} {seen : Slice U64} {seen_count : Usize}
    {module : U32} {hash toolchain : Array U8 32#usize}
    {provenance : parse.artifact.manifest.Provenance} {nm : alloc.sync.Arc Str}
    {count : Usize} {direct : alloc.vec.Vec U32} {iter : core.ops.range.Range Usize}
    {s : Slice U8} {own : Option InputId} {q rest : Cursor pureSignature}
    {res : _root_.Sum
      ((core.result.Result parse.artifact.Installed (error_ast.Error error.Diagnostic)) ×
        parse.Input × parse.artifact.wire.Reader × Slice U64 × Usize)
      (parse.artifact.Installed × parse.Input × parse.artifact.wire.Reader × Slice U64 × Usize)}
    (hord : ∀ fm, input.views.ordinals_by_name.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0
        mapped_owners input image reader seen seen_count module hash toolchain provenance nm
        count direct iter s).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0
        mapped_owners input image reader seen seen_count module hash toolchain provenance nm
        count direct iter s).entry q = ok (res, rest)) :
    parse.artifact.io.bootstrap.read_module_loop0
      mapped_owners input image reader seen seen_count module hash toolchain provenance nm
      count direct iter s = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module_loop0.recovers
      mapped_owners input image reader seen seen_count module hash toolchain provenance nm
      count direct iter s)
    (read_module_loop0_post ⟨hord, hni⟩).agree hrun hq

private theorem read_module_post {own : Option InputId} {input : parse.Input}
    {image : flat.Image} {reader : parse.artifact.wire.Reader}
    {mapped_owners : Slice U32} {seen : Slice U64} {seen_count : Usize}
    {modIdx : U32} {hash toolchain : Array U8 32#usize} {prov : parse.artifact.manifest.Provenance}
    (hv : ViewsBootOK input.views) :
    AgreePost own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module input image reader mapped_owners
          seen seen_count modIdx hash toolchain prov).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module input image reader mapped_owners
          seen seen_count modIdx hash toolchain prov).entry)
      (fun out => ViewsBootOK out.2.1.views ∧ out.2.1.env = input.env ∧ out.2.1.t = input.t) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module.eq_body]
  refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun rTxt _ => ?_
  cases rTxt.1 with
  | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩
  | Ok _ =>
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.bind (AgreePost.lift fun _ _ => trivial) fun rCnt _ => ?_
    cases rCnt.1 with
    | Err _ => exact AgreePost.lift fun out h => by cases Result.ok_injective h; exact ⟨hv, rfl, rfl⟩
    | Ok _ =>
      refine AgreePost.bind (read_module_loop0_post hv) fun s hs =>
        AgreePost.lift fun out h => by
          cases s <;> (cases Result.ok_injective h; exact hs)

/-- A returning legal-reply Twin run of `parse.artifact.io.bootstrap.read_module` agrees with the
extracted source equation. -/
theorem parse.artifact.io.bootstrap.read_module_src
    {input : parse.Input} {image : flat.Image} {reader : parse.artifact.wire.Reader}
    {mapped_owners : Slice U32} {seen : Slice U64} {seen_count : Usize}
    {module : U32} {hash toolchain : Array U8 32#usize}
    {provenance : parse.artifact.manifest.Provenance}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : (core.result.Result parse.artifact.Installed (error_ast.Error error.Diagnostic)) ×
      parse.Input × parse.artifact.wire.Reader × Slice U64 × Usize}
    (hord : ∀ fm, input.views.ordinals_by_name.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module
        input image reader mapped_owners seen seen_count module hash toolchain provenance).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module
        input image reader mapped_owners seen seen_count module hash toolchain provenance).entry q =
      ok (res, rest)) :
    parse.artifact.io.bootstrap.read_module
      input image reader mapped_owners seen seen_count module hash toolchain provenance = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.read_module.recovers
      input image reader mapped_owners seen seen_count module hash toolchain provenance)
    (read_module_post ⟨hord, hni⟩).agree hrun hq

private theorem decode_bootstrap_registry_loop0_loop0_agree {own : Option InputId}
    {sections : Slice (U32 × Array U8 32#usize)}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {input : parse.Input} {image : flat.Image} {toolchain : Array U8 32#usize}
    {bootstrap : Slice U8} {length : Usize} {reader : parse.artifact.wire.Reader}
    {val : Usize} {r : parse.artifact.wire.Reader} {pad val1 owners_start : Usize}
    {val2 : Slice U8} {r1 : core.ops.range.Range Usize} {mapped_owners : Slice U32}
    {declaration_records : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U32)}
    {seen : alloc.vec.Vec U64} {seen_count : Usize}
    {s s1 : Slice U8} {i i1 i2 i3 i4 : Usize}
    {s2 s3 s4 s5 s6 val3 s7 s8 s9 : Slice U8} {s10 : Slice U32} {s11 : Slice U8}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hv : ViewsBootOK input.views) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
          sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
          val2 r1 mapped_owners declaration_records seen seen_count s s1 i i1 i2 i3 i4
          s2 s3 s4 s5 s6 val3 s7 s8 s9 s10 s11).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
          sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
          val2 r1 mapped_owners declaration_records seen seen_count s s1 i i1 i2 i3 i4
          s2 s3 s4 s5 s6 val3 s7 s8 s9 s10 s11).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0.eq_body]
  refine (AgreePost.mutual
    (Inv := fun _ st => ViewsBootOK st.2.2.1.views ∧ st.2.2.1.env = input.env ∧ st.2.2.1.t = input.t)
    (Post := fun _ _ _ => True) ?_ ⟨hv, rfl, rfl⟩).agree
  intro idx st calls oracle hst; cases idx
  obtain ⟨hvSt, henvSt, htSt⟩ := hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
  cases a.1 with
  | none =>
    refine AgreePost.mdite (fun _ => AgreePost.mlift fun _ _ => trivial) fun _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.membed (finish_bootstrap_declarations_post
      (henvSt ▸ hdecls) (henvSt ▸ hnameMap) hvSt)) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree bootstrap_layout_matches_agree))
      fun _ _ => ?_
    exact AgreePost.mlift fun _ _ => trivial
  | some _ =>
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a1 _ => ?_
    refine AgreePost.mbind (P := fun s => match s with
        | Sum.inl _ => True
        | Sum.inr p => match p with
          | Sum.inl t => ViewsBootOK t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t
          | Sum.inr _ => True) ?_ fun s hs => ?_
    · cases a1.1 with
      | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
      | Ok _ =>
        refine AgreePost.mbind (P := fun s => match s with
            | Sum.inl _ => True
            | Sum.inr s15 => match s15 with
              | Sum.inl t => ViewsBootOK t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t
              | Sum.inr _ => True) ?_ fun s hs => AgreePost.mlift fun out h => by
          obtain ⟨s14, hs14, h⟩ := bind_eq_ok h
          cases s with
          | inl _ =>
            obtain ⟨_, _, hs14⟩ := bind_eq_ok hs14
            cases Result.ok_injective hs14
            cases Result.ok_injective h; trivial
          | inr s15 =>
            cases s15 with
            | inl _ =>
              cases Result.ok_injective hs14
              cases Result.ok_injective h; exact hs
            | inr s16 =>
              cases s16 with
              | inl _ =>
                cases Result.ok_injective hs14
                cases Result.ok_injective h; trivial
              | inr _ =>
                cases Result.ok_injective hs14
                cases Result.ok_injective h; trivial
        refine AgreePost.mdite (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial) fun _ => ?_
        refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a3 _ => ?_
        cases a3.1 with
        | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
        | Ok _ =>
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
          refine AgreePost.mdite (fun _ => AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial) fun _ => ?_
          refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a6 _ => ?_
          refine AgreePost.mbind (P := fun s => match s with
              | Sum.inl _ => True
              | Sum.inr s16 => match s16 with
                | Sum.inl t => ViewsBootOK t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t
                | Sum.inr _ => True) ?_ fun s14 hs14 => ?_
          · cases a6.1 with
            | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
            | Ok _ =>
              refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun s15 _ => ?_
              cases s15 with
              | inr _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
              | inl _ =>
                refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                refine AgreePost.mbind (AgreePost.membed (read_module_post hvSt))
                  fun aRM ⟨hvRM, henvRM, htRM⟩ => ?_
                cases aRM.1 with
                | Err _ => exact AgreePost.mlift fun out h => by cases Result.ok_injective h; trivial
                | Ok _ =>
                  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
                  refine AgreePost.mbind (AgreePost.membed (AgreePost.of_agree mapInsert_i4233408301_L006_3_agree))
                    fun _ _ => ?_
                  exact AgreePost.mlift fun out h => by
                    cases Result.ok_injective h
                    exact ⟨hvRM, henvRM.trans henvSt, htRM.trans htSt⟩
          · exact AgreePost.mlift fun out h => by
              obtain ⟨s15, hs15, h⟩ := bind_eq_ok h
              cases s14 with
              | inl _ =>
                cases Result.ok_injective hs15
                cases Result.ok_injective h; trivial
              | inr s16 =>
                cases s16 with
                | inl _ =>
                  cases Result.ok_injective hs15
                  cases Result.ok_injective h; exact hs14
                | inr _ =>
                  cases Result.ok_injective hs15
                  cases Result.ok_injective h; trivial
    · refine AgreePost.mbind (P := fun s' => match s' with
          | Sum.inl _ => True
          | Sum.inr t => ViewsBootOK t.1.views ∧ t.1.env = input.env ∧ t.1.t = input.t)
        (AgreePost.mlift fun out h => by
          cases s with
          | inl _ => cases Result.ok_injective h; trivial
          | inr s14 =>
            cases s14 with
            | inl _ => cases Result.ok_injective h; exact hs
            | inr _ => cases Result.ok_injective h; trivial)
        fun s' hs' => ?_
      cases s' with
      | inl _ => exact AgreePost.mlift fun _ _ => trivial
      | inr _ => exact AgreePost.mcall (oracle () _) hs'

/-- A returning legal-reply Twin run of
`parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0` agrees with the extracted
source equation. -/
theorem parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0_src
    {sections : Slice (U32 × Array U8 32#usize)}
    {iter : core.slice.iter.Iter (U32 × Array U8 32#usize)}
    {input : parse.Input} {image : flat.Image} {toolchain : Array U8 32#usize}
    {bootstrap : Slice U8} {length : Usize} {reader : parse.artifact.wire.Reader}
    {val : Usize} {r : parse.artifact.wire.Reader} {pad val1 owners_start : Usize}
    {val2 : Slice U8} {r1 : core.ops.range.Range Usize} {mapped_owners : Slice U32}
    {declaration_records : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U32)}
    {seen : alloc.vec.Vec U64} {seen_count : Usize}
    {s s1 : Slice U8} {i i1 i2 i3 i4 : Usize}
    {s2 s3 s4 s5 s6 val3 s7 s8 s9 : Slice U8} {s10 : Slice U32} {s11 : Slice U8}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : _root_.Sum
      ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)
      (_root_.Sum
        ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)
        (error_ast.Error error.Diagnostic × parse.Input))}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hord : ∀ fm, input.views.ordinals_by_name.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
        sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
        val2 r1 mapped_owners declaration_records seen seen_count s s1 i i1 i2 i3 i4
        s2 s3 s4 s5 s6 val3 s7 s8 s9 s10 s11).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
        sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
        val2 r1 mapped_owners declaration_records seen seen_count s s1 i i1 i2 i3 i4
        s2 s3 s4 s5 s6 val3 s7 s8 s9 s10 s11).entry q = ok (res, rest)) :
    parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0
      sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
      val2 r1 mapped_owners declaration_records seen seen_count s s1 i i1 i2 i3 i4
      s2 s3 s4 s5 s6 val3 s7 s8 s9 s10 s11 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_loop0.recovers
      sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
      val2 r1 mapped_owners declaration_records seen seen_count s s1 i i1 i2 i3 i4
      s2 s3 s4 s5 s6 val3 s7 s8 s9 s10 s11)
    (decode_bootstrap_registry_loop0_loop0_agree hdecls hnameMap ⟨hord, hni⟩) hrun hq

private theorem decode_bootstrap_registry_loop0_agree {own : Option InputId}
    {sections : Slice (U32 × Array U8 32#usize)}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {input : parse.Input} {image : flat.Image} {toolchain : Array U8 32#usize}
    {bootstrap : Slice U8} {length : Usize} {reader : parse.artifact.wire.Reader}
    {val : Usize} {r : parse.artifact.wire.Reader} {pad val1 owners_start : Usize}
    {val2 : Slice U8} {r1 : core.ops.range.Range Usize} {mapped_owners : Slice U32}
    {declaration_records : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U32)}
    {s s1 : Slice U8} {i i1 i2 i3 i4 : Usize}
    {s2 s3 s4 s5 s6 val3 s7 s8 : Slice U8} {s9 : Slice U32}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hv : ViewsBootOK input.views) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0
          sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
          val2 r1 mapped_owners declaration_records s s1 i i1 i2 i3 i4
          s2 s3 s4 s5 s6 val3 s7 s8 s9).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0
          sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
          val2 r1 mapped_owners declaration_records s s1 i i1 i2 i3 i4
          s2 s3 s4 s5 s6 val3 s7 s8 s9).entry) := by
  rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0.eq_body]
  refine (AgreePost.mutualUnit (Q := fun _ => True) (fun st => st.2.2.1 = input) ?_ rfl).agree
  intro st calls oracle hst
  rcases st with ⟨_, _, inp, _⟩
  dsimp only at hst
  subst hst
  refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun a _ => ?_
  cases a.1 with
  | some _ =>
    refine AgreePost.mdite (fun _ => AgreePost.mcall (oracle _) rfl) fun _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    exact AgreePost.mdite (fun _ => AgreePost.mcall (oracle _) rfl)
      (fun _ => AgreePost.mlift fun _ _ => trivial)
  | none =>
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mdite (fun _ => AgreePost.mlift fun _ _ => trivial) fun _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind (AgreePost.mlift fun _ _ => trivial) fun _ _ => ?_
    refine AgreePost.mbind
      (AgreePost.membed (AgreePost.of_agree
        (decode_bootstrap_registry_loop0_loop0_agree hdecls hnameMap hv)))
      fun _ _ => AgreePost.mlift fun _ _ => trivial

/-- A returning legal-reply Twin run of
`parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0` agrees with the extracted source
equation. -/
theorem parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0_src
    {sections : Slice (U32 × Array U8 32#usize)}
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)}
    {input : parse.Input} {image : flat.Image} {toolchain : Array U8 32#usize}
    {bootstrap : Slice U8} {length : Usize} {reader : parse.artifact.wire.Reader}
    {val : Usize} {r : parse.artifact.wire.Reader} {pad val1 owners_start : Usize}
    {val2 : Slice U8} {r1 : core.ops.range.Range Usize} {mapped_owners : Slice U32}
    {declaration_records : core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U32)}
    {s s1 : Slice U8} {i i1 i2 i3 i4 : Usize}
    {s2 s3 s4 s5 s6 val3 s7 s8 : Slice U8} {s9 : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : _root_.Sum (error_ast.Error error.Diagnostic)
      (_root_.Sum
        ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)
        ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input))}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hord : ∀ fm, input.views.ordinals_by_name.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0
        sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
        val2 r1 mapped_owners declaration_records s s1 i i1 i2 i3 i4
        s2 s3 s4 s5 s6 val3 s7 s8 s9).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0
        sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
        val2 r1 mapped_owners declaration_records s s1 i i1 i2 i3 i4
        s2 s3 s4 s5 s6 val3 s7 s8 s9).entry q = ok (res, rest)) :
    parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0
      sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
      val2 r1 mapped_owners declaration_records s s1 i i1 i2 i3 i4
      s2 s3 s4 s5 s6 val3 s7 s8 s9 = ok res :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry_loop0.recovers
      sections iter input image toolchain bootstrap length reader val r pad val1 owners_start
      val2 r1 mapped_owners declaration_records s s1 i i1 i2 i3 i4
      s2 s3 s4 s5 s6 val3 s7 s8 s9)
    (decode_bootstrap_registry_loop0_agree hdecls hnameMap ⟨hord, hni⟩) hrun hq

/-- A returning legal-reply Twin run of `parse.artifact.io.bootstrap.decode_bootstrap_registry`
agrees with the extracted source equation. -/
theorem parse.artifact.io.bootstrap.decode_bootstrap_registry_src {input : parse.Input}
    {image : flat.Image} {sections : Slice (U32 × Array U8 32#usize)}
    {toolchain : Array U8 32#usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnameMap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hord : ∀ fm, input.views.ordinals_by_name.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hni : ∀ fm, input.views.native_indices.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).eval
      (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).entry q =
      ok (res, rest)) :
    parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain = ok res := by
  have hAgree : PureReplyAgreement own
      ((Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).eval
       (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry input image sections toolchain).entry) := by
    rw [Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry.eq_body]
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
    refine PrefixAgreement.bind PrefixAgreement.lift fun a2 _ _ _ => ?_
    cases a2.1 with
    | Err _ => exact PrefixAgreement.lift
    | Ok _ =>
      refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
      refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
      refine PrefixAgreement.bind PrefixAgreement.lift fun a5 _ _ _ => ?_
      cases a5.1 with
      | Err _ => exact PrefixAgreement.lift
      | Ok _ =>
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
        refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
        refine PrefixAgreement.bind PrefixAgreement.lift fun a9 _ _ _ => ?_
        cases a9.1 with
        | Err _ => exact PrefixAgreement.lift
        | Ok _ =>
          refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
          refine PrefixAgreement.bind PrefixAgreement.lift fun a13 _ _ _ => ?_
          cases a13.1 with
          | Err _ => exact PrefixAgreement.lift
          | Ok _ =>
            iterate 6 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
            refine PrefixAgreement.bind PrefixAgreement.lift fun a21 _ _ _ => ?_
            cases a21.1 with
            | Err _ => exact PrefixAgreement.lift
            | Ok _ =>
              iterate 2 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
              refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
              refine PrefixAgreement.bind PrefixAgreement.lift fun a26 _ _ _ => ?_
              cases a26.1 with
              | Err _ => exact PrefixAgreement.lift
              | Ok _ =>
                refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
                iterate 3 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                refine PrefixAgreement.bind PrefixAgreement.lift fun a32 _ _ _ => ?_
                cases a32.1 with
                | Err _ => exact PrefixAgreement.lift
                | Ok _ =>
                  iterate 8 refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
                  exact PrefixAgreement.bind
                    (decode_bootstrap_registry_loop0_agree hdecls hnameMap ⟨hord, hni⟩)
                    fun _ _ _ _ => PrefixAgreement.lift
  exact PrefixAgreement.source_eq
    (Twin.Body.Kernel.parse.artifact.io.bootstrap.decode_bootstrap_registry.recovers input image sections toolchain)
    hAgree hrun hq

end Leap.Host.Transfer

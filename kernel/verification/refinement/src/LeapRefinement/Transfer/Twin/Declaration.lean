module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Synthetic

/-! Transfers for the `declaration` sources. `Input::valid_name` reads the names arena through
`Arena::try_get` (`Environment::impl::names` is `ok self.names`). -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `declaration::Input::declare`'s `call_mut` closure on a cursor of legal replies
gives the source equation. The closure looks up the argument in the captured declaration map and returns
the answer with the captured closure. -/
theorem declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_src
    {c : declaration.Input.declare.closure} {tupled_args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × declaration.Input.declare.closure}
    (hfm : ∀ m, env.Environment.impl.decls c = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c tupled_args).entry q = ok (r, rest)) :
    declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_body] at h
  unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
  obtain ⟨m1, hm, h⟩ := body_bind_lift_ok h
  rw [hm, bind_ok]
  obtain ⟨_, _, hc, h⟩ := body_bind_ok h
  rw [Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
    (hfm m1 hm) hq hc, bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `root_declaration`'s `call_mut` closure on a cursor of legal replies gives the
source equation. The closure tests whether the argument is a protected synthetic name in the captured
environment via `synthetic.is_protected`. -/
theorem
    declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut_src
    {c : declaration.Input.root_declaration.closure} {tupled_args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × declaration.Input.root_declaration.closure}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.env.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut c tupled_args).entry q = ok (r, rest)) :
    declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut.eq_body] at h
  unfold declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut
  obtain ⟨b, mid, hp, h⟩ := body_bind_ok h
  rw [synthetic.is_protected_src hnames hq hp, bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `StdModel.find` over the `root_declaration` predicate closure on a cursor of legal
replies gives the source equation. -/
theorem StdModel.find.i4241392998_src {self : core.slice.iter.Iter U32}
    {p : declaration.Input.root_declaration.closure} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option U32 × core.slice.iter.Iter U32}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.env.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.StdModel.find.i4241392998.LeapRefinement.Host.Twin.Bodies.L003_0 self p).eval
      (Leap.Host.Twin.Body.StdModel.find.i4241392998.LeapRefinement.Host.Twin.Bodies.L003_0 self p).entry q = ok (r, rest)) :
    StdModel.find (core.iter.traits.iterator.IteratorSliceIter U32)
      declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool self p = ok r := by
  rw [Leap.Host.Twin.Body.StdModel.find.i4241392998.LeapRefinement.Host.Twin.Bodies.L003_0.eq_body] at h
  have hmain : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.env.names.base →
      AllReplies (LegalReply pureClosures own) q →
      StdModel.find (core.iter.traits.iterator.IteratorSliceIter U32)
        declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool self p = ok r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (x : core.slice.iter.Iter U32 × declaration.Input.root_declaration.closure)
        (q' : Cursor pureSignature) (r' : Option U32 × core.slice.iter.Iter U32) _ =>
        FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord x.2.env.names.base →
        AllReplies (LegalReply pureClosures own) q' →
        StdModel.find (core.iter.traits.iterator.IteratorSliceIter U32)
          declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool x.1 x.2 = ok r')
      _ ?_ () (self, p) q r rest h
    intro _ ⟨it', p'⟩ _ ih q' r' mid' hrun hnames' hq'
    dsimp only at hrun hnames' ⊢
    obtain ⟨⟨item, self_it⟩, ha, hrun⟩ := bind_lift_ok hrun
    unfold StdModel.find
    have ha' : (core.iter.traits.iterator.IteratorSliceIter U32).next it' = ok (item, self_it) := ha
    rw [ha', bind_ok]
    dsimp only at hrun ⊢
    cases item with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      obtain ⟨a1, mid1, hcm, hrun⟩ := bind_body_ok hrun
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hcm
      have hq1 := allReplies_suffix (hu1 ▸ hq')
      have hcm' : declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut p' val = ok a1 :=
        declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut_src hnames' hq' hcm
      have ha12 : a1.2 = p' := by
        unfold declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut at hcm'
        obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
        exact (Prod.mk.inj (Result.ok_injective hcm')).2.symm
      change (declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool.call_mut p' val >>=
        fun (keep, p1) => if keep = true then ok (some val, self_it)
          else StdModel.find (core.iter.traits.iterator.IteratorSliceIter U32)
            declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool self_it p1) = ok r'
      rw [hcm', Aeneas.Std.bind_tc_ok]
      dsimp only
      by_cases hb : a1.1 = true
      · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
        simp only [hb, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hrun).1
      · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih () (self_it, a1.2) mid1 r' mid' (MBody.evalWith_call_ok hrun) (ha12 ▸ hnames') hq1
  exact hmain hnames hq

end Leap.Host.Transfer

end

module

public import LeapRefinement.Transfer.Twin.DeclarationM4
public import LeapRefinement.Transfer.Twin.FixedInputReplay
public import LeapRefinement.Transfer.Twin.ParseInstallM4
public import LeapRefinement.Transfer.Twin.ParseViewNames
public import LeapRefinement.Transfer.Twin.ParseViews
public import LeapRefinement.Transfer.Twin.ProjectionReplay
public meta import Lean
meta import LeapRefinement.Transfer.Derive

/-! Source equations for the front checks of an inductive block. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Refinement.Terms
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- `reserved_recursor_names_loop` interns `n.rec` for each remaining former name; a legal twin run is the source's
result. -/
theorem inductive.reserved_recursor_names_loop_src {iter : core.slice.iter.Iter U32} {input : parse.Input}
    {recnames : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : alloc.vec.Vec U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop iter input recnames).entry q =
        ok (r, rest)) :
    inductive.reserved_recursor_names_loop iter input recnames = ok r := by
  have hn : NameBasesOK input.env := ⟨hnames, hkeys, hintern, hmap⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (NameBasesOK input.env → AllReplies (LegalReply pureClosures own) q →
        inductive.reserved_recursor_names_loop iter input recnames = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : core.slice.iter.Iter U32 × parse.Input × alloc.vec.Vec U32)
        (q : Cursor pureSignature) (w : alloc.vec.Vec U32 × parse.Input) (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (NameBasesOK p.2.1.env → AllReplies (LegalReply pureClosures own) q →
            inductive.reserved_recursor_names_loop p.1 p.2.1 p.2.2 = ok w)) _
      ?_ () (iter, input, recnames) q r rest h
    intro _ ⟨it, inp, acc⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro hn' hq'
    dsimp only at hn' hrun ⊢
    rw [inductive.reserved_recursor_names_loop]
    obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
    rw [hnext, bind_ok]
    cases o with
    | none =>
      exact (MBody.evalWith_lift_ok hrun).1
    | some n =>
      dsimp only at hrun ⊢
      obtain ⟨⟨i, e⟩, mid1, nameRun, hrun⟩ := bind_body_ok hrun
      obtain ⟨hn1, hn2, hn3, hn4⟩ := hn'
      have nameEq := env.Environment.str_name_src hn1 hn2 hn3 hn4 hq' nameRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ nameRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := by
        rw [hpre1] at hq'; exact allReplies_suffix hq'
      obtain ⟨acc1, hpush, hrun⟩ := bind_lift_ok hrun
      have hcall1 := MBody.evalWith_call_ok hrun
      have frame := str_name_backing nameEq
      obtain ⟨m1, m2, m3, m4⟩ := nameBacking_reads (after := e) (before := inp.env) frame hn1 hn2 hn3 hn4
      have hrec := (hcall () _ _ _ _ hcall1).2 ⟨m1, m2, m3, m4⟩ hq1
      simp [nameEq, hpush]
      exact hrec
  exact key.2 hn hq

/-- `reserved_recursor_names` (`inductive.rs:1014-1020`): a legal twin run is the source's result. -/
theorem inductive.reserved_recursor_names_src {input : parse.Input} {names : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : alloc.vec.Vec U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hintern : ∀ fm, input.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names input names).entry q = ok (r, rest)) :
    inductive.reserved_recursor_names input names = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserved_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.reserved_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.reserved_recursor_names_loop_src hnames hkeys hintern hmap hq h

/-- The reads of `Environment::taken`: the flat declaration map and the name keys. -/
def TakenReadsOK (ev : env.Environment) : Prop :=
  (∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
  FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base

/-- `check_recursor_names_loop` refuses a primary recursor name that is taken, submitted or a constructor's; a legal
twin run is the source's result. -/
theorem inductive.check_recursor_names_loop_src {names : Slice U32} {ctors : Slice inductive.Ctor}
    {iter : core.slice.iter.Iter U32} {input : parse.Input} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop names ctors iter input).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names_loop names ctors iter input = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names_loop.eq_body] at h
  have key : (∃ used, q = used ++ rest) ∧
      (TakenReadsOK input.env → AllReplies (LegalReply pureClosures own) q →
        inductive.check_recursor_names_loop names ctors iter input = ok r) := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit)
        (p : Slice U32 × Slice inductive.Ctor × core.slice.iter.Iter U32 × parse.Input)
        (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
        (mid : Cursor pureSignature) =>
        (∃ used, q = used ++ mid) ∧
          (TakenReadsOK p.2.2.2.env → AllReplies (LegalReply pureClosures own) q →
            inductive.check_recursor_names_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
      ?_ () (names, ctors, iter, input) q r rest h
    intro _ ⟨ns, cs, it, inp⟩ callCore hcall q0 w0 mid0 hrun
    obtain ⟨used, hused⟩ := member_prefix
      (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
    refine ⟨⟨used, hused⟩, ?_⟩
    intro ht' hq'
    dsimp only at ht' hrun ⊢
    rw [inductive.check_recursor_names_loop]
    obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
    rw [hnext, bind_ok]
    cases o with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some n =>
      dsimp only at hrun
      obtain ⟨taken, mid1, takenRun, hrun⟩ := bind_body_ok hrun
      have takenEq := env.Environment.taken_src ht'.1 ht'.2 hq' takenRun
      obtain ⟨pre1, hpre1⟩ := body_prefix _ _ takenRun
      have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
      by_cases ht1 : taken = true
      · replace hrun := (evalWith_dite_pos ht1).symm.trans hrun
        simp [takenEq, ht1]
        exact (MBody.evalWith_lift_ok hrun).1
      · replace hrun := (evalWith_dite_neg ht1).symm.trans hrun
        obtain ⟨b1, hb1, hrun⟩ := bind_lift_ok hrun
        by_cases hb : b1 = true
        · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
          simp [takenEq, ht1, hb1, hb]
          exact (MBody.evalWith_lift_ok hrun).1
        · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
          obtain ⟨i, hi, hrun⟩ := bind_lift_ok hrun
          obtain ⟨⟨b2, it2⟩, hb2, hrun⟩ := bind_lift_ok hrun
          by_cases hc : b2 = true
          · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
            simp [takenEq, ht1, hb1, hb, hi, hb2, hc]
            exact (MBody.evalWith_lift_ok hrun).1
          · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 ht' hq1
            simp [takenEq, ht1, hb1, hb, hi, hb2, hc]
            exact hrec
  exact key.2 ht hq

/-- `check_recursor_names` (`inductive.rs:1021-1036`): a legal twin run is the source's result. -/
theorem inductive.check_recursor_names_src {input : parse.Input} {recnames names : Slice U32}
    {ctors : Slice inductive.Ctor} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names input recnames names ctors).entry q =
        ok (r, rest)) :
    inductive.check_recursor_names input recnames names ctors = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_recursor_names.eq_body] at h
  obtain ⟨iter, iterEq, h⟩ := body_bind_lift_ok h
  unfold inductive.check_recursor_names
  rw [iterEq, bind_ok]
  exact inductive.check_recursor_names_loop_src hdecls hkeys hq h

/-- `reserve_names_loop` inserts each submitted name into the used set until a name is taken or repeated; a legal
twin run is the source's result, and a stop at a name returns the input it was given. -/
private theorem reserve_names_loop_src_input
    {iter : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2)}
    {input : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (parse.Input × U32)}
    (ht : TakenReadsOK input.env)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).entry q = ok (r, rest)) :
    inductive.reserve_names_loop iter input used = ok r ∧ ∀ i n, r = .inr (i, n) → i = input := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2) ×
        parse.Input × std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (q : Cursor pureSignature)
      (w : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
        (parse.Input × U32)) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (TakenReadsOK p.2.1.env → AllReplies (LegalReply pureClosures own) q →
          inductive.reserve_names_loop p.1 p.2.1 p.2.2 = ok w ∧ ∀ i n, w = .inr (i, n) → i = p.2.1)) _
    ?_ () (iter, input, used) q r rest h).2 ht hq
  intro _ ⟨it, inp, us⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro ht' hq'
  dsimp only at ht' hrun ⊢
  rw [inductive.reserve_names_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none =>
    have done := (MBody.evalWith_lift_ok hrun).1
    refine ⟨done, fun i n hw => ?_⟩
    cases (Result.ok_injective done).trans hw
  | some n =>
    dsimp only at hrun
    obtain ⟨taken, mid1, takenRun, hrun⟩ := bind_body_ok hrun
    have takenEq := env.Environment.taken_src ht'.1 ht'.2 hq' takenRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ takenRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    obtain ⟨s, hs, hrun⟩ := bind_lift_ok hrun
    cases s with
    | inl _ =>
      have done := (MBody.evalWith_lift_ok hrun).1
      refine ⟨?_, fun i n' hw => ?_⟩
      · simp [takenEq, hs]
        exact Result.ok_injective done
      · have := (Result.ok_injective done).trans hw
        cases this
        rfl
    | inr t =>
      obtain ⟨i, hs', c⟩ := t
      have same : i = inp := by
        by_cases hb : taken = true
        · simp [hb] at hs
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
          obtain ⟨⟨b1, us1⟩, _, hs⟩ := bind_eq_ok hs
          by_cases hb1 : b1 = true
          · simp only [hb1] at hs
            cases Result.ok_injective hs
            rfl
          · simp [hb1] at hs
      subst same
      obtain ⟨hrec, hin⟩ := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 ht' hq1
      refine ⟨?_, hin⟩
      simp [takenEq, hs]
      exact hrec

/-- `reserve_names_loop`: a legal twin run is the source's result. -/
theorem inductive.reserve_names_loop_src
    {iter : core.iter.adapters.chain.Chain (core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reserve_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.reserve_names.closure_1))
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Rec) inductive.reserve_names.closure_2)}
    {input : parse.Input}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (parse.Input × U32)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names_loop iter input used).entry q = ok (r, rest)) :
    inductive.reserve_names_loop iter input used = ok r :=
  (reserve_names_loop_src_input ⟨hdecls, hkeys⟩ hq h).1

/-- `reserve_names` (`inductive.rs:942-964`): a legal twin run is the source's result. -/
theorem inductive.reserve_names_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recs : Slice inductive.Rec} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result (std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (error_ast.Error error.Diagnostic)}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord input.env.name_keys.base)
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reserve_names input inds ctors recs).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reserve_names input inds ctors recs).entry q = ok (r, rest)) :
    inductive.reserve_names input inds ctors recs = ok r := by
  have ht : TakenReadsOK input.env := ⟨hdecls, hkeys⟩
  rw [Leap.Host.Twin.Body.Kernel.inductive.reserve_names.eq_body] at h
  obtain ⟨used, hused, h⟩ := body_bind_lift_ok h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
  obtain ⟨m2, hm2, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  obtain ⟨s, mid, loopRun, h⟩ := body_bind_ok h
  obtain ⟨loopEq, loopInput⟩ := reserve_names_loop_src_input ht hq loopRun
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ loopRun
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  unfold inductive.reserve_names
  cases s with
  | inl hs =>
    simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq]
    exact Result.ok_injective (body_lift_ok h).1
  | inr p =>
    obtain ⟨i3, n⟩ := p
    cases loopInput i3 n rfl
    dsimp only at h
    obtain ⟨taken, mid2, takenRun, h⟩ := body_bind_ok h
    have takenEq := env.Environment.taken_src ht.1 ht.2 hq1 takenRun
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ takenRun
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    by_cases hb : taken = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      obtain ⟨i4, hi4, h⟩ := body_bind_lift_ok h
      cases Result.ok_injective (hi4.symm.trans hi)
      obtain ⟨⟨b1, i4'⟩, hb1, h⟩ := body_bind_lift_ok h
      by_cases hb1' : b1 = true
      · replace h := (body_dite_pos hb1').symm.trans h
        simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1']
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hb1').symm.trans h
        obtain ⟨i5, hi5, h⟩ := body_bind_lift_ok h
        cases Result.ok_injective (hi5.symm.trans hi1)
        obtain ⟨f, hf, h⟩ := body_bind_lift_ok h
        obtain ⟨i6, hi6, h⟩ := body_bind_lift_ok h
        by_cases hgt : i6 > 1#usize
        · replace h := (body_dite_pos hgt).symm.trans h
          have hgt' : 1 < (↑i6 : ℕ) := by simpa using hgt
          obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
          have aEq : a = input.env.names := (Result.ok_injective ha).symm
          subst aEq
          obtain ⟨i7, hi7, h⟩ := body_bind_lift_ok h
          obtain ⟨args, mid3, argsRun, h⟩ := body_bind_ok h
          have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
              alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
            arena_index_transfer .ArcStr hnames hq2 argsRun
          simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1', hf, hi6, hgt', ha, hi7, argsEq]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hgt).symm.trans h
          have hgt' : ¬ 1 < (↑i6 : ℕ) := by simpa using hgt
          simp [hused, hi, hm, hi1, hm1, hc, hi2, hm2, hit, loopEq, takenEq, hb, hb1, hb1', hf, hi6, hgt']
          exact (body_lift_ok h).1

/-- `check_block_closed_loop0` checks that each former and constructor type is closed; a legal twin run is the
source's result. -/
theorem inductive.check_block_closed_loop0_src
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_closed.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_closed.closure_1)}
    {input : parse.Input} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))}
    (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0 iter input).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0 iter input).entry q = ok (r, rest)) :
    inductive.check_block_closed_loop0 iter input = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop0.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.check_block_closed.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor) inductive.check_block_closed.closure_1) ×
        parse.Input)
      (q : Cursor pureSignature)
      (w : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.check_block_closed_loop0 p.1 p.2 = ok w)) _
    ?_ () (iter, input) q r rest h).2 rfl hq
  intro _ ⟨it, inp⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst hinp
  rw [inductive.check_block_closed_loop0]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some d =>
    dsimp only at hrun
    obtain ⟨res, mid1, closedRun, hrun⟩ := bind_body_ok hrun
    have closedEq := parse.Input.check_closed_src names packed hq' closedRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ closedRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    cases res with
    | Ok u =>
      have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
      simp [closedEq]
      exact hrec
    | Err e =>
      have done := (MBody.evalWith_lift_ok hrun).1
      simp [closedEq]
      exact Result.ok_injective done

/-- `check_block_closed_loop1_loop0` checks that each recursor rule's RHS is closed; a legal twin run is the
source's result. -/
theorem inductive.check_block_closed_loop1_loop0_src
    {iter : core.slice.iter.Iter env.Rule} {input : parse.Input}
    {recs : alloc.vec.Vec inductive.Rec} {i : U32}
    {v : alloc.vec.Vec U32} {i1 : U32} {i2 i3 i4 i5 : Usize}
    {rules : alloc.vec.Vec env.Rule} {b : Bool} {i6 : U32} {b1 b2 : Bool}
    {o : Option (alloc.sync.Arc env.Identity)} {v1 : alloc.vec.Vec U32}
    {iter1 : core.slice.iter.Iter inductive.Rec}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))}
    (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop1_loop0
        iter input recs i v i1 i2 i3 i4 i5 rules b i6 b1 b2 o v1 iter1).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop1_loop0
        iter input recs i v i1 i2 i3 i4 i5 rules b i6 b1 b2 o v1 iter1).entry q = ok (r, rest)) :
    inductive.check_block_closed_loop1_loop0
      iter input recs i v i1 i2 i3 i4 i5 rules b i6 b1 b2 o v1 iter1 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop1_loop0.eq_body] at h
  let spec : Unit →
      (core.slice.iter.Iter env.Rule × parse.Input × alloc.vec.Vec inductive.Rec × U32 ×
        alloc.vec.Vec U32 × U32 × Usize × Usize × Usize × Usize × alloc.vec.Vec env.Rule ×
        Bool × U32 × Bool × Bool × Option (alloc.sync.Arc env.Identity) × alloc.vec.Vec U32 ×
        core.slice.iter.Iter inductive.Rec) →
      Cursor pureSignature → _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic)) →
      Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.2.1.env.names → ArenaWF p.2.1.t.scope.packed →
      AllReplies (LegalReply pureClosures own) q →
      inductive.check_block_closed_loop1_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_
    () (iter, input, recs, i, v, i1, i2, i3, i4, i5, rules, b, i6, b1, b2, o, v1, iter1)
    q r rest h names packed hq
  intro _ p callCore hcall q0 w0 mid0 hrun names0 packed0 hq0
  obtain ⟨it, inp, rcs, n, ps, ty, j2, j3, j4, j5, rls, fl, j6, fl1, fl2, oid, all, it1⟩ := p
  dsimp only at hrun names0 packed0 ⊢
  rw [inductive.check_block_closed_loop1_loop0]
  obtain ⟨⟨o1, it2⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o1 with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some rule =>
    dsimp only at hrun ⊢
    obtain ⟨res, mid1, closedRun, hrun⟩ := bind_body_ok hrun
    have closedEq := parse.Input.check_closed_src names0 packed0 hq0 closedRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ closedRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq0)
    rw [closedEq, bind_ok]
    cases res with
    | Ok _ =>
      exact hcall () (it2, inp, rcs, n, ps, ty, j2, j3, j4, j5, rls, fl, j6, fl1, fl2, oid, all, it1)
        _ _ _ (MBody.evalWith_call_ok hrun) names0 packed0 hq1
    | Err _ =>
      exact (MBody.evalWith_lift_ok hrun).1

/-- `check_block_closed_loop1` checks that each exported recursor's type and rules are closed; a legal twin
run is the source's result. -/
theorem inductive.check_block_closed_loop1_src
    {iter : core.slice.iter.Iter inductive.Rec} {input : parse.Input}
    {recs : alloc.vec.Vec inductive.Rec} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic))}
    (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop1 iter input recs).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop1 iter input recs).entry q =
        ok (r, rest)) :
    inductive.check_block_closed_loop1 iter input recs = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed_loop1.eq_body] at h
  let spec : Unit →
      (core.slice.iter.Iter inductive.Rec × parse.Input × alloc.vec.Vec inductive.Rec) →
      Cursor pureSignature → _root_.Sum Unit (core.result.Result Unit (error_ast.Error error.Diagnostic)) →
      Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      ArenaWF p.2.1.env.names → ArenaWF p.2.1.t.scope.packed →
      AllReplies (LegalReply pureClosures own) q →
      inductive.check_block_closed_loop1 p.1 p.2.1 p.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, input, recs) q r rest h names packed hq
  intro _ ⟨it, inp, rcs⟩ callCore hcall q0 w0 mid0 hrun names0 packed0 hq0
  dsimp only at hrun names0 packed0 ⊢
  rw [inductive.check_block_closed_loop1]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some rec =>
    dsimp only at hrun ⊢
    obtain ⟨r1, mid1, closedRun, hrun⟩ := bind_body_ok hrun
    have closedEq := parse.Input.check_closed_src names0 packed0 hq0 closedRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ closedRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq0)
    rw [closedEq, bind_ok]
    obtain ⟨s, midS, sRun, hrun⟩ := MBody.evalWith_bind_ok hrun
    cases r1 with
    | Err e =>
      dsimp only at sRun ⊢
      obtain ⟨hs, _⟩ := MBody.evalWith_lift_ok sRun
      cases Result.ok_injective hs
      rw [bind_ok]
      exact (MBody.evalWith_lift_ok hrun).1
    | Ok _ =>
      dsimp only at sRun ⊢
      cases hk : rec.d.kind with
      | Recursor i i1 i2 i3 rules b i4 =>
        rw [hk] at sRun
        dsimp only at sRun ⊢
        obtain ⟨it2, hit2, sRun⟩ := bind_lift_ok sRun
        obtain ⟨s1, mid2, innerRun, sRun⟩ := bind_body_ok sRun
        have innerEq := inductive.check_block_closed_loop1_loop0_src names0 packed0 hq1 innerRun
        obtain ⟨pre2, hpre2⟩ := body_prefix _ _ innerRun
        have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
        rw [hit2, bind_ok, innerEq, bind_ok]
        cases s1 with
        | inl _ =>
          dsimp only at sRun ⊢
          obtain ⟨hs, hmid⟩ := MBody.evalWith_lift_ok sRun
          cases Result.ok_injective hs
          rw [bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          exact hcall () (it1, inp, rcs) _ _ _ (MBody.evalWith_call_ok hrun) names0 packed0 (hmid ▸ hq2)
        | inr r2 =>
          dsimp only at sRun ⊢
          obtain ⟨hs, _⟩ := MBody.evalWith_lift_ok sRun
          cases Result.ok_injective hs
          rw [bind_ok]
          exact (MBody.evalWith_lift_ok hrun).1
      | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _ | Constructor _ _ _ =>
        rw [hk] at sRun
        dsimp only at sRun ⊢
        obtain ⟨hs, hmid⟩ := MBody.evalWith_lift_ok sRun
        cases Result.ok_injective hs
        rw [bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact hcall () (it1, inp, rcs) _ _ _ (MBody.evalWith_call_ok hrun) names0 packed0 (hmid ▸ hq1)

/-- `check_block_closed` (`inductive.rs:821-836`): a legal twin run on either `.Generated` or `.Export`
recursors is the source's result. -/
theorem inductive.check_block_closed_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {records : inductive.BlockRecords} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (names : ArenaWF input.env.names) (packed : ArenaWF input.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors records).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_block_closed input inds ctors records).entry q =
        ok (r, rest)) :
    inductive.check_block_closed input inds ctors records = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_block_closed.eq_body] at h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  obtain ⟨s, mid, loopRun, h⟩ := body_bind_ok h
  have loopEq := inductive.check_block_closed_loop0_src names packed hq loopRun
  obtain ⟨pre0, hpre0⟩ := body_prefix _ _ loopRun
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre0 ▸ hq)
  unfold inductive.check_block_closed
  rw [hi, bind_ok, hm, bind_ok, hi1, bind_ok, hm1, bind_ok, hc, bind_ok, loopEq, bind_ok]
  cases s with
  | inl _ =>
    dsimp only at h ⊢
    cases records with
    | Generated => exact (body_lift_ok h).1
    | Export recs =>
      dsimp only at h ⊢
      obtain ⟨iter1, hiter1, h⟩ := body_bind_lift_ok h
      obtain ⟨s1, _, loop1Run, h⟩ := body_bind_ok h
      have loop1Eq := inductive.check_block_closed_loop1_src names packed hq1 loop1Run
      rw [hiter1, bind_ok, loop1Eq, bind_ok]
      cases s1 with
      | inl _ => exact (body_lift_ok h).1
      | inr _ => exact (body_lift_ok h).1
  | inr _ => exact (body_lift_ok h).1

derive_transfer_source Leap.Host.Transfer.InductiveFront.name_map_get_src
  from Leap.Host.Twin.Body.Kernel.storage.Map.get.i1040473751.LeapRefinement.Host.Twin.Bodies.L000_6
  with "0"

private abbrev LiteralLoopState := Slice U32 × core.slice.iter.Iter Str × env.Environment

private abbrev literalNameMapInvariant (_ : Unit) (state : LiteralLoopState) : Prop :=
  ∀ fm, (alloc.sync.Arc.deref state.2.2.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

theorem inductive.literal_has_occ_loop_src.agreement {names : Slice U32} {iter : core.slice.iter.Iter Str}
    {env1 : env.Environment} {own : Option InputId}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    PureReplyAgreement own ((Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).eval
      (Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).entry) := by
  rw [Twin.Body.Kernel.inductive.literal_has_occ_loop.eq_body]
  refine PrefixAgreement.mutual literalNameMapInvariant ?_ hmap
  intro i state calls oracle
  cases i
  obtain ⟨names, iter, env1⟩ := state
  apply MemberAgreement.introCore
  intro hmap
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro step input middle next legal
  obtain ⟨chosen, remaining⟩ := step
  cases chosen with
  | none => exact PrefixAgreement.mlift
  | some text =>
    apply PrefixAgreement.mbind PrefixAgreement.mlift
    intro map input middle readMap legal
    have mapEq : map = alloc.sync.Arc.deref env1.name_map := by
      simpa only [env.Environment.impl.name_map] using
        (Result.ok_injective (MBody.evalWith_lift_ok readMap).1).symm
    subst map
    apply PrefixAgreement.mbind
      (PrefixAgreement.membed (InductiveFront.name_map_get_src.agreement hmap))
    intro found input middle lookup legal
    cases found with
    | none => exact PrefixAgreement.mcall (oracle _ _) hmap
    | some index =>
      apply PrefixAgreement.mbind PrefixAgreement.mlift
      intro contains input middle compare legal
      apply PrefixAgreement.mdite
      · intro same
        exact PrefixAgreement.mlift
      · intro different
        exact PrefixAgreement.mcall (oracle _ _) hmap

register_transfer_agreement inductive.literal_has_occ_loop_src.agreement
  for Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop

/-- `literal_has_occ_loop` looks each literal's text up in the name map and asks whether the name is one of the
block's; a legal twin run is the source's result. -/
theorem inductive.literal_has_occ_loop_src {names : Slice U32} {iter : core.slice.iter.Iter Str}
    {env1 : env.Environment} {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).eval
      (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ_loop names iter env1).entry q = ok (r, rest)) :
    inductive.literal_has_occ_loop names iter env1 = ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.inductive.literal_has_occ_loop.recovers names iter env1)
    (inductive.literal_has_occ_loop_src.agreement hmap) h hq

derive_transfer_source Leap.Host.Transfer.InductiveFront.literal_has_occ_src
  from Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ
  with "0.2"

/-- `literal_has_occ` (`inductive.rs:205-214`): a legal twin run is the source's result. -/
theorem inductive.literal_has_occ_src {env1 : env.Environment} {literals : Slice Str} {names : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ env1 literals names).eval
      (Leap.Host.Twin.Body.Kernel.inductive.literal_has_occ env1 literals names).entry q = ok (r, rest)) :
    inductive.literal_has_occ env1 literals names = ok r :=
  InductiveFront.literal_has_occ_src hmap hq h

derive_transfer_source Leap.Host.Transfer.InductiveFront.reject_nested_names_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop
  with "1.0.0.0.0" "1.0.0.1.0" "1.1.3.0" "1.1.1.0"

/-- `reject_nested_names_loop` walks the subterms of a type and refuses a constant or projection owner under the
reserved root `_nested`; a legal twin run is the source's result. -/
theorem inductive.reject_nested_names_loop_src {todo : alloc.vec.Vec U32} {input : parse.Input} {nm : U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hkeys : ArenaWF input.env.name_keys) (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop todo input nm seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names_loop todo input nm seen).entry q = ok (r, rest)) :
    inductive.reject_nested_names_loop todo input nm seen = ok r :=
  InductiveFront.reject_nested_names_loop_src hpacked.base hextra.base hkeys.base hnames.base hq h

/-- `reject_nested_names` (`inductive.rs:1097-1132`): a legal twin run is the source's result. -/
theorem inductive.reject_nested_names_src {input : parse.Input} {nm e : U32}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hkeys : ArenaWF input.env.name_keys) (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names input nm e seen todo).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names input nm e seen todo).entry q = ok (r, rest)) :
    inductive.reject_nested_names input nm e seen todo = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_nested_names.eq_body] at h
  obtain ⟨t1, ht1, h⟩ := body_bind_lift_ok h
  obtain ⟨t2, ht2, h⟩ := body_bind_lift_ok h
  unfold inductive.reject_nested_names
  rw [ht1, bind_ok, ht2, bind_ok]
  exact inductive.reject_nested_names_loop_src hpacked hextra hkeys hnames hq h

/-- `reject_block_nested_names_loop` refuses a former or constructor named under `_nested`, a copy name, or a
type mentioning a `_nested` constant; a legal twin run is the source's result. -/
theorem inductive.reject_block_nested_names_loop_src
    {iter : core.iter.adapters.chain.Chain
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reject_block_nested_names.closure)
      (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor)
        inductive.reject_block_nested_names.closure_1)}
    {input : parse.Input}
    {seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {todo : alloc.vec.Vec U32} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF input.t.scope.packed) (extra : ArenaWF input.t.scope.extra)
    (keys : ArenaWF input.env.name_keys) (names : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop iter input seen todo).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop iter input seen todo).entry q =
        ok (r, rest)) :
    inductive.reject_block_nested_names_loop iter input seen todo = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.chain.Chain
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ind) inductive.reject_block_nested_names.closure)
        (core.iter.adapters.map.Map (core.slice.iter.Iter inductive.Ctor)
          inductive.reject_block_nested_names.closure_1) × parse.Input ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × alloc.vec.Vec U32)
      (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.1 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.reject_block_nested_names_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = ok w)) _
    ?_ () (iter, input, seen, todo) q r rest h).2 rfl hq
  clear h
  intro _ ⟨it, inp, sn, td⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst inp
  rw [inductive.reject_block_nested_names_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some d =>
    dsimp only at hrun
    obtain ⟨rooted, mid1, rootRun, hrun⟩ := bind_body_ok hrun
    have rootEq := env.Environment.has_root_src keys hq' rootRun
    obtain ⟨pre1, hpre1⟩ := body_prefix _ _ rootRun
    have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
    by_cases hr : rooted = true
    · replace hrun := (evalWith_dite_pos hr).symm.trans hrun
      obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
      have aEq : a = input.env.names := (Result.ok_injective ha).symm
      subst aEq
      obtain ⟨i7, hi7, hrun⟩ := bind_lift_ok hrun
      obtain ⟨args, mid4, argsRun, hrun⟩ := bind_body_ok hrun
      have argsEq : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names i7 = ok args :=
        arena_index_transfer .ArcStr names.base hq1 argsRun
      have done := (MBody.evalWith_lift_ok hrun).1
      simp only [core.convert.IntoFrom.into] at done ⊢
      simp [rootEq, hr, ha, hi7, argsEq]
      exact done
    · replace hrun := (evalWith_dite_neg hr).symm.trans hrun
      obtain ⟨copy, mid2, copyRun, hrun⟩ := bind_body_ok hrun
      have copyEq := parse.views.Input.reject_copy_name_src keys.base names.base hq1 copyRun
      obtain ⟨pre2, hpre2⟩ := body_prefix _ _ copyRun
      have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
      cases copy with
      | Err err =>
        have done := (MBody.evalWith_lift_ok hrun).1
        simp [rootEq, hr, copyEq]
        exact Result.ok_injective done
      | Ok u =>
        dsimp only at hrun
        obtain ⟨⟨r1, sn1, td1⟩, mid3, nestRun, hrun⟩ := bind_body_ok hrun
        have nestEq := inductive.reject_nested_names_src packed extra keys names hq2 nestRun
        obtain ⟨pre3, hpre3⟩ := body_prefix _ _ nestRun
        have hq3 : AllReplies (LegalReply pureClosures own) mid3 := allReplies_suffix (hpre3 ▸ hq2)
        cases r1 with
        | Ok u' =>
          have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq3
          simp [rootEq, hr, copyEq, nestEq]
          exact hrec
        | Err err =>
          have done := (MBody.evalWith_lift_ok hrun).1
          simp [rootEq, hr, copyEq, nestEq]
          exact Result.ok_injective done

/-- `reject_block_nested_names` (`inductive.rs:997-1012`): a legal twin run is the source's result. -/
theorem inductive.reject_block_nested_names_src {input : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hpacked : ArenaWF input.t.scope.packed) (hextra : ArenaWF input.t.scope.extra)
    (hkeys : ArenaWF input.env.name_keys) (hnames : ArenaWF input.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names input inds ctors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names input inds ctors).entry q = ok (r, rest)) :
    inductive.reject_block_nested_names input inds ctors = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.reject_block_nested_names.eq_body] at h
  obtain ⟨sn, hsn, h⟩ := body_bind_lift_ok h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨c, hc, h⟩ := body_bind_lift_ok h
  unfold inductive.reject_block_nested_names
  rw [hsn, bind_ok, hi, bind_ok, hm, bind_ok, hi1, bind_ok, hm1, bind_ok, hc, bind_ok]
  exact inductive.reject_block_nested_names_loop_src hpacked hextra hkeys hnames hq h

/-- The state of `uniform_loop`. -/
abbrev UniformLoopState :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32) × term.Terms × env.Environment × U32 × Usize ×
    U32 × std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global × U32 ×
    small_args.Arguments × U32 × Bool × scope_backend.Storage × U32 × Bool × Bool × Slice U32

derive_transfer_source Leap.Host.Transfer.InductiveFront.uniform_loop_src
  from Leap.Host.Twin.Body.Kernel.inductive.uniform_loop
  with "1.0.0.0" "1.0.1.0" "2.1.0"

/-- `uniform_loop` checks that each of a constant's leading arguments is the bound variable of the matching
parameter; a legal twin run is the source's result. -/
theorem inductive.uniform_loop_src
    {iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U32)} {t : term.Terms}
    {env1 : env.Environment} {e : U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {f : U32} {args : small_args.Arguments} {n : U32} {empty : Bool} {s : scope_backend.Storage} {n1 : U32}
    {empty1 levelsMatch : Bool} {s1 : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra) (names : ArenaWF env1.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1
        levelsMatch s1).eval
      (Leap.Host.Twin.Body.Kernel.inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1
        levelsMatch s1).entry q = ok (r, rest)) :
    inductive.uniform_loop iter t env1 e np depth seen f args n empty s n1 empty1 levelsMatch s1 = ok r :=
  InductiveFront.uniform_loop_src packed.base extra.base names.base hq h

/-- The state of `uniform`. -/
abbrev UniformState :=
  term.Terms × env.Environment × U32 × Slice U32 × Slice U32 × Usize × U32 ×
    std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev UniformSeen :=
  std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev UniformResult := core.result.Result Unit (error_ast.Error error.Diagnostic) × UniformSeen

private abbrev UniformReads (t : term.Terms) (ev : env.Environment) : Prop :=
  FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base ∧
  FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base ∧
  FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base ∧
  FlatBaseOK PageRecordKind.ArcStr.record ev.names.base ∧
  (∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)

private abbrev uniformInvariant (_ : Unit) (state : UniformState) : Prop :=
  UniformReads state.1 state.2.1

-- Extract the two node dispatches from the generated mutual member.
open Lean Elab Term Meta in
local elab "uniform_fragment% " state:ident spine:ident seen:ident headView:ident node:ident mode:ident : term => do
  let state ← elabTerm state none
  let spine ← elabTerm spine none
  let seen ← elabTerm seen none
  let headView ← elabTerm headView none
  let node ← elabTerm node none
  let mut fields := #[]
  let mut tail := state
  for _ in [:7] do
    fields := fields.push (mkProj ``Prod 0 tail)
    tail := mkProj ``Prod 1 tail
  let equation ← mkAppM ``Twin.Body.Kernel.inductive.uniform.eq_body (fields.push tail)
  let some (_, _, rhs) := (← inferType equation).eq? | throwError "expected the uniform body equation"
  let member := (mkApp2 (rhs.getArg! 4) (mkConst ``Unit.unit) state).headBeta
  let inserted ← mkAppM ``Prod.mk #[mkConst ``Bool.true, seen]
  let choose := (mkApp member.appArg! inserted).headBeta
  let afterInsert := (choose.getArg! 3).bindingBody!
  let afterSpine := (mkApp afterInsert.appArg! spine).headBeta
  let store := mkProj ``term.Terms 0 fields[0]!
  let readHead := (mkApp afterSpine.appArg! store).headBeta
  let compare := (mkApp readHead.appArg! headView).headBeta
  unless compare.isAppOf ``MBody.bind do throwError "expected uniform former check"
  let former := compare.getArg! (compare.getAppNumArgs - 2)
  if mode.getId == `former then return former
  let result := (← inferType former).getAppArgs.back!
  let selected := mkApp3 (mkConst ``Sum.inl [Level.zero, Level.zero])
    result.getAppArgs[0]! result.getAppArgs[1]! seen
  let afterFormer ← whnfCore (mkApp compare.appArg! selected)
  let readNode := (mkApp afterFormer.appArg! store).headBeta
  pure (mkApp readNode.appArg! node).headBeta

private noncomputable def uniformFormer (state : UniformState) (spine : U32 × small_args.Arguments)
    (seen : UniformSeen) (headView : scope_backend.NodeView) :=
  uniform_fragment% state spine seen headView headView former

private noncomputable def uniformSubterms (state : UniformState) (spine : U32 × small_args.Arguments)
    (seen : UniformSeen) (headView node : scope_backend.NodeView) :=
  uniform_fragment% state spine seen headView node subterms

private theorem uniformNameReport_agree {ev : env.Environment} {n : U32}
    {report : alloc.sync.Arc Str → Result (UniformSeen ⊕ UniformResult)} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (names : FlatBaseOK PageRecordKind.ArcStr.record ev.names.base) :
    let body : MBody pureSignature Unit (fun _ => UniformState) (fun _ => UniformResult)
        (UniformSeen ⊕ UniformResult) :=
      (MBody.lift (env.Environment.impl.names ev)).bind fun arena =>
        (MBody.lift (lift (UScalar.cast .Usize n))).bind fun index =>
          (MBody.ofBody (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9
            arena index)).bind fun label =>
            MBody.lift (report label)
    PureReplyAgreement own (body.evalWith calls body.entry) := by
  dsimp only
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro arena input middle view legal
  have arenaEq : arena = ev.names := (Result.ok_injective (MBody.evalWith_lift_ok view).1).symm
  subst arena
  transfer_agreement

private theorem uniformConst_agree {state : UniformState} {spine : U32 × small_args.Arguments}
    {seen : UniformSeen} {n : U32} {empty : Bool} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (reads : UniformReads state.1 state.2.1) :
    PureReplyAgreement own ((uniformFormer state spine seen (.Const n empty)).evalWith calls
      (uniformFormer state spine seen (.Const n empty)).entry) := by
  obtain ⟨t, ev, e, names, levels, np, depth, previous⟩ := state
  obtain ⟨packed, extra, levelArgs, nameBase, nameMap⟩ := reads
  unfold uniformFormer
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro occurs input middle contains legal
  apply PrefixAgreement.mdite
  · intro belongs
    apply PrefixAgreement.mbind PrefixAgreement.mlift
    intro arguments input middle read legal
    apply PrefixAgreement.mdite
    · intro atMost
      apply PrefixAgreement.mbind
      · transfer_agreement
      · intro equalLevels input middle compare legal
        apply PrefixAgreement.mbind PrefixAgreement.mlift
        intro arguments input middle read legal
        apply PrefixAgreement.mdite
        · intro wrongArity
          exact uniformNameReport_agree nameBase
        · intro correctArity
          apply PrefixAgreement.mdite
          · intro correctLevels
            apply PrefixAgreement.mbind PrefixAgreement.mlift
            intro bound input middle cast legal
            apply PrefixAgreement.mdite
            · intro loose
              exact uniformNameReport_agree nameBase
            · intro bound
              transfer_agreement
          · intro wrongLevels
            exact uniformNameReport_agree nameBase
    · intro tooMany
      exact PrefixAgreement.mlift
  · intro foreign
    exact PrefixAgreement.mlift

private theorem uniformFormer_agree {state : UniformState} {spine : U32 × small_args.Arguments}
    {seen : UniformSeen} {headView : scope_backend.NodeView} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (reads : UniformReads state.1 state.2.1) :
    PureReplyAgreement own ((uniformFormer state spine seen headView).evalWith calls
      (uniformFormer state spine seen headView).entry) := by
  cases headView
  case Const n empty => exact uniformConst_agree reads
  all_goals exact PrefixAgreement.mlift

private theorem uniformSubterms_agree {state : UniformState} {spine : U32 × small_args.Arguments}
    {seen : UniformSeen} {headView node : scope_backend.NodeView} {own : Option InputId}
    {calls : Unit → UniformState → Core pureSignature UniformResult}
    (oracle : ∀ i p, CoreSpec (MemberAgreement (Out := fun _ => UniformResult) own uniformInvariant i p) (calls i p))
    (reads : UniformReads state.1 state.2.1) :
    PureReplyAgreement own ((uniformSubterms state spine seen headView node).evalWith calls
      (uniformSubterms state spine seen headView node).entry) := by
  obtain ⟨packed, extra, levelArgs, names, nameMap⟩ := reads
  unfold uniformSubterms
  transfer_agreement

theorem inductive.uniform_src.agreement {t : term.Terms} {env1 : env.Environment}
    {e : U32} {names levels : Slice U32} {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId}
    (packed : FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base)
    (extra : FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base)
    (levelArgs : FlatBaseOK PageRecordKind.U32.record t.scope.level_args.base)
    (nameBase : FlatBaseOK PageRecordKind.ArcStr.record env1.names.base)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) :
    PureReplyAgreement own ((Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).eval
      (Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).entry) := by
  rw [Twin.Body.Kernel.inductive.uniform.eq_body]
  refine PrefixAgreement.mutual uniformInvariant ?_ ⟨packed, extra, levelArgs, nameBase, nameMap⟩
  intro i state calls oracle
  cases i
  obtain ⟨t, ev, e, names, levels, np, depth, seen⟩ := state
  apply MemberAgreement.introCore
  intro reads
  have bases := reads
  obtain ⟨packed, extra, levelArgs, nameBase, nameMap⟩ := bases
  apply PrefixAgreement.mbind PrefixAgreement.mlift
  intro inserted input middle insert legal
  apply PrefixAgreement.mdite
  · intro fresh
    apply PrefixAgreement.mbind (PrefixAgreement.membed (term.Terms.spine_src.agreement packed extra))
    intro spine input middle readSpine legal
    apply PrefixAgreement.mbind PrefixAgreement.mlift
    intro store input middle deref legal
    have storeValue : (.ok t.scope : Result scope_backend.Storage) = .ok store :=
      (MBody.evalWith_lift_ok deref).1
    have storeEq := Result.ok_injective storeValue
    subst store
    apply PrefixAgreement.mbind
      (PrefixAgreement.membed (scope_backend.Storage.view_node_flat_src.agreement packed extra))
    intro headView input middle view legal
    apply PrefixAgreement.mbind
      (uniformFormer_agree (state := (t, ev, e, names, levels, np, depth, seen))
        (spine := spine) (seen := inserted.2) (headView := headView) reads)
    intro stage input middle compare legal
    cases stage with
    | inr out => exact PrefixAgreement.mlift
    | inl nextSeen =>
      apply PrefixAgreement.mbind PrefixAgreement.mlift
      intro store input middle deref legal
      have storeValue : (.ok t.scope : Result scope_backend.Storage) = .ok store :=
        (MBody.evalWith_lift_ok deref).1
      have storeEq := Result.ok_injective storeValue
      subst store
      apply PrefixAgreement.mbind
        (PrefixAgreement.membed (scope_backend.Storage.view_node_flat_src.agreement packed extra))
      intro node input middle view legal
      exact uniformSubterms_agree (state := (t, ev, e, names, levels, np, depth, seen))
        (spine := spine) (seen := nextSeen) (headView := headView) (node := node) oracle reads
  · intro known
    exact PrefixAgreement.mlift

register_transfer_agreement inductive.uniform_src.agreement for Leap.Host.Twin.Body.Kernel.inductive.uniform

/-- `uniform` (`inductive.rs:337-397`) checks that the block's own formers occur only applied to the block
parameters and outside literal expansions and projection owners; a legal twin run is the source's result. -/
theorem inductive.uniform_src {t : term.Terms} {env1 : env.Environment} {e : U32} {names levels : Slice U32}
    {np : Usize} {depth : U32}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic) ×
      std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    (packed : ArenaWF t.scope.packed) (extra : ArenaWF t.scope.extra) (levelArgs : ArenaWF t.scope.level_args)
    (hnames : ArenaWF env1.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.uniform t env1 e names levels np depth seen).entry q = ok (r, rest)) :
    inductive.uniform t env1 e names levels np depth seen = ok r :=
  PrefixAgreement.source_eq
    (Twin.Body.Kernel.inductive.uniform.recovers t env1 e names levels np depth seen)
    (inductive.uniform_src.agreement packed.base extra.base levelArgs.base hnames.base hmap) h hq

/-- `check_ctor_params_loop` checks each constructor's safety, universe parameters, parameter count and the
uniform occurrences of the block's formers in its type; a legal twin run is the source's result. -/
theorem inductive.check_ctor_params_loop_src {ps names levels : Slice U32} {iter : core.slice.iter.Iter inductive.Ctor}
    {input : parse.Input} {np : Usize} {unsafe_ : Bool}
    {seen : std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF input.t.scope.packed) (extra : ArenaWF input.t.scope.extra)
    (levelArgs : ArenaWF input.t.scope.level_args) (hnames : ArenaWF input.env.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen).entry
        q = ok (r, rest)) :
    inductive.check_ctor_params_loop ps names levels iter input np unsafe_ seen = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor × parse.Input × Usize × Bool ×
        std.collections.hash.set.HashSet (U32 × U32) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (q : Cursor pureSignature) (w : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        (p.2.2.2.2.1 = input → AllReplies (LegalReply pureClosures own) q →
          inductive.check_ctor_params_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
            p.2.2.2.2.2.2.2 = ok w)) _
    ?_ () (ps, names, levels, iter, input, np, unsafe_, seen) q r rest h).2 rfl hq
  clear h
  intro _ ⟨ps', ns, lv, it, inp, np', us, sn⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro hinp hq'
  dsimp only at hinp hrun ⊢
  subst inp
  rw [inductive.check_ctor_params_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok hrun).1
  | some c =>
    dsimp only at hrun
    by_cases hu : (c.d.unsafe_ != us) = true
    · replace hrun := (evalWith_dite_pos hu).symm.trans hrun
      have huN : ¬ c.d.unsafe_ = us := by simpa using hu
      have done := (MBody.evalWith_lift_ok hrun).1
      simp only [core.convert.IntoFrom.into] at done ⊢
      simp [huN]
      exact done
    · replace hrun := (evalWith_dite_neg hu).symm.trans hrun
      have huN : c.d.unsafe_ = us := by simpa using hu
      obtain ⟨pn, hpn, hrun⟩ := bind_lift_ok hrun
      by_cases hp : pn = true
      · replace hrun := (evalWith_dite_pos hp).symm.trans hrun
        have done := (MBody.evalWith_lift_ok hrun).1
        simp only [core.convert.IntoFrom.into] at done ⊢
        simp [huN, hpn, hp]
        exact done
      · replace hrun := (evalWith_dite_neg hp).symm.trans hrun
        by_cases hc : (c.params != np') = true
        · replace hrun := (evalWith_dite_pos hc).symm.trans hrun
          have hcN : ¬ c.params.val = np'.val := by simpa using hc
          have done := (MBody.evalWith_lift_ok hrun).1
          simp only [core.convert.IntoFrom.into] at done ⊢
          simp [huN, hpn, hp, hcN]
          exact done
        · replace hrun := (evalWith_dite_neg hc).symm.trans hrun
          have hcN : c.params.val = np'.val := by simpa using hc
          obtain ⟨⟨ru, sn1⟩, mid1, uniRun, hrun⟩ := bind_body_ok hrun
          have uniEq := inductive.uniform_src packed extra levelArgs hnames hmap hq' uniRun
          obtain ⟨pre1, hpre1⟩ := body_prefix _ _ uniRun
          have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hpre1 ▸ hq')
          cases ru with
          | Ok u =>
            have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 rfl hq1
            simp [huN, hpn, hp, hcN, uniEq]
            exact hrec
          | Err err =>
            have done := (MBody.evalWith_lift_ok hrun).1
            simp [huN, hpn, hp, hcN, uniEq]
            exact Result.ok_injective done

/-- `check_ctor_params` (`inductive.rs:976-996`): a legal twin run is the source's result. -/
theorem inductive.check_ctor_params_src {input : parse.Input} {ctors : Slice inductive.Ctor} {ps : Slice U32}
    {np : Usize} {names levels : Slice U32} {unsafe_ : Bool} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (packed : ArenaWF input.t.scope.packed) (extra : ArenaWF input.t.scope.extra)
    (levelArgs : ArenaWF input.t.scope.level_args) (hnames : ArenaWF input.env.names)
    (hmap : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params input ctors ps np names levels unsafe_).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params input ctors ps np names levels unsafe_).entry q =
        ok (r, rest)) :
    inductive.check_ctor_params input ctors ps np names levels unsafe_ = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_ctor_params.eq_body] at h
  obtain ⟨sn, hsn, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  unfold inductive.check_ctor_params
  rw [hsn, bind_ok, hit, bind_ok]
  exact inductive.check_ctor_params_loop_src packed extra levelArgs hnames hmap hq h

/-- A returning pure run of `fresh_universe`'s `FnMut` closure on a cursor of legal replies gives the source
equation. The closure is `(env, text)`: it looks the handle up in the names arena and compares the page's text
against the captured one, returning the boolean and the closure unchanged. -/
theorem
    inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut_src
    {c : inductive.fresh_universe.closure} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × inductive.fresh_universe.closure}
    (hb : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.1.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c args).eval
      (Leap.Host.Twin.Body.Kernel.inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c args).entry q =
      ok (r, rest)) :
    inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_body] at h
  unfold inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
  change Std.bind (env.Environment.impl.names c.1) _ = Result.ok r
  obtain ⟨a, h1, h⟩ := body_bind_lift_ok h
  have hnames : a = c.1.names := by
    unfold env.Environment.impl.names at h1
    exact (Result.ok_injective h1).symm
  subst hnames
  rw [h1]
  rw [bind_ok]
  obtain ⟨i, h2, h⟩ := body_bind_lift_ok h
  rw [h2]
  rw [bind_ok]
  obtain ⟨a1, mid, hidx, h⟩ := body_bind_ok h
  have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.1.names i = ok a1 :=
    arena_index_transfer .ArcStr hb hq hidx
  rw [hidx']
  rw [bind_ok]
  exact (body_lift_ok h).1


/-- `check_ctor`'s formatting closure (`inductive.rs:1602-1604`): the captured environment's names arena holds the
constructor's name at the closure's captured index; the rest is pure formatting. -/
theorem inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once_src
    {c : inductive.check_ctor.closure_1} {u : error_ast.Error error.Diagnostic}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : String}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord c.1.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once
        c u).eval
      (Leap.Host.Twin.Body.Kernel.inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once
        c u).entry q = ok (r, rest)) :
    inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once c u = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once.eq_body] at h
  unfold inductive.check_ctor.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticString.call_once
  change Std.bind (env.Environment.impl.names c.1) _ = ok r
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  have haEq : a = c.1.names := (Result.ok_injective ha).symm
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨args, mid, hr, h⟩ := body_bind_ok h
  have hr' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i = ok args :=
    arena_index_transfer .ArcStr (haEq ▸ hw) hq hr
  rw [ha, bind_ok, hi, bind_ok, hr', bind_ok]
  exact (body_lift_ok h).1

/-- `dependencies::check`'s inner loop (`inductive/dependencies.rs:302-311`): on a needed name it reads the
dependent inductive's name and the name itself from the names arena on successive cursors, formats the
source error on a hit, and otherwise recurses with the wrapped index on the unchanged cursor; exhaustion
returns `Sum.inr ()`. -/
theorem inductive.dependencies.check_loop8_loop0_src
    {inds : Slice inductive.Ind} {i : parse.Input} {known : nbe.Known}
    {native_names : Array (Option U32) 5#usize} {string_names : Array (Option U32) 3#usize}
    {character_names : Array (Option U32) 2#usize}
    {dw : inductive.dependencies.DependencyWalk} {i1 : Usize}
    {needed : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {missing : Usize} {names : alloc.vec.Vec U32}
    {seen_names : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {next : Usize} {t t1 t2 : term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum (error_ast.Error error.Diagnostic) Unit}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord i.env.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.dependencies.check_loop8_loop0 inds i known native_names
        string_names character_names dw i1 needed missing names seen_names next t t1 t2).eval
      (Leap.Host.Twin.Body.Kernel.inductive.dependencies.check_loop8_loop0 inds i known native_names
        string_names character_names dw i1 needed missing names seen_names next t t1 t2).entry q =
        ok (r, rest)) :
    inductive.dependencies.check_loop8_loop0 inds i known native_names string_names character_names
      dw i1 needed missing names seen_names next t t1 t2 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.dependencies.check_loop8_loop0.eq_body] at h
  let spec : (i : Unit) →
      (Slice inductive.Ind × parse.Input × nbe.Known × Array (Option U32) 5#usize ×
        Array (Option U32) 3#usize × Array (Option U32) 2#usize ×
        inductive.dependencies.DependencyWalk × Usize ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × Usize ×
        alloc.vec.Vec U32 ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × Usize ×
        term.Terms × term.Terms × term.Terms) →
      Cursor pureSignature → _root_.Sum (error_ast.Error error.Diagnostic) Unit →
      Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord p.2.1.env.names.base →
      AllReplies (LegalReply pureClosures own) q →
      inductive.dependencies.check_loop8_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_
    () (inds, i, known, native_names, string_names, character_names, dw, i1, needed, missing, names,
      seen_names, next, t, t1, t2) q r rest h hw hq
  intro _ p callCore hcall q0 w0 mid0 hrun hw0 hq0
  obtain ⟨ind, inp, kn, nn, sn, cn, dwl, idx, need, miss, nms, seen, nxt, t0, t0', t0''⟩ := p
  dsimp only at hrun hw0 ⊢
  rw [inductive.dependencies.check_loop8_loop0]
  by_cases hlt : idx < nms.len
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    rw [ite_eq_left hlt]
    obtain ⟨«name», hname, hrun⟩ := bind_lift_ok hrun
    rw [hname, bind_ok]
    obtain ⟨b, hb, hrun⟩ := bind_lift_ok hrun
    rw [hb, bind_ok]
    by_cases hbt : b = true
    · replace hrun := (evalWith_dite_pos hbt).symm.trans hrun
      rw [ite_eq_left hbt]
      obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
      have haEq : a = inp.env.names := (Result.ok_injective ha).symm
      obtain ⟨i3, hi3, hrun⟩ := bind_lift_ok hrun
      obtain ⟨i4, hi4, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a1, midA, hrA, hrun⟩ := bind_body_ok hrun
      have hrA' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i4 = ok a1 :=
        arena_index_transfer .ArcStr (haEq ▸ hw0) hq0 hrA
      obtain ⟨pA, hpA⟩ := body_prefix _ _ hrA
      have hqA : AllReplies (LegalReply pureClosures own) midA := allReplies_suffix (hpA ▸ hq0)
      obtain ⟨a2, ha2, hrun⟩ := bind_lift_ok hrun
      have ha2Eq : a2 = a := Result.ok_injective (ha2.symm.trans ha)
      obtain ⟨i5, hi5, hrun⟩ := bind_lift_ok hrun
      obtain ⟨a3, midB, hrB, hrun⟩ := bind_body_ok hrun
      have hrB' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i5 = ok a3 :=
        ha2Eq ▸ arena_index_transfer .ArcStr ((ha2Eq.trans haEq) ▸ hw0) hqA hrB
      rw [ha, bind_ok, hi3, bind_ok, hi4, bind_ok, hrA', bind_ok, bind_ok, hi5, bind_ok, hrB', bind_ok]
      exact (MBody.evalWith_lift_ok hrun).1
    · replace hrun := (evalWith_dite_neg hbt).symm.trans hrun
      rw [ite_eq_right hbt]
      obtain ⟨i3, hi3, hrun⟩ := bind_lift_ok hrun
      rw [hi3, bind_ok]
      exact hcall () (ind, inp, kn, nn, sn, cn, dwl, i3, need, miss, nms, seen, nxt, t0, t0', t0'')
        _ _ _ (MBody.evalWith_call_ok hrun) hw0 hq0
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    rw [ite_eq_right hlt]
    exact (MBody.evalWith_lift_ok hrun).1

private theorem declaration_resolving_loop0_terms :
    ∀ dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out,
      inductive.dependencies.DependencyWalk.declaration_resolving_loop0
        dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 = ok out →
      out.1.terms = dw.terms := by
  partial_induct inductive.dependencies.DependencyWalk.declaration_resolving_loop0
  intro loop ih dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · split at hs
    · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, _, _, _⟩, _, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hrec := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      exact hrec
    · cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

private theorem declaration_resolving_loop1_terms :
    ∀ dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out,
      inductive.dependencies.DependencyWalk.declaration_resolving_loop1
        dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 = ok out →
      out.1.terms = dw.terms := by
  partial_induct inductive.dependencies.DependencyWalk.declaration_resolving_loop1
  intro loop ih dw input d seen needed missing i i1 ctors b b1 i2 all i3 i4 i5 out h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · split at hs
    · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, _, _, _⟩, _, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hrec := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      exact hrec
    · cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

private theorem declaration_resolving_loop2_terms :
    ∀ dw input d seen needed missing i i1 i2 i3 rules b induct i4 out,
      inductive.dependencies.DependencyWalk.declaration_resolving_loop2
        dw input d seen needed missing i i1 i2 i3 rules b induct i4 = ok out →
      out.1.terms = dw.terms := by
  partial_induct inductive.dependencies.DependencyWalk.declaration_resolving_loop2
  intro loop ih dw input d seen needed missing i i1 i2 i3 rules b induct i4 out h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · split at hs
    · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, _, _, _⟩, _, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hrec := ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      exact hrec
    · cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

private theorem declaration_resolving_terms
    {self : inductive.dependencies.DependencyWalk} {input : parse.Input} {d : env.Decl}
    {seen needed : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {missing : Usize}
    {out : inductive.dependencies.DependencyWalk ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × Usize}
    (h : inductive.dependencies.DependencyWalk.declaration_resolving
      self input d seen needed missing = ok out) :
    out.1.terms = self.terms := by
  unfold inductive.dependencies.DependencyWalk.declaration_resolving at h
  obtain ⟨v, _, h⟩ := bind_eq_ok h
  cases hk : d.kind with
  | Axiom | Opaque =>
    rw [hk] at h
    cases Result.ok_injective h
    rfl
  | Definition _ _ =>
    rw [hk] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  | Inductive _ _ _ _ _ _ _ _ _ =>
    rw [hk] at h
    obtain ⟨⟨_, _, _, _, _⟩, h0, h1⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h1
    have ht1 := declaration_resolving_loop1_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1
    have ht0 := declaration_resolving_loop0_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0
    exact ht1.trans ht0
  | Constructor _ _ _ =>
    rw [hk] at h
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    rfl
  | Recursor _ _ _ _ _ _ _ =>
    rw [hk] at h
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    have ht2 := declaration_resolving_loop2_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    exact ht2
  | Quot _ =>
    rw [hk] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨o1, _, h⟩ := bind_eq_ok h
        cases o1 with
        | none =>
          cases Result.ok_injective h
          rfl
        | some _ =>
          obtain ⟨⟨_, _, _, _⟩, _, h⟩ := bind_eq_ok h
          simp only [Aeneas.Std.uncurry_apply_pair] at h
          cases Result.ok_injective h
          rfl
      · cases Result.ok_injective h
        rfl
    · cases Result.ok_injective h
      rfl

private theorem expressions_resolving_loop_terms :
    ∀ dw seen needed missing out,
      inductive.dependencies.DependencyWalk.expressions_resolving_loop dw seen needed missing = ok out →
      out.1.terms = dw.terms := by
  partial_induct inductive.dependencies.DependencyWalk.expressions_resolving_loop
  intro loop ih dw seen needed missing out h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  split at hs
  · obtain ⟨⟨o, _⟩, _, hs⟩ := bind_eq_ok hs
    simp only [Aeneas.Std.uncurry_apply_pair] at hs
    cases o with
    | none =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
      simp only [Aeneas.Std.uncurry_apply_pair] at hs
      split at hs
      · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨_, _, _, _, _, _⟩, _, hs⟩ := bind_eq_ok hs
        simp only [Aeneas.Std.uncurry_apply_pair] at hs
        cases Result.ok_injective hs
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have hrec := ih _ _ _ _ _ h
        exact hrec
      · cases Result.ok_injective hs
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have hrec := ih _ _ _ _ _ h
        exact hrec
  · cases Result.ok_injective hs
    cases Result.ok_injective h
    rfl

/-- `dependencies::check`'s outer resolution loop (`inductive/dependencies.rs:285-311`): while unresolved
dependencies remain, it advances `next` through `dw.names`, looking up each declaration in `i.env.decls` and
expanding it via `declaration_resolving` and `expressions_resolving` (both preserving `dw.terms`), and when the
queue drains with unresolved dependencies left it reports the error via `check_loop8_loop0`. -/
theorem inductive.dependencies.check_loop8_src
    {inds : Slice inductive.Ind} {i : parse.Input} {known : nbe.Known}
    {native_names : Array (Option U32) 5#usize} {string_names : Array (Option U32) 3#usize}
    {character_names : Array (Option U32) 2#usize}
    {dw : inductive.dependencies.DependencyWalk} {i1 : Usize}
    {needed : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {missing : Usize} {names : alloc.vec.Vec U32}
    {seen_names : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {next : Usize} {t t1 t2 : term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : _root_.Sum Unit (_root_.Sum (error_ast.Error error.Diagnostic) (error_ast.Error error.Diagnostic))}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord i.env.names.base)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref i.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnm : ∀ fm, (alloc.sync.Arc.deref i.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hpacked : FlatBaseOK PageRecordKind.PackedNode.record dw.terms.scope.packed.base)
    (hextra : FlatBaseOK PageRecordKind.ArrayU322.record dw.terms.scope.extra.base)
    (hstrs : FlatBaseOK PageRecordKind.ArcString.record dw.terms.scope.strs.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.dependencies.check_loop8 inds i known native_names
        string_names character_names dw i1 needed missing names seen_names next t t1 t2).eval
      (Leap.Host.Twin.Body.Kernel.inductive.dependencies.check_loop8 inds i known native_names
        string_names character_names dw i1 needed missing names seen_names next t t1 t2).entry q =
        ok (r, rest)) :
    inductive.dependencies.check_loop8 inds i known native_names string_names character_names
      dw i1 needed missing names seen_names next t t1 t2 = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.dependencies.check_loop8.eq_body] at h
  let spec : (u : Unit) →
      (Slice inductive.Ind × parse.Input × nbe.Known × Array (Option U32) 5#usize ×
        Array (Option U32) 3#usize × Array (Option U32) 2#usize ×
        inductive.dependencies.DependencyWalk × Usize ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × Usize ×
        alloc.vec.Vec U32 ×
        std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global × Usize ×
        term.Terms × term.Terms × term.Terms) →
      Cursor pureSignature →
      _root_.Sum Unit (_root_.Sum (error_ast.Error error.Diagnostic) (error_ast.Error error.Diagnostic)) →
      Cursor pureSignature → Prop :=
    fun _ p q w _ =>
      p.2.1 = i → p.2.2.2.2.2.2.1.terms = dw.terms → AllReplies (LegalReply pureClosures own) q →
      inductive.dependencies.check_loop8 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = ok w
  refine Body.mutual_spec (spec := spec) _ ?_
    () (inds, i, known, native_names, string_names, character_names, dw, i1, needed, missing, names,
      seen_names, next, t, t1, t2) q r rest h rfl rfl hq
  intro _ p callCore hcall q0 w0 mid0 hrun hinp hterms hq0
  obtain ⟨ind, inp, kn, nn, sn, cn, dwl, idx, need, miss, nms, seen, nxt, t0, t0', t0''⟩ := p
  dsimp only at hrun hinp hterms ⊢
  subst inp
  rw [inductive.dependencies.check_loop8]
  obtain ⟨s, midS, sRun, hrun⟩ := MBody.evalWith_bind_ok hrun
  obtain ⟨s1, midS1, s1Run, hrun⟩ := MBody.evalWith_bind_ok hrun
  by_cases hmiss : (miss != 0#usize) = true
  · replace sRun := (evalWith_dite_pos hmiss).symm.trans sRun
    rw [ite_eq_left hmiss]
    by_cases hlt : nxt < dwl.names.len
    · replace sRun := (evalWith_dite_pos hlt).symm.trans sRun
      rw [ite_eq_left hlt]
      obtain ⟨nm, hnm', sRun⟩ := bind_lift_ok sRun
      obtain ⟨next1, hnext1, sRun⟩ := bind_lift_ok sRun
      obtain ⟨m, hm, sRun⟩ := bind_lift_ok sRun
      have hmEq : m = alloc.sync.Arc.deref i.env.decls := (Result.ok_injective hm).symm
      obtain ⟨o, midO, hget, sRun⟩ := bind_body_ok sRun
      have hget' : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
          PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m nm = ok o :=
        Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl (hmEq ▸ hdecls) hq0 hget
      obtain ⟨pO, hpO⟩ := body_prefix _ _ hget
      have hqO : AllReplies (LegalReply pureClosures own) midO := allReplies_suffix (hpO ▸ hq0)
      rw [hnm', bind_ok, hnext1, bind_ok, hm, bind_ok, hget', bind_ok]
      cases o with
      | none =>
        obtain ⟨hsEq, hmidS⟩ := MBody.evalWith_lift_ok sRun
        cases Result.ok_injective hsEq
        obtain ⟨hs1Eq, hmidS1⟩ := MBody.evalWith_lift_ok s1Run
        cases Result.ok_injective hs1Eq
        rw [bind_ok, bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        exact hcall () (ind, i, kn, nn, sn, cn, dwl, idx, need, miss, nms, seen, next1, t0, t0', t0'')
          _ _ _ (MBody.evalWith_call_ok hrun) rfl hterms (hmidS1 ▸ hmidS ▸ hqO)
      | some d =>
        dsimp only
        obtain ⟨d1, hd1, sRun⟩ := bind_lift_ok sRun
        obtain ⟨⟨walk, sn1, nd1, m1⟩, midD, hdecl, sRun⟩ := bind_body_ok sRun
        have hdecl' := Leap.Host.Transfer.inductive.dependencies.DependencyWalk.declaration_resolving_src hnm hqO hdecl
        have hwalkT : walk.terms = dw.terms := (declaration_resolving_terms hdecl').trans hterms
        obtain ⟨pD, hpD⟩ := body_prefix _ _ hdecl
        have hqD : AllReplies (LegalReply pureClosures own) midD := allReplies_suffix (hpD ▸ hqO)
        rw [hd1, bind_ok, hdecl', bind_ok]
        simp only [Aeneas.Std.uncurry_apply_pair]
        by_cases hm1 : m1 = 0#usize
        · replace sRun := (evalWith_dite_pos hm1).symm.trans sRun
          rw [ite_eq_left hm1]
          obtain ⟨hsEq, _⟩ := MBody.evalWith_lift_ok sRun
          cases Result.ok_injective hsEq
          obtain ⟨hs1Eq, _⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective hs1Eq
          rw [bind_ok, bind_ok]
          exact (MBody.evalWith_lift_ok hrun).1
        · replace sRun := (evalWith_dite_neg hm1).symm.trans sRun
          rw [ite_eq_right hm1]
          obtain ⟨⟨walk1, sn2, nd2, m2⟩, midE, hexpr, sRun⟩ := bind_body_ok sRun
          have hexpr' : inductive.dependencies.DependencyWalk.expressions_resolving
              walk sn1 nd1 m1 = ok (walk1, sn2, nd2, m2) :=
            inductive.dependencies.DependencyWalk.expressions_resolving_src
              (by simpa [hwalkT] using hpacked) (by simpa [hwalkT] using hextra)
              (by simpa [hwalkT] using hstrs) hqD hexpr
          have hwalk1T : walk1.terms = dw.terms :=
            (expressions_resolving_loop_terms _ _ _ _ _ hexpr').trans hwalkT
          obtain ⟨pE, hpE⟩ := body_prefix _ _ hexpr
          have hqE : AllReplies (LegalReply pureClosures own) midE := allReplies_suffix (hpE ▸ hqD)
          obtain ⟨hsEq, hmidS⟩ := MBody.evalWith_lift_ok sRun
          simp only [Aeneas.Std.uncurry_apply_pair] at hsEq
          cases Result.ok_injective hsEq
          obtain ⟨hs1Eq, hmidS1⟩ := MBody.evalWith_lift_ok s1Run
          cases Result.ok_injective hs1Eq
          rw [hexpr', bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          rw [bind_ok, bind_ok]
          simp only [Aeneas.Std.uncurry_apply_pair]
          exact hcall () (ind, i, kn, nn, sn, cn, walk1, idx, nd2, m2, nms, sn2, next1, t0, t0', t0'')
            _ _ _ (MBody.evalWith_call_ok hrun) rfl hwalk1T (hmidS1 ▸ hmidS ▸ hqE)
    · replace sRun := (evalWith_dite_neg hlt).symm.trans sRun
      rw [ite_eq_right hlt]
      obtain ⟨hsEq, hmidS⟩ := MBody.evalWith_lift_ok sRun
      cases Result.ok_injective hsEq
      rw [bind_ok]
      have hmissNe : miss ≠ 0#usize := by simpa using hmiss
      replace s1Run := (evalWith_dite_neg hmissNe).symm.trans s1Run
      rw [ite_eq_right hmissNe]
      obtain ⟨s2, _, hl0, s1Run⟩ := bind_body_ok s1Run
      have hl0' := inductive.dependencies.check_loop8_loop0_src hnames (hmidS ▸ hq0) hl0
      rw [hl0', bind_ok]
      obtain ⟨hs1Eq, _⟩ := MBody.evalWith_lift_ok s1Run
      cases s2 with
      | inl e =>
        cases Result.ok_injective hs1Eq
        rw [bind_ok]
        exact (MBody.evalWith_lift_ok hrun).1
      | inr u =>
        obtain ⟨e, he, hs1Eq⟩ := bind_eq_ok hs1Eq
        cases Result.ok_injective hs1Eq
        rw [he, bind_ok, bind_ok]
        exact (MBody.evalWith_lift_ok hrun).1
  · replace sRun := (evalWith_dite_neg hmiss).symm.trans sRun
    rw [ite_eq_right hmiss]
    obtain ⟨hsEq, _⟩ := MBody.evalWith_lift_ok sRun
    cases Result.ok_injective hsEq
    rw [bind_ok]
    have hmissEq : miss = 0#usize := Classical.byContradiction fun hne => hmiss (bne_iff_ne.mpr hne)
    replace s1Run := (evalWith_dite_pos hmissEq).symm.trans s1Run
    rw [ite_eq_left hmissEq]
    obtain ⟨hs1Eq, _⟩ := MBody.evalWith_lift_ok s1Run
    cases Result.ok_injective hs1Eq
    rw [bind_ok]
    exact (MBody.evalWith_lift_ok hrun).1

private theorem recursor_syntax_loop_terms (rules : alloc.vec.Vec env.Rule) :
    ∀ dw i out,
      inductive.dependencies.DependencyWalk.recursor_syntax_loop dw rules i = ok out →
      out.terms = dw.terms := by
  partial_induct inductive.dependencies.DependencyWalk.recursor_syntax_loop
  intro loop ih dw i out h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hrec := ih _ _ _ h
    exact hrec
  · cases Result.ok_injective h
    rfl

private theorem recursor_syntax_terms
    {self out : inductive.dependencies.DependencyWalk} {d : env.Decl}
    (h : inductive.dependencies.DependencyWalk.recursor_syntax self d = ok out) :
    out.terms = self.terms := by
  unfold inductive.dependencies.DependencyWalk.recursor_syntax at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases hk : d.kind with
  | Recursor _ _ _ _ rules _ _ =>
    rw [hk] at h
    have hrec := recursor_syntax_loop_terms rules _ _ _ h
    exact hrec
  | Axiom | Definition _ _ | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _ | Constructor _ _ _ =>
    rw [hk] at h
    cases Result.ok_injective h
    rfl

private theorem check_loop0_terms (recursors : Slice env.Decl) :
    ∀ dw i out,
      inductive.dependencies.check_loop0 recursors dw i = ok out →
      out.terms = dw.terms := by
  partial_induct inductive.dependencies.check_loop0
  intro loop ih dw i out h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨walk, hwalk, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hrec := ih _ _ _ h
    exact hrec.trans (recursor_syntax_terms hwalk)
  · cases Result.ok_injective h
    rfl

private theorem expressions_loop_terms :
    ∀ dw out,
      inductive.dependencies.DependencyWalk.expressions_loop dw = ok out →
      out.terms = dw.terms := by
  partial_induct inductive.dependencies.DependencyWalk.expressions_loop
  intro loop ih dw out h
  obtain ⟨⟨o, _⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    rfl
  | some _ =>
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_eq_ok h
      simp only [Aeneas.Std.uncurry_apply_pair] at h
      have hrec := ih _ _ h
      exact hrec
    · have hrec := ih _ _ h
      exact hrec

private theorem check_loop6_terms (inds : Slice inductive.Ind) :
    ∀ dw i seen out,
      inductive.dependencies.check_loop6 inds dw i seen = ok out →
      out.1.terms = dw.terms := by
  partial_induct inductive.dependencies.check_loop6
  intro loop ih dw i seen out h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hrec := ih _ _ _ _ h
    exact hrec
  · cases Result.ok_injective h
    rfl

private theorem check_loop7_terms (ctors : Slice inductive.Ctor) :
    ∀ dw i seen out,
      inductive.dependencies.check_loop7 ctors dw i seen = ok out →
      out.1.terms = dw.terms := by
  partial_induct inductive.dependencies.check_loop7
  intro loop ih dw i seen out h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hrec := ih _ _ _ _ h
    exact hrec
  · cases Result.ok_injective h
    rfl

/-- `dependencies::check` (`inductive/dependencies.rs:220-311`): collects recursor term dependencies via
`check_loop0` and `DependencyWalk.expressions`, resolves direct block/native dependencies, and if any remain
unresolved runs `check_loop6`, `check_loop7`, and `check_loop8`, carrying `dw.terms = input.t` throughout. -/
theorem inductive.dependencies.check_src
    {input : parse.Input} {known : nbe.Known}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recursors : Slice env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord input.env.names.base)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref input.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnm : ∀ fm, (alloc.sync.Arc.deref input.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hpacked : FlatBaseOK PageRecordKind.PackedNode.record input.t.scope.packed.base)
    (hextra : FlatBaseOK PageRecordKind.ArrayU322.record input.t.scope.extra.base)
    (hstrs : FlatBaseOK PageRecordKind.ArcString.record input.t.scope.strs.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.dependencies.check input known inds ctors recursors).eval
      (Leap.Host.Twin.Body.Kernel.inductive.dependencies.check input known inds ctors recursors).entry q =
        ok (r, rest)) :
    inductive.dependencies.check input known inds ctors recursors = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.dependencies.check.eq_body] at h
  unfold inductive.dependencies.check
  obtain ⟨⟨natives, sn, cn⟩, hdep, h⟩ := body_bind_lift_ok h
  obtain ⟨hs, hhs, h⟩ := body_bind_lift_ok h
  obtain ⟨dw, hdw, h⟩ := body_bind_lift_ok h
  have hdwT : dw.terms = input.t := check_loop0_terms _ _ _ _ hdw
  obtain ⟨walk, mid1, hexpr, h⟩ := body_bind_ok h
  have hexpr' : inductive.dependencies.DependencyWalk.expressions dw = ok walk :=
    inductive.dependencies.DependencyWalk.expressions_src
      (by simpa [hdwT] using hpacked) (by simpa [hdwT] using hextra)
      (by simpa [hdwT] using hstrs) hq hexpr
  have hwalkT : walk.terms = input.t := (expressions_loop_terms _ _ hexpr').trans hdwT
  obtain ⟨p1, hp1⟩ := body_prefix _ _ hexpr
  have hq1 : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hp1 ▸ hq)
  obtain ⟨needed, hneeded, h⟩ := body_bind_lift_ok h
  have hneededEq : needed = hs := Result.ok_injective (hneeded.symm.trans hhs)
  obtain ⟨⟨names, v⟩, htake, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨needed1, missing⟩, hl1, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨needed2, missing1⟩, hl2, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨needed3, missing2⟩, hl3, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨needed4, missing3⟩, hl4, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨needed5, missing4⟩, hl5, h⟩ := body_bind_lift_ok h
  rw [hdep, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hhs, bind_ok, hdw, bind_ok, hexpr', bind_ok, bind_ok, htake, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [← hneededEq, hl1, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hl2, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hl3, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hl4, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hl5, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  by_cases hzero : missing4 = 0#usize
  · rw [ite_eq_left hzero]
    exact (body_lift_ok ((body_dite_pos hzero).symm.trans h)).1
  · rw [ite_eq_right hzero]
    replace h := (body_dite_neg hzero).symm.trans h
    obtain ⟨hs1, hhs1, h⟩ := body_bind_lift_ok h
    obtain ⟨seen0, hseen0, h⟩ := body_bind_lift_ok h
    have hseen0Eq : seen0 = needed := Result.ok_injective (hseen0.symm.trans hneeded)
    obtain ⟨⟨dw1, seen1⟩, hl6, h⟩ := body_bind_lift_ok h
    have hdw1T : dw1.terms = input.t := (check_loop6_terms _ _ _ _ _ hl6).trans hwalkT
    obtain ⟨⟨dw2, idx, seen2⟩, hl7, h⟩ := body_bind_lift_ok h
    have hdw2T : dw2.terms = input.t := (check_loop7_terms _ _ _ _ _ hl7).trans hdw1T
    obtain ⟨s, _, hl8, h⟩ := body_bind_ok h
    have hl8' := inductive.dependencies.check_loop8_src hnames hdecls hnm
      (hdw2T.symm ▸ hpacked) (hdw2T.symm ▸ hextra) (hdw2T.symm ▸ hstrs) hq1 hl8
    rw [hhs1, bind_ok, bind_ok, ← hseen0Eq, hl6, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hl7, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hl8', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of the `Gadgets.find` predicate closure on a cursor of legal replies gives the source
equation. The closure resolves a name, reads its declaration and inspects the body node view. -/
theorem
    inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call_src
    {c : inductive.Gadgets.find.closure} {tupled_args : Str × Bool} {r : Option U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hpacked : ArenaWF c.2.2.scope.packed) (hextra : ArenaWF c.2.2.scope.extra)
    (hlevels : ArenaWF c.2.2.u.levels)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref c.1.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnm : ∀ fm, (alloc.sync.Arc.deref c.1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
        c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
        c tupled_args).entry q = ok (r, rest)) :
    inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
      c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call.eq_body] at hrun
  unfold inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call
  rcases c with ⟨ev, ctx, t⟩
  rcases tupled_args with ⟨nm, bin⟩
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at hrun hpacked hextra hlevels hdecls hnm ⊢
  obtain ⟨o, _, rRun, hrun⟩ := body_bind_ok hrun
  have hnm' : ∀ m, env.Environment.impl.name_map ev = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro m hm; unfold env.Environment.impl.name_map at hm; cases Result.ok_injective hm; exact hnm
  rw [synthetic.resolve_src hnm' hq rRun, bind_ok]
  obtain ⟨_, pre0⟩ := body_prefix _ _ rRun
  replace hq := allReplies_suffix (pre0 ▸ hq)
  cases o with
  | none => exact (body_lift_ok hrun).1
  | some val =>
    dsimp only at hrun ⊢
    obtain ⟨m, hm, hrun⟩ := body_bind_lift_ok hrun
    rw [hm, bind_ok]
    obtain ⟨o1, _, gRun, hrun⟩ := body_bind_ok hrun
    have hm' : env.Environment.impl.decls ev = ok m := hm
    unfold env.Environment.impl.decls at hm'
    cases Result.ok_injective hm'
    rw [mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hdecls hq gRun, bind_ok]
    obtain ⟨_, pre1⟩ := body_prefix _ _ gRun
    replace hq := allReplies_suffix (pre1 ▸ hq)
    cases o1 with
    | none => exact (body_lift_ok hrun).1
    | some val1 =>
      dsimp only at hrun ⊢
      obtain ⟨d, hd, hrun⟩ := body_bind_lift_ok hrun
      rw [hd, bind_ok]
      generalize hk : d.kind = k at hrun ⊢
      cases k with
      | Definition value _ =>
        dsimp only at hrun ⊢
        obtain ⟨hidden, hh, hrun⟩ := body_bind_lift_ok hrun
        rw [hh, bind_ok]
        by_cases hide : hidden = true
        · rw [ite_eq_left hide]; exact (body_lift_ok ((body_dite_pos hide).symm.trans hrun)).1
        rw [ite_eq_right hide]
        replace hrun := (body_dite_neg hide).symm.trans hrun
        obtain ⟨d1, hd1, hrun⟩ := body_bind_lift_ok hrun
        cases Result.ok_injective (hd.symm.trans hd1)
        rw [bind_ok]
        by_cases hu : d.unsafe_ = true
        · rw [ite_eq_left hu]; exact (body_lift_ok ((body_dite_pos hu).symm.trans hrun)).1
        · rw [ite_eq_right hu]; replace hrun := (body_dite_neg hu).symm.trans hrun
          obtain ⟨d2, hd2, hrun⟩ := body_bind_lift_ok hrun
          cases Result.ok_injective (hd.symm.trans hd2)
          rw [bind_ok]
          by_cases hp : d.partial = true
          · rw [ite_eq_left hp]; exact (body_lift_ok ((body_dite_pos hp).symm.trans hrun)).1
          · rw [ite_eq_right hp]; replace hrun := (body_dite_neg hp).symm.trans hrun
            obtain ⟨d3, hd3, hrun⟩ := body_bind_lift_ok hrun
            cases Result.ok_injective (hd.symm.trans hd3)
            rw [bind_ok]
            by_cases hlen : d.params.len != 1#usize
            · rw [ite_eq_left hlen]; exact (body_lift_ok ((body_dite_pos hlen).symm.trans hrun)).1
            · rw [ite_eq_right hlen]; replace hrun := (body_dite_neg hlen).symm.trans hrun
              obtain ⟨sc, hsc, hrun⟩ := body_bind_lift_ok hrun
              change Result.ok t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
              rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
              obtain ⟨nv, _, vRun, hrun⟩ := body_bind_ok hrun
              rw [scope_backend.Storage.view_node_src hpacked hextra hq vRun, bind_ok]
              obtain ⟨_, pre2⟩ := body_prefix _ _ vRun
              replace hq := allReplies_suffix (pre2 ▸ hq)
              cases nv with
              | Lam sort body =>
                dsimp only at hrun ⊢
                obtain ⟨sc1, hsc1, hrun⟩ := body_bind_lift_ok hrun
                change Result.ok t.scope = Result.ok sc1 at hsc1; cases Result.ok_injective hsc1
                rw [bind_ok]
                obtain ⟨nv1, _, v1Run, hrun⟩ := body_bind_ok hrun
                rw [scope_backend.Storage.view_node_src hpacked hextra hq v1Run, bind_ok]
                obtain ⟨_, pre3⟩ := body_prefix _ _ v1Run
                replace hq := allReplies_suffix (pre3 ▸ hq)
                cases nv1 with
                | «Sort» l =>
                  dsimp only at hrun ⊢
                  obtain ⟨i1, hi1, hrun⟩ := body_bind_lift_ok hrun
                  rw [hi1, bind_ok]
                  obtain ⟨u, _, uRun, hrun⟩ := body_bind_ok hrun
                  erw [arena_index_transfer .Univ hlevels.base hq uRun, bind_ok]
                  obtain ⟨_, pre4⟩ := body_prefix _ _ uRun
                  replace hq := allReplies_suffix (pre4 ▸ hq)
                  obtain ⟨b, hb, hrun⟩ := body_bind_lift_ok hrun
                  rw [hd] at hb
                  rw [hb, bind_ok]
                  by_cases hb1 : b = true
                  · rw [ite_eq_left hb1]; replace hrun := (body_dite_pos hb1).symm.trans hrun
                    obtain ⟨s2, _, s2Run, hrun⟩ := body_bind_ok hrun
                    have hs2 : (if bin = true then do
                        let s3 ← Result.ok t.scope
                        let nv2 ← scope_backend.Storage.view_node s3 body
                        match nv2 with
                        | scope_backend.NodeView.Lam _ b1 => Result.ok (Sum.inl b1)
                        | _ => Result.ok (Sum.inr none)
                      else Result.ok (Sum.inl body)) = Result.ok s2 := by
                      by_cases hbin : bin = true
                      · rw [ite_eq_left hbin]
                        replace s2Run := (body_dite_pos hbin).symm.trans s2Run
                        obtain ⟨s3, hs3, s2Run⟩ := body_bind_lift_ok s2Run
                        change Result.ok t.scope = Result.ok s3 at hs3; cases Result.ok_injective hs3
                        rw [bind_ok]
                        obtain ⟨nv2, _, v2Run, s2Run⟩ := body_bind_ok s2Run
                        rw [scope_backend.Storage.view_node_src hpacked hextra hq v2Run, bind_ok]
                        exact (body_lift_ok s2Run).1
                      · rw [ite_eq_right hbin]
                        exact (body_lift_ok ((body_dite_neg hbin).symm.trans s2Run)).1
                    erw [hs2, bind_ok]
                    obtain ⟨_, pre5⟩ := body_prefix _ _ s2Run
                    replace hq := allReplies_suffix (pre5 ▸ hq)
                    cases s2 with
                    | inr o2 => exact (body_lift_ok hrun).1
                    | inl body1 =>
                      dsimp only at hrun ⊢
                      obtain ⟨first, hfirst, hrun⟩ := body_bind_lift_ok hrun
                      rw [hfirst, bind_ok]
                      obtain ⟨s3, hs3, hrun⟩ := body_bind_lift_ok hrun
                      change Result.ok t.scope = Result.ok s3 at hs3; cases Result.ok_injective hs3
                      rw [bind_ok]
                      obtain ⟨nv2, _, v2Run, hrun⟩ := body_bind_ok hrun
                      rw [scope_backend.Storage.view_node_src hpacked hextra hq v2Run, bind_ok]
                      exact (body_lift_ok hrun).1
                  · rw [ite_eq_right hb1]; exact (body_lift_ok ((body_dite_neg hb1).symm.trans hrun)).1
                | _ => exact (body_lift_ok hrun).1
              | _ => exact (body_lift_ok hrun).1
      | _ => exact (body_lift_ok hrun).1

/-- A returning pure run of `inductive::Gadgets::find` on a cursor of legal replies gives the source equation.
It calls the predicate closure four times with the gadget names. -/
theorem inductive.Gadgets.find_src {t : term.Terms} {env1 : env.Environment}
    {context : synthetic.Context} {r : inductive.Gadgets}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hpacked : ArenaWF t.scope.packed) (hextra : ArenaWF t.scope.extra)
    (hlevels : ArenaWF t.u.levels)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref env1.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnm : ∀ fm, (alloc.sync.Arc.deref env1.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.inductive.Gadgets.find t env1 context).eval
      (Leap.Host.Twin.Body.Kernel.inductive.Gadgets.find t env1 context).entry q = ok (r, rest)) :
    inductive.Gadgets.find t env1 context = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.Gadgets.find.eq_body] at hrun
  unfold inductive.Gadgets.find
  repeat' (
    obtain ⟨_, _, cRun, hrun⟩ := body_bind_ok hrun
    rw [inductive.Gadgets.find.closure.Insts.CoreOpsFunctionFnPairShared3StrBoolOptionU32.call_src
      hpacked hextra hlevels hdecls hnm hq cRun, bind_ok]
    obtain ⟨_, pre⟩ := body_prefix _ _ cRun
    replace hq := allReplies_suffix (pre ▸ hq))
  exact (body_lift_ok hrun).1

/-- A legal twin run of `inductive::has_recursive_ctor` gives the source result. -/
theorem inductive.has_recursive_ctor_src {own : Option InputId} {t : term.Terms} {ev : env.Environment}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {b : Bool} {q rest : Cursor pureSignature}
    (hpacked : FlatBaseOK PageRecordKind.PackedNode.record t.scope.packed.base)
    (hextra : FlatBaseOK PageRecordKind.ArrayU322.record t.scope.extra.base)
    (hnm : ∀ fm, (alloc.sync.Arc.deref ev.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.has_recursive_ctor t ev ctors names).eval
      (Twin.Body.Kernel.inductive.has_recursive_ctor t ev ctors names).entry q = .ok (b, rest)) :
    inductive.has_recursive_ctor t ev ctors names = .ok b := by
  rw [Twin.Body.Kernel.inductive.has_recursive_ctor.eq_body] at run
  unfold inductive.has_recursive_ctor
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  rw [hiter, bind_ok]
  obtain ⟨todo, mid0, todoRun, run⟩ := body_bind_ok run
  have htodo := inductive.has_recursive_ctor_loop0_src hpacked hextra legal todoRun
  rw [htodo, bind_ok]
  obtain ⟨_, pre0⟩ := body_prefix _ _ todoRun
  have legal0 := allReplies_suffix (pre0 ▸ legal)
  obtain ⟨emp, hemp, run⟩ := body_bind_lift_ok run
  rw [hemp, bind_ok]
  by_cases hE : emp = true
  · rw [ite_eq_left hE]
    exact (body_lift_ok ((body_dite_pos hE).symm.trans run)).1
  · rw [ite_eq_right hE]
    replace run := (body_dite_neg hE).symm.trans run
    obtain ⟨seen, hseen, run⟩ := body_bind_lift_ok run
    rw [hseen, bind_ok]
    obtain ⟨⟨b1, todo', seen'⟩, _, wRun, run⟩ := body_bind_ok run
    rw [Twin.Body.Kernel.inductive.has_occ_walk.eq_body] at wRun
    have hwSrc : inductive.has_occ_walk t ev todo seen names = .ok (b1, todo', seen') := by
      unfold inductive.has_occ_walk
      obtain ⟨s0, hs0, wRun⟩ := body_bind_lift_ok wRun
      obtain ⟨nl, _, nlRun, wRun⟩ := body_bind_ok wRun
      obtain ⟨_, pre1⟩ := body_prefix _ _ nlRun
      have hnl := inductive.literal_has_occ_src hnm legal0 nlRun
      have legal1 := allReplies_suffix (pre1 ▸ legal0)
      obtain ⟨s1, hs1, wRun⟩ := body_bind_lift_ok wRun
      obtain ⟨sl, _, slRun, wRun⟩ := body_bind_ok wRun
      obtain ⟨_, pre2⟩ := body_prefix _ _ slRun
      have hsl := inductive.literal_has_occ_src hnm legal1 slRun
      have legal2 := allReplies_suffix (pre2 ▸ legal1)
      have hlp := inductive.has_occ_walk_loop_src hpacked hextra legal2 wRun
      rw [hs0, bind_ok, hnl, bind_ok, hs1, bind_ok, hsl, bind_ok]
      exact hlp
    rw [hwSrc, bind_ok]
    exact (body_lift_ok run).1

end Leap.Host.Transfer

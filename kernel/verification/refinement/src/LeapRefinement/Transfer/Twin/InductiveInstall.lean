module

public import LeapRefinement.Image.Install
public import LeapRefinement.Transfer.Twin.EnvInstallM4
public import LeapRefinement.Transfer.Twin.NbeStore
public import LeapRefinement.Transfer.Twin.Storage

/-! Source equations for the metadata install of an inductive block. -/

@[expose] public section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms
open Leap.EndStatement Leap.Statement Leap.Host Leap.Host.Accessors Leap.Host.Occurrence Leap.Host.PureRun

namespace Leap.Host.Transfer

private theorem put_decls_flat {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = .ok ev') : ev'.decls.flat = ev.decls.flat := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold env.Environment.decls_mut at hdm
    obtain ⟨⟨i, i1⟩, _, hdm⟩ := bind_eq_ok hdm
    obtain ⟨⟨m0, mb⟩, hmm, hdm⟩ := bind_eq_ok hdm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
    unfold alloc.sync.Arc.make_mut at hmm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
    exact map_insert_flat hins
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold env.Environment.decls_mut at hdm
    obtain ⟨⟨i, i1⟩, _, hdm⟩ := bind_eq_ok hdm
    obtain ⟨⟨m0, mb⟩, hmm, hdm⟩ := bind_eq_ok hdm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hdm)
    unfold alloc.sync.Arc.make_mut at hmm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmm)
    exact map_insert_flat hins

/-- `inductive::replace` (`inductive.rs:2173-2175`): a legal twin run gives the source's result. -/
theorem inductive.replace_src {input out : parse.Input} {d : env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.replace input d).eval
      (Leap.Host.Twin.Body.Kernel.inductive.replace input d).entry q = .ok (out, rest)) :
    inductive.replace input d = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.replace.eq_body] at h
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  obtain ⟨e, mid, putRun, h⟩ := body_bind_ok h
  have putEq := env.Environment.put_src declMap legal putRun
  unfold inductive.replace
  rw [ha, bind_ok, putEq, bind_ok]
  exact (body_lift_ok h).1

private theorem replace_decls_flat {input out : parse.Input} {d : env.Decl}
    (h : inductive.replace input d = .ok out) : out.env.decls.flat = input.env.decls.flat := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, put, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact put_decls_flat put

/-- `install_inductive_metadata_loop`: a legal twin run gives the source's result. -/
theorem inductive.install_inductive_metadata_loop_src
    {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32)}
    {input out : parse.Input} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata_loop iter input recursive reflexive
      nested result).eval
      (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata_loop iter input recursive reflexive
        nested result).entry q = .ok (out, rest)) :
    inductive.install_inductive_metadata_loop iter input recursive reflexive nested result = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata_loop.eq_body] at h
  refine (Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32) ×
        parse.Input × Bool × Bool × Usize × U32)
      (q : Cursor pureSignature) (w : parse.Input) (mid : Cursor pureSignature) =>
      (∃ used, q = used ++ mid) ∧
        ((∀ fm, p.2.1.env.decls.deref.flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
          AllReplies (LegalReply pureClosures own) q →
          inductive.install_inductive_metadata_loop p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = .ok w)) _
    ?_ () (iter, input, recursive, reflexive, nested, result) q out rest h).2 declMap legal
  intro _ ⟨it, inp, rc, rf, ns, res⟩ callCore hcall q0 w0 mid0 hrun
  obtain ⟨u0, hu0⟩ := member_prefix
    (fun j x a b c hs => (hcall j x a b c hs).1) _ _ hrun
  refine ⟨⟨u0, hu0⟩, ?_⟩
  intro flat legal
  dsimp only at flat hrun ⊢
  rw [inductive.install_inductive_metadata_loop]
  obtain ⟨⟨o, it1⟩, hnext, hrun⟩ := bind_lift_ok hrun
  rw [hnext, bind_ok]
  cases o with
  | none =>
    exact (MBody.evalWith_lift_ok hrun).1
  | some p =>
    obtain ⟨ind, index⟩ := p
    dsimp only at hrun ⊢
    obtain ⟨d, hd, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v, hv, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v1, hv1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v2, hv2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨v3, hv3, hrun⟩ := bind_lift_ok hrun
    obtain ⟨a, ha, hrun⟩ := bind_lift_ok hrun
    obtain ⟨inp1, mid1, replaceRun, hrun⟩ := bind_body_ok hrun
    have replaceEq := inductive.replace_src flat legal replaceRun
    have flat1 : ∀ fm, inp1.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries := by
      intro fm hf
      change inp1.env.decls.flat = some fm at hf
      rw [replace_decls_flat replaceEq] at hf
      exact flat fm hf
    obtain ⟨_, pre⟩ := body_prefix _ _ replaceRun
    have hrec := (hcall () _ _ _ _ (MBody.evalWith_call_ok hrun)).2 flat1
      (allReplies_suffix (pre ▸ legal))
    obtain rfl : v2 = v := Result.ok_injective (hv2.symm.trans hv)
    obtain rfl : v3 = v1 := Result.ok_injective (hv3.symm.trans hv1)
    simp only [lift, Result.ok.injEq] at ha
    subst ha
    simp [hd, hv2, hv3, lift, replaceEq]
    exact hrec

/-- `install_inductive_metadata` (`inductive.rs:3813-3847`): a legal twin run gives the source's
result. -/
theorem inductive.install_inductive_metadata_src {input out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {indexLevels : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata input inds recursive reflexive nested
      result indexLevels).eval
      (Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata input inds recursive reflexive nested
        result indexLevels).entry q = .ok (out, rest)) :
    inductive.install_inductive_metadata input inds recursive reflexive nested result indexLevels = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.install_inductive_metadata.eq_body] at h
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨iter, hiter, h⟩ := body_bind_lift_ok h
  unfold inductive.install_inductive_metadata
  rw [hi, bind_ok, hiter, bind_ok]
  exact inductive.install_inductive_metadata_loop_src declMap legal h


/-- Replay each rule insertion under the declaration-map backing invariant. -/
theorem inductive.install_rules_loop_src {iter : core.slice.iter.Iter env.Decl} {input out : parse.Input}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.install_rules_loop iter input).eval
      (Twin.Body.Kernel.inductive.install_rules_loop iter input).entry q = .ok (out, rest)) :
    inductive.install_rules_loop iter input = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.install_rules_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input)
      (q : Cursor pureSignature) (w : parse.Input) (_ : Cursor pureSignature) =>
      ((∀ fm, p.2.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
        AllReplies (LegalReply pureClosures own) q →
        inductive.install_rules_loop p.1 p.2 = .ok w))
    _ ?_ () (iter, input) q out rest run declMap legal
  intro _ ⟨it, inp⟩ callCore ih cursor out0 tail0 run0 flat legal0
  rw [inductive.install_rules_loop]
  obtain ⟨⟨d0, it1⟩, nextRun, run0⟩ := bind_lift_ok run0
  rw [nextRun, bind_ok]
  cases d0 with
  | none => exact (MBody.evalWith_lift_ok run0).1
  | some d =>
    obtain ⟨d1, cloneRun, run0⟩ := bind_lift_ok run0
    obtain ⟨inp1, mid1, replaceRun, run0⟩ := bind_body_ok run0
    have replaceEq := inductive.replace_src flat legal0 replaceRun
    have replaceEq' : inductive.replace inp d1 = .ok inp1 := replaceEq
    change Aeneas.Std.bind (env.Decl.Insts.CoreCloneClone.clone d) (fun x =>
      Aeneas.Std.bind (inductive.replace inp x) (fun i =>
        inductive.install_rules_loop it1 i)) = .ok out0
    rw [cloneRun, bind_ok, replaceEq', bind_ok]
    have flat1 : ∀ fm, inp1.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries := by
      intro fm hf
      change inp1.env.decls.flat = some fm at hf
      rw [replace_decls_flat replaceEq] at hf
      exact flat fm hf
    obtain ⟨_, pre⟩ := body_prefix _ _ replaceRun
    exact ih () (it1, inp1) _ _ _ (MBody.evalWith_call_ok run0) flat1
      (allReplies_suffix (pre ▸ legal0))

/-- Replay rule installation followed by the verdict-preserving store reset. -/
theorem inductive.install_rules_src {input out : parse.Input} {checks checks' : nbe.Store}
    {recs : Slice env.Decl} {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.install_rules input checks recs).eval
      (Twin.Body.Kernel.inductive.install_rules input checks recs).entry q =
        .ok ((out, checks'), rest)) :
    inductive.install_rules input checks recs = .ok (out, checks') := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.install_rules.eq_body] at run
  obtain ⟨iter, iterRun, run⟩ := body_bind_lift_ok run
  obtain ⟨input1, mid1, rulesRun, run⟩ := body_bind_ok run
  obtain ⟨checks1, mid2, resetRun, finish⟩ := body_bind_ok run
  obtain ⟨used, pre⟩ := body_prefix _ _ rulesRun
  have legalMid : AllReplies (LegalReply pureClosures own) mid1 :=
    allReplies_suffix (pre ▸ legal)
  have resetEq : nbe.Store.reset_keeping_verdicts checks = .ok checks1 := by
    rw [Leap.Host.Twin.Body.Kernel.nbe.Store.reset_keeping_verdicts.eq_body] at resetRun
    unfold nbe.Store.reset_keeping_verdicts
    obtain ⟨⟨native, _⟩, takeRun, resetRun⟩ := body_bind_lift_ok resetRun
    obtain ⟨fresh, _, defaultRun, resetRun⟩ := body_bind_ok resetRun
    have defaultEq := nbe.Store.Insts.CoreDefaultDefault.default_src legalMid defaultRun
    have tail := (body_lift_ok resetRun).1
    simp only [takeRun, defaultEq, bind_ok]
    exact tail
  unfold inductive.install_rules
  rw [iterRun, bind_ok, inductive.install_rules_loop_src declMap legal rulesRun, bind_ok,
    resetEq, bind_ok]
  exact (body_lift_ok finish).1

/-- `verify_recs_loop1` (`inductive.rs:2141-2143`) removes each omitted recursor name from the declaration map;
`storage.Map.remove` preserves the flat backing map across iterations. -/
theorem inductive.verify_recs_loop1_src {iter : core.slice.iter.Iter U32}
    {decls out : storage.Map U32 (alloc.sync.Arc env.Decl)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, decls.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.verify_recs_loop1 iter decls).eval
      (Twin.Body.Kernel.inductive.verify_recs_loop1 iter decls).entry q = .ok (out, rest)) :
    inductive.verify_recs_loop1 iter decls = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.verify_recs_loop1.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : core.slice.iter.Iter U32 × storage.Map U32 (alloc.sync.Arc env.Decl))
      (q : Cursor pureSignature) (w : storage.Map U32 (alloc.sync.Arc env.Decl)) (_ : Cursor pureSignature) =>
      ((∀ fm, p.2.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
        AllReplies (LegalReply pureClosures own) q →
        inductive.verify_recs_loop1 p.1 p.2 = .ok w))
    _ ?_ () (iter, decls) q out rest run declMap legal
  intro _ ⟨it, m⟩ callCore ih cursor out0 tail0 run0 flat legal0
  rw [inductive.verify_recs_loop1]
  obtain ⟨⟨o, it1⟩, nextRun, run0⟩ := bind_lift_ok run0
  rw [nextRun, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok run0).1
  | some n =>
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨found, m1⟩, mid1, remRun, run0⟩ := bind_body_ok run0
    have remEq := storage.Map.remove.i3613161407_src flat legal0 remRun
    rw [remEq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have flat1 : ∀ fm, m1.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries := by
      intro fm hf
      rw [map_remove_flat remEq] at hf
      exact flat fm hf
    obtain ⟨_, pre⟩ := body_prefix _ _ remRun
    exact ih () (it1, m1) _ _ _ (MBody.evalWith_call_ok run0) flat1 (allReplies_suffix (pre ▸ legal0))

/-- `declare_supplied_loop` (`inductive.rs:2161-2170`) replaces each supplied recursor after copying its `induct`
field (the eliminated inductive) from the generated recursor of the same name; `inductive.replace` preserves
`env.decls.flat`. -/
theorem inductive.declare_supplied_loop_src {generated : Slice env.Decl}
    {iter : core.slice.iter.Iter inductive.Rec} {input out : parse.Input}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_supplied_loop generated iter input).eval
      (Twin.Body.Kernel.inductive.declare_supplied_loop generated iter input).entry q = .ok (out, rest)) :
    inductive.declare_supplied_loop generated iter input = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.declare_supplied_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit)
      (p : Slice env.Decl × core.slice.iter.Iter inductive.Rec × parse.Input)
      (q : Cursor pureSignature) (w : parse.Input) (_ : Cursor pureSignature) =>
      ((∀ fm, p.2.2.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries) →
        AllReplies (LegalReply pureClosures own) q →
        inductive.declare_supplied_loop p.1 p.2.1 p.2.2 = .ok w))
    _ ?_ () (generated, iter, input) q out rest run declMap legal
  intro _ ⟨gen, it, inp⟩ callCore ih cursor out0 tail0 run0 flat legal0
  dsimp only at flat run0 ⊢
  rw [inductive.declare_supplied_loop]
  obtain ⟨⟨o, it1⟩, nextRun, run0⟩ := bind_lift_ok run0
  rw [nextRun, bind_ok]
  cases o with
  | none => exact (MBody.evalWith_lift_ok run0).1
  | some actual =>
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨d, hd, run0⟩ := bind_lift_ok run0
    obtain ⟨i, hi, run0⟩ := bind_lift_ok run0
    obtain ⟨⟨o1, _⟩, hfind, run0⟩ := bind_lift_ok run0
    obtain ⟨gen1, hgen1, run0⟩ := bind_lift_ok run0
    obtain ⟨k, hk, run0⟩ := bind_lift_ok run0
    obtain ⟨inp1, mid1, repRun, run0⟩ := bind_body_ok run0
    have repEq := inductive.replace_src flat legal0 repRun
    rw [hd, bind_ok, hi, bind_ok, hfind, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hgen1, bind_ok, hk, bind_ok, repEq, bind_ok]
    have flat1 : ∀ fm, inp1.env.decls.deref.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries := by
      intro fm hf
      change inp1.env.decls.flat = some fm at hf
      rw [replace_decls_flat repEq] at hf
      exact flat fm hf
    obtain ⟨_, pre⟩ := body_prefix _ _ repRun
    exact ih () (gen, it1, inp1) _ _ _ (MBody.evalWith_call_ok run0) flat1 (allReplies_suffix (pre ▸ legal0))

/-- `declare_supplied` (`inductive.rs:2160-2171`): a legal twin run gives the source's result. -/
theorem inductive.declare_supplied_src {input out : parse.Input}
    {recs : Slice inductive.Rec} {generated : Slice env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (declMap : ∀ fm, input.env.decls.deref.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.declare_supplied input recs generated).eval
      (Twin.Body.Kernel.inductive.declare_supplied input recs generated).entry q = .ok (out, rest)) :
    inductive.declare_supplied input recs generated = .ok out := by
  rw [Leap.Host.Twin.Body.Kernel.inductive.declare_supplied.eq_body] at run
  unfold inductive.declare_supplied
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  rw [hiter, bind_ok]
  exact inductive.declare_supplied_loop_src declMap legal run

end Leap.Host.Transfer

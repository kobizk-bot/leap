import Layered.Stateful.ModuleFlush

set_option autoImplicit false

namespace Layered.Stateful

open ModuleRollbackProof (basePages)

section ModuleCheckpointSection

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical
open Leap.Statement Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)

attribute [local instance] Classical.propDecidable

private theorem bodyRun_of_evalWith_ofBody_local {I : Type} {In Out : I → Type} {α : Type}
    {cc : ∀ i, In i → Cursor pureSignature → Result (Out i × Cursor pureSignature)}
    {b : Body pureSignature α} {q rest : Cursor pureSignature} {a : α}
    (h : (MBody.ofBody b).evalWith cc (MBody.ofBody b).entry q = .ok (a, rest)) :
    ∃ used, BodyRun b used rest a := by
  have he := MBody.evalWith_ofBody_ok h
  obtain ⟨used, rfl⟩ := body_prefix b b.entry he
  exact ⟨used, he⟩

private theorem pooled_store_body_root_view_local {s s' : parse.Input} {st : nbe.Store}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.pooled_store s) used rest (st, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.pooled_store.eq_body] at hrun
  obtain ⟨⟨o, v⟩, _, hrun⟩ := BodyRun.lift_bind hrun
  cases o with
  | none =>
    dsimp only at hrun
    obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨_, _, _, _, _, hfin⟩ := BodyRun.bind hrun
    obtain ⟨hfin, -⟩ := BodyRun.lift hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some _ =>
    dsimp only at hrun
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]

private theorem join_abandoned_body_root_view_local {s s' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned s dispatched) used rest s') :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned.eq_body] at hrun
  obtain ⟨iter, _, hrun⟩ := BodyRun.lift_bind hrun
  let spec := fun (_ : Unit) (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input)
      (_ : Cursor pureSignature) (out : parse.Input) (_ : Cursor pureSignature) =>
    out.root_view = args.2.root_view
  erw [Leap.Host.Twin.Body.Kernel.parse.Input.join_abandoned_loop.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s) (used ++ rest) s' rest hrun
  intro _ ⟨it, inp⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨item, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases item with
  | none =>
    obtain ⟨heq, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective heq; rfl
  | some d =>
    obtain ⟨_, _, _, run1⟩ := bind_body_ok run
    obtain ⟨_, _, run2⟩ := bind_lift_ok run1
    obtain ⟨_, _, run3⟩ := bind_lift_ok run2
    obtain ⟨⟨_, ms, _, _, _⟩, _, run4⟩ := bind_lift_ok run3
    cases ms with
    | none =>
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run4)
    | some st =>
      obtain ⟨_, _, run5⟩ := bind_lift_ok run4
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run5)

private theorem dispatch_loop_1_root_view_local {iter : core.ops.range.Range Usize} {s s' : parse.Input}
    {work : parse.Input.dispatch_batch.closure_1} {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1
      iter s work dispatched) used rest (r, s')) :
    s'.root_view = s.root_view := by
  let spec := fun (_ : Unit)
      (args : core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_1 × alloc.vec.Vec parse.Dispatched)
      (_ : Cursor pureSignature) (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
      (_ : Cursor pureSignature) =>
    out.2.root_view = args.2.1.root_view
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, work, dispatched) (used ++ rest) (r, s') rest hrun
  intro _ ⟨it, inp, wk, disp⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨o, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases o with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some wid =>
    obtain ⟨⟨⟨terms, lease⟩, t⟩, mid1, hfork, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨st, s1⟩, mid2, hps, run⟩ := MBody.evalWith_bind_ok run
    have hs1 : s1.root_view = inp.root_view := by
      have ⟨u1, h1⟩ := bodyRun_of_evalWith_ofBody_local hps
      exact pooled_store_body_root_view_local (s := { inp with t := t }) h1
    obtain ⟨⟨w, wk1⟩, mid3, hwk, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨rRun, mid4, _, run⟩ := MBody.evalWith_bind_ok run
    cases rRun with
    | Ok handle =>
      obtain ⟨disp1, _, run1⟩ := bind_lift_ok run
      have hrec := ih () _ _ out tail (MBody.evalWith_call_ok run1)
      exact hrec.trans hs1
    | Err e =>
      obtain ⟨t1, _, run1⟩ := bind_lift_ok run
      obtain ⟨s2, _, hjoin, run2⟩ := bind_body_ok run1
      have hs2 : s2.root_view = s1.root_view := by
        obtain ⟨u2, rfl⟩ := body_prefix _ _ hjoin
        exact join_abandoned_body_root_view_local (s := { s1 with t := t1 }) hjoin
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run2
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]; exact hs2.trans hs1

private theorem dispatch_loop_3_root_view_local {iter : core.ops.range.Range Usize} {s s' : parse.Input}
    {work : parse.Input.dispatch_batch.closure_3} {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1
      iter s work dispatched) used rest (r, s')) :
    s'.root_view = s.root_view := by
  let spec := fun (_ : Unit)
      (args : core.ops.range.Range Usize × parse.Input × parse.Input.dispatch_batch.closure_3 × alloc.vec.Vec parse.Dispatched)
      (_ : Cursor pureSignature) (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input)
      (_ : Cursor pureSignature) =>
    out.2.root_view = args.2.1.root_view
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, work, dispatched) (used ++ rest) (r, s') rest hrun
  intro _ ⟨it, inp, wk, disp⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨o, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases o with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some wid =>
    obtain ⟨⟨⟨terms, lease⟩, t⟩, mid1, hfork, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨⟨st, s1⟩, mid2, hps, run⟩ := MBody.evalWith_bind_ok run
    have hs1 : s1.root_view = inp.root_view := by
      have ⟨u1, h1⟩ := bodyRun_of_evalWith_ofBody_local hps
      exact pooled_store_body_root_view_local (s := { inp with t := t }) h1
    obtain ⟨⟨w, wk1⟩, mid3, hwk, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨rRun, mid4, _, run⟩ := MBody.evalWith_bind_ok run
    cases rRun with
    | Ok handle =>
      obtain ⟨disp1, _, run1⟩ := bind_lift_ok run
      have hrec := ih () _ _ out tail (MBody.evalWith_call_ok run1)
      exact hrec.trans hs1
    | Err e =>
      obtain ⟨t1, _, run1⟩ := bind_lift_ok run
      obtain ⟨s2, _, hjoin, run2⟩ := bind_body_ok run1
      have hs2 : s2.root_view = s1.root_view := by
        obtain ⟨u2, rfl⟩ := body_prefix _ _ hjoin
        exact join_abandoned_body_root_view_local (s := { s1 with t := t1 }) hjoin
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run2
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hOut]; exact hs2.trans hs1

private theorem release_batch_root_view_local {s s' : parse.Input} {b : parse.Batch}
    (h : parse.Input.release_batch s b = .ok s') : s'.root_view = s.root_view := by
  unfold parse.Input.release_batch at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h; rfl

private theorem dispatch_batch_body_root_view_local {s s' : parse.Input}
    {p : Usize × Usize} {useNsLex : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch) (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_batch s p useNsLex) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch_batch.eq_body] at hrun
  obtain ⟨_, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨workers, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨s1, disp⟩, _, _, rfl, hdisp, hfin⟩ := BodyRun.bind hrun
  have hs1 : s1.root_view = s.root_view := by
    split at hdisp
    · obtain ⟨⟨d1, s2⟩, hd1, hret⟩ := BodyRun.bind_lift hdisp
      obtain ⟨h2, _⟩ := Prod.mk.inj (Result.ok_injective hret)
      rw [← h2]
      erw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hd1
      have h := dispatch_loop_1_root_view_local hd1
      exact h
    · obtain ⟨_, _, hdisp⟩ := BodyRun.lift_bind hdisp
      obtain ⟨_, _, _, rfl, _, hdisp⟩ := BodyRun.bind hdisp
      obtain ⟨_, _, hdisp⟩ := BodyRun.lift_bind hdisp
      obtain ⟨⟨d1, s2⟩, hd1, hret⟩ := BodyRun.bind_lift hdisp
      obtain ⟨h2, _⟩ := Prod.mk.inj (Result.ok_injective hret)
      rw [← h2]
      erw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hd1
      have h := dispatch_loop_3_root_view_local hd1
      exact h
  obtain ⟨hfin, -⟩ := BodyRun.lift hfin
  cases disp with
  | Ok _ =>
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact hs1
  | Err _ =>
    obtain ⟨s2, hs2, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1

private theorem recheck_body_root_view_local {s s' : parse.Input} {b : parse.Batch}
    {seen : Slice Bool} {before : Usize} {r : Option (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.recheck s b seen before) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.recheck.eq_body] at hrun
  obtain ⟨⟨_, t⟩, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨st, s1⟩, _, _, rfl, hps, hrun⟩ := BodyRun.bind hrun
  have hs1 : s1.root_view = s.root_view := pooled_store_body_root_view_local (s := { s with t := t }) hps
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨rc, _⟩, _, _, rfl, _, hrun⟩ := BodyRun.bind hrun
  obtain ⟨hfin, -⟩ := BodyRun.lift hrun
  cases rc with
  | Ok _ =>
    dsimp only at hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact hs1
  | Err _ =>
    dsimp only at hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact hs1

private theorem settle_batch_loop_body_root_view_local
    {iter : alloc.vec.into_iter.IntoIter parse.Dispatched} {s s' : parse.Input}
    {b : parse.Batch} {seen seen' : alloc.vec.Vec Bool} {cov cov' : Usize}
    {covOk covOk' : Bool} {ear ear' : Option (Usize × error_ast.Error error.Diagnostic)}
    {pan pan' : Option (Usize × error_ast.Error error.Diagnostic)} {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop iter s b seen cov covOk ear pan)
      used rest (s', seen', cov', covOk', ear', pan')) :
    s'.root_view = s.root_view := by
  let spec := fun (_ : Unit)
      (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input × parse.Batch ×
        alloc.vec.Vec Bool × Usize × Bool × Option (Usize × error_ast.Error error.Diagnostic) ×
        Option (Usize × error_ast.Error error.Diagnostic))
      (_ : Cursor pureSignature)
      (out : parse.Input × alloc.vec.Vec Bool × Usize × Bool ×
        Option (Usize × error_ast.Error error.Diagnostic) × Option (Usize × error_ast.Error error.Diagnostic))
      (_ : Cursor pureSignature) =>
    out.1.root_view = args.2.1.root_view
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch_loop.eq_body] at hrun
  refine Body.mutual_spec (spec := spec) _ ?_ () (iter, s, b, seen, cov, covOk, ear, pan) (used ++ rest)
    (s', seen', cov', covOk', ear', pan') rest hrun
  intro _ ⟨it, inp, ba, sn, cv, ok0, er0, pn0⟩ calls ih start out tail run
  dsimp only [spec] at run ⊢
  obtain ⟨⟨item, it'⟩, _, hnext, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨-, rfl⟩ := MBody.evalWith_lift_ok hnext
  cases item with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    obtain ⟨hOut, _⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | some _ =>
    obtain ⟨_, _, _, run1⟩ := bind_body_ok run
    obtain ⟨_, _, run2⟩ := bind_lift_ok run1
    obtain ⟨_, _, run3⟩ := bind_lift_ok run2
    obtain ⟨_, _, run4⟩ := bind_lift_ok run3
    obtain ⟨_, _, run5⟩ := bind_lift_ok run4
    obtain ⟨_, _, run6⟩ := bind_lift_ok run5
    obtain ⟨_, _, run7⟩ := bind_lift_ok run6
    obtain ⟨_, _, run8⟩ := bind_lift_ok run7
    obtain ⟨⟨upd, _⟩, _, run9⟩ := bind_lift_ok run8
    cases upd with
    | none =>
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run9)
    | some _ =>
      obtain ⟨_, _, run10⟩ := bind_lift_ok run9
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run10)

private theorem settle_batch_body_root_view_local {s s' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {b : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch s dispatched b) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.settle_batch.eq_body] at hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
  obtain ⟨⟨s1, seen1, covCount, covOk, earliest, panic1⟩, _, _, rfl, hloop, hrun⟩ := BodyRun.bind hrun
  have hs1 : s1.root_view = s.root_view := settle_batch_loop_body_root_view_local hloop
  cases panic1 with
  | some _ =>
    obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1
  | none =>
    dsimp only at hrun
    cases earliest with
    | some p =>
      dsimp only at hrun
      by_cases hreo : b.reordered = true
      · rw [dite_eq_left hreo] at hrun
        by_cases hgt : p.1 > 0#usize
        · rw [dite_eq_left hgt] at hrun
          obtain ⟨⟨_, s2⟩, _, _, rfl, hrec, hrun⟩ := BodyRun.bind hrun
          have hs2 : s2.root_view = s1.root_view := recheck_body_root_view_local hrec
          obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨s3, hs3, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
          obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut]; exact ((release_batch_root_view_local hs3).trans hs2).trans hs1
        · rw [dite_eq_right hgt] at hrun
          obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
          obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1
      · rw [dite_eq_right hreo] at hrun
        obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1
    | none =>
      dsimp only at hrun
      by_cases hcov : covOk = true
      · rw [dite_eq_left hcov] at hrun
        split at hrun
        · obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨⟨allOk, _⟩, _, hrun⟩ := BodyRun.lift_bind hrun
          by_cases hall : allOk = true
          · rw [dite_eq_left hall] at hrun
            obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
            obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
            obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
            rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1
          · rw [dite_eq_right hall] at hrun
            obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
            obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
            obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
            obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
            rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1
        · obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
          obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
          obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1
      · rw [dite_eq_right hcov] at hrun
        obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨_, _, hfin⟩ := BodyRun.bind_lift hrun
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]; exact (release_batch_root_view_local hs2).trans hs1

private theorem flush_body_root_view_local {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    s'.root_view = s.root_view := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.flush.eq_body] at hrun
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at hrun
  obtain ⟨ready, _, hrun⟩ := BodyRun.lift_bind hrun
  cases ready with
  | Err _ =>
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hOut]
  | Ok _ =>
    obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨_, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨⟨checked, mid⟩, _, _, rfl, hcheck, hfinish⟩ := BodyRun.bind hrun
    have hmid : mid.root_view = s.root_view := by
      rw [Leap.Host.Twin.Body.Kernel.parse.Input.check_queued_with_order.eq_body] at hcheck
      obtain ⟨empty, _, hcheck⟩ := BodyRun.lift_bind hcheck
      cases empty with
      | true =>
        rw [dite_eq_left rfl] at hcheck
        obtain ⟨hfin, -⟩ := BodyRun.lift hcheck
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hOut]
      | false =>
        rw [dite_eq_right Bool.false_ne_true] at hcheck
        erw [Leap.Host.Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L042_0.eq_body] at hcheck
        obtain ⟨⟨_, g1⟩, hbody, hret⟩ := BodyRun.bind_lift hcheck
        simp only [core.mem.replace] at hret
        obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective hret)
        rw [← hOut]
        erw [Leap.Host.Twin.Body.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once.eq_body] at hbody
        obtain ⟨⟨disp, s1⟩, _, _, rfl, hdisp, hsettle⟩ := BodyRun.bind hbody
        have hs1 : s1.root_view = s.root_view :=
          dispatch_batch_body_root_view_local (s := { s with transaction_failed := true }) hdisp
        cases disp with
        | Err _ =>
          obtain ⟨hfin, -⟩ := BodyRun.lift hsettle
          obtain ⟨_, hOut2⟩ := Prod.mk.inj (Result.ok_injective hfin)
          rw [← hOut2]; exact hs1
        | Ok p =>
          exact (settle_batch_body_root_view_local hsettle).trans hs1
    obtain ⟨_, _, htrans⟩ := BodyRun.bind_lift hfinish
    unfold parse.transaction.Input.transaction_result at htrans
    obtain ⟨bErr, _, htrans⟩ := bind_eq_ok htrans
    cases bErr with
    | true =>
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective htrans)
      rw [← hOut]; exact hmid
    | false =>
      obtain ⟨_, hOut⟩ := Prod.mk.inj (Result.ok_injective htrans)
      rw [← hOut]; exact hmid

/-- Local module-layer flush simulation built from `Layered.Stateful.ModuleFlush`,
preserving `g`, `s'.root_view = s.root_view`, and `s'.views = s.views`. -/
private theorem flush_repM_local
    {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    ∃ k',
      Model.KM.Step blake3 k (.session .flush) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      s'.root_view = s.root_view ∧
      s'.views = s.views ∧
      (r = .Ok () → k' = k.flushed ∧ ArenasExtend s' s ∧
        s'.jobs.val = [] ∧ RepM s' k' g ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepMFailed s' k' g ctr) := by
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have legal := (poolHandleFrame (flush_balanced s) hrun hq).2
  have hrootView : s'.root_view = s.root_view := flush_body_root_view_local hrun
  have hflWO : BodyRun (Twin.Body.Kernel.parse.Input.flush_with_order s false) used rest (r, s') := by
    change (Twin.Body.Kernel.parse.Input.flush s).eval
      (Twin.Body.Kernel.parse.Input.flush s).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
    rw [Twin.Body.Kernel.parse.Input.flush.eq_body] at hrun
    exact hrun
  have post := flush_with_order_simP entry rows hinv.base legal hflWO
  cases r with
  | Ok u =>
    cases u
    obtain ⟨checks, back, empty, ready⟩ := post.success rfl
    exact ⟨k.flushed, .flush hrep.notFailed.2 checks, post.frame.growth, hrootView, post.frame.views,
      fun _ => ⟨rfl, back, empty, post.frame.moduleReady hrep hrootView ready⟩,
      fun _ bad => by cases bad⟩
  | Err err =>
    exact ⟨{ k with failed := true }, .flushRefused, post.frame.growth, hrootView, post.frame.views,
      (fun bad => by cases bad),
      fun _ hit => ⟨rfl, post.frame.modulePoisoned hrep hrootView (post.refusal _ hit)⟩⟩

/-! ### 2. Packed body-to-source replay and preservation for `checkpoint_after_flush` -/

private theorem exclusive_source {α : Type} (a : alloc.sync.Arc α) :
    verified_exclusive.arc_exclusive_mut a = .ok (a, id) := by
  unfold verified_exclusive.arc_exclusive_mut
  rw [alloc.sync.Arc.get_mut.eq_source]
  simp [alloc.sync.Arc.get_mut.source, core.option.Option.expect0Mut1T0,
    core.option.Option.unwrapMut0T0, bind_ok]
  rfl

private theorem cursor_after {o : Option InputId} {α : Type} {q rest : Cursor pureSignature}
    {b : Body pureSignature α} {out : α}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : b.eval b.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureSessionProgram.closures o) rest := by
  obtain ⟨_, rfl⟩ := body_prefix _ _ run
  exact allReplies_suffix legal

private theorem append_to_empty {A : Type} {α : Type} {dst tail : alloc.vec.Vec α}
    (empty : dst.val = []) : alloc.vec.Vec.append A dst tail = .ok (tail, dst) := by
  unfold alloc.vec.Vec.append
  have fits : dst.val.length + tail.val.length ≤ Usize.max := by simp [empty]
  rw [dite_eq_left fits]
  congr 1
  apply Prod.ext
  · apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.from_val, empty, List.nil_append]
  · apply alloc.vec.Vec.ext
    simpa [alloc.vec.Vec.new] using empty.symm

private def appendBaseValues {α : Type} (values tail : alloc.vec.Vec α) (len : Usize)
    (back : alloc.vec.Vec α → alloc.vec.Vec α × Option (storage.Flat α)) :
    Result (storage.Base α × alloc.vec.Vec α) :=
  Std.bind (alloc.vec.Vec.append alloc.alloc.Global values tail) fun result =>
    let p := back result.1
    Result.ok (⟨p.1, len, p.2⟩, result.2)

private noncomputable def appendBaseBody (k : PureVecKind) (values tail : alloc.vec.Vec k.Elem)
    (len : Usize)
    (back : alloc.vec.Vec k.Elem → alloc.vec.Vec k.Elem × Option (storage.Flat k.Elem)) :
    Body pureSignature (storage.Base k.Elem × alloc.vec.Vec k.Elem) :=
  if _ : values.val.isEmpty = true then
    (Body.read (σ := pureSignature) (PureSite.vecCapacity k) tail).bind fun tailCap =>
      (Body.read (σ := pureSignature) (PureSite.vecCapacity k) values).bind fun valuesCap =>
        Body.lift (if (show Usize from tailCap) ≥ (show Usize from valuesCap) then
          let p := back tail
          Result.ok (⟨p.1, len, p.2⟩, values)
        else appendBaseValues values tail len back)
  else
    Body.lift (appendBaseValues values tail len back)

private theorem appendBaseBody_result {k : PureVecKind} {values tail : alloc.vec.Vec k.Elem}
    {len : Usize}
    {back : alloc.vec.Vec k.Elem → alloc.vec.Vec k.Elem × Option (storage.Flat k.Elem)}
    {q rest : Cursor pureSignature} {out : storage.Base k.Elem × alloc.vec.Vec k.Elem}
    (run : (appendBaseBody k values tail len back).eval
      (appendBaseBody k values tail len back).entry q = .ok (out, rest)) :
    appendBaseValues values tail len back = .ok out := by
  unfold appendBaseBody at run
  by_cases empty : values.val.isEmpty = true
  · replace run := (body_dite_pos empty).symm.trans run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨eq, _⟩ := body_lift_ok run
    have vals : values.val = [] := List.isEmpty_iff.mp empty
    have hEq : appendBaseValues values tail len back =
        Result.ok (⟨(back tail).1, len, (back tail).2⟩, values) := by
      unfold appendBaseValues
      rw [append_to_empty vals, bind_ok]
    simpa only [hEq, ite_self] using eq
  · exact (body_lift_ok ((body_dite_neg empty).symm.trans run)).1

private theorem base_append_normal {α : Type} (base : storage.Base α) (tail : alloc.vec.Vec α) :
    storage.Base.append base tail =
      match base.flat with
      | none =>
        appendBaseValues base.values tail (base.len.wrapping_add tail.len) (fun v => (v, none))
      | some flat1 =>
        appendBaseValues flat1.tail tail (base.len.wrapping_add tail.len)
          (fun v => (base.values, some { flat1 with tail := v })) := by
  unfold storage.Base.append
  cases hf : base.flat with
  | none =>
    simp only [bind_ok, lift, alloc.vec.Vec.is_empty, Aeneas.Std.uncurry_apply_pair]
    by_cases empty : base.values.val.isEmpty = true
    · rw [ite_eq_left empty]
      have vals : base.values.val = [] := List.isEmpty_iff.mp empty
      rw [appendBaseValues, append_to_empty vals, bind_ok]
      rw [alloc.vec.Vec.capacity.eq_source]
      simp [alloc.vec.Vec.capacity.source, core.mem.swap, bind_ok]
    · rw [ite_eq_right empty]
      rfl
  | some flat1 =>
    simp only [bind_ok, lift, alloc.vec.Vec.is_empty, Aeneas.Std.uncurry_apply_pair]
    by_cases empty : flat1.tail.val.isEmpty = true
    · rw [ite_eq_left empty]
      have vals : flat1.tail.val = [] := List.isEmpty_iff.mp empty
      rw [appendBaseValues, append_to_empty vals, bind_ok]
      rw [alloc.vec.Vec.capacity.eq_source]
      simp [alloc.vec.Vec.capacity.source, core.mem.swap, bind_ok]
    · rw [ite_eq_right empty]
      rfl

set_option hygiene false in
local macro "replay_base_append_packed" kind:term " using " equation:ident : tactic => `(tactic| (
  dsimp only at run
  rw [$equation:ident] at run
  obtain ⟨len, hlen, run⟩ := body_bind_lift_ok run
  have hlen : base.len.wrapping_add tail.len = len := Result.ok_injective hlen
  subst len
  obtain ⟨dst, hdst, run⟩ := body_bind_lift_ok run
  rw [base_append_normal base tail]
  cases hf : base.flat with
  | none =>
    rw [hf] at hdst
    cases Result.ok_injective hdst
    obtain ⟨empty, hempty, run⟩ := body_bind_lift_ok run
    have he : base.values.val.isEmpty = empty := Result.ok_injective hempty
    subst empty
    exact appendBaseBody_result (k := $kind) (q := q) run
  | some flat1 =>
    rw [hf] at hdst
    cases Result.ok_injective hdst
    obtain ⟨empty, hempty, run⟩ := body_bind_lift_ok run
    have he : flat1.tail.val.isEmpty = empty := Result.ok_injective hempty
    subst empty
    exact appendBaseBody_result (k := $kind) (q := q) run))

set_option hygiene false in
local macro "replay_arena_freeze_packed" kind:term " with " appendSource:ident " using " equation:ident : tactic =>
  `(tactic| (
    dsimp only at run
    rw [$equation:ident] at run
    obtain ⟨empty, hEmpty, run⟩ := body_bind_lift_ok run
    unfold verified_arena.Arena.freeze
    rw [hEmpty, bind_ok]
    by_cases h : empty = true
    · rw [ite_eq_left h]
      exact (body_lift_ok ((body_dite_pos h).symm.trans run)).1
    rw [ite_eq_right h]
    replace run := (body_dite_neg h).symm.trans run
    by_cases privateBase : a.private = true
    · rw [ite_eq_left privateBase]
      exact (body_lift_ok ((body_dite_pos privateBase).symm.trans run)).1
    rw [ite_eq_right privateBase]
    replace run := (body_dite_neg privateBase).symm.trans run
    by_cases leased : a.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨view, _, borrow, run⟩ := body_bind_ok run
    have borrowed := Leap.Host.Accessors.arc_exclusive_mut_transfer $kind legal borrow
    have hview := Result.ok_injective (borrowed.symm.trans (exclusive_source a.base))
    subst view
    obtain ⟨append, _, happend, run⟩ := body_bind_ok run
    have eq := $appendSource:ident happend
    dsimp only at eq
    rw [exclusive_source a.base, bind_ok]
    change ((storage.Base.append a.base a.tail) >>= _) = .ok out
    rw [eq, bind_tc_ok]
    exact (body_lift_ok run).1))

private theorem base_append_level_src {base : storage.Base level_ast.Univ}
    {tail : alloc.vec.Vec level_ast.Univ} {q rest : Cursor pureSignature}
    {out : storage.Base level_ast.Univ × alloc.vec.Vec level_ast.Univ}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i2962644282.LeapRefinement.Host.Twin.Bodies.L000_10 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append_packed .level using Twin.Body.Kernel.storage.Base.append.i2962644282.LeapRefinement.Host.Twin.Bodies.L000_10.eq_body

private theorem arena_freeze_level_src {o : Option InputId} {a : verified_arena.Arena level_ast.Univ}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena level_ast.Univ}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Twin.Bodies.L000_10 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze_packed .levelBase with base_append_level_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i2547216067.LeapRefinement.Host.Twin.Bodies.L000_10.eq_body

private theorem universes_freeze_packed_src {o : Option InputId} {q rest : Cursor pureSignature}
    {u out : term.Universes}
    (mapFlatOK : ∀ fm, u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.term.Universes.freeze u
      b.eval b.entry q = .ok (out, rest)) :
    term.Universes.freeze u = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Universes.freeze.eq_body] at run
  unfold term.Universes.freeze
  obtain ⟨frozen, _, arena, run⟩ := body_bind_ok run
  rw [arena_freeze_level_src legal arena, bind_ok]
  have legal := cursor_after legal arena
  rcases frozen with ⟨ready, levelsOut⟩
  obtain ⟨_, readyRun, run⟩ := body_bind_lift_ok run
  change (massert (ready = true) >>= _) = .ok out
  rw [readyRun, bind_tc_ok]
  obtain ⟨mapOut, _, interner, run⟩ := body_bind_ok run
  rw [Leap.Host.Transfer.verified_interner.Interner.freeze.i1455831908_src mapFlatOK legal interner, bind_ok]
  exact (body_lift_ok run).1

private theorem base_append_name_src {base : storage.Base (alloc.sync.Arc Str)}
    {tail : alloc.vec.Vec (alloc.sync.Arc Str)} {q rest : Cursor pureSignature}
    {out : storage.Base (alloc.sync.Arc Str) × alloc.vec.Vec (alloc.sync.Arc Str)}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_1 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append_packed .name using Twin.Body.Kernel.storage.Base.append.i1241205410.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem arena_freeze_name_src {o : Option InputId} {a : verified_arena.Arena (alloc.sync.Arc Str)}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena (alloc.sync.Arc Str)}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_0 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze_packed .nameBase with base_append_name_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i2003829803.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem base_append_name_key_src {base : storage.Base env.NameKey}
    {tail : alloc.vec.Vec env.NameKey} {q rest : Cursor pureSignature}
    {out : storage.Base env.NameKey × alloc.vec.Vec env.NameKey}
    (run : let b := Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_0 base tail
      b.eval b.entry q = .ok (out, rest)) :
    storage.Base.append base tail = .ok out := by
  replay_base_append_packed .nameKey using Twin.Body.Kernel.storage.Base.append.i1654680587.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body

private theorem arena_freeze_name_key_src {o : Option InputId} {a : verified_arena.Arena env.NameKey}
    {q rest : Cursor pureSignature} {out : Bool × verified_arena.Arena env.NameKey}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_1 a
      b.eval b.entry q = .ok (out, rest)) :
    verified_arena.Arena.freeze a = .ok out := by
  replay_arena_freeze_packed .nameKeyBase with base_append_name_key_src using Twin.Body.Kernel.verified_arena.Arena.freeze.i1578364354.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body

private theorem terms_freeze_packed_src {o : Option InputId} {q rest : Cursor pureSignature}
    {s : parse.Input} {rows : U32 → Option env.Decl} {out : term.Terms}
    (hp : RepPacked s rows)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.term.Terms.freeze s.t
      b.eval b.entry q = .ok (out, rest)) :
    term.Terms.freeze s.t = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.term.Terms.freeze.eq_body] at run
  unfold term.Terms.freeze
  obtain ⟨frozen, _, froz, run⟩ := body_bind_ok run
  rw [scope_freeze_src hp.packedNodesBase legal froz, bind_ok]
  have legal := cursor_after legal froz
  rcases frozen with ⟨ready, scope⟩
  obtain ⟨_, readyRun, run⟩ := body_bind_lift_ok run
  change (massert (ready = true) >>= _) = .ok out
  rw [readyRun, bind_tc_ok]
  obtain ⟨universes, _, h, run⟩ := body_bind_ok run
  have hlm : ∀ fm, s.t.u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hfm => (hp.levelMapFlat.flatOK fm hfm).1
  rw [universes_freeze_packed_src hlm legal h, bind_ok]
  exact (body_lift_ok run).1

private theorem environment_begin_packed_src {o : Option InputId} {ev : env.Environment}
    {q rest : Cursor pureSignature}
    {out : core.result.Result Usize (error_ast.Error error.Diagnostic) × env.Environment}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : let b := Twin.Body.Kernel.env.Environment.begin_transaction ev
      b.eval b.entry q = .ok (out, rest)) :
    env.Environment.begin_transaction ev = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.env.Environment.begin_transaction.eq_body] at run
  obtain ⟨_, noCompact, run⟩ := body_bind_lift_ok run
  obtain ⟨held, hheld, run⟩ := body_bind_lift_ok run
  unfold env.Environment.begin_transaction
  simp only [noCompact, bind_ok, hheld]
  by_cases declsHeld : held = true
  · rw [ite_eq_left declsHeld]
    exact (body_lift_ok ((body_dite_pos declsHeld).symm.trans run)).1
  · rw [ite_eq_right declsHeld]
    replace run := (body_dite_neg declsHeld).symm.trans run
    obtain ⟨namesHeld, hn, run⟩ := body_bind_lift_ok run
    rw [hn, bind_ok]
    by_cases names : namesHeld = true
    · rw [ite_eq_left names]
      exact (body_lift_ok ((body_dite_pos names).symm.trans run)).1
    · rw [ite_eq_right names]
      replace run := (body_dite_neg names).symm.trans run
      obtain ⟨frozenNames, _, freezeNames, run⟩ := body_bind_ok run
      rw [arena_freeze_name_src legal freezeNames, bind_ok]
      have legal := cursor_after legal freezeNames
      rcases frozenNames with ⟨namesReady, namesArena⟩
      obtain ⟨_, namesOK, run⟩ := body_bind_lift_ok run
      change (massert (namesReady = true) >>= _) = .ok out
      rw [namesOK, bind_tc_ok]
      obtain ⟨frozenKeys, _, freezeKeys, run⟩ := body_bind_ok run
      rw [arena_freeze_name_key_src legal freezeKeys, bind_ok]
      have legal := cursor_after legal freezeKeys
      rcases frozenKeys with ⟨keysReady, keysArena⟩
      obtain ⟨_, keysOK, run⟩ := body_bind_lift_ok run
      change (massert (keysReady = true) >>= _) = .ok out
      rw [keysOK, bind_tc_ok]
      obtain ⟨decls, _, borrowDecls, run⟩ := body_bind_ok run
      rw [Leap.Host.Accessors.arc_exclusive_mut_transfer .declMap legal borrowDecls, bind_ok]
      have legal := cursor_after legal borrowDecls
      rcases decls with ⟨declTable, declWrite⟩
      obtain ⟨journal, journalRun, run⟩ := body_bind_lift_ok run
      change (storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash declTable >>= _) = .ok out
      rw [journalRun, bind_tc_ok]
      obtain ⟨nameMap, _, borrowNameMap, run⟩ := body_bind_ok run
      rw [Leap.Host.Accessors.arc_exclusive_mut_transfer .nameMap legal borrowNameMap, bind_ok]
      exact (body_lift_ok run).1

private theorem checkpoint_after_flush_ok_src
    {o : Option InputId} {q : Cursor pureSignature}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {owner : Option U64} {cp : parse.transaction.Checkpoint}
    (hp : RepPacked s rows)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q =
      .ok (.Ok cp, s')) :
    parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s') := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at run
  obtain ⟨request, requestRun, run⟩ := body_bind_lift_ok run
  cases request with
  | Err err =>
    obtain ⟨out, _⟩ := body_lift_ok run
    obtain ⟨_, _, out⟩ := bind_eq_ok out
    cases (Prod.mk.inj (Result.ok_injective out)).1
  | Ok id =>
    obtain ⟨t, afterFreeze, freezeRun, run⟩ := body_bind_ok run
    obtain ⟨out, _, beginRun, run⟩ := body_bind_ok run
    obtain ⟨ret, _⟩ := body_lift_ok run
    have beginLegal := cursor_after hq freezeRun
    unfold parse.transaction.Input.checkpoint_after_flush
    have frozen := terms_freeze_packed_src hp hq freezeRun
    have beginning := environment_begin_packed_src beginLegal beginRun
    simp only [requestRun, frozen, beginning, bind_ok]
    exact ret

private theorem checkpoint_held_of_empty {ledger : env.MapLedger} (empty : ledger.holders.val = []) :
    env.MapLedger.held ledger = .ok false := by
  unfold env.MapLedger.held env.MapLedger.entry
  rw [env.MapLedger.entry_loop]
  simp [alloc.vec.Vec.len, empty, core.option.Option.is_some, bind_ok]

private theorem begin_transaction_readyP {s : parse.Input} {ev : env.Environment}
    {q rest : Cursor pureSignature} {err : error_ast.Error error.Diagnostic}
    (unleased : Unleased s)
    (run : let b := Twin.Body.Kernel.env.Environment.begin_transaction s.env
      b.eval b.entry q = .ok ((.Err err, ev), rest)) :
    False := by
  rw [Twin.Body.Kernel.env.Environment.begin_transaction.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨declsHeld, hdecls, run⟩ := body_bind_lift_ok run
  have decls : env.Environment.decls_held { s.env with checking_cache := none } = .ok false := by
    unfold env.Environment.decls_held
    change Std.bind (env.MapLedger.held s.env.decls_ledger)
      (fun b => if b then Result.ok true else Result.ok (decide (s.env.saved_decls_undo > 0#usize))) = _
    rw [checkpoint_held_of_empty unleased.1, bind_ok]
    simp [unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have noDecls : declsHeld = false := Result.ok_injective (hdecls.symm.trans decls)
  subst declsHeld
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨namesHeld, hnames, run⟩ := body_bind_lift_ok run
  have noNames : namesHeld = false :=
    Result.ok_injective (hnames.symm.trans (checkpoint_held_of_empty unleased.2.1))
  subst namesHeld
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  obtain ⟨tail, _⟩ := Leap.Host.PureRun.body_lift_ok run
  iterate 3 obtain ⟨_, _, tail⟩ := bind_eq_ok tail
  cases (Prod.mk.inj (Result.ok_injective tail)).1

private theorem checkpoint_after_flush_err_eq
    {q : Cursor pureSignature}
    {s s' : parse.Input} {owner : Option U64} {err : error_ast.Error error.Diagnostic}
    (unleased : Unleased s)
    (hrun : bodyAt (Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s owner) q =
      .ok (.Err err, s')) :
    s' = s := by
  obtain ⟨rest, run⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at run
  obtain ⟨draw, _, run⟩ := body_bind_lift_ok run
  cases draw with
  | Err reason =>
    obtain ⟨output, _⟩ := Leap.Host.PureRun.body_lift_ok run
    obtain ⟨_, _, output⟩ := bind_eq_ok output
    exact (Prod.mk.inj (Result.ok_injective output)).2.symm
  | Ok owner =>
    obtain ⟨_, _, _, run⟩ := body_bind_ok run
    obtain ⟨⟨started, ev⟩, _, start, run⟩ := body_bind_ok run
    cases started with
    | Err refusal =>
      exact (begin_transaction_readyP unleased start).elim
    | Ok names =>
      obtain ⟨output, _⟩ := Leap.Host.PureRun.body_lift_ok run
      iterate 7 obtain ⟨_, _, output⟩ := bind_eq_ok output
      cases (Prod.mk.inj (Result.ok_injective output)).1


private theorem arenaFreezePages {T : Type} [ArenaRecord T] {a a' : verified_arena.Arena T}
    {flag : Bool} (wf : ArenaWF a) (call : a.freeze = .ok (flag, a')) :
    basePages a'.base = basePages a.base := by
  unfold verified_arena.Arena.freeze at call
  obtain ⟨isEmpty, _, call⟩ := bind_eq_ok call
  split at call
  · cases (Prod.mk.inj (Result.ok_injective call)).2; rfl
  split at call
  · cases (Prod.mk.inj (Result.ok_injective call)).2; rfl
  split at call
  · cases (Prod.mk.inj (Result.ok_injective call)).2; rfl
  obtain ⟨⟨base, back⟩, borrow, call⟩ := bind_eq_ok call
  obtain ⟨rfl, restore⟩ := arc_exclusive_mut_ok arcBaseGetMutLaw borrow
  obtain ⟨⟨next, tail⟩, append, call⟩ := bind_eq_ok call
  cases (Prod.mk.inj (Result.ok_injective call)).2
  change basePages (back next) = basePages a.base
  rw [restore]
  have bounded : a.base.len.val + a.tail.val.length ≤ Usize.max := wf.bounded
  have shape := (base_append bounded append).2.2
  split at shape
  · rename_i h
    simp [basePages, h, shape.1]
  · rename_i h
    obtain ⟨_, _, made, _⟩ := shape
    simp [basePages, h, made]

private structure TermPagesKept (t t' : term.Terms) : Prop where
  packed : basePages t'.scope.packed.base = basePages t.scope.packed.base
  extra : basePages t'.scope.extra.base = basePages t.scope.extra.base
  levelArgs : basePages t'.scope.level_args.base = basePages t.scope.level_args.base
  wideMasks : basePages t'.scope.wide_masks.base = basePages t.scope.wide_masks.base
  nats : basePages t'.scope.nats.base = basePages t.scope.nats.base
  strs : basePages t'.scope.strs.base = basePages t.scope.strs.base
  freeBounds : basePages t'.scope.free_bounds.base = basePages t.scope.free_bounds.base
  levels : basePages t'.u.levels.base = basePages t.u.levels.base

private theorem termsFreezePages {t t' : term.Terms}
    (phys : TermsPhysOK t) (call : t.freeze = .ok t') : TermPagesKept t t' := by
  unfold term.Terms.freeze at call
  obtain ⟨⟨flag, sc⟩, storage, call⟩ := bind_eq_ok call
  obtain ⟨_, checked, call⟩ := bind_eq_ok call
  rw [massert_ok checked] at storage
  obtain ⟨u, universes, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.freeze at universes
  obtain ⟨⟨_, levels⟩, freezeLevels, universes⟩ := bind_eq_ok universes
  iterate 3 obtain ⟨_, _, universes⟩ := bind_eq_ok universes
  cases Result.ok_injective universes
  have levelPages := arenaFreezePages phys.levels.mem freezeLevels
  have wf := phys.store.terms.store
  unfold scope_backend.Storage.freeze at storage
  obtain ⟨leased, _, storage⟩ := bind_eq_ok storage
  cases leased
  case true => cases (Prod.mk.inj (Result.ok_injective storage)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at storage
  obtain ⟨leased, _, storage⟩ := bind_eq_ok storage
  cases leased
  case true => cases (Prod.mk.inj (Result.ok_injective storage)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at storage
  obtain ⟨leased, _, storage⟩ := bind_eq_ok storage
  cases leased
  case true => cases (Prod.mk.inj (Result.ok_injective storage)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at storage
  obtain ⟨staged, flush, storage⟩ := bind_eq_ok storage
  obtain ⟨⟨flag, packed⟩, freezePacked, storage⟩ := bind_eq_ok storage
  obtain ⟨⟨extra, args, masks, nats, strs, bounds, hints, successful⟩, rest, storage⟩ := bind_eq_ok storage
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective storage)
  obtain ⟨⟨fb, ft, ftb, rfl⟩, _, afterFlush⟩ := flush_free_tail_spec phys.store.terms flush
  have flushBase := (flush_free_tail_backing flush).2.1
  have packedPages := arenaFreezePages wf.packed freezePacked
  have aux : basePages extra.base = basePages t.scope.extra.base ∧
      basePages args.base = basePages t.scope.level_args.base ∧
      basePages masks.base = basePages t.scope.wide_masks.base ∧
      basePages nats.base = basePages t.scope.nats.base ∧
      basePages strs.base = basePages t.scope.strs.base ∧
      basePages bounds.base = basePages t.scope.free_bounds.base := by
    unwind rest
    all_goals
      first
      | (have impossible := congrArg (fun x => x.2.2.2.2.2.2.2) (Result.ok_injective rest)
         cases impossible; done)
      | (cases Result.ok_injective rest
         exact ⟨arenaFreezePages wf.extra (by assumption),
           arenaFreezePages wf.level_args (by assumption),
           arenaFreezePages wf.wide_masks (by assumption),
           arenaFreezePages wf.nats (by assumption),
           arenaFreezePages wf.strs (by assumption),
           (arenaFreezePages afterFlush.store.free_bounds (by assumption)).trans (congrArg basePages flushBase)⟩)
  exact ⟨packedPages, aux.1, aux.2.1, aux.2.2.1, aux.2.2.2.1, aux.2.2.2.2.1,
    aux.2.2.2.2.2, levelPages⟩

private theorem envBeginPages {before after : env.Environment} {n : Usize}
    (names : ArenaWF before.names) (keys : ArenaWF before.name_keys)
    (call : before.begin_transaction = .ok (.Ok n, after)) :
    basePages after.names.base = basePages before.names.base ∧
    basePages after.name_keys.base = basePages before.name_keys.base := by
  unfold env.Environment.begin_transaction at call
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨b1, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  obtain ⟨b2, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  obtain ⟨⟨_, frozenNames⟩, freezeNames, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, frozenKeys⟩, freezeKeys, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases (Prod.mk.inj (Result.ok_injective call)).2
  exact ⟨arenaFreezePages names freezeNames, arenaFreezePages keys freezeKeys⟩

private theorem BasePagesMatch_congr {T : Type} {b b' : storage.Base T}
    {img : Option (alloc.sync.Arc flat.Image)} (pages : basePages b' = basePages b)
    (prior : ∀ fl, b.flat = some fl → ∀ pg, fl.pages = some pg → img = some pg.cache.image) :
    ∀ fl, b'.flat = some fl → ∀ pg, fl.pages = some pg → img = some pg.cache.image := by
  intro fl flatAt pg pageAt
  have found : basePages b = some pg := pages ▸ (by simp [basePages, flatAt, pageAt])
  cases backing : b.flat with
  | none => simp [basePages, backing] at found
  | some original =>
    exact prior original backing pg (by simpa [basePages, backing] using found)

private theorem arenaReadsOfValues {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
    (wa : ArenaWF a) (wb : ArenaWF b) (h : arenaVals b = arenaVals a) : ArenaReads a b := by
  have len := congrArg List.length h
  rw [arenaVals_length wb, arenaVals_length wa] at len
  exact ⟨fun _ => wb, funext fun i => by rw [arenaCell_eq_vals wb, arenaCell_eq_vals wa, h], len⟩

private theorem extendingBaseOfValues {s s' : parse.Input} {img : flat.Image}
    (w : Layered.Check.ExtendingBaseWitness s img)
    (packed : ArenaReads s.t.scope.packed s'.t.scope.packed)
    (extra : ArenaReads s.t.scope.extra s'.t.scope.extra)
    (args : ArenaReads s.t.scope.level_args s'.t.scope.level_args)
    (wide : ArenaReads s.t.scope.wide_masks s'.t.scope.wide_masks)
    (nats : ArenaReads s.t.scope.nats s'.t.scope.nats)
    (strs : ArenaReads s.t.scope.strs s'.t.scope.strs)
    (levels : ArenaReads s.t.u.levels s'.t.u.levels)
    (names : ArenaReads s.env.names s'.env.names)
    (keys : ArenaReads s.env.name_keys s'.env.name_keys)
    (nodes : termCell s'.t.scope = termCell s.t.scope)
    (declsFlatEq : s'.env.decls.flat = s.env.decls.flat) :
    Layered.Check.ExtendingBaseOK s' img := by
  exact ⟨{
    all := w.all
    baseFmt := w.baseFmt
    baseDir := w.baseDir
    baseV := w.baseV
    loaded := w.loaded
    decoded := w.decoded
    derived := w.derived
    tables := w.tables
    packedLe := by rw [packed.len]; exact w.packedLe
    extraLe := by rw [extra.len]; exact w.extraLe
    levelArgsLe := by rw [args.len]; exact w.levelArgsLe
    wideMasksLe := by rw [wide.len]; exact w.wideMasksLe
    natsLe := by rw [nats.len]; exact w.natsLe
    strsLe := by rw [strs.len]; exact w.strsLe
    levelsLe := by rw [levels.len]; exact w.levelsLe
    namesLe := by rw [names.len]; exact w.namesLe
    prefixKeys := by simp only [keys.cell]; exact w.prefixKeys
    prefixDisplay := by simp only [names.cell]; exact w.prefixDisplay
    prefixLevels := by simp only [levels.cell]; exact w.prefixLevels
    prefixNodes := by simp only [nodes]; exact w.prefixNodes
    prefixPacked := by simp only [packed.cell]; exact w.prefixPacked
    prefixExtra := by simp only [extra.cell]; exact w.prefixExtra
    prefixLevelArgs := by simp only [args.cell]; exact w.prefixLevelArgs
    prefixWideMasks := by simp only [wide.cell]; exact w.prefixWideMasks
    prefixNats := by simp only [nats.cell]; exact w.prefixNats
    prefixStrs := by simp only [strs.cell]; exact w.prefixStrs
    declsFlat := by rw [declsFlatEq]; exact w.declsFlat
  }⟩

private theorem map_get_eq_of_undo {K V Q : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {HQ : core.hash.Hash Q} {EQ : core.cmp.Eq Q} {SQ : storage.StableHash Q}
    {B : core.borrow.Borrow K Q} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} (h : m' = { m with undo := m'.undo }) (q : Q) :
    storage.Map.get H E S HQ EQ SQ B P m' q = storage.Map.get H E S HQ EQ SQ B P m q := by
  rw [h]
  unfold storage.Map.get
  congr 1
  funext item
  cases item with
  | some _ => rfl
  | none =>
    dsimp only
    split
    · rfl
    · congr 1
      funext removed
      split
      · rfl
      · apply get_base_flat
        rfl

private theorem map_len_eq_of_undo {K V : Type}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {m m' : storage.Map K V} (h : m' = { m with undo := m'.undo }) :
    storage.Map.impl.len H E S m' = storage.Map.impl.len H E S m := by
  rw [h]
  unfold storage.Map.impl.len
  rfl

private theorem env_begin_decls_undo {ev ev' : env.Environment} {n : Usize}
    (h : env.Environment.begin_transaction ev = .ok (.Ok n, ev')) :
    alloc.sync.Arc.deref ev'.decls =
      { alloc.sync.Arc.deref ev.decls with undo := (alloc.sync.Arc.deref ev'.decls).undo } := by
  unfold env.Environment.begin_transaction at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hbor, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hrest⟩ := arc_exclusive_mut_ok (fun x o b hg => arcGetMutLaw x o b hg) hbor
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases (Prod.mk.inj (Result.ok_injective h)).2
  dsimp only [alloc.sync.Arc.deref]
  rw [hrest]
  exact map_begin_frame hm1

private theorem flatBaseOK_baseLenWF {T : Type} {inst : storage.PageRecord T} {b : storage.Base T}
    (hb : FlatBaseOK inst b) : BaseLenWF b := by
  unfold BaseLenWF
  cases hf : b.flat with
  | none => exact (hb.memLen hf).symm
  | some fl =>
    obtain ⟨_, _, hsum, hvals, _, _, _⟩ := hb.flatOK fl hf
    exact ⟨hvals, hsum.symm⟩

private theorem owner_map_begin_ops {o o' : storage.packed.OwnerMap}
    (h : storage.packed.OwnerMap.begin o = .ok o') :
    o' = { o with undo := o'.undo } ∧
    (∀ n, storage.packed.OwnerMap.lookup_entry o' n = storage.packed.OwnerMap.lookup_entry o n) ∧
    (∀ n, storage.packed.OwnerMap.owner o' n = storage.packed.OwnerMap.owner o n) ∧
    (∀ n, storage.packed.OwnerMap.declaration_row o' n = storage.packed.OwnerMap.declaration_row o n) ∧
    storage.packed.OwnerMap.impl.len o' = storage.packed.OwnerMap.impl.len o := by
  obtain ⟨hfr, -⟩ := owner_begin_frame h
  refine ⟨hfr, fun n => by rw [hfr]; rfl, fun n => by rw [hfr]; rfl,
    fun n => by rw [hfr]; rfl, by rw [hfr]; rfl⟩

private structure ViewsBeginSteps (v mv : parse.views.ModuleViews) (mark : parse.views.ViewsMark) : Prop where
  modules : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash v.modules = .ok mv.modules
  ordinals : storage.Map.begin (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
    (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
    alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash v.ordinals_by_name = .ok mv.ordinals_by_name
  artifacts : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash v.artifacts = .ok mv.artifacts
  owners : storage.packed.OwnerMap.begin v.owners = .ok mv.owners
  copies : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash v.copies = .ok mv.copies
  copyOf : storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
    U32.Insts.Leap_kernelStorageStableHash v.copy_of = .ok mv.copy_of
  shape : mv = { v with
    modules := mv.modules
    ordinals_by_name := mv.ordinals_by_name
    owners := mv.owners
    artifacts := mv.artifacts
    copies := mv.copies
    copy_of := mv.copy_of }
  markEq : mark = {
    closures := v.closures.len
    base := v.base
    repeated := v.repeated.len
    current := v.current
    next_row := v.next_row
    blocks := alloc.vec.Vec.len v.installed_blocks
    unexposed_undo := alloc.vec.Vec.len v.unexposed_undo
    unexposed_len := alloc.vec.Vec.len v.unexposed_owner.deref
    unexposed_native := alloc.vec.Vec.len v.unexposed_native }

private theorem views_begin_steps {v mv : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = .ok (mark, mv)) : ViewsBeginSteps v mv mark := by
  unfold parse.views.ModuleViews.begin at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨m2, hm2, h⟩ := bind_eq_ok h
  obtain ⟨om, hom, h⟩ := bind_eq_ok h
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  simp only [storage.Base.impl.len, lift, bind_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨hm, hm1, hm2, hom, hm3, hm4, rfl, rfl⟩

private theorem viewMapJournaled_begin {K V : Type} [DecidableEq K]
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {field : parse.views.ModuleViews → storage.Map K V}
    {s s' : parse.Input} {g : RepGhost} {m : SavedMark}
    (hm : m.inpC = s')
    (prior : ViewMapJournaled field s.views g.marks)
    (hcall : storage.Map.begin H E S (field s.views) = .ok (field s'.views)) :
    ViewMapJournaled field s'.views (m :: g.marks) := by
  obtain ⟨hj, hsnap, hflat⟩ := journaled_begin H E S prior.1 hcall
  refine ⟨?_, ?_⟩
  · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hm, hsnap]
    exact hj
  · intro m' hm'
    rcases List.mem_cons.mp hm' with rfl | hm'
    · rw [hm]
    · exact hflat.trans (prior.2 m' hm')

private theorem pairwise_snoc_dup {α : Type} {R : α → α → Prop} {L : List α} {x y : α}
    (h : (L ++ [x]).Pairwise R) (hrefl : R y y) (htrans : ∀ a, R a x → R a y) :
    (L ++ [y] ++ [y]).Pairwise R := by
  rw [List.pairwise_append] at h
  obtain ⟨hL, -, hLx⟩ := h
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hL, by simp [hrefl], fun a ha b hb => ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, or_self] at hb
  subst hb
  exact htrans a (hLx a ha x (by simp))

private theorem arenasExtend_of_values {s s' : parse.Input}
    (hpS : TermStoreWF s.t.scope) (hpT : TermStoreWF s'.t.scope)
    (hlS : ArenaWF s.t.u.levels) (hlT : ArenaWF s'.t.u.levels)
    (hnS : ArenaWF s.env.names) (hnT : ArenaWF s'.env.names)
    (hkS : ArenaWF s.env.name_keys) (hkT : ArenaWF s'.env.name_keys)
    (hTE : TermArenasEq s'.t.scope s.t.scope)
    (hLV : arenaVals s'.t.u.levels = arenaVals s.t.u.levels)
    (hNV : arenaVals s'.env.names = arenaVals s.env.names)
    (hKV : arenaVals s'.env.name_keys = arenaVals s.env.name_keys) :
    ArenasExtend s s' ∧ ArenasExtend s' s := by
  have extF {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (wa : ArenaWF a) (wb : ArenaWF b) (hv : arenaVals b = arenaVals a) :
      ArenaExtends a b := fun i x hx => by
    rw [arenaCell_eq_vals wb, hv, ← arenaCell_eq_vals wa]; exact hx
  have extB {T : Type} [ArenaRecord T] {a b : verified_arena.Arena T}
      (wa : ArenaWF a) (wb : ArenaWF b) (hv : arenaVals b = arenaVals a) :
      ArenaExtends b a := fun i x hx => by
    rw [arenaCell_eq_vals wa, ← hv, ← arenaCell_eq_vals wb]; exact hx
  refine ⟨⟨⟨by rw [hTE.packed], by rw [hTE.extra], by rw [hTE.level_args], by rw [hTE.wide_masks],
      by rw [hTE.nats], by rw [hTE.strs], by rw [hLV]⟩,
    ⟨by rw [hNV], by rw [hKV]⟩,
    hTE.symm.extends hpS hpT, extF hlS hlT hLV, extF hnS hnT hNV, extF hkS hkT hKV⟩,
    ⟨⟨by rw [hTE.packed], by rw [hTE.extra], by rw [hTE.level_args], by rw [hTE.wide_masks],
      by rw [hTE.nats], by rw [hTE.strs], by rw [hLV]⟩,
    ⟨by rw [hNV], by rw [hKV]⟩,
    hTE.extends hpT hpS, extB hlS hlT hLV, extB hnS hnT hNV, extB hkS hkT hKV⟩⟩

private theorem checkpoint_repPacked_and_image {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {owner : Option U64} {cp : parse.transaction.Checkpoint}
    (hp : RepPacked s rows)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    RepPacked s' rows ∧ ArenasExtend s s' ∧ ArenasExtend s' s ∧
      (∀ img, SingleBaseImage s img → SingleBaseImage s' img) := by
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, -, -, -, hvb, -, -, rfl, -⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, htN, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.terms.phys hp.termNames hfz
  obtain ⟨hbk, -, hkF, hrF, -, -⟩ := env_begin_frame (rows := rows) hbeg
  obtain ⟨hag, hwN, hwK, -, -, -⟩ := env_begin_agrees hbeg hp.keys.keys.tables.1 hp.keys.keys.tables.2.1
  have hTB := terms_freeze_backing hfz
  have hhp : t.scope.hints.packed = s.t.scope.hints.packed :=
    hTB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlmFlat := Layered.Session.terms_freeze_map_flat hfz
  have hvbS := views_begin_steps hvb
  obtain ⟨_, _, hownEq, hrowEq, _⟩ := owner_map_begin_ops hvbS.owners
  have hwS := hp.terms.phys.store.terms.store
  have hwT := htP.store.terms.store
  have hlenN : arenaLen e.names = arenaLen s.env.names :=
    arenaLen_agree hp.keys.keys.tables.1 hwN hag.2.2.2.2.2.2.1
  have hlenP : termLen t.scope = termLen s.t.scope :=
    (arenaReadsOfValues hwS.packed hwT.packed hTE.packed).len
  have hStrs := (arenaReadsOfValues hwS.strs hwT.strs hTE.strs).cell
  have hNames := (arenaReadsOfValues hp.keys.keys.tables.1 hwN hag.2.2.2.2.2.2.1).cell
  have hCells := hTE.cells_eq hwT hwS
  have hpreT : TermsPrefix s.t t :=
    ⟨by simp only [hTE.packed, List.prefix_refl], by simp only [hTE.extra, List.prefix_refl],
      by simp only [hTE.level_args, List.prefix_refl], by simp only [hTE.wide_masks, List.prefix_refl],
      by simp only [hTE.nats, List.prefix_refl], by simp only [hTE.strs, List.prefix_refl],
      by simp only [hLV, List.prefix_refl]⟩
  let sOut : parse.Input := { s with t := t, env := e, names := im, levels := im1, exprs := im2, transaction := some o, views := mv }
  obtain ⟨hext, hext'⟩ := arenasExtend_of_values (s := s) (s' := sOut) hwS hwT
    hp.terms.phys.levels.mem htP.levels.mem
    hp.keys.keys.tables.1 hwN hp.keys.keys.tables.2.1 hwK hTE hLV hag.2.2.2.2.2.2.1 hag.2.2.2.2.2.2.2
  have termPages := termsFreezePages hp.terms.phys hfz
  obtain ⟨namesPages, keysPages⟩ := envBeginPages hp.keys.keys.tables.1 hp.keys.keys.tables.2.1 hbeg
  have transfer : ∀ img, SingleBaseImage s img → SingleBaseImage sOut img := by
    intro img prior
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩ := prior
    dsimp only [sOut]
    exact ⟨BasePagesMatch_congr termPages.packed p1, BasePagesMatch_congr termPages.extra p2,
      BasePagesMatch_congr termPages.levelArgs p3, BasePagesMatch_congr termPages.wideMasks p4,
      BasePagesMatch_congr termPages.nats p5, BasePagesMatch_congr termPages.strs p6,
      BasePagesMatch_congr termPages.freeBounds p7, BasePagesMatch_congr termPages.levels p8,
      BasePagesMatch_congr namesPages p9, BasePagesMatch_congr keysPages p10,
      by simpa only [hlmFlat] using p11, by simpa only [hag.2.2.2.1] using p12,
      by simpa only [hag.2.2.2.2.2.1] using p13, by simpa only [hag.2.1] using p14,
      by simpa only [hhp] using p15⟩
  have hBaseCoh : ∃ baseImg, SingleBaseImage sOut baseImg ∧
      ∀ img, baseImg = some img → Layered.Check.ExtendingBaseOK sOut img := by
    obtain ⟨baseImg, hImg, hExt⟩ := hp.baseCoherence
    refine ⟨baseImg, transfer baseImg hImg, fun img himg => ?_⟩
    obtain ⟨w⟩ := hExt img himg
    exact extendingBaseOfValues w
      (arenaReadsOfValues hwS.packed hwT.packed hTE.packed)
      (arenaReadsOfValues hwS.extra hwT.extra hTE.extra)
      (arenaReadsOfValues hwS.level_args hwT.level_args hTE.level_args)
      (arenaReadsOfValues hwS.wide_masks hwT.wide_masks hTE.wide_masks)
      (arenaReadsOfValues hwS.nats hwT.nats hTE.nats)
      (arenaReadsOfValues hwS.strs hwT.strs hTE.strs)
      (arenaReadsOfValues hp.terms.phys.levels.mem htP.levels.mem hLV)
      (arenaReadsOfValues hp.keys.keys.tables.1 hwN hag.2.2.2.2.2.2.1)
      (arenaReadsOfValues hp.keys.keys.tables.2.1 hwK hag.2.2.2.2.2.2.2)
      hCells hag.2.1
  have hOwnerOK : OwnerMapOK mv.owners := fun x => by
    rw [hvbS.shape]
    simpa only [hownEq x, hrowEq x] using hp.ownerMapOK x
  have hEnvRows : EnvRows e rows := hrF hp.envRows
  have chains := htP.store.hints
  refine ⟨{
    envRows := hEnvRows
    keys := ⟨hkF hp.keys.keys, fun i nm h => hp.keys.displayUtf8 i nm (by rwa [hNames] at h)⟩
    bounded := ⟨hwT.packed.bounded, hwT.extra.bounded, hwT.level_args.bounded,
      hwT.wide_masks.bounded, hwT.nats.bounded, hwT.strs.bounded, hwT.free_bounds.bounded,
      htP.levels.mem.bounded, hwN.bounded, hwK.bounded⟩
    terms := ⟨htP, fun i str h => hp.terms.strsUtf8 i str (by rwa [hStrs] at h)⟩
    termNames := ⟨fun i u hu => by rw [hlenN]; exact htN.levels i u hu,
      fun i nd hc => by rw [hlenN]; exact htN.nodes i nd hc⟩
    envNames := by rw [hlenN]; exact hp.envNames
    envHandles := envHandlesIn_mono_terms hwS hwT hp.terms.phys.levels.mem htP.levels.mem
      hp.envHandles hpreT
    quotValid := hp.quotValid
    unleased := hp.unleased.of_backing hbk hTB
    compactNone := hbk.2.2.2.2.2.2.2.2.2.1.trans hp.compactNone
    packedNodesBase := hwT.packed.base
    extraBase := hwT.extra.base
    levelArgsBase := hwT.level_args.base
    wideMasksBase := hwT.wide_masks.base
    natsBase := hwT.nats.base
    strsBase := hwT.strs.base
    freeBoundsBase := hwT.free_bounds.base
    levelsBase := htP.levels.mem.base
    namesBase := hwN.base
    nameKeysBase := hwK.base
    levelMapFlat := levelMapOfSameFlat hp.levelMapFlat hlmFlat
    nameMapFlat := hp.nameMapFlat.of_flat_eq hag.2.2.2.1 fun key allowed => by
      change ∃ o, nameGet e key = .ok o
      rw [nameGet_agree hag]
      exact hp.nameMapFlat.total key allowed
    nameInternFlat := hp.nameInternFlat.of_flat_eq hag.2.2.2.2.2.1 fun key allowed => by
      change ∃ o, internGet e key = .ok o
      rw [internGet_agree hag]
      exact hp.nameInternFlat.total key allowed
    declsFlat := hp.declsFlat.of_flat_eq hag.2.1 fun key _ => ⟨rows key, hEnvRows.map key⟩
    baseCoherence := hBaseCoh
    ownerMapOK := hOwnerOK
    hintsOK := fun hi atHint => by
      have old := hp.hintsOK hi (hhp ▸ atHint)
      simpa only [hlenP, hlenN] using old
    hintChains := ⟨chains.headsIn, chains.prevDown, chains.prevKeysIn, chains.prevInj,
      chains.headNotPrev, chains.headsInj⟩
    hintBasesUnpacked := hTB.hintBasesUnpacked hp.hintBasesUnpacked
    depsTail := hp.depsTail }, hext, hext', transfer⟩

private theorem checkpoint_repViews {s s' : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {owner : Option U64} {cp : parse.transaction.Checkpoint}
    (hp : RepPacked s rows) (hviews : RepViews s k rows)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    RepViews s' k rows := by
  obtain ⟨hp', hext, hext', -⟩ := checkpoint_repPacked_and_image hp hcall
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, -, -, -, hvb, -, -, rfl, -⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.terms.phys hp.termNames hfz
  obtain ⟨hag, hwN, hwK, -, -, -⟩ := env_begin_agrees hbeg hp.keys.keys.tables.1 hp.keys.keys.tables.2.1
  have hvbS := views_begin_steps hvb
  have hModFr := map_begin_frame hvbS.modules
  have hOrdFr := map_begin_frame hvbS.ordinals
  have hArtFr := map_begin_frame hvbS.artifacts
  have hCopFr := map_begin_frame hvbS.copies
  have hCofFr := map_begin_frame hvbS.copyOf
  obtain ⟨_, hloEq, hOwnEq, _, hOwnLen⟩ := owner_map_begin_ops hvbS.owners
  have hModGet : ∀ x, lookupModU32 mv.modules x = lookupModU32 s.views.modules x := fun x =>
    map_get_eq_of_undo hModFr x
  have hModLen : Layered.Session.mapLen mv.modules = Layered.Session.mapLen s.views.modules :=
    map_len_eq_of_undo hModFr
  have hOrdGet : ∀ x, lookupStrU32 mv.ordinals_by_name x = lookupStrU32 s.views.ordinals_by_name x :=
    fun x => map_get_eq_of_undo hOrdFr x
  have hArtGet : ∀ x, lookupArtifactMap mv.artifacts x = lookupArtifactMap s.views.artifacts x :=
    fun x => map_get_eq_of_undo hArtFr x
  have hArtLen : Layered.Session.mapLen mv.artifacts = Layered.Session.mapLen s.views.artifacts :=
    map_len_eq_of_undo hArtFr
  have hCopGet : ∀ x, lookupCopiesMap mv.copies x = lookupCopiesMap s.views.copies x := fun x =>
    map_get_eq_of_undo hCopFr x
  have hCofGet : ∀ x, lookupModU32 mv.copy_of x = lookupModU32 s.views.copy_of x := fun x =>
    map_get_eq_of_undo hCofFr x
  have hlenN : arenaLen e.names = arenaLen s.env.names :=
    arenaLen_agree hp.keys.keys.tables.1 hwN hag.2.2.2.2.2.2.1
  have hlenL : arenaLen t.u.levels = arenaLen s.t.u.levels :=
    arenaLen_agree hp.terms.phys.levels.mem htP.levels.mem hLV
  have hcellL : arenaCell t.u.levels = arenaCell s.t.u.levels :=
    (arenaReadsOfValues hp.terms.phys.levels.mem htP.levels.mem hLV).cell
  have hInc : ∀ a b, parse.views.ModuleViews.includes mv a b =
      parse.views.ModuleViews.includes s.views a b := fun a b => by
    unfold parse.views.ModuleViews.includes
    rw [hvbS.shape]
  have hVis : ∀ x, parse.views.ModuleViews.visible mv x = parse.views.ModuleViews.visible s.views x := by
    intro x
    unfold parse.views.ModuleViews.visible
    have hcur : mv.current = s.views.current := by rw [hvbS.shape]
    rw [hcur]
    cases s.views.current with
    | none => rfl
    | some cur =>
      dsimp only
      rw [hOwnEq x]
      congr 1
      funext o0
      cases o0 with
      | none => rfl
      | some own => exact hInc cur own
  let sOut : parse.Input := { s with t := t, env := e, names := im, levels := im1, exprs := im2, transaction := some o, views := mv }
  have hUnowned : parse.views.Input.has_unowned_declarations sOut =
      parse.views.Input.has_unowned_declarations s := by
    dsimp only [sOut]
    unfold parse.views.Input.has_unowned_declarations env.Environment.impl.decls
    simp only [bind_ok]
    rw [map_len_eq_of_undo (env_begin_decls_undo hbeg), hOwnLen]
  have hArtMatch : ∀ rawArt art, InstalledArtifactMatches s rawArt art →
      InstalledArtifactMatches sOut rawArt art := by
    intro rawArt art prior
    obtain ⟨a1, a2, a3, a4, a5, ⟨cnt, hcnt, hcntEq, hd1, hd2, hn, hl⟩,
      tblBytes, names, levels, terms, bootRows, henc, hdec, hlen, hrows, hlvls⟩ := prior
    refine ⟨a1, a2, a3, a4, a5, ⟨cnt, hcnt, hcntEq, ?_, ?_, ?_, ?_⟩,
      tblBytes, names, levels, terms, bootRows, henc, ?_, hlen, ?_, ?_⟩
    · intro i nm hi hat
      obtain ⟨h, hdecl, hden⟩ := hd1 i nm hi hat
      exact ⟨h, hdecl, hden.mono hext⟩
    · intro i h hdecl
      obtain ⟨nm, hat, hden, hlt⟩ := hd2 i h hdecl
      exact ⟨nm, hat, hden.mono hext, by dsimp only [sOut]; rw [hlenN]; exact hlt⟩
    · intro i h hnm
      dsimp only [sOut]; rw [hlenN]; exact hn i h hnm
    · intro i h poly hlv
      obtain ⟨hlt, hcl⟩ := hl i h poly hlv
      exact ⟨by dsimp only [sOut]; rw [hlenL]; exact hlt, fun hp0 => by
        dsimp only [sOut]
        have h0 := hcl hp0
        simpa only [LevelClosedA, hcellL] using h0⟩
    · dsimp only [sOut]; simpa only [hlenN] using hdec
    · intro r hr ru hru
      dsimp only [sOut]
      simp only [hCofGet]
      exact hrows r hr ru hru
    · intro x hx hz
      dsimp only [sOut]
      have h0 := hlvls x hx hz
      simpa only [LevelClosedA, hcellL] using h0
  have hnmEq : mv.native_modules = s.views.native_modules := by rw [hvbS.shape]
  have hniEq : mv.native_indices = s.views.native_indices := by rw [hvbS.shape]
  have hcurEq : mv.current = s.views.current := by rw [hvbS.shape]
  have hlocEq : mv.«local» = s.views.«local» := by rw [hvbS.shape]
  have hmintEq : mv.minted = s.views.minted := by rw [hvbS.shape]
  have hblksEq : mv.installed_blocks = s.views.installed_blocks := by rw [hvbS.shape]
  have hidsEq : mv.identities = s.views.identities := by rw [hvbS.shape]
  have hpdefsEq : mv.partial_definitions = s.views.partial_definitions := by rw [hvbS.shape]
  refine {
    rootEq := hviews.rootEq
    nativesByIdx := fun idx => by
      simpa only [parse.views.Input.native_module_name, hnmEq] using hviews.nativesByIdx idx
    nativesByName := fun raw nm hnm => by
      simpa only [parse.views.Input.native_module_index, hniEq] using hviews.nativesByName raw nm hnm
    artifactsMatch := fun idx => by
      obtain ⟨o0, hget, hiff, hcoupled⟩ := hviews.artifactsMatch idx
      exact ⟨o0, by rw [hArtGet]; exact hget, hiff, fun rawArt art ho hart =>
        hArtMatch rawArt art (hcoupled rawArt art ho hart)⟩
    registryMatch := by
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hviews.registryMatch
      have hnames : mv.names = s.views.names := by rw [hvbS.shape]
      have hclos : mv.closures = s.views.closures := by rw [hvbS.shape]
      have hpars : mv.parents = s.views.parents := by rw [hvbS.shape]
      refine ⟨by rw [hnames, hclos]; exact r1, by rw [hpars, hclos]; exact r2,
        by rw [hidsEq, hclos]; exact r3, by rw [hArtLen]; exact r4, by rw [hModLen]; exact r5,
        fun idx => by simp only [hModGet, hclos]; exact r6 idx,
        fun idx1 idx2 ord1 ord2 h1 h2 => by
          rw [hModGet] at h1 h2
          rw [hInc]
          exact r7 idx1 idx2 ord1 ord2 h1 h2,
        fun idx ord art h1 h2 => by
          rw [hModGet] at h1
          simp only [hnames, hOrdGet]
          exact r8 idx ord art h1 h2,
        fun v nm idx curOrd hv hnat hidx hmod => by
          rw [hModGet] at hmod
          simp only [hnames, hOrdGet]
          exact r9 v nm idx curOrd hv hnat hidx hmod⟩
    ownersMatch := ⟨by rw [hUnowned]; exact hviews.ownersMatch.1,
      fun hd raw r hrow hdr => by
        obtain ⟨o0, ho, hnone, hsome⟩ := hviews.ownersMatch.2 hd raw r hrow (hdr.mono hext')
        refine ⟨o0, by rw [hOwnEq]; exact ho, hnone, fun ord hord => ?_⟩
        obtain ⟨idx, hidx, hkow⟩ := hsome ord hord
        exact ⟨idx, by rw [hModGet]; exact hidx, hkow⟩⟩
    viewMatch := by
      have hdimp : mv.direct_imports = s.views.direct_imports := by rw [hvbS.shape]
      refine ⟨by rw [hcurEq]; exact hviews.viewMatch.1,
        fun hnone => by rw [hdimp, hblksEq]; exact hviews.viewMatch.2.1 hnone,
        fun v hv => by
          obtain ⟨curOrd, idx, v1, v2, v3, v4, v5, v6, v7⟩ := hviews.viewMatch.2.2.1 v hv
          refine ⟨curOrd, idx, by rw [hcurEq]; exact v1, v2, by rw [hModGet]; exact v3,
            fun ord => by simp only [hInc, hModGet]; exact v4 ord,
            by rw [hdimp]; exact v5,
            by rw [hdimp]; exact v6,
            fun hnat => by
              obtain ⟨hlens, hfor⟩ := v7 hnat
              rw [hblksEq]
              exact ⟨hlens, hfor.imp fun _ _ blk => blk.imp fun _ _ dn => dn.mono hext⟩⟩,
        fun h nm hrow hdn => by
          rw [hVis]
          exact hviews.viewMatch.2.2.2 h nm hrow (hdn.mono hext')⟩
    displayRouting := by
      refine ⟨fun c disp hget => ?_, fun disp actual hget => ?_,
        fun c disp hget => ?_, fun disp cs hget => ?_⟩
      · rw [hCofGet] at hget
        obtain ⟨hc, hd, cn, dn, n1, n2, pl⟩ := hviews.displayRouting.1 c disp hget
        exact ⟨by rw [hlenN]; exact hc, by rw [hlenN]; exact hd,
          cn, dn, n1.mono hext, n2.mono hext, pl⟩
      · rw [hlocEq] at hget
        obtain ⟨ha, hroute, hvis⟩ := hviews.displayRouting.2.1 disp actual hget
        refine ⟨by rw [hlenN]; exact ha, ?_, fun hsome => by rw [hVis]; exact hvis hsome⟩
        rcases hroute with rfl | hco | hmi
        · exact .inl rfl
        · exact .inr (.inl (by rw [hCofGet]; exact hco))
        · exact .inr (.inr (by rw [hmintEq]; exact hmi))
      · rw [hmintEq] at hget
        obtain ⟨hc, hd, cn, dn, n1, n2, pl⟩ := hviews.displayRouting.2.2.1 c disp hget
        exact ⟨by rw [hlenN]; exact hc, by rw [hlenN]; exact hd,
          cn, dn, n1.mono hext, n2.mono hext, pl⟩
      · rw [hCopGet] at hget
        intro c hc
        obtain ⟨hlt, hroute⟩ := hviews.displayRouting.2.2.2 disp cs hget c hc
        refine ⟨by rw [hlenN]; exact hlt, ?_⟩
        rcases hroute with rfl | hco
        · exact .inl rfl
        · exact .inr (by rw [hCofGet]; exact hco)
    quotientDisplay := fun x raw r q fam eqNm hrow hdr hkind hnotType => by
      rcases hviews.quotientDisplay x raw r q fam eqNm hrow (hdr.mono hext') hkind hnotType with
        ⟨hdn, hno⟩ | ⟨disp, cs, hdn, hgot, hmem⟩
      · exact .inl ⟨hdn.mono hext, fun cs h => by rw [hCopGet] at h; exact hno cs h⟩
      · exact .inr ⟨disp, cs, hdn.mono hext, by rw [hCopGet]; exact hgot, hmem⟩
    quotientCopyOwners := ⟨
      fun key cs hget => by
        rw [hCopGet] at hget
        obtain ⟨hlt, dn, hdn, hnr⟩ := hviews.quotientCopyOwners.1 key cs hget
        exact ⟨by rw [hlenN]; exact hlt, dn, hdn.mono hext, hnr⟩,
      fun hr disp actual qk hrt hne hden => by
        have hrt0 : lookupModU32 s.views.«local» disp = .ok (some actual) ∨
            lookupModU32 s.views.minted actual = .ok (some disp) ∨
            lookupModU32 s.views.copy_of actual = .ok (some disp) := by
          rcases hrt with h | h | h
          · exact .inl (by rwa [hlocEq] at h)
          · exact .inr (.inl (by rwa [hmintEq] at h))
          · exact .inr (.inr (by rwa [hCofGet] at h))
        exact hviews.quotientCopyOwners.2 hr disp actual qk hrt0 hne (hden.mono hext')⟩
    eqCopyIsEqName := fun c disp cn hrt hdisp hc => by
      have hrt0 : lookupModU32 s.views.copy_of c = .ok (some disp) ∨
          lookupModU32 s.views.minted c = .ok (some disp) ∨
          lookupModU32 s.views.«local» disp = .ok (some c) := by
        rcases hrt with h | h | h
        · exact .inl (by rwa [hCofGet] at h)
        · exact .inr (.inl (by rwa [hmintEq] at h))
        · exact .inr (.inr (by rwa [hlocEq] at h))
      exact hviews.eqCopyIsEqName c disp cn hrt0 (hdisp.mono hext') (hc.mono hext')
    anonNotCopied := fun disp actual hrt hne hden => by
      have hrt0 : lookupModU32 s.views.«local» disp = .ok (some actual) ∨
          lookupModU32 s.views.minted actual = .ok (some disp) ∨
          lookupModU32 s.views.copy_of actual = .ok (some disp) := by
        rcases hrt with h | h | h
        · exact .inl (by rwa [hlocEq] at h)
        · exact .inr (.inl (by rwa [hmintEq] at h))
        · exact .inr (.inr (by rwa [hCofGet] at h))
      exact hviews.anonNotCopied disp actual hrt0 hne (hden.mono hext')
    rootQuotEqTether := fun hr fam eqName hlog hown => by
      obtain ⟨disp, key, dEq, hdisp, hkey, hvc, hrow, hna, hno, hvis, hco⟩ :=
        hviews.rootQuotEqTether hr fam eqName hlog hown
      refine ⟨disp, key, dEq, hdisp.mono hext, hkey.mono hext, ?_, hrow, hna, hno,
        by rw [hVis]; exact hvis, fun hne => by rw [hCofGet]; exact hco hne⟩
      unfold parse.views.Input.visible_constant at hvc ⊢
      dsimp only
      rw [hlocEq]; exact hvc
    eqMintedInstalledCopyOf := fun c disp hm hdisp hrow => by
      rw [hmintEq] at hm
      rw [hCofGet]
      exact hviews.eqMintedInstalledCopyOf c disp hm (hdisp.mono hext') hrow
    repeatedFlatOK := by
      have hrepEq : mv.repeated = s.views.repeated := by rw [hvbS.shape]
      rw [hrepEq]; exact hviews.repeatedFlatOK
    copiesRepeated := fun d cs hget => by
      rw [hCopGet] at hget
      have hrepEq : mv.repeated = s.views.repeated := by rw [hvbS.shape]
      rw [hrepEq]; exact hviews.copiesRepeated d cs hget
    inactiveLocalEmpty := fun hcur d => by
      rw [hcurEq] at hcur; rw [hlocEq]; exact hviews.inactiveLocalEmpty hcur d
    rootEqCandidates := fun hr disp key hdisp hrow hroute => by
      have hroute0 : key = disp ∨ lookupModU32 s.views.copy_of key = .ok (some disp) := by
        rcases hroute with rfl | hco
        · exact .inl rfl
        · exact .inr (by rwa [hCofGet] at hco)
      rcases hviews.rootEqCandidates hr disp key (hdisp.mono hext') hrow hroute0 with ⟨rfl, hno⟩ | ⟨cs, hget, hmem⟩
      · exact .inl ⟨rfl, fun cs h => by rw [hCopGet] at h; exact hno cs h⟩
      · exact .inr ⟨cs, by rw [hCopGet]; exact hget, hmem⟩
    effectiveForward := fun r hr => by
      obtain ⟨hd, raw, hrow, hdr⟩ := hviews.effectiveForward r hr
      exact ⟨hd, raw, hrow, hdr.mono hext⟩
    effectiveBackward := fun hd raw hrow => by
      obtain ⟨r, hr, hdr⟩ := hviews.effectiveBackward hd raw hrow
      exact ⟨r, hr, hdr.mono hext⟩
    maskedExact := by
      rw [hpdefsEq]
      exact hviews.maskedExact.imp fun _ _ ⟨dr, d', hrow, dn, hkind, huns, hty⟩ =>
        ⟨dr.mono hext, d', hrow, dn.mono hext, hkind, huns, hty⟩
    maskOwners := hviews.maskOwners
    fixedUnrelocated := hviews.fixedUnrelocated
    writerDisplay := fun v hv hnat x raw nm hrow hdn hown fn hfn hcopy => by
      obtain ⟨disp, hgot, hdisp⟩ :=
        hviews.writerDisplay v hv hnat x raw nm hrow (hdn.mono hext') hown fn hfn hcopy
      exact ⟨disp, by rw [hCofGet]; exact hgot, hdisp.mono hext⟩
    viewsBases := by
      have hnames : mv.names = s.views.names := by rw [hvbS.shape]
      have hclos : mv.closures = s.views.closures := by rw [hvbS.shape]
      rw [hnames, hclos]
      exact hviews.viewsBases
    localFlatNone := by rw [hlocEq]; exact hviews.localFlatNone
    copyMapsUnpacked := by
      have hcofFlat : mv.copy_of.flat = s.views.copy_of.flat := by rw [hCofFr]
      rw [hmintEq, hcofFlat]
      exact hviews.copyMapsUnpacked
    nativeIndicesFlatNone := by rw [hniEq]; exact hviews.nativeIndicesFlatNone
    ordinalsByNameFlatNone := by rw [hOrdFr]; exact hviews.ordinalsByNameFlatNone
    identitiesFlatOK := by rw [hidsEq]; exact hviews.identitiesFlatOK
    closureSupport := fun idx₁ ord₁ ord₂ hmod hinc => by
      rw [hModGet] at hmod
      rw [hInc] at hinc
      obtain ⟨idx₂, hmod₂, hmem⟩ := hviews.closureSupport idx₁ ord₁ ord₂ hmod hinc
      exact ⟨idx₂, by rw [hModGet]; exact hmod₂, hmem⟩
    copyOfInstalled := fun c disp h => by
      rw [hCofGet] at h
      exact hviews.copyOfInstalled c disp h
    copyOfMintedAgree := fun c d₁ d₂ h1 h2 => by
      rw [hCofGet] at h1
      rw [hmintEq] at h2
      exact hviews.copyOfMintedAgree c d₁ d₂ h1 h2
    mintedStrRelocated := hviews.mintedStrRelocated_transport (s' := sOut) hext
      (fun x d h => by dsimp only [sOut]; rw [hCofGet]; exact h)
      (fun x d h => by dsimp only [sOut] at h; rwa [hmintEq] at h)
      (fun x d h => by dsimp only [sOut]; rwa [hmintEq])
    mintedDirtyDirect := hviews.mintedDirtyDirect_transport (s' := sOut) hext
      (fun c d h => by dsimp only [sOut] at h; rwa [hmintEq] at h)
    recDisplaySuffix := hviews.recDisplaySuffix_transport (s' := sOut) hext
      (fun x hx => by dsimp only [sOut] at hx; rwa [hblksEq] at hx)
      (fun _ _ h _ => h) (fun _ h => h)
      (fun x d hx => by
        obtain ⟨r, _, hr⟩ := hviews.effectiveBackward x d hx
        exact ⟨r.name, hp.envRows.names x d hx ▸ hr.name⟩)
      (fun x _ ox' hox => ⟨ox', by dsimp only [sOut] at hox; rwa [hCofGet] at hox, rfl⟩)
    activeIdentity := fun v ord hv hcur' => by
      rw [hcurEq] at hcur'
      rw [hidsEq]
      exact hviews.activeIdentity v ord hv hcur'
    eqMintedLocal := fun c disp hmint' hdn => by
      rw [hmintEq] at hmint'
      rw [hcurEq, hlocEq]
      exact hviews.eqMintedLocal c disp hmint' (hdn.mono hext')
    declarationCounts := by
      obtain ⟨nd, no, hnd, hno, hlen, hle⟩ := hviews.declarationCounts
      refine ⟨nd, no, ?_, ?_, hlen, hle⟩
      · dsimp only
        change storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash (alloc.sync.Arc.deref e.decls) = .ok nd
        rw [map_len_eq_of_undo (env_begin_decls_undo hbeg)]
        exact hnd
      · rw [hOwnLen]; exact hno
    ownerSupport := fun h hr => by
      rw [hloEq]; exact hviews.ownerSupport h hr
    copyRoutesDistinct := ⟨fun c disp h => by
        rw [hCofGet] at h; exact hviews.copyRoutesDistinct.1 c disp h,
      fun c disp h => by
        rw [hmintEq] at h; exact hviews.copyRoutesDistinct.2 c disp h⟩
    rootViewMatch := fun v hv hrt => by
      have hmodLoc : mv.modules.«local» = s.views.modules.«local» := by rw [hModFr]
      rw [hcurEq, hmodLoc]
      exact hviews.rootViewMatch v hv hrt
    maskedNodup := by rw [hpdefsEq]; exact hviews.maskedNodup
    maskedDeclOK := fun d hd => by
      rw [hpdefsEq] at hd
      exact (hviews.maskedDeclOK d hd).mono (s' := sOut) hext (fun _ x => x)
        (fun nm ⟨k0, d0, h1, h2, h3⟩ =>
          ⟨k0, d0, by rw [nameGet_agree hag]; exact h1,
            NameKeyDenotes.mono hext.2.2.2.2.2 h2,
            by rw [lookupDeclInMap_agree hag]; exact h3⟩)
    nativesValid := fun idx raw hraw => by
      unfold parse.views.Input.native_module_name at hraw
      rw [hnmEq] at hraw
      exact hviews.nativesValid idx raw hraw
    fixedSupportLocal := fun disp actual nm hrt hne hden hmem => by
      have hrt0 : lookupModU32 s.views.«local» disp = .ok (some actual) ∨
          lookupModU32 s.views.minted actual = .ok (some disp) ∨
          (lookupModU32 s.views.copy_of actual = .ok (some disp) ∧
            (s.views.current = none ∨ parse.views.ModuleViews.visible s.views actual = .ok true)) := by
        rcases hrt with h | h | ⟨h, hcv⟩
        · exact .inl (by rwa [hlocEq] at h)
        · exact .inr (.inl (by rwa [hmintEq] at h))
        · refine .inr (.inr ⟨by rwa [hCofGet] at h, ?_⟩)
          rcases hcv with hc | hv
          · exact .inl (by rwa [hcurEq] at hc)
          · exact .inr (by rwa [hVis] at hv)
      obtain ⟨hcs, hrt1, hnr1⟩ := hviews.fixedSupportLocal disp actual nm hrt0 hne (hden.mono hext') hmem
      refine ⟨by rw [hcurEq]; exact hcs, fun hr hvis => hrt1 hr ⟨hvis.1, by have h2 := hvis.2; rwa [hVis] at h2⟩, fun hr => ?_⟩
      obtain ⟨hneA, hrest⟩ := hnr1 hr
      refine ⟨hneA, ?_⟩
      rcases hrest with ⟨h1, h2⟩ | ⟨par, suf, hpar, hdn, hneP, hdp, h1, h2⟩
      · exact .inl ⟨h1, by rw [hVis]; exact h2⟩
      · exact .inr ⟨par, suf, hpar, hdn, hneP, hdp.mono hext, h1, by rw [hVis]; exact h2⟩
    fixedSupportCopyOwner := fun disp actual nm hco hne hden hmem => by
      obtain ⟨v, cn, hkv, hcn, hown⟩ := hviews.fixedSupportCopyOwner disp actual nm
        (by rwa [hCofGet] at hco) hne (hden.mono hext') hmem
      exact ⟨v, cn, hkv, hcn.mono hext, hown⟩ }

private theorem repViews_same_marks {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    {mks : List Model.Mark} (h : RepViews s k rows) :
    RepViews s { k with marks := mks } rows :=
  { h with rootEq := h.rootEq }

private theorem indexMap_begin_ok {P : U32 → Prop} {m m' : parse.IndexMap}
    (h : parse.IndexMap.begin m = Result.ok m') (hm : IndexMapOK P m) : IndexMapOK P m' := by
  unfold parse.IndexMap.begin at h
  obtain ⟨len, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨iu, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; exact hm
  · dsimp only at h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; exact hm

private theorem spelling_agree_checkpoint {a b : parse.Input} (hE : EnvAgrees b.env a.env)
    (hloc : b.views.local = a.views.local) (hcur : b.views.current = a.views.current)
    (hcl : b.views.closures = a.views.closures)
    (how : ∀ n, storage.packed.OwnerMap.owner b.views.owners n = storage.packed.OwnerMap.owner a.views.owners n)
    (text : Str) : parse.views.Input.spelling b text = parse.views.Input.spelling a text := by
  have h1 := nameGet_agree hE text
  have h2 : ∀ n, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref b.env.decls) n =
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref a.env.decls) n :=
    fun n => lookupDeclInMap_agree hE n
  unfold nameGet at h1
  unfold parse.views.Input.spelling parse.views.Input.visible_constant env.Environment.impl.name_map
    env.Environment.impl.decls parse.views.ModuleViews.visible parse.views.ModuleViews.includes
    storage.Map.contains_key
  simp only [bind_ok, h1, h2, hloc, hcur, hcl, how]

private theorem declaration_identity_agree_checkpoint {a b : parse.Input}
    (hE : EnvAgrees b.env a.env)
    (hrow : ∀ n, storage.packed.OwnerMap.declaration_row b.views.owners n =
      storage.packed.OwnerMap.declaration_row a.views.owners n)
    (hown : ∀ n, storage.packed.OwnerMap.owner b.views.owners n =
      storage.packed.OwnerMap.owner a.views.owners n)
    (hbase : b.views.base = a.views.base)
    (hids : b.views.identities = a.views.identities) (n : U32) :
    parse.views.Input.declaration_identity b n = parse.views.Input.declaration_identity a n := by
  have hdecls : ∀ x, storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref b.env.decls) x =
    storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref a.env.decls) x :=
    fun x => lookupDeclInMap_agree hE x
  unfold parse.views.Input.declaration_identity env.Environment.impl.decls storage.Map.contains_key
  simp only [hrow, hown, hbase, hids, hdecls, bind_ok]

private theorem checkpoint_repCaches {s s' : parse.Input} {g : RepGhost} {owner : Option U64}
    {cp : parse.transaction.Checkpoint}
    (hp : RepPacked s g.rows) (hpart : PartialShape s.env) (hc : RepCaches s g)
    (hquiesc : s.jobs.val = [])
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    RepCaches s' g := by
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, hbn, hbl, hbx, hvb, -, -, rfl, -⟩ :=
    checkpoint_after_flush_steps hcall
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hp.terms.phys hp.termNames hfz
  obtain ⟨hbk, hcache, -, hrF, hpsF, heF⟩ := env_begin_frame (rows := g.rows) hbeg
  obtain ⟨hag, hwN, hwK, -, -, -⟩ := env_begin_agrees hbeg hp.keys.keys.tables.1 hp.keys.keys.tables.2.1
  have hvbS := views_begin_steps hvb
  obtain ⟨_, _, hOwnEq, hRowEq, _⟩ := owner_map_begin_ops hvbS.owners
  have hloc : mv.«local» = s.views.«local» := by rw [hvbS.shape]
  have hcur : mv.current = s.views.current := by rw [hvbS.shape]
  have hcl : mv.closures = s.views.closures := by rw [hvbS.shape]
  have hbase : mv.base = s.views.base := by rw [hvbS.shape]
  have hids : mv.identities = s.views.identities := by rw [hvbS.shape]
  have hwS := hp.terms.phys.store.terms
  have hwT := htP.store.terms
  have hxN : TermArenasExtend s.t.scope t.scope := hTE.symm.extends hwS.store hwT.store
  have hcL : arenaCell t.u.levels = arenaCell s.t.u.levels :=
    (arenaReadsOfValues hwS.levelsWF hwT.levelsWF hLV).cell
  have hxL : ArenaExtends s.t.u.levels t.u.levels := fun i x hx => by rw [hcL]; exact hx
  have hcells : termCell t.scope = termCell s.t.scope := hTE.cells_eq hwT.store hwS.store
  have hkeys : arenaCell e.name_keys = arenaCell s.env.name_keys :=
    (arenaReadsOfValues hp.keys.keys.tables.2.1 hwK hag.2.2.2.2.2.2.2).cell
  have hxK : ArenaExtends s.env.name_keys e.name_keys := fun i x h => by rw [hkeys]; exact h
  have hlenN : arenaLen e.names = arenaLen s.env.names :=
    arenaLen_agree hp.keys.keys.tables.1 hwN hag.2.2.2.2.2.2.1
  have hlenT : termLen s.t.scope ≤ termLen t.scope := by
    unfold termLen
    rw [(arenaReadsOfValues hwS.store.packed hwT.store.packed hTE.packed).len]
  have hrowsE : EnvRows e g.rows := hrF hp.envRows
  have hEnvT : ∀ ctx rows, EnvOK s.t s.env ctx rows → EnvOK t e ctx rows := fun ctx rows h =>
    (env_begin_frame (rows := rows) hbeg).2.2.2.2.2 t ctx (h.grow hxN hwS.levelsWF hwT.levelsWF hxL)
  have hspelled : ∀ nm, Spelled s.env nm → Spelled e nm := fun nm ⟨k, d, h1, h2, h3⟩ =>
    ⟨k, d, by rw [nameGet_agree hag]; exact h1, by rw [hkeys]; exact h2,
      by rw [lookupDeclInMap_agree hag]; exact h3⟩
  have hVis : ∀ x, parse.views.ModuleViews.visible mv x = parse.views.ModuleViews.visible s.views x := by
    intro x
    unfold parse.views.ModuleViews.visible
    rw [hcur]
    cases s.views.current with
    | none => rfl
    | some cur =>
      dsimp only
      rw [hOwnEq x]
      congr 1
      funext o0
      cases o0 with
      | none => rfl
      | some own => unfold parse.views.ModuleViews.includes; rw [hcl]
  let sOut : parse.Input := { s with t := t, env := e, names := im, levels := im1, exprs := im2, transaction := some o, views := mv }
  have hDeclared : ∀ x, Declared s x → Declared sOut x := by
    rintro x ⟨d, hd⟩
    refine ⟨d, ?_⟩
    unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility at hd ⊢
    obtain ⟨r, hr, hd⟩ := bind_eq_ok hd
    obtain ⟨b, hb, hr⟩ := bind_eq_ok hr
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨e', -, hr⟩ := bind_eq_ok hr
      cases Result.ok_injective hr
      cases Result.ok_injective hd
    | true =>
      simp only [↓reduceIte] at hr
      cases Result.ok_injective hr
      rw [hVis, hb]
      simp only [bind_ok, ↓reduceIte]
      exact (env_get_rows hrowsE x d).mpr ((env_get_rows hp.envRows x d).mp hd)
  obtain ⟨hk, hlive, hgen, hsp⟩ := hc.cached
  have hT := hc.entry.1.1
  refine {
    cached := ⟨fun i text o0 h1 h2 => by rw [resolve_agree hag]; exact hk i text o0 h1 h2,
      hlive, hgen,
      fun text ht o0 hs => by
        rw [spelling_agree_checkpoint (a := s) hag hloc hcur hcl hOwnEq] at hs
        rw [resolve_agree hag]; exact hsp text ht o0 hs⟩
    packageHolder := Layered.Session.HolderOK.agree hc.packageHolder hxN hxL hag
      hp.keys.keys.tables.1 hwN hp.keys.keys.tables.2.1 hwK
    baseHolder := Layered.Session.HolderOK.agree hc.baseHolder hxN hxL hag
      hp.keys.keys.tables.1 hwN hp.keys.keys.tables.2.1 hwK
    pool := fun st hst => by
      rcases hc.pool st hst with ⟨hgen', hh, hall⟩ | ⟨tag, hgen', hlive', hle, hh, hnames, hread⟩
      · exact .inl ⟨hgen', Layered.Session.HolderOK.agree hh hxN hxL hag
          hp.keys.keys.tables.1 hwN hp.keys.keys.tables.2.1 hwK, hall⟩
      · refine .inr ⟨tag, hgen', hlive', hle, Layered.Session.HolderOK.agree hh hxN hxL hag
          hp.keys.keys.tables.1 hwN hp.keys.keys.tables.2.1 hwK,
          fun m hm => by rw [hlenN]; exact hnames m hm, fun reader ctx hel htag => ?_⟩
        cases hel with
        | queued hj =>
          have hj' := hj
          simp only [hquiesc] at hj'
          cases hj'
        | captured =>
          obtain ⟨htag', jobRows, G, hjr, hkn, henv, hsi, hlocs⟩ := hread s.env s.context .captured htag
          obtain rfl := hjr rfl
          refine ⟨htag', g.rows, G, fun _ => rfl, fun slot text hmem => ?_, hEnvT _ _ henv,
            storeInv_staticWorld_agree hp.terms.phys.store htP.store
              hTE hcL hag (.inl hcache) hp.envRows hp.keys.keys.tables.1 hwN
              hp.keys.keys.tables.2.1 hwK hsi, hlocs⟩
          rw [resolve_agree hag]; exact hkn slot text hmem
    poolPhys := fun st hst => by
      obtain ⟨hin, hnm⟩ := hc.poolPhys st hst
      exact ⟨hin.mono hlenT, ⟨fun i u h => by rw [hlenN]; exact hnm.lvlNames i u h,
        fun i slot h => by rw [hlenN]; exact hnm.valNames i slot h⟩⟩
    entry := ⟨⟨⟨(indexMap_begin_ok hbn hT.1).mono fun _ h => NameOK.mono hxK h,
      (indexMap_begin_ok hbl hT.2.1).mono fun _ ⟨u, hcu⟩ => ⟨u, hxL _ _ hcu⟩,
      (indexMap_begin_ok hbx hT.2.2).mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN.cells, h0⟩⟩,
      hc.entry.1.2.1, DepClosed.grow hc.entry.1.2.2 hxN hDeclared rfl rfl rfl⟩,
      hc.entry.2⟩
    literals := ⟨fun hpk nm hm => hspelled nm (hc.literals.cached hpk nm hm),
      fun root nm hd hl => hspelled nm (hc.literals.memo root nm hd (by rw [← hcells]; exact hl))⟩
    stringPackageSafe :=
      ⟨fun hsp0 nm hnm => by
        obtain ⟨text, h, d, hst, hcell, hsp1, hdecl, huns, hpart0, hdn⟩ := hc.stringPackageSafe.1 hsp0 nm hnm
        have hnamesCell : arenaCell e.names = arenaCell s.env.names :=
          (arenaReadsOfValues hp.keys.keys.tables.1 hwN hag.2.2.2.2.2.2.1).cell
        refine ⟨text, h, d, hst, ?_, ?_, ?_, huns, hpart0, ?_⟩
        · dsimp only; rw [hnamesCell]; exact hcell
        · rw [spelling_agree_checkpoint (a := s) hag hloc hcur hcl hOwnEq]; exact hsp1
        · dsimp only; rw [lookupDeclInMap_agree hag]; exact hdecl
        · exact NameKeyDenotes.mono hxK hdn,
       fun e x hdm htc => hc.stringPackageSafe.2 e x hdm (by rw [← hcells]; exact htc)⟩
    natLitVisible := hc.natLitVisible.of_transport hxK (fun _ h => h)
      (fun _ _ _ htc => by rw [← hcells]; exact htc)
      (fun h d hd => ⟨d, (lookupDeclInMap_agree hag h).trans hd⟩)
      (fun h _ _ hv => by
        unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hv ⊢
        simp only [hcur, hcl, hOwnEq]
        exact hv)
    declsClosed := declsClosed_of_agree hc.declsClosed hcells (lookupDeclInMap_agree hag)
      hspelled (hpsF hpart)
    fingerprints := hc.fingerprints.mono
      (FingerprintsAgree.of_arenaExtends hxN hxL hxK
        fun x d hid => by
          rw [declaration_identity_agree_checkpoint (a := s) hag hRowEq hOwnEq hbase hids x]
          exact hid)
    constant := ⟨hc.constant.1, hbk.2.2.2.2.2.2.2.2.2.2.2.trans hc.constant.2⟩ }

private theorem repMarksModelM_cons {s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {m : SavedMark} {mk : Model.Mark}
    (prior : RepMarksModelM k g)
    (hlen : mk.len = k.entries.length)
    (hartLen : mk.artLen = k.artifacts.length)
    (hmInp : m.inpC = s') (hmRows : m.rowsC = g.rows)
    (hId : DeclIdentityOK s' k.toK.entries g.rows)
    (hchk : ∀ e ∈ k.entries, e.checked = true) :
    RepMarksModelM { k with marks := mk :: k.marks } { g with marks := m :: g.marks } where
  lenEq := by simp [prior.lenEq]
  markBounds := fun mk' mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_of_eq hlen
    · exact prior.markBounds mk' mem
  markDesc := by
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, prior.markDesc⟩
    obtain ⟨mk', hmk', rfl⟩ := List.mem_map.mp hx
    rw [hlen]
    exact prior.markBounds mk' hmk'
  markArtBounds := fun mk' mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_of_eq hartLen
    · exact prior.markArtBounds mk' mem
  markArtDesc := by
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, prior.markArtDesc⟩
    obtain ⟨mk', hmk', rfl⟩ := List.mem_map.mp hx
    rw [hartLen]
    exact prior.markArtBounds mk' hmk'
  markIdentity := fun i hi => by
    cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      rw [hmInp, hmRows, hlen]
      have hlenK : k.toK.entries.length = k.entries.length := by
        simp [Model.KM.toK]
      rw [show ({ k with marks := mk :: k.marks } : Model.KM).toK.entries = k.toK.entries from rfl,
        ← hlenK, List.take_length]
      exact hId
    | succ i' =>
      dsimp only [List.getElem_cons_succ, Model.KM.toK]
      exact prior.markIdentity i' (Nat.lt_of_succ_lt_succ hi)
  markChecked := fun i hi => by
    cases i with
    | zero =>
      dsimp only [List.getElem_cons_zero]
      rw [hlen, List.take_length]
      exact hchk
    | succ i' =>
      simpa only [List.getElem_cons_succ] using prior.markChecked i' (Nat.lt_of_succ_lt_succ hi)

private theorem repM_checkpoint_ok {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {owner : Option U64} {cp : parse.transaction.Checkpoint} {tid : TokenId}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hquiesc : s.jobs.val = []) (hown : ctr < cp.owner.val)
    (hcall : parse.transaction.Input.checkpoint_after_flush s owner = .ok (.Ok cp, s')) :
    let m : SavedMark := ⟨s', cp, tid, s.env, g.rows⟩
    let mk : Model.Mark := ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩
    let k' : Model.KM := { k with marks := mk :: k.marks }
    let g' : RepGhost := { g with marks := m :: g.marks }
    RepM s' k' g' cp.owner.val ∧ ArenasExtend s s' ∧ ArenasExtend s' s ∧
      s'.root_view = s.root_view ∧ s'.jobs.val = [] := by
  intro m mk k' g'
  obtain ⟨hp', hext, hext', hImg⟩ := checkpoint_repPacked_and_image hrep.packed hcall
  have hviews0 := checkpoint_repViews hrep.packed hrep.views hcall
  have hviews' : RepViews s' k' g.rows := repViews_same_marks hviews0
  have hcaches' := checkpoint_repCaches hrep.packed hrep.partialShape hrep.caches hquiesc hcall
  obtain ⟨o, t, e, n, im, im1, im2, mark, mv, tc, deps, rfl, hfz, hbeg, hbn, hbl, hbx, hvb, htc,
    hdeps, hs', hcp⟩ := checkpoint_after_flush_steps hcall
  have hrootView : s'.root_view = s.root_view := by rw [hs']
  have hjobs' : s'.jobs.val = [] := by rw [hs']; exact hquiesc
  have hchkK : ∀ e ∈ k.toK.entries, e.checked = true :=
    RepJobsModel.all_checked_of_empty hrep.jobs.model hquiesc
  have hchkM : ∀ e ∈ k.entries, e.checked = true := fun em hem =>
    hchkK em.toEntry (List.mem_map.mpr ⟨em, hem, rfl⟩)
  obtain ⟨htP, -, hTE, hLV, -⟩ := terms_freeze_phys_frame hrep.packed.terms.phys hrep.packed.termNames hfz
  obtain ⟨-, hcache, -, -, hpsF, heF⟩ := env_begin_frame (rows := g.rows) hbeg
  obtain ⟨hag, hwN, hwK, hkn, -, -⟩ :=
    env_begin_agrees hbeg hrep.packed.keys.keys.tables.1 hrep.packed.keys.keys.tables.2.1
  obtain ⟨hjour, -, -, -, -, -⟩ :=
    env_begin_journaled hrep.marks.journaled
      hrep.packed.keys.keys.tables.1 hrep.packed.keys.keys.tables.2.1 hbeg
  have hTB := terms_freeze_backing hfz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhp, hbl', -, -, -, -⟩ := hTB
  have hvbS := views_begin_steps hvb
  have hwS := hrep.packed.terms.phys.store.terms
  have hwT := htP.store.terms
  have hxN : TermArenasExtend s.t.scope t.scope := hTE.symm.extends hwS.store hwT.store
  have hcL : arenaCell t.u.levels = arenaCell s.t.u.levels :=
    (arenaReadsOfValues hwS.levelsWF hwT.levelsWF hLV).cell
  have hxL : ArenaExtends s.t.u.levels t.u.levels := fun i x hx => by rw [hcL]; exact hx
  have hlive' : EnvOK s'.t s'.env synthetic.Context.LIVE g.rows := by
    rw [hs']
    exact heF t _ (hrep.live.grow hxN hwS.levelsWF hwT.levelsWF hxL)
  have hlenN : arenaLen e.names = arenaLen s.env.names :=
    arenaLen_agree hrep.packed.keys.keys.tables.1 hwN hag.2.2.2.2.2.2.1
  simp only [node_memo.NodeMemo.impl.len] at hdeps
  cases Result.ok_injective hdeps
  have hmarkOK : MarkOKM g.marks.length m := {
    packed := hp'
    live := hlive'
    entry := hcaches'.entry
    literals := hcaches'.literals
    stringPackageSafe := hcaches'.stringPackageSafe
    natLitVisible := hcaches'.natLitVisible
    idle := ⟨hjobs', by dsimp only [m]; rw [hs']; exact hrep.notFailed.1, by dsimp only [m]; rw [hs']; exact hcache⟩
    declsClosed := hcaches'.declsClosed
    baseHolder := hcaches'.baseHolder
    owner := by dsimp only [m]; rw [hs', hcp]
    terms := by dsimp only [m]; rw [hs', hcp]; exact htc
    names := by dsimp only [m]; rw [hs', hcp]; exact hkn.trans hlenN.symm
    memoLen := by dsimp only [m]; rw [hs', hcp]
    count := by dsimp only [m]; rw [hs', hcp]
    stringFlag := by dsimp only [m]; rw [hs', hcp]
    agrees := by dsimp only [m]; rw [hs']; exact hag
    viewsMark := by
      dsimp only [m]
      rw [hs', hcp, hvbS.markEq, hvbS.shape]
      exact ⟨rfl, rfl, rfl, rfl, rfl, alloc.vec.Vec.len_val _⟩ }
  have hId' : DeclIdentityOK s' k.toK.entries g.rows :=
    DeclIdentityOK.of_arenasExtend hext hrep.identityOK
  have hModel' : RepMarksModelM k' g' :=
    repMarksModelM_cons hrep.marks.model rfl rfl rfl rfl hId' hchkM
  have hpreT : TermsPrefix s.t s'.t := by
    rw [hs']
    exact ⟨by simp only [hTE.packed, List.prefix_refl], by simp only [hTE.extra, List.prefix_refl],
      by simp only [hTE.level_args, List.prefix_refl], by simp only [hTE.wide_masks, List.prefix_refl],
      by simp only [hTE.nats, List.prefix_refl], by simp only [hTE.strs, List.prefix_refl],
      by simp only [hLV, List.prefix_refl]⟩
  have hpreN : NamesPrefix s.env s'.env := by
    rw [hs']
    exact ⟨by simp only [hag.2.2.2.2.2.2.1, List.prefix_refl],
      by simp only [hag.2.2.2.2.2.2.2, List.prefix_refl]⟩
  have hlenU : (alloc.vec.Vec.len s.dependency_undo).val = s.dependency_undo.val.length := by
    simp [alloc.vec.Vec.len]
  have hViewsRefl : ViewPrefixes s'.views s'.views := by
    rw [hs', hvbS.shape]
    exact {
      lengths := ⟨hrep.views.registryMatch.1, hrep.views.registryMatch.2.1,
        hrep.views.registryMatch.2.2.1⟩
      closures := BaseExtends.refl (flatBaseOK_baseLenWF hrep.views.viewsBases.2)
      names := BaseExtends.refl (flatBaseOK_baseLenWF hrep.views.viewsBases.1)
      parents := BaseExtends.refl hrep.marks.parentsIdentitiesWF.1
      identities := BaseExtends.refl hrep.marks.parentsIdentitiesWF.2
      repeated := BaseExtends.refl hrep.marks.repeatedWF
      blocks := List.take_length
      active := fun _ => ⟨rfl, rfl⟩ }
  have hViewsStep : ∀ a, ViewPrefixes a s.views → ViewPrefixes a s'.views := by
    intro a ha
    rw [hs', hvbS.shape]
    exact ⟨ha.lengths, ha.closures, ha.names, ha.parents, ha.identities,
      ha.repeated, ha.blocks, ha.active⟩
  have hOwnJournal : ModuleCodec.OwnerJournaled s'.views.owners
      (g'.marks.reverse.map fun x => ModuleCodec.ownerSnapshot x.inpC.views.owners) ∧
      (∀ x ∈ g'.marks, s'.views.owners.base = x.inpC.views.owners.base) ∧
      (g'.marks = [] → s'.views.owners.undo = none) := by
    obtain ⟨hjO, hbaseO, _⟩ := hrep.marks.ownerUndo
    obtain ⟨hjO', hsnapO, hbaseEq⟩ := ModuleCodec.owner_journal_begin hjO hvbS.owners
    refine ⟨?_, ?_, fun h => by cases h⟩
    · simp only [g', m, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hs']
      rw [hsnapO]
      exact hjO'
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · rw [hs', hbaseEq]
        exact hbaseO x hx
  have hMarkViews : ∀ (i : Nat) (sm : SavedMark) (mk' : Model.Mark),
      g'.marks[i]? = some sm → k'.marks[i]? = some mk' →
      sm.cp.views.current.isSome = mk'.view.isSome ∧
      RepViews sm.inpC
        { k' with
          entries := k'.entries.take mk'.len
          artifacts := k'.artifactsAt mk'.artLen
          view := mk'.view
          masked := mk'.masked } sm.rowsC := by
    intro i sm mk' hsm hmk'
    cases i with
    | zero =>
      cases hsm
      cases hmk'
      refine ⟨?_, ?_⟩
      · have hcur : cp.views.current = s.views.current := by rw [hcp, hvbS.markEq]
        dsimp only [m]
        rw [hcur]
        cases hc1 : s.views.current with
        | none =>
          have hk1 : k.view = none := hrep.views.viewMatch.1.mp hc1
          simp [mk, hk1]
        | some cur =>
          cases hk1 : k.view with
          | none => exact absurd (hrep.views.viewMatch.1.mpr hk1) (by rw [hc1]; simp)
          | some v => simp [mk, hk1]
      · have htake : k'.entries.take mk.len = k'.entries := List.take_length
        have hfilt : k'.artifactsAt mk.artLen = k'.artifacts := Model.KM.artifactsAt_self k'
        have hEqK : ({ k' with
            entries := k'.entries.take mk.len
            artifacts := k'.artifactsAt mk.artLen
            view := mk.view
            masked := mk.masked } : Model.KM) = k' := by
          cases k
          simp only [k', mk, htake, hfilt]
        rw [hEqK]
        exact hviews'
    | succ i' =>
      obtain ⟨hcur, hrv⟩ := hrep.marks.markViews i' sm mk' hsm hmk'
      exact ⟨hcur, repViews_same_marks hrv⟩
  have hMarks' : RepMarksM s' k' g' cp.owner.val := {
    mark := fun i m' hi => by
      cases i with
      | zero =>
        cases hi
        simpa only [g', List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] using hmarkOK
      | succ i' =>
        have old := hrep.marks.mark i' m' hi
        have hidx : g.marks.length - 1 - i' = g'.marks.length - 1 - (i' + 1) := by
          simp only [g', List.length_cons]; omega
        rw [← hidx]
        exact old
    readers := by
      rw [hs']
      exact ⟨indexIdle_begin (by simp) hrep.marks.readers.1 hbn,
        indexIdle_begin (by simp) hrep.marks.readers.2.1 hbl,
        indexIdle_begin (by simp) hrep.marks.readers.2.2 hbx⟩
    transaction := by dsimp only [g', m]; rw [hs', hcp]; rfl
    parents := fun i m' hi => by
      cases i with
      | zero =>
        cases hi
        dsimp only [m, g']
        rw [hcp]
        change s.transaction = _
        rw [hrep.marks.transaction]
        cases g.marks <;> rfl
      | succ i' => exact hrep.marks.parents i' m' hi
    owners := by
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, hrep.marks.owners.1⟩
        obtain ⟨m'', hm'', heq⟩ := List.mem_map.mp hmem
        have := hrep.marks.owners.2 m'' hm''
        exact absurd (heq ▸ this) (Nat.not_le.mpr hown)
      · intro m' hm'
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact Nat.le_refl _
        · exact (hrep.marks.owners.2 m' hm').trans (Nat.le_of_lt hown)
    journaled := by
      simp only [g', m, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hs']
      exact hjour
    modules := viewMapJournaled_begin rfl hrep.marks.modules (by rw [hs']; exact hvbS.modules)
    ordinals := viewMapJournaled_begin rfl hrep.marks.ordinals (by rw [hs']; exact hvbS.ordinals)
    artifacts := viewMapJournaled_begin rfl hrep.marks.artifacts (by rw [hs']; exact hvbS.artifacts)
    copies := viewMapJournaled_begin rfl hrep.marks.copies (by rw [hs']; exact hvbS.copies)
    copyOf := viewMapJournaled_begin rfl hrep.marks.copyOf (by rw [hs']; exact hvbS.copyOf)
    ownerUndo := hOwnJournal
    repeatedWF := by rw [hs', hvbS.shape]; exact hrep.marks.repeatedWF
    parentsIdentitiesWF := by rw [hs', hvbS.shape]; exact hrep.marks.parentsIdentitiesWF
    viewChain := by
      simp only [g', m, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      exact pairwise_snoc_dup hrep.marks.viewChain hViewsRefl hViewsStep
    chain := by
      simp only [g', m, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      exact pairwise_snoc_dup hrep.marks.chain (Layered.Check.TermsPrefix.refl _)
        (fun a ha => ha.trans hpreT)
    nameChain := by
      simp only [g', m, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      exact pairwise_snoc_dup hrep.marks.nameChain (NamesPrefix.refl _)
        (fun a ha => ⟨ha.1.trans hpreN.1, ha.2.trans hpreN.2⟩)
    depUndo := fun m' hm' => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · dsimp only [m]
        refine ⟨by rw [hs', hcp, hlenU], fun j => ?_⟩
        rw [hs', hcp]
        change memoFlag s.dependencies j = (memoFlag s.dependencies j && !(s.dependency_undo.val.drop
          (alloc.vec.Vec.len s.dependency_undo).val).any (fun e => e.val == j))
        rw [hlenU, List.drop_length]
        simp
      · rw [hs']
        exact hrep.marks.depUndo m' hm'
    outermost := fun h => by cases h
    depUndoDesc := by
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, hrep.marks.depUndoDesc⟩
      obtain ⟨m'', hm'', rfl⟩ := List.mem_map.mp hx
      dsimp only [m]
      rw [hcp]
      change (alloc.vec.Vec.len s.dependency_undo).val ≥ _
      rw [hlenU]
      exact (hrep.marks.depUndo m'' hm'').1
    outermostUndo := fun m' hlast => by
      cases hg : g.marks with
      | nil =>
        simp only [g', hg, List.getLast?_singleton] at hlast
        cases hlast
        dsimp only [m]
        rw [hcp]
        change (alloc.vec.Vec.len s.dependency_undo).val = 0
        rw [hlenU, hrep.marks.outermost hg]
        rfl
      | cons a rest' =>
        simp only [g', hg, List.getLast?_cons_cons] at hlast
        exact hrep.marks.outermostUndo m' (by rw [hg]; exact hlast)
    constant := fun m' hm' => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact ⟨rfl, rfl, rfl⟩
      · rw [hs']; exact hrep.marks.constant m' hm'
    natives := fun m' hm' => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact ⟨rfl, rfl⟩
      · rw [hs', hvbS.shape]; exact hrep.marks.natives m' hm'
    savedBaseLen := fun m' hm' => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · rfl
      · rw [hs', hbl']; exact hrep.marks.savedBaseLen m' hm'
    savedPackedHints := fun m' hm' => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · rfl
      · rw [hs', hhp]; exact hrep.marks.savedPackedHints m' hm'
    savedBaseImage := fun m' hm' img hsi => by
      rcases List.mem_cons.mp hm' with rfl | hm'
      · exact hsi
      · exact hImg img (hrep.marks.savedBaseImage m' hm' img hsi)
    model := hModel'
    markViews := hMarkViews
    rootView := fun i sm mk' hsm hmk' hv => by
      cases i with
      | zero =>
        cases hsm
        rfl
      | succ i' =>
        exact hrootView.trans (hrep.marks.rootView i' sm mk' hsm hmk' hv) }
  exact ⟨{
    notFailed := ⟨by rw [hs']; exact hrep.notFailed.1, hrep.notFailed.2⟩
    packed := hp'
    partialShape := by rw [hs']; exact hpsF hrep.partialShape
    live := hlive'
    views := hviews'
    marks := hMarks'
    caches := ⟨hcaches'.cached, hcaches'.packageHolder, hcaches'.baseHolder, hcaches'.pool,
      hcaches'.poolPhys, hcaches'.entry, hcaches'.literals, hcaches'.stringPackageSafe, hcaches'.natLitVisible, hcaches'.declsClosed,
      hcaches'.fingerprints, hcaches'.constant⟩
    jobs := RepJobs.of_empty hjobs' (RepJobsModel.of_all_checked hjobs' hchkK)
    identityOK := hId'
    prefixSafeRowRefs := hrep.prefixSafeRowRefs }, hext, hext', hrootView, hjobs'⟩

private theorem simpleReplies_draws_sub {c : PureClosures} {o : Option InputId}
    {σ σ' : ReplyState} {q : Cursor pureSignature}
    (hq : SimpleReplies c o σ q σ') : ∀ p ∈ σ.draws, p ∈ σ'.draws := by
  induction hq using SimpleReplies.rec
    (motive_1 := fun before _ after _ => ∀ p ∈ before.draws, p ∈ after.draws)
  all_goals try intro p hp
  all_goals first
    | assumption
    | exact List.mem_cons_of_mem _ (by assumption)
    | rwa [‹FileStep _ _ _ _›.1]
    | solve_by_elim

private theorem checkpoint_after_flush_owner_local {s s' : parse.Input} {o : U64}
    {q rest : Cursor pureSignature} {cp : parse.transaction.Checkpoint}
    (h : (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s (some o)).eval
      (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s (some o)).entry q =
      Result.ok ((core.result.Result.Ok cp, s'), rest)) : cp.owner = o := by
  rw [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at h
  obtain ⟨x, hx, h⟩ := Leap.Host.PureRun.body_bind_lift_ok h
  simp only [core.option.Option.ok_or] at hx
  cases Result.ok_injective hx
  obtain ⟨a, m1, hf1, h2⟩ :=
    Leap.Host.PureRun.body_bind_ok (b := Leap.Host.Twin.Body.Kernel.term.Terms.freeze s.t) h
  obtain ⟨⟨r1, e⟩, m2, hf2, h3⟩ := Leap.Host.PureRun.body_bind_ok h2
  obtain ⟨hv, -⟩ := Leap.Host.PureRun.body_lift_ok h3
  cases r1 with
  | Err err => simp at hv
  | Ok val1 =>
    simp at hv
    obtain ⟨_, -, hv⟩ := bind_eq_ok hv
    obtain ⟨_, -, hv⟩ := bind_eq_ok hv
    obtain ⟨_, -, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨_, _⟩, -, hv⟩ := bind_eq_ok hv
    obtain ⟨⟨_, _⟩, -, hv⟩ := bind_eq_ok hv
    obtain ⟨_, -, hv⟩ := bind_eq_ok hv
    obtain ⟨_, -, hv⟩ := bind_eq_ok hv
    simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at hv
    rw [← hv.1]

/-! ### Exported Helper + Theorem 1: `checkpoint_repM_sim_strong` and `checkpoint_repM_sim` -/

/-- Strong module-layer `checkpoint` simulation under `RepM` over `BodyRun` and `SimpleReplies`
for downstream callers (Batches 34c/34d): exposes `s'.root_view = s.root_view`, `g'.rows = g.rows`,
the pushed `SavedMark` on `.Ok cp` (`g'.marks = m :: g.marks`, `m.cp = cp`, `ArenasExtend s m.inpC`,
`m.rowsC = g.rows`, `s' = m.inpC`), exact `k'`, `s'.jobs.val = []`, and `g'.marks = g.marks` on `.Err`. -/
theorem checkpoint_repM_sim_strong
    {blake3 : List UInt8 → Model.Digest}
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s) used rest (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧ s'.root_view = s.root_view ∧ g'.rows = g.rows ∧
      (∀ cp, r = .Ok cp →
        FreshDraw rs.draws iid cp.owner ∧ (iid, cp.owner) ∈ rs'.draws ∧ ctr' = cp.owner.val ∧
        ArenasExtend s' s ∧
        (∀ p h, SelectedPartialHandle s'.views p h ↔ SelectedPartialHandle s.views p h) ∧
        (∃ m, g'.marks = m :: g.marks ∧ m.cp = cp ∧ ArenasExtend s m.inpC ∧
          m.rowsC = g.rows ∧ s' = m.inpC) ∧
        k' = { k.flushed with marks := ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ :: k.marks } ∧
        s'.jobs.val = [] ∧
        Model.KM.Step blake3 k (.session .checkpoint) .ok k' ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧ g'.marks = g.marks ∧
        Model.KM.Step blake3 k (.session .checkpoint) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  obtain ⟨⟨r1, s1⟩, u₁, u₂, rfl, hfl, hcont⟩ := BodyRun.bind hrun
  obtain ⟨rs₁, hq₁, hq₂⟩ := SimpleReplies.split hq
  have hsub₁ := simpleReplies_draws_sub hq₁
  obtain ⟨k₁, hstep₁, hext₁, hrv₁, hviews₁, hok₁, herr₁⟩ :=
    flush_repM_local (blake3 := blake3) hrep hinv hq₁ hfl
  cases r1 with
  | Err e =>
    unfold BodyRun at hcont
    change (Body.lift (σ := Leap.Host.Twin.signature) (Result.ok (core.result.Result.Err e, s1))).eval
      (Body.lift (σ := Leap.Host.Twin.signature) (Result.ok (core.result.Result.Err e, s1))).entry (u₂ ++ rest) =
      Result.ok ((r, s'), rest) at hcont
    obtain ⟨hv, -⟩ := Leap.Host.PureRun.body_lift_ok hcont
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hv).symm
    obtain ⟨hk₁, hfail⟩ := herr₁ e rfl
    subst hk₁
    refine ⟨{ k with failed := true }, g, ctr, Nat.le_refl _, hext₁, hrv₁, rfl,
      (fun _ h => by cases h), fun _ _ => ⟨rfl, rfl,
        Model.KM.Step.sessionRefusedInFlush (Or.inr (Or.inl rfl)),
        (fun h => by cases h), fun _ => hfail⟩⟩
  | Ok u =>
    cases u
    obtain ⟨hk₁, hext₁', hjobs, hrep₁⟩ := hok₁ rfl
    subst hk₁
    have hfOK : k.toK.FlushOK := by cases hstep₁; assumption
    have hinv₁ : Model.KM.Inv k.flushed := Model.KM.inv_step hinv hstep₁
    unfold BodyRun at hcont
    change ((Body.lift (σ := Leap.Host.Twin.signature) parse.transaction.CHECKPOINTS).bind fun a =>
      (Body.read (σ := Leap.Host.Twin.signature) Leap.Statement.PureSite.nextCheckpoint a).bind fun a =>
        Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s1 a).eval
      ((Body.lift (σ := Leap.Host.Twin.signature) parse.transaction.CHECKPOINTS).bind fun a =>
      (Body.read (σ := Leap.Host.Twin.signature) Leap.Statement.PureSite.nextCheckpoint a).bind fun a =>
        Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s1 a).entry (u₂ ++ rest) =
      Result.ok ((r, s'), rest) at hcont
    obtain ⟨a₂, -, hc₁⟩ := Leap.Host.PureRun.body_bind_lift_ok hcont
    obtain ⟨a₃, mid, hread, hc₂⟩ := Leap.Host.PureRun.body_bind_ok hc₁
    obtain ⟨t, hcur⟩ := Leap.Host.PureRun.body_read_ok hread
    obtain ⟨u₃, rfl⟩ := Leap.Host.PureRun.body_prefix _ _ hc₂
    have hu₂ : u₂ = ⟨Leap.Statement.PureSite.nextCheckpoint, a₂, a₃, t⟩ :: u₃ := by
      have := hcur
      rw [← List.cons_append] at this
      exact List.append_cancel_right this
    subst hu₂
    cases hq₂ with
    | cons hr hq₃ =>
    have hsub₃ := simpleReplies_draws_sub hq₃
    have hlegal := SimpleReplies.allLegal hq₃
    have hat : bodyAt (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush s1 a₃) u₃ =
        Result.ok (r, s') := BodyRun.bodyAt (rest := rest) hc₂
    cases r with
    | Err err =>
      have hsEq : s' = s1 := checkpoint_after_flush_err_eq hrep₁.packed.unleased hat
      subst hsEq
      refine ⟨k.flushed, g, ctr, Nat.le_refl _, hext₁, hrv₁, rfl,
        (fun _ h => by cases h), fun _ _ => ⟨rfl, rfl,
          Model.KM.Step.sessionRefusedAfter (Or.inr rfl) hrep.notFailed.2 hfOK,
          fun _ => hrep₁, fun h => by
            change k.failed = true at h
            rw [hrep.notFailed.2] at h; cases h⟩⟩
    | Ok cp =>
      cases hr with
      | drawNone =>
        exfalso
        rw [Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint_after_flush.eq_body] at hc₂
        obtain ⟨x, hx, hc₃⟩ := Leap.Host.PureRun.body_bind_lift_ok hc₂
        simp only [core.option.Option.ok_or] at hx
        cases Result.ok_injective hx
        dsimp only at hc₃
        obtain ⟨hv, -⟩ := body_lift_ok hc₃
        obtain ⟨e1, -, hv⟩ := bind_eq_ok hv
        simp at hv
      | @drawSome _ _ o _ _ hi hfresh =>
        cases hi
        have hfresh₀ : FreshDraw rs.draws iid o :=
          ⟨hfresh.1, fun p hp => hfresh.2.1 p (hsub₁ p hp), fun p hp => hfresh.2.2 p (hsub₁ p hp)⟩
        have hlt : ctr < o.val := by
          rcases hctr with h0 | ⟨v, hv, hle⟩
          · rw [h0]; exact hfresh₀.1
          · exact Nat.lt_of_le_of_lt hle (hfresh₀.2.2 _ hv rfl)
        have hcpo : cp.owner = o := checkpoint_after_flush_owner_local hc₂
        have hsrc : parse.transaction.Input.checkpoint_after_flush s1 (some o) = .ok (.Ok cp, s') :=
          checkpoint_after_flush_ok_src hrep₁.packed hlegal hat
        have hown : ctr < cp.owner.val := hcpo ▸ hlt
        obtain ⟨hrep', hext₂, hext₂', hrv₂, hjobs'⟩ :=
          repM_checkpoint_ok (tid := (iid, 0)) hrep₁ hinv₁ hjobs hown hsrc
        have hextAll : ArenasExtend s s' := hext₁.trans hext₂
        have hextBack : ArenasExtend s' s := hext₂'.trans hext₁'
        have hselEq : ∀ p h, SelectedPartialHandle s'.views p h ↔ SelectedPartialHandle s.views p h := by
          obtain ⟨_, _, _, _, _, _, _, _, mv, _, _, _, _, _, _, _, _, hvb, _, _, hs'Eq, _⟩ :=
            checkpoint_after_flush_steps hsrc
          have hvbS := views_begin_steps hvb
          have hModGet : ∀ q, lookupModU32 mv.modules q = lookupModU32 s1.views.modules q :=
            map_get_eq_of_undo (map_begin_frame hvbS.modules)
          have hCopGet : ∀ q, lookupCopiesMap mv.copies q = lookupCopiesMap s1.views.copies q :=
            map_get_eq_of_undo (map_begin_frame hvbS.copies)
          obtain ⟨_, _, hOwnEq, _, _⟩ := owner_map_begin_ops hvbS.owners
          intro p h
          rw [hs'Eq]
          dsimp only
          simp only [SelectedPartialHandle, hModGet, hCopGet, hOwnEq, hviews₁]
        have hlenFl : k.flushed.entries.length = k.entries.length := by
          simp [Model.KM.flushed]
        have hstep' : Model.KM.Step blake3 k (.session .checkpoint) .ok
            { k.flushed with marks := ⟨k.flushed.entries.length, k.flushed.artifacts.length, .session, k.flushed.view, k.flushed.masked⟩ :: k.flushed.marks } := by
          rw [hlenFl]
          exact Model.KM.Step.checkpoint hrep.notFailed.2 hfOK
        refine ⟨{ k.flushed with marks := ⟨k.flushed.entries.length, k.flushed.artifacts.length, .session, k.flushed.view, k.flushed.masked⟩ :: k.flushed.marks },
          { g with marks := ⟨s', cp, (iid, 0), s1.env, g.rows⟩ :: g.marks }, cp.owner.val,
          Nat.le_of_lt hown, hextAll, hrv₂.trans hrv₁, rfl, ?_, fun _ h => by cases h⟩
        intro cp' hcp'
        cases hcp'
        refine ⟨hcpo ▸ hfresh₀, hcpo ▸ hsub₃ _ (List.mem_cons_self ..), rfl, hextBack, hselEq,
          ⟨⟨s', cp, (iid, 0), s1.env, g.rows⟩, rfl, rfl, hextAll, rfl, rfl⟩,
          by simp [Model.KM.flushed], hjobs', hstep', hrep'⟩

/-- Lifted `checkpoint` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem checkpoint_repM_sim
    {blake3 : List UInt8 → Model.Digest}
    {iid : InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result parse.transaction.Checkpoint (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hctr : ctr = 0 ∨ ∃ v, (iid, v) ∈ rs.draws ∧ ctr ≤ v.val)
    (hq : SimpleReplies pureSessionProgram.closures (some iid) rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint s) used rest (r, s')) :
    ∃ k' g' ctr',
      ctr ≤ ctr' ∧ ArenasExtend s s' ∧
      (∀ cp, r = .Ok cp →
        FreshDraw rs.draws iid cp.owner ∧ (iid, cp.owner) ∈ rs'.draws ∧ ctr' = cp.owner.val ∧
        Model.KM.Step blake3 k (.session .checkpoint) .ok k' ∧
        RepM s' k' g' ctr') ∧
      (∀ err, r = .Err err →
        ctr' = ctr ∧
        Model.KM.Step blake3 k (.session .checkpoint) .err k' ∧
        (k'.failed = false → RepM s' k' g' ctr') ∧
        (k'.failed = true → RepMFailed s' k' g' ctr')) := by
  obtain ⟨k', g', ctr', hle, hext, _, _, hok, herr⟩ :=
    checkpoint_repM_sim_strong (blake3 := blake3) hrep hinv hctr hq hrun
  exact ⟨k', g', ctr', hle, hext,
    fun cp h => let ⟨a, b, c, _, _, _, _, _, d, e⟩ := hok cp h; ⟨a, b, c, d, e⟩,
    fun err h => let ⟨a, _, b, c, d⟩ := herr err h; ⟨a, b, c, d⟩⟩

/-! ### 3. Commit-checkpoint helpers and Target 2: `commit_checkpoint_repM_sim` -/

private theorem current_module_is_closure_true
    {c : parse.views.Input.current_module_is.closure} {curOrd : U32}
    {used rest : Cursor pureSignature} {b1 : Bool}
    (hloc : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      c.1.views.modules.«local» c.2 = .ok (some curOrd))
    (hrun : (Twin.Body.Kernel.parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      c curOrd).eval
      (Twin.Body.Kernel.parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
        c curOrd).entry (used ++ rest) = .ok (b1, rest)) :
    b1 = true := by
  rw [Twin.Body.Kernel.parse.views.Input.current_module_is.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hrun
  obtain ⟨optOrd, _, hget, hcmp⟩ := body_bind_ok hrun
  rw [Twin.Body.Kernel.storage.Map.get.i2580547887.LeapRefinement.Host.Twin.Bodies.L000_6.eq_body] at hget
  obtain ⟨locOpt, hloc', hget⟩ := body_bind_lift_ok hget
  rw [hloc] at hloc'
  cases Result.ok_injective hloc'
  obtain ⟨hopt, -⟩ := body_lift_ok hget
  cases Result.ok_injective hopt
  obtain ⟨hfin, -⟩ := body_lift_ok hcmp
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    core.cmp.impls.PartialEqU32.eq, core.cmp.impls.PartialEqShared.eq,
    Result.ok.injEq] at hfin
  exact hfin.symm

private theorem in_root_view_body_true {s : parse.Input} {idx curOrd : U32}
    {used rest : Cursor pureSignature} {b1 : Bool}
    (hrv : s.root_view = some idx) (hcur : s.views.current = some curOrd)
    (hloc : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32
      s.views.modules.«local» idx = .ok (some curOrd))
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.in_root_view s) used rest b1) :
    b1 = true := by
  change (Twin.Body.Kernel.parse.Input.in_root_view s).eval
    (Twin.Body.Kernel.parse.Input.in_root_view s).entry (used ++ rest) = .ok (b1, rest) at hrun
  rw [Twin.Body.Kernel.parse.Input.in_root_view.eq_body, hrv] at hrun
  dsimp only at hrun
  rw [Twin.Body.Kernel.parse.Input.in_root_view.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body,
    Twin.Body.Kernel.parse.views.Input.current_module_is.eq_body, hcur] at hrun
  dsimp only at hrun
  exact current_module_is_closure_true (c := (s, idx)) hloc hrun

private theorem commit_transaction_twin_src_local {e e' : env.Environment} {own : Option InputId}
    {q rest : Cursor pureSignature}
    (hq : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.commit_transaction e).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.commit_transaction e).entry q = Result.ok (e', rest)) :
    env.Environment.commit_transaction e = Result.ok e' := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.commit_transaction.eq_body] at h
  obtain ⟨b, hb, h⟩ := body_bind_lift_ok h
  obtain ⟨u, hu, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨m, back⟩, mid1, hx1, h⟩ := body_bind_ok h
  have hs1 := Leap.Host.Accessors.arc_exclusive_mut_transfer .declMap hq (by exact hx1)
  obtain ⟨w, hw⟩ := body_prefix _ _ hx1
  have hq1 : AllReplies (LegalReply pureSessionProgram.closures own) mid1 := by
    rw [hw] at hq; exact allReplies_suffix hq
  obtain ⟨m1, hm1, h⟩ := body_bind_lift_ok h
  obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
  obtain ⟨u1, hu1, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨m2, back1⟩, mid2, hx2, h⟩ := body_bind_ok h
  have hs2 := Leap.Host.Accessors.arc_exclusive_mut_transfer .nameMap hq1 (by exact hx2)
  obtain ⟨hv, -⟩ := body_lift_ok h
  unfold env.Environment.commit_transaction
  simp only [hb, hu, hs1, bind_ok]
  change Std.bind (storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m) _ =
    Result.ok e'
  rw [hm1, bind_ok]
  simp only [hb1, hu1, hs2, bind_ok]
  exact hv

private theorem map_commit_undo_local {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {SH : storage.StableHash K} {m m' : storage.Map K V}
    (h : storage.Map.commit H E SH m = .ok m') :
    m' = { m with undo := m'.undo } := by
  unfold storage.Map.commit at h
  obtain ⟨⟨o, as_mut_back⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨undo, expect_back⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, v⟩, -, h⟩ := bind_eq_ok h
  cases o1 with
  | none =>
    simp only [core.option.Option.is_none] at h
    cases Result.ok_injective h; rfl
  | some _ =>
    simp only [core.option.Option.is_none] at h
    cases Result.ok_injective h; rfl

private theorem env_commit_exact {ev ev' : env.Environment}
    (h : env.Environment.commit_transaction ev = .ok ev') :
    ev' = { ev with
      decls := { ev.decls with undo := ev'.decls.undo }
      name_map := { ev.name_map with undo := ev'.name_map.undo }
      name_intern := { ev.name_intern with undo := ev'.name_intern.undo } } := by
  unfold env.Environment.commit_transaction at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m, back⟩, hex, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hb⟩ := arc_exclusive_mut_eq hex
  obtain ⟨m1, hm1, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨m2, back1⟩, hex1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, hb1⟩ := arc_exclusive_mut_eq hex1
  obtain ⟨m3, hm3, h⟩ := bind_eq_ok h
  obtain ⟨m4, hm4, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rw [hb m1, hb1 m3]
  have u1 := map_commit_undo_local hm1
  have u3 := map_commit_undo_local hm3
  have u4 := map_commit_undo_local hm4
  dsimp only
  rw [← u1, ← u3, ← u4]

private theorem views_commit_open_fields {v mv : parse.views.ModuleViews}
    {mark : parse.views.ViewsMark}
    (hnoClose : mark.current.isSome ∨ v.current = none)
    (hcall : parse.views.ModuleViews.commit v mark = .ok mv) :
    ∃ m m1 m2 om m3 m4,
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash v.modules = .ok m ∧
      storage.Map.commit (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
        (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
        alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash v.ordinals_by_name = .ok m1 ∧
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash v.artifacts = .ok m2 ∧
      storage.packed.OwnerMap.commit v.owners = .ok om ∧
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash v.copies = .ok m3 ∧
      storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash v.copy_of = .ok m4 ∧
      mv = { v with modules := m, ordinals_by_name := m1, owners := om,
                    artifacts := m2, copies := m3, copy_of := m4 } := by
  unfold parse.views.ModuleViews.commit at hcall
  obtain ⟨m, hm, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m1, hm1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m2, hm2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨om, hom, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m3, hm3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m4, hm4, hcall⟩ := bind_eq_ok hcall
  refine ⟨m, m1, m2, om, m3, m4, hm, hm1, hm2, hom, hm3, hm4, ?_⟩
  rcases hnoClose with hms | hvNone
  · cases hmc : mark.current with
    | none => rw [hmc] at hms; cases hms
    | some _ =>
      simp only [hmc, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hcall
      exact (Result.ok_injective hcall).symm
  · cases hmc : mark.current with
    | some _ =>
      simp only [hmc, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hcall
      exact (Result.ok_injective hcall).symm
    | none =>
      simp only [hmc, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
        hvNone, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true] at hcall
      have hmv := (Result.ok_injective hcall).symm
      simpa only [hvNone] using hmv

private theorem map_get_of_undo_eq {K V K1 : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {SH : storage.StableHash K} {H1 : core.hash.Hash K1} {E1 : core.cmp.Eq K1}
    {SH1 : storage.StableHash K1} {B : core.borrow.Borrow K K1} {R : storage.PageRecord (K × V)}
    {m : storage.Map K V} {u' : Option (storage.MapUndo K V)} (k : K1) :
    storage.Map.get H E SH H1 E1 SH1 B R { m with undo := u' } k =
      storage.Map.get H E SH H1 E1 SH1 B R m k := by
  unfold storage.Map.get
  rw [Layered.Check.get_base_flat H E SH H1 E1 SH1 B R (m := m) (m' := { m with undo := u' }) rfl k]

private theorem mapLen_of_undo_eq {V : Type} {m : storage.Map U32 V}
    {u' : Option (storage.MapUndo U32 V)} :
    Layered.Session.mapLen { m with undo := u' } = Layered.Session.mapLen m := rfl

private theorem owner_of_undo_eq {om : storage.packed.OwnerMap}
    {u' : Option storage.packed.OwnerUndo} (n : U32) :
    storage.packed.OwnerMap.owner { om with undo := u' } n = storage.packed.OwnerMap.owner om n ∧
    storage.packed.OwnerMap.declaration_row { om with undo := u' } n =
      storage.packed.OwnerMap.declaration_row om n := ⟨rfl, rfl⟩

private theorem viewMapJournaled_commit {K V : Type} [DecidableEq K]
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {SH : storage.StableHash K}
    {field : parse.views.ModuleViews → storage.Map K V}
    {v mv : parse.views.ModuleViews} {sm : SavedMark} {srest : List SavedMark}
    (hjm : ViewMapJournaled field v (sm :: srest))
    (hcom : storage.Map.commit H E SH (field v) = .ok (field mv)) :
    ViewMapJournaled field mv srest := by
  have hj : Journaled (field v) (srest.reverse.map (fun m => mapSnap (field m.inpC.views)) ++
      [mapSnap (field sm.inpC.views)]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hjm.1
  obtain ⟨hj', -, hflat⟩ := Layered.Check.journaled_commit H E SH hj hcom
  exact ⟨hj', fun m hm => hflat.trans (hjm.2 m (List.mem_cons_of_mem _ hm))⟩

private theorem indexMap_commit_ok_local {P : U32 → Prop} {m m' : parse.IndexMap}
    (h : parse.IndexMap.commit m = .ok m') (hm : IndexMapOK P m) : IndexMapOK P m' := by
  unfold parse.IndexMap.commit at h
  obtain ⟨⟨o, back⟩, hasm, h⟩ := bind_eq_ok h
  obtain ⟨⟨undo, exp⟩, hexp, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, v⟩, -, h⟩ := bind_eq_ok h
  cases o1 with
  | none => cases Result.ok_injective h; exact hm
  | some t => cases Result.ok_injective h; exact hm

private theorem pairwise_drop_mid {α : Type} {R : α → α → Prop} {L : List α} {x y z : α}
    (h : (L ++ [x] ++ [y]).Pairwise R) (htrans : ∀ a, R a y → R a z) : (L ++ [z]).Pairwise R := by
  rw [List.append_assoc, List.pairwise_append] at h
  obtain ⟨hL, -, hLy⟩ := h
  rw [List.pairwise_append]
  refine ⟨hL, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  simp only [List.mem_singleton] at hb
  subst hb
  exact htrans a (hLy a ha y (by simp))

private theorem repMarksModelM_tail {k : Model.KM} {g : RepGhost}
    {m : Model.Mark} {ms : List Model.Mark} {sm : SavedMark} {srest : List SavedMark}
    (h : RepMarksModelM k g) (hk : k.marks = m :: ms) (hg : g.marks = sm :: srest) :
    RepMarksModelM { k with marks := ms } ⟨g.rows, srest⟩ where
  lenEq := by have := h.lenEq; rw [hk, hg] at this; exact Nat.succ.inj this
  markBounds := fun mk hmk => h.markBounds mk (by rw [hk]; exact List.mem_cons_of_mem _ hmk)
  markDesc := by
    have := h.markDesc
    rw [hk, List.map_cons, List.pairwise_cons] at this
    exact this.2
  markArtBounds := fun mk hmk => h.markArtBounds mk (by rw [hk]; exact List.mem_cons_of_mem _ hmk)
  markArtDesc := by
    have := h.markArtDesc
    rw [hk, List.map_cons, List.pairwise_cons] at this
    exact this.2
  markIdentity := fun i hi => by
    have hi' : i + 1 < g.marks.length := by rw [hg]; exact Nat.succ_lt_succ hi
    have h0 := h.markIdentity (i + 1) hi'
    have hgGet : g.marks[i + 1]'hi' = srest[i]'hi := by simp [hg]
    have hkGet : k.marks[i + 1]'(h.lenEq ▸ hi') = ms[i]'(by
        have := h.lenEq; rw [hk, hg] at this; exact Nat.succ.inj this ▸ hi) := by simp [hk]
    simpa only [hgGet, hkGet, Model.KM.toK] using h0
  markChecked := fun i hi => by
    have hi' : i + 1 < g.marks.length := by rw [hg]; exact Nat.succ_lt_succ hi
    have h0 := h.markChecked (i + 1) hi'
    have hkGet : k.marks[i + 1]'(h.lenEq ▸ hi') = ms[i]'(by
        have := h.lenEq; rw [hk, hg] at this; exact Nat.succ.inj this ▸ hi) := by simp [hk]
    simpa only [hkGet] using h0

private theorem repPacked_commit_open
    {sFl : parse.Input} {e5 : env.Environment} {im im1 im2 : parse.IndexMap}
    {mv : parse.views.ModuleViews} {par : Option U64}
    {undo : alloc.vec.Vec Usize} {rows : U32 → Option env.Decl}
    (p : RepPacked sFl rows)
    (he5Eq : e5 = { sFl.env with
      decls := { sFl.env.decls with undo := e5.decls.undo }
      name_map := { sFl.env.name_map with undo := e5.name_map.undo }
      name_intern := { sFl.env.name_intern with undo := e5.name_intern.undo } })
    (hnamesEq : e5.names = sFl.env.names) (hkeysEq : e5.name_keys = sFl.env.name_keys)
    (hrowsE : EnvRows e5 rows) (hkeysE : NameKeysOK e5)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner sFl.views.owners n ∧
      storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row sFl.views.owners n) :
    RepPacked { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := par, dependency_undo := undo, transaction_failed := false } rows := by
  have he5DeclsFlat : e5.decls.flat = sFl.env.decls.flat := by rw [he5Eq]
  have he5NameMapFlat : e5.name_map.flat = sFl.env.name_map.flat := by rw [he5Eq]
  have he5NameInternFlat : e5.name_intern.flat = sFl.env.name_intern.flat := by rw [he5Eq]
  refine {
    envRows := hrowsE
    keys := ⟨hkeysE, by dsimp only; rw [hnamesEq]; exact p.keys.displayUtf8⟩
    bounded := ⟨p.bounded.packed, p.bounded.extra, p.bounded.levelArgs, p.bounded.wideMasks,
      p.bounded.nats, p.bounded.strs, p.bounded.freeBounds, p.bounded.levels,
      by dsimp only; rw [hnamesEq]; exact p.bounded.names,
      by dsimp only; rw [hkeysEq]; exact p.bounded.nameKeys⟩
    terms := p.terms
    termNames := by dsimp only; rw [hnamesEq]; exact p.termNames
    envNames := by dsimp only; rw [hnamesEq]; exact p.envNames
    envHandles := p.envHandles
    quotValid := p.quotValid
    unleased := by
      have hu := p.unleased
      unfold Unleased at hu ⊢
      dsimp only; rw [he5Eq]; exact hu
    compactNone := by dsimp only; rw [he5Eq]; exact p.compactNone
    packedNodesBase := p.packedNodesBase
    extraBase := p.extraBase
    levelArgsBase := p.levelArgsBase
    wideMasksBase := p.wideMasksBase
    natsBase := p.natsBase
    strsBase := p.strsBase
    freeBoundsBase := p.freeBoundsBase
    levelsBase := p.levelsBase
    namesBase := by dsimp only; rw [hnamesEq]; exact p.namesBase
    nameKeysBase := by dsimp only; rw [hkeysEq]; exact p.nameKeysBase
    levelMapFlat := p.levelMapFlat
    nameMapFlat := p.nameMapFlat.of_flat_eq he5NameMapFlat (fun key hkey => by
      have hget : lookupStrU32 e5.name_map key = lookupStrU32 sFl.env.name_map key := by
        unfold lookupStrU32; rw [he5Eq]; dsimp only; exact map_get_of_undo_eq key
      simpa only [hget] using p.nameMapFlat.total key hkey)
    nameInternFlat := p.nameInternFlat.of_flat_eq he5NameInternFlat (fun key hkey => by
      have hget : lookupNameKeyMap e5.name_intern key = lookupNameKeyMap sFl.env.name_intern key := by
        unfold lookupNameKeyMap; rw [he5Eq]; dsimp only; exact map_get_of_undo_eq key
      simpa only [hget] using p.nameInternFlat.total key hkey)
    declsFlat := p.declsFlat.of_flat_eq he5DeclsFlat (fun key _ => ⟨rows key, hrowsE.map key⟩)
    baseCoherence := by
      obtain ⟨img, hsb, hext⟩ := p.baseCoherence
      refine ⟨img, ?_, fun img1 himg => ?_⟩
      · unfold SingleBaseImage at hsb ⊢
        dsimp only; rw [he5Eq]; exact hsb
      · obtain ⟨w⟩ := hext img1 himg
        exact ⟨{ w with
          namesLe := by dsimp only; rw [he5Eq]; exact w.namesLe
          prefixKeys := by dsimp only; rw [he5Eq]; exact w.prefixKeys
          prefixDisplay := by dsimp only; rw [he5Eq]; exact w.prefixDisplay
          declsFlat := by dsimp only; rw [he5Eq]; exact w.declsFlat }⟩
    ownerMapOK := fun n => by
      dsimp only; rw [(hlookOm n).1, (hlookOm n).2]; exact p.ownerMapOK n
    hintsOK := by dsimp only; rw [hnamesEq]; exact p.hintsOK
    hintChains := p.hintChains
    hintBasesUnpacked := p.hintBasesUnpacked
    depsTail := p.depsTail }

private theorem repViews_commit_open
    {sFl : parse.Input} {e5 : env.Environment} {im im1 im2 : parse.IndexMap}
    {mv : parse.views.ModuleViews} {par : Option U64}
    {undo : alloc.vec.Vec Usize}
    {k' : Model.KM} {rows : U32 → Option env.Decl}
    {mMod mCopOf : storage.Map U32 U32}
    {mOrd : storage.Map (alloc.sync.Arc Str) U32}
    {mArt : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {mCop : storage.Map U32 (alloc.vec.Vec U32)}
    {om : storage.packed.OwnerMap}
    (hv : RepViews sFl k' rows)
    (hrowNames : ∀ h raw, rows h = some raw → raw.«name» = h)
    (hagEnv : EnvAgrees e5 sFl.env)
    (he5Eq : e5 = { sFl.env with
      decls := { sFl.env.decls with undo := e5.decls.undo }
      name_map := { sFl.env.name_map with undo := e5.name_map.undo }
      name_intern := { sFl.env.name_intern with undo := e5.name_intern.undo } })
    (hmvEq : mv = { sFl.views with
      modules := mMod, ordinals_by_name := mOrd, owners := om,
      artifacts := mArt, copies := mCop, copy_of := mCopOf })
    (huMod : mMod = { sFl.views.modules with undo := mMod.undo })
    (huOrd : mOrd = { sFl.views.ordinals_by_name with undo := mOrd.undo })
    (huOm : om = { sFl.views.owners with undo := om.undo })
    (huCopOf : mCopOf = { sFl.views.copy_of with undo := mCopOf.undo })
    (hlookMod : ∀ x, lookupModU32 mv.modules x = lookupModU32 sFl.views.modules x)
    (hlookOrd : ∀ x, lookupStrU32 mv.ordinals_by_name x = lookupStrU32 sFl.views.ordinals_by_name x)
    (hlookArt : ∀ x, lookupArtifactMap mv.artifacts x = lookupArtifactMap sFl.views.artifacts x)
    (hlookCop : ∀ x, lookupCopiesMap mv.copies x = lookupCopiesMap sFl.views.copies x)
    (hlookCopOf : ∀ x, lookupModU32 mv.copy_of x = lookupModU32 sFl.views.copy_of x)
    (hlenMod : Layered.Session.mapLen mv.modules = Layered.Session.mapLen sFl.views.modules)
    (hlenArt : Layered.Session.mapLen mv.artifacts = Layered.Session.mapLen sFl.views.artifacts)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner sFl.views.owners n ∧
      storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row sFl.views.owners n)
    (hnamesEq : e5.names = sFl.env.names)
    (hExt2 : ArenasExtend sFl { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := par, dependency_undo := undo, transaction_failed := false })
    (hExt2Back : ArenasExtend { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := par, dependency_undo := undo, transaction_failed := false } sFl) :
    RepViews { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := par, dependency_undo := undo, transaction_failed := false } k' rows := by
  let sOut : parse.Input := { sFl with
    env := e5, names := im, levels := im1, exprs := im2, views := mv,
    transaction := par, dependency_undo := undo, transaction_failed := false }
  have hmvBase : mv.names = sFl.views.names ∧ mv.closures = sFl.views.closures ∧
      mv.parents = sFl.views.parents ∧ mv.identities = sFl.views.identities ∧
      mv.native_modules = sFl.views.native_modules ∧ mv.native_indices = sFl.views.native_indices ∧
      mv.current = sFl.views.current ∧ mv.direct_imports = sFl.views.direct_imports ∧
      mv.installed_blocks = sFl.views.installed_blocks ∧ mv.«local» = sFl.views.«local» ∧
      mv.minted = sFl.views.minted ∧ mv.partial_definitions = sFl.views.partial_definitions := by
    rw [hmvEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hincEq : ∀ o1 o2, parse.views.ModuleViews.includes mv o1 o2 =
      parse.views.ModuleViews.includes sFl.views o1 o2 := fun o1 o2 => by
    unfold parse.views.ModuleViews.includes; rw [hmvBase.2.1]
  have HvisEq : ∀ h, parse.views.ModuleViews.visible mv h =
      parse.views.ModuleViews.visible sFl.views h := fun h => by
    unfold parse.views.ModuleViews.visible; rw [hmvBase.2.2.2.2.2.2.1, (hlookOm h).1]
    simp only [hincEq]
  have hUnownedEq : parse.views.Input.has_unowned_declarations sOut =
      parse.views.Input.has_unowned_declarations sFl := by
    unfold parse.views.Input.has_unowned_declarations env.Environment.impl.decls
      storage.Map.impl.len storage.packed.OwnerMap.impl.len
    dsimp only [sOut]
    rw [he5Eq, hmvEq]; dsimp only
    simp only [alloc.sync.Arc.deref, bind_ok]
    rw [huOm]
  refine {
    rootEq := hv.rootEq
    nativesByIdx := fun idx => by
      unfold parse.views.Input.native_module_name
      dsimp only; rw [hmvBase.2.2.2.2.1]
      exact hv.nativesByIdx idx
    nativesByName := fun raw nm hnm => by
      unfold parse.views.Input.native_module_index
      dsimp only; rw [hmvBase.2.2.2.2.2.1]
      exact hv.nativesByName raw nm hnm
    artifactsMatch := fun idx => by
      dsimp only; rw [hlookArt idx]
      obtain ⟨o0, ho0, his, hinst⟩ := hv.artifactsMatch idx
      refine ⟨o0, ho0, his, fun rawArt art ho' ha' => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, ⟨cnt, c1, c2, c3, c4, c5, c6⟩, tbl, ns, ls, ts, br, b1, b2, b3, b4⟩ :=
        hinst rawArt art ho' ha'
      refine ⟨a1, a2, a3, a4, a5, ⟨cnt, c1, c2,
        fun i nm hi hnm => let ⟨h, hh, hd⟩ := c3 i nm hi hnm; ⟨h, hh, hd.mono hExt2⟩,
        fun i h hh => let ⟨nm, hnm, hd, hlt⟩ := c4 i h hh; ⟨nm, hnm, hd.mono hExt2, by rw [hnamesEq]; exact hlt⟩,
        fun i h hh => by rw [hnamesEq]; exact c5 i h hh,
        c6⟩, tbl, ns, ls, ts, br, b1, by rw [hnamesEq]; exact b2, b3, by
          dsimp only; simpa only [hlookCopOf] using b4⟩
    registryMatch := by
      dsimp only
      rw [hmvBase.1, hmvBase.2.1, hmvBase.2.2.1, hmvBase.2.2.2.1, hlenArt, hlenMod]
      simp only [hlookMod, hincEq, hlookOrd]
      exact hv.registryMatch
    ownersMatch := by
      rw [hUnownedEq]
      refine ⟨hv.ownersMatch.1, fun h raw r hr hd => ?_⟩
      dsimp only; rw [(hlookOm h).1]
      simp only [hlookMod]
      exact hv.ownersMatch.2 h raw r hr (hd.mono hExt2Back)
    viewMatch := by
      dsimp only
      rw [hmvBase.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.1]
      simp only [hlookMod, hincEq, HvisEq]
      refine ⟨hv.viewMatch.1, hv.viewMatch.2.1, fun v hv' => ?_,
        fun h nm his hd => hv.viewMatch.2.2.2 h nm his (hd.mono hExt2Back)⟩
      obtain ⟨curOrd, idx, a1, a2, a3, a4, a5, a6, a7⟩ := hv.viewMatch.2.2.1 v hv'
      refine ⟨curOrd, idx, a1, a2, a3, a4, a5, a6, fun hn => ?_⟩
      obtain ⟨b1, b2⟩ := a7 hn
      exact ⟨b1, b2.imp fun _ _ hfl => hfl.imp fun _ _ hd => hd.mono hExt2⟩
    displayRouting := by
      dsimp only
      rw [hnamesEq, hmvBase.2.2.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.2.2.1]
      simp only [hlookCopOf, hlookCop, HvisEq]
      refine ⟨
        fun c disp h => let ⟨h1, h2, cn, dn, hc, hd, hp⟩ := hv.displayRouting.1 c disp h
          ⟨h1, h2, cn, dn, hc.mono hExt2, hd.mono hExt2, hp⟩,
        hv.displayRouting.2.1,
        fun c disp h => let ⟨h1, h2, cn, dn, hc, hd, hp⟩ := hv.displayRouting.2.2.1 c disp h
          ⟨h1, h2, cn, dn, hc.mono hExt2, hd.mono hExt2, hp⟩,
        hv.displayRouting.2.2.2⟩
    quotientDisplay := fun h raw r qk fam eqName hr hd hk hne => by
      dsimp only; simp only [hlookCop]
      exact (hv.quotientDisplay h raw r qk fam eqName hr (hd.mono hExt2Back) hk hne).elim
        (fun ⟨h1, hno⟩ => .inl ⟨h1.mono hExt2, hno⟩)
        (fun ⟨disp, cs, hd', hcop, hmem⟩ => .inr ⟨disp, cs, hd'.mono hExt2, hcop, hmem⟩)
    quotientCopyOwners := ⟨
      fun key cs hget => by
        dsimp only at hget ⊢; rw [hlookCop] at hget
        obtain ⟨hlt, dn, hdn, hnr⟩ := hv.quotientCopyOwners.1 key cs hget
        exact ⟨by rw [hnamesEq]; exact hlt, dn, hdn.mono hExt2, hnr⟩,
      fun hr disp actual qk hrt hne hden => by
        have hrt0 : lookupModU32 sFl.views.«local» disp = .ok (some actual) ∨
            lookupModU32 sFl.views.minted actual = .ok (some disp) ∨
            lookupModU32 sFl.views.copy_of actual = .ok (some disp) := by
          rcases hrt with h | h | h
          · exact .inl (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.1] at h)
          · exact .inr (.inl (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h))
          · exact .inr (.inr (by dsimp only at h; rwa [hlookCopOf] at h))
        exact hv.quotientCopyOwners.2 hr disp actual qk hrt0 hne (hden.mono hExt2Back)⟩
    eqCopyIsEqName := fun c disp cn hrt hdisp hc => by
      have hrt0 : lookupModU32 sFl.views.copy_of c = .ok (some disp) ∨
          lookupModU32 sFl.views.minted c = .ok (some disp) ∨
          lookupModU32 sFl.views.«local» disp = .ok (some c) := by
        rcases hrt with h | h | h
        · exact .inl (by dsimp only at h; rwa [hlookCopOf] at h)
        · exact .inr (.inl (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h))
        · exact .inr (.inr (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.1] at h))
      exact hv.eqCopyIsEqName c disp cn hrt0 (hdisp.mono hExt2Back) (hc.mono hExt2Back)
    anonNotCopied := fun disp actual hrt hne hden => by
      have hrt0 : lookupModU32 sFl.views.«local» disp = .ok (some actual) ∨
          lookupModU32 sFl.views.minted actual = .ok (some disp) ∨
          lookupModU32 sFl.views.copy_of actual = .ok (some disp) := by
        rcases hrt with h | h | h
        · exact .inl (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.1] at h)
        · exact .inr (.inl (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h))
        · exact .inr (.inr (by dsimp only at h; rwa [hlookCopOf] at h))
      exact hv.anonNotCopied disp actual hrt0 hne (hden.mono hExt2Back)
    rootQuotEqTether := fun hr fam eqName hlog hown => by
      obtain ⟨disp, key, dEq, hdisp, hkey, hvc, hrow, hna, hno, hvis, hco⟩ :=
        hv.rootQuotEqTether hr fam eqName hlog hown
      refine ⟨disp, key, dEq, hdisp.mono hExt2, hkey.mono hExt2, ?_, hrow, hna, hno,
        by dsimp only; rw [HvisEq]; exact hvis, fun hne => by dsimp only; rw [hlookCopOf]; exact hco hne⟩
      unfold parse.views.Input.visible_constant at hvc ⊢
      dsimp only; rw [hmvBase.2.2.2.2.2.2.2.2.2.1]; exact hvc
    eqMintedInstalledCopyOf := fun c disp hm hdisp hrow => by
      dsimp only at hm ⊢
      rw [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at hm
      rw [hlookCopOf]
      exact hv.eqMintedInstalledCopyOf c disp hm (hdisp.mono hExt2Back) hrow
    repeatedFlatOK := by dsimp only; rw [hmvEq]; exact hv.repeatedFlatOK
    copiesRepeated := fun d cs hget => by
      dsimp only at hget ⊢; rw [hlookCop] at hget; rw [hmvEq]
      exact hv.copiesRepeated d cs hget
    inactiveLocalEmpty := fun hcur d => by
      dsimp only at hcur ⊢
      rw [hmvBase.2.2.2.2.2.2.1] at hcur
      rw [hmvBase.2.2.2.2.2.2.2.2.2.1]
      exact hv.inactiveLocalEmpty hcur d
    rootEqCandidates := fun hr disp key hdisp hrow hroute => by
      have hroute0 : key = disp ∨ lookupModU32 sFl.views.copy_of key = .ok (some disp) := by
        rcases hroute with rfl | hco
        · exact .inl rfl
        · exact .inr (by dsimp only at hco; rwa [hlookCopOf] at hco)
      rcases hv.rootEqCandidates hr disp key (hdisp.mono hExt2Back) hrow hroute0 with ⟨rfl, hno⟩ | ⟨cs, hget, hmem⟩
      · exact .inl ⟨rfl, fun cs h => by dsimp only at h; rw [hlookCop] at h; exact hno cs h⟩
      · exact .inr ⟨cs, by dsimp only; rw [hlookCop]; exact hget, hmem⟩
    effectiveForward := fun r hr =>
      let ⟨h, raw, hrow, hd⟩ := hv.effectiveForward r hr
      ⟨h, raw, hrow, hd.mono hExt2⟩
    effectiveBackward := fun h raw hrow =>
      let ⟨r, hr, hd⟩ := hv.effectiveBackward h raw hrow
      ⟨r, hr, hd.mono hExt2⟩
    maskedExact := by
      dsimp only; rw [hmvBase.2.2.2.2.2.2.2.2.2.2.2]
      exact hv.maskedExact.imp fun _ _ ⟨hd, d', hrow, hdn, hk, hu, hty⟩ =>
        ⟨hd.mono hExt2, d', hrow, hdn.mono hExt2, hk, hu, hty⟩
    maskOwners := hv.maskOwners
    fixedUnrelocated := hv.fixedUnrelocated
    writerDisplay := fun v hv' hn h d cn hrow hdn hown fn hfn hcopy => by
      dsimp only; simp only [hlookCopOf]
      let ⟨disp, hcop, hdn'⟩ := hv.writerDisplay v hv' hn h d cn hrow (hdn.mono hExt2Back) hown fn hfn hcopy
      exact ⟨disp, hcop, hdn'.mono hExt2⟩
    viewsBases := by dsimp only; rw [hmvBase.1, hmvBase.2.1]; exact hv.viewsBases
    localFlatNone := by dsimp only; rw [hmvBase.2.2.2.2.2.2.2.2.2.1]; exact hv.localFlatNone
    copyMapsUnpacked := by
      dsimp only; rw [hmvBase.2.2.2.2.2.2.2.2.2.2.1, hmvEq]; dsimp only; rw [huCopOf]
      exact hv.copyMapsUnpacked
    nativeIndicesFlatNone := by dsimp only; rw [hmvBase.2.2.2.2.2.1]; exact hv.nativeIndicesFlatNone
    ordinalsByNameFlatNone := by dsimp only; rw [hmvEq]; dsimp only; rw [huOrd]; exact hv.ordinalsByNameFlatNone
    identitiesFlatOK := by dsimp only; rw [hmvBase.2.2.2.1]; exact hv.identitiesFlatOK
    closureSupport := by
      dsimp only; simp only [hlookMod, hincEq]; exact hv.closureSupport
    copyOfInstalled := fun c disp h => by
      dsimp only at h; rw [hlookCopOf] at h; exact hv.copyOfInstalled c disp h
    copyOfMintedAgree := fun c d₁ d₂ h1 h2 => by
      dsimp only at h1 h2
      rw [hlookCopOf] at h1
      rw [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h2
      exact hv.copyOfMintedAgree c d₁ d₂ h1 h2
    mintedStrRelocated := hv.mintedStrRelocated_transport (s' := sOut) hExt2
      (fun x d h => by dsimp only [sOut]; rw [hlookCopOf]; exact h)
      (fun x d h => by dsimp only [sOut] at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h)
      (fun x d h => by dsimp only [sOut]; rwa [hmvBase.2.2.2.2.2.2.2.2.2.2.1])
    mintedDirtyDirect := hv.mintedDirtyDirect_transport (s' := sOut) hExt2
      (fun c d h => by dsimp only [sOut] at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h)
    recDisplaySuffix := hv.recDisplaySuffix_transport (s' := sOut) hExt2
      (fun x hx => by dsimp only [sOut] at hx; rwa [hmvBase.2.2.2.2.2.2.2.2.1] at hx)
      (fun _ _ h _ => h) (fun _ h => h)
      (fun x d hx => by
        obtain ⟨r, _, hr⟩ := hv.effectiveBackward x d hx
        exact ⟨r.name, hrowNames x d hx ▸ hr.name⟩)
      (fun x _ ox' hox => ⟨ox', by dsimp only [sOut] at hox; rwa [hlookCopOf] at hox, rfl⟩)
    activeIdentity := fun v ord hv' hcur' => by
      dsimp only at hcur' ⊢
      rw [hmvBase.2.2.2.2.2.2.1] at hcur'
      rw [hmvBase.2.2.2.1]
      exact hv.activeIdentity v ord hv' hcur'
    eqMintedLocal := fun c disp hmint' hdn => by
      dsimp only at hmint' ⊢
      rw [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at hmint'
      rw [hmvBase.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.2.1]
      exact hv.eqMintedLocal c disp hmint' (hdn.mono hExt2Back)
    declarationCounts := by
      dsimp only
      obtain ⟨nd, no, hnd, hno, hlen, hle⟩ := hv.declarationCounts
      refine ⟨nd, no, ?_, ?_, hlen, hle⟩
      · unfold Layered.Session.mapLen storage.Map.impl.len at hnd ⊢
        rw [he5Eq]; exact hnd
      · unfold storage.packed.OwnerMap.impl.len at hno ⊢
        rw [hmvEq]; dsimp only; rw [huOm]; exact hno
    ownerSupport := fun h hr => by
      dsimp only; rw [hmvEq]; dsimp only; rw [huOm]
      exact hv.ownerSupport h hr
    copyRoutesDistinct := ⟨fun c disp h => by
        dsimp only at h; rw [hlookCopOf] at h; exact hv.copyRoutesDistinct.1 c disp h,
      fun c disp h => by
        dsimp only at h; rw [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h; exact hv.copyRoutesDistinct.2 c disp h⟩
    rootViewMatch := fun v hv' hrt => by
      dsimp only
      rw [hmvBase.2.2.2.2.2.2.1, hmvEq]; dsimp only; rw [huMod]
      exact hv.rootViewMatch v hv' hrt
    maskedNodup := by
      dsimp only; rw [hmvBase.2.2.2.2.2.2.2.2.2.2.2]; exact hv.maskedNodup
    maskedDeclOK := fun d hd => by
      dsimp only at hd ⊢
      rw [hmvBase.2.2.2.2.2.2.2.2.2.2.2] at hd
      exact (hv.maskedDeclOK d hd).mono (s' := sOut) hExt2 (fun _ x => x)
        (fun nm ⟨k0, d0, h1, h2, h3⟩ =>
          ⟨k0, d0, by rw [nameGet_agree hagEnv]; exact h1,
            NameKeyDenotes.mono hExt2.2.2.2.2.2 h2,
            by rw [lookupDeclInMap_agree hagEnv]; exact h3⟩)
    nativesValid := fun idx raw hraw => by
      unfold parse.views.Input.native_module_name at hraw
      dsimp only at hraw
      rw [hmvBase.2.2.2.2.1] at hraw
      exact hv.nativesValid idx raw hraw
    fixedSupportLocal := fun disp actual nm hrt hne hden hmem => by
      have hrt0 : lookupModU32 sFl.views.«local» disp = .ok (some actual) ∨
          lookupModU32 sFl.views.minted actual = .ok (some disp) ∨
          (lookupModU32 sFl.views.copy_of actual = .ok (some disp) ∧
            (sFl.views.current = none ∨ parse.views.ModuleViews.visible sFl.views actual = .ok true)) := by
        rcases hrt with h | h | ⟨h, hcv⟩
        · exact .inl (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.1] at h)
        · exact .inr (.inl (by dsimp only at h; rwa [hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h))
        · refine .inr (.inr ⟨by dsimp only at h; rwa [hlookCopOf] at h, ?_⟩)
          rcases hcv with hc | hv'
          · exact .inl (by dsimp only at hc; rwa [hmvBase.2.2.2.2.2.2.1] at hc)
          · exact .inr (by dsimp only at hv'; rwa [HvisEq] at hv')
      obtain ⟨hcs, hrt1, hnr1⟩ := hv.fixedSupportLocal disp actual nm hrt0 hne (hden.mono hExt2Back) hmem
      refine ⟨by dsimp only; rw [hmvBase.2.2.2.2.2.2.1]; exact hcs,
        fun hr hvis => hrt1 hr ⟨hvis.1, by have h2 := hvis.2; dsimp only at h2; rwa [HvisEq] at h2⟩, fun hr => ?_⟩
      obtain ⟨hneA, hrest⟩ := hnr1 hr
      refine ⟨hneA, ?_⟩
      rcases hrest with ⟨h1, h2⟩ | ⟨par, suf, hpar, hdn, hneP, hdp, h1, h2⟩
      · exact .inl ⟨h1, by dsimp only; rw [HvisEq]; exact h2⟩
      · exact .inr ⟨par, suf, hpar, hdn, hneP, hdp.mono hExt2, h1, by dsimp only; rw [HvisEq]; exact h2⟩
    fixedSupportCopyOwner := fun disp actual nm hco hne hden hmem => by
      obtain ⟨v, cn, hkv, hcn, hown⟩ := hv.fixedSupportCopyOwner disp actual nm
        (by dsimp only at hco; rwa [hlookCopOf] at hco) hne (hden.mono hExt2Back) hmem
      exact ⟨v, cn, hkv, hcn.mono hExt2, hown⟩ }

private theorem repMarks_commit_open
    {sFl : parse.Input} {e5 : env.Environment} {im im1 im2 : parse.IndexMap}
    {mv : parse.views.ModuleViews} {cp : parse.transaction.Checkpoint}
    {undo : alloc.vec.Vec Usize}
    {kFl : Model.KM} {g : RepGhost} {ctr : Nat}
    {m : Model.Mark} {ms : List Model.Mark} {sm : SavedMark} {srest : List SavedMark}
    {mMod mCopOf : storage.Map U32 U32}
    {mOrd : storage.Map (alloc.sync.Arc Str) U32}
    {mArt : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {mCop : storage.Map U32 (alloc.vec.Vec U32)}
    {om : storage.packed.OwnerMap}
    (hmFl : RepMarksM sFl kFl g ctr)
    (hkMarks : kFl.marks = m :: ms) (hgMarks : g.marks = sm :: srest) (hmCp : sm.cp = cp)
    (him : parse.IndexMap.commit sFl.names = .ok im)
    (him1 : parse.IndexMap.commit sFl.levels = .ok im1)
    (him2 : parse.IndexMap.commit sFl.exprs = .ok im2)
    (hmMod : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash sFl.views.modules = .ok mMod)
    (hmOrd : storage.Map.commit (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash sFl.views.ordinals_by_name = .ok mOrd)
    (hmArt : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash sFl.views.artifacts = .ok mArt)
    (hom : storage.packed.OwnerMap.commit sFl.views.owners = .ok om)
    (hmCop : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash sFl.views.copies = .ok mCop)
    (hmCopOf : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash sFl.views.copy_of = .ok mCopOf)
    (hmvEq : mv = { sFl.views with
      modules := mMod, ordinals_by_name := mOrd, owners := om,
      artifacts := mArt, copies := mCop, copy_of := mCopOf })
    (hjourEnv : EnvJournaled e5 (srest.reverse.map (·.e0)))
    (hnamesEq : e5.names = sFl.env.names) (hkeysEq : e5.name_keys = sFl.env.name_keys)
    (he5Eq : e5 = { sFl.env with
      decls := { sFl.env.decls with undo := e5.decls.undo }
      name_map := { sFl.env.name_map with undo := e5.name_map.undo }
      name_intern := { sFl.env.name_intern with undo := e5.name_intern.undo } })
    (hundoNone : cp.parent = none → undo.val = [])
    (hundoSome : cp.parent ≠ none → undo = sFl.dependency_undo) :
    RepMarksM { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := cp.parent, dependency_undo := undo, transaction_failed := false }
      { kFl with marks := ms } ⟨g.rows, srest⟩ ctr := by
  have hpar : cp.parent = srest.head?.map (·.cp.owner) := by
    have := hmFl.parents 0 sm (by rw [hgMarks]; rfl)
    rw [hmCp] at this
    rw [this, hgMarks]
    cases srest <;> rfl
  have hchain := hmFl.chain
  have hnchain := hmFl.nameChain
  have hvchain := hmFl.viewChain
  rw [hgMarks] at hchain hnchain hvchain
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hchain hnchain hvchain
  have hownJ : ModuleCodec.OwnerJournaled sFl.views.owners
      (srest.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) ++
        [ModuleCodec.ownerSnapshot sm.inpC.views.owners]) := by
    have := hmFl.ownerUndo.1
    rw [hgMarks] at this
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using this
  obtain ⟨hownJ', -, hownBase⟩ := ModuleCodec.owner_journal_commit hownJ hom
  have hownNil : srest = [] → om.undo = none := by
    intro hnil
    obtain ⟨_, _, _, closed⟩ := Layered.Session.owner_commit_frame hom
    rcases closed with ⟨_, hnone⟩ | ⟨newMarks, hne, hvEq, hsome⟩
    · exact hnone
    · unfold ModuleCodec.OwnerJournaled at hownJ'
      rw [hnil, hsome] at hownJ'
      simp only [List.reverse_nil, List.map_nil, List.forall₂_nil_right_iff] at hownJ'
      exact absurd (hvEq.symm.trans hownJ'.2) hne
  refine {
    mark := fun i m' hi => by
      have h0 := hmFl.mark (i + 1) m' (by rw [hgMarks]; exact hi)
      rw [hgMarks] at h0
      rw [show (sm :: srest).length - 1 - (i + 1) = srest.length - 1 - i by
        simp only [List.length_cons]; omega] at h0
      exact h0
    readers := by
      have hr := hmFl.readers
      rw [hgMarks] at hr
      exact ⟨indexIdle_commit hr.1 him, indexIdle_commit hr.2.1 him1, indexIdle_commit hr.2.2 him2⟩
    transaction := hpar
    parents := fun i m' hi => by
      have := hmFl.parents (i + 1) m' (by rw [hgMarks]; exact hi)
      rw [hgMarks] at this
      exact this
    owners := by
      have ho := hmFl.owners
      rw [hgMarks] at ho
      exact ⟨(List.nodup_cons.mp ho.1).2, fun m' hm' => ho.2 m' (List.mem_cons_of_mem _ hm')⟩
    journaled := hjourEnv
    modules := viewMapJournaled_commit (hgMarks ▸ hmFl.modules) (by dsimp only; rw [hmvEq]; exact hmMod)
    ordinals := viewMapJournaled_commit (hgMarks ▸ hmFl.ordinals) (by dsimp only; rw [hmvEq]; exact hmOrd)
    artifacts := viewMapJournaled_commit (hgMarks ▸ hmFl.artifacts) (by dsimp only; rw [hmvEq]; exact hmArt)
    copies := viewMapJournaled_commit (hgMarks ▸ hmFl.copies) (by dsimp only; rw [hmvEq]; exact hmCop)
    copyOf := viewMapJournaled_commit (hgMarks ▸ hmFl.copyOf) (by dsimp only; rw [hmvEq]; exact hmCopOf)
    ownerUndo := by
      dsimp only; rw [hmvEq]; dsimp only
      exact ⟨hownJ', fun m' hm' => hownBase.trans (hmFl.ownerUndo.2.1 m' (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm')), hownNil⟩
    repeatedWF := by dsimp only; rw [hmvEq]; exact hmFl.repeatedWF
    parentsIdentitiesWF := by dsimp only; rw [hmvEq]; exact hmFl.parentsIdentitiesWF
    viewChain := pairwise_drop_mid hvchain fun a ha => by
      dsimp only; rw [hmvEq]
      exact ⟨ha.lengths, ha.closures, ha.names, ha.parents, ha.identities, ha.repeated, ha.blocks, ha.active⟩
    chain := pairwise_drop_mid hchain (fun _ h => h)
    nameChain := pairwise_drop_mid hnchain (fun a ha =>
      ⟨by change arenaVals a.names <+: arenaVals e5.names; rw [hnamesEq]; exact ha.1,
       by change arenaVals a.name_keys <+: arenaVals e5.name_keys; rw [hkeysEq]; exact ha.2⟩)
    depUndo := fun m' hm' => by
      have hne : cp.parent ≠ none := by
        rw [hpar]
        cases srest with
        | nil => cases hm'
        | cons _ _ => simp
      have huEq := hundoSome hne
      have hbase := hmFl.depUndo m' (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm')
      unfold DepUndoAt at hbase ⊢
      dsimp only
      rw [huEq]
      exact hbase
    outermost := fun hnil => by dsimp only at hnil; exact hundoNone (by rw [hpar, hnil]; rfl)
    depUndoDesc := by
      have hd := hmFl.depUndoDesc
      rw [hgMarks] at hd
      exact (List.pairwise_cons.mp hd).2
    outermostUndo := fun m' hlast => by
      dsimp only at hlast
      cases hs : srest with
      | nil => rw [hs] at hlast; cases hlast
      | cons a t =>
        rw [hs] at hlast
        exact hmFl.outermostUndo m' (by rw [hgMarks, hs, List.getLast?_cons_cons]; exact hlast)
    constant := fun m' hm' => hmFl.constant m' (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm')
    natives := fun m' hm' => by
      dsimp only; rw [hmvEq]
      exact hmFl.natives m' (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm')
    savedBaseLen := fun m' hm' => hmFl.savedBaseLen m' (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm')
    savedPackedHints := fun m' hm' => hmFl.savedPackedHints m' (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm')
    savedBaseImage := fun m' hm' img hi => by
      have h0 := hmFl.savedBaseImage m' (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm') img hi
      unfold SingleBaseImage at h0 ⊢
      dsimp only; rw [he5Eq]; exact h0
    model := repMarksModelM_tail hmFl.model hkMarks hgMarks
    markViews := fun i m' mk' hm' hmk' => by
      obtain ⟨hiso, hrv⟩ := hmFl.markViews (i + 1) m' mk' (by rw [hgMarks]; exact hm') (by rw [hkMarks]; exact hmk')
      exact ⟨hiso, repViews_same_marks hrv⟩
    rootView := fun i m' mk' hm' hmk' hv =>
      hmFl.rootView (i + 1) m' mk' (by rw [hgMarks]; exact hm') (by rw [hkMarks]; exact hmk') hv }

private theorem repCaches_commit_open
    {sFl : parse.Input} {e5 : env.Environment} {im im1 im2 : parse.IndexMap}
    {mv : parse.views.ModuleViews} {par : Option U64}
    {undo : alloc.vec.Vec Usize}
    {kFl : Model.KM} {g : RepGhost} {ctr : Nat} {srest : List SavedMark}
    {mMod mCopOf : storage.Map U32 U32}
    {mOrd : storage.Map (alloc.sync.Arc Str) U32}
    {mArt : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {mCop : storage.Map U32 (alloc.vec.Vec U32)}
    {om : storage.packed.OwnerMap}
    (hrepFl : RepM sFl kFl g ctr)
    (hJobsEmpty : sFl.jobs.val = [])
    (him : parse.IndexMap.commit sFl.names = .ok im)
    (him1 : parse.IndexMap.commit sFl.levels = .ok im1)
    (him2 : parse.IndexMap.commit sFl.exprs = .ok im2)
    (hmvEq : mv = { sFl.views with
      modules := mMod, ordinals_by_name := mOrd, owners := om,
      artifacts := mArt, copies := mCop, copy_of := mCopOf })
    (he5Eq : e5 = { sFl.env with
      decls := { sFl.env.decls with undo := e5.decls.undo }
      name_map := { sFl.env.name_map with undo := e5.name_map.undo }
      name_intern := { sFl.env.name_intern with undo := e5.name_intern.undo } })
    (hagEnv : EnvAgrees e5 sFl.env)
    (hnamesEq : e5.names = sFl.env.names) (hkeysEq : e5.name_keys = sFl.env.name_keys)
    (hccEq : e5.checking_cache = sFl.env.checking_cache)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner sFl.views.owners n ∧
      storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row sFl.views.owners n)
    (hrowsE : EnvRows e5 g.rows)
    (hpsE : PartialShape e5)
    (heF : ∀ ctx, EnvOK sFl.t sFl.env ctx g.rows → EnvOK sFl.t e5 ctx g.rows) :
    RepCaches { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := par, dependency_undo := undo, transaction_failed := false } ⟨g.rows, srest⟩ := by
  have hc := hrepFl.caches
  have p := hrepFl.packed
  have hxN : TermArenasExtend sFl.t.scope sFl.t.scope := TermArenasExtend.refl _
  have hxL : ArenaExtends sFl.t.u.levels sFl.t.u.levels := fun _ _ h => h
  have hwN : ArenaWF e5.names := by rw [hnamesEq]; exact p.keys.keys.tables.1
  have hwK : ArenaWF e5.name_keys := by rw [hkeysEq]; exact p.keys.keys.tables.2.1
  have hxK : ArenaExtends sFl.env.name_keys e5.name_keys := fun i x h => by rw [hkeysEq]; exact h
  have hspell : ∀ text, parse.views.Input.spelling { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := par, dependency_undo := undo, transaction_failed := false } text =
      parse.views.Input.spelling sFl text := fun text =>
    spelling_agree_checkpoint hagEnv (by dsimp only; rw [hmvEq]) (by dsimp only; rw [hmvEq])
      (by dsimp only; rw [hmvEq]) (fun n => (hlookOm n).1) text
  have hspelled : ∀ nm, Spelled sFl.env nm → Spelled e5 nm := fun nm ⟨k0, d0, h1, h2, h3⟩ =>
    ⟨k0, d0, by rw [nameGet_agree hagEnv]; exact h1, by rw [hkeysEq]; exact h2,
      by rw [lookupDeclInMap_agree hagEnv]; exact h3⟩
  have hfpAgree : FingerprintsAgree sFl { sFl with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := par, dependency_undo := undo, transaction_failed := false } := by
    refine ⟨fun _ _ h => h, fun _ _ h => h,
      fun n kn hk => by unfold env.Environment.name_key at hk ⊢; dsimp only; rw [hkeysEq]; exact hk,
      fun n d hd => ?_⟩
    unfold parse.views.Input.declaration_identity at hd ⊢
    dsimp only
    rw [(hlookOm n).2]
    obtain ⟨o0, ho0, hd⟩ := bind_eq_ok hd
    rw [ho0, bind_ok]
    cases o0 with
    | none =>
      dsimp only at hd ⊢
      have hbaseEq : mv.base = sFl.views.base := by rw [hmvEq]
      rw [(hlookOm n).1, hbaseEq]
      obtain ⟨o1, ho1, hd⟩ := bind_eq_ok hd
      rw [ho1, bind_ok]
      obtain ⟨sw, hsw, hd⟩ := bind_eq_ok hd
      rw [hsw, bind_ok]
      cases sw with
      | inr _ => exact hd
      | inl _ =>
        simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at hd ⊢
        obtain ⟨b, hb, hd⟩ := bind_eq_ok hd
        have hb' : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
            PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord e5.decls n = .ok b := by
          unfold storage.Map.contains_key at hb ⊢
          have := lookupDeclInMap_agree hagEnv n
          unfold lookupDeclInMap at this
          simpa only [this] using hb
        rw [hb', bind_ok]; exact hd
    | some pair =>
      dsimp only at hd ⊢
      have hident : mv.identities = sFl.views.identities := by rw [hmvEq]
      rw [hident]; exact hd
  obtain ⟨hk, hlive, hgen, hsp⟩ := hc.cached
  have hT := hc.entry.1.1
  refine {
    cached := ⟨fun i text o0 h1 h2 => by dsimp only; rw [resolve_agree hagEnv]; exact hk i text o0 h1 h2,
      hlive, hgen,
      fun text ht o0 hs => by rw [hspell] at hs; dsimp only; rw [resolve_agree hagEnv]; exact hsp text ht o0 hs⟩
    packageHolder := Layered.Session.HolderOK.agree hc.packageHolder hxN hxL hagEnv p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK
    baseHolder := Layered.Session.HolderOK.agree hc.baseHolder hxN hxL hagEnv p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK
    pool := fun st hst => by
      rcases hc.pool st hst with ⟨hg0, hh, hall⟩ | ⟨tag, hg0, hl0, hle, hh, hnb, hread⟩
      · exact .inl ⟨hg0, Layered.Session.HolderOK.agree hh hxN hxL hagEnv p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK, hall⟩
      · refine .inr ⟨tag, hg0, hl0, hle,
          Layered.Session.HolderOK.agree hh hxN hxL hagEnv p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK,
          fun n hn => by dsimp only; rw [hnamesEq]; exact hnb n hn,
          fun reader ctx hel htag => ?_⟩
        cases hel with
        | queued hj' =>
          dsimp only at hj'; rw [hJobsEmpty] at hj'; cases hj'
        | captured =>
          obtain ⟨htag', jobRows, G, hjr, hkn, henv, hsi, hlocs⟩ := hread sFl.env sFl.context .captured htag
          obtain rfl := hjr rfl
          refine ⟨htag', g.rows, G, fun _ => rfl,
            fun slot text hmem => by dsimp only; rw [resolve_agree hagEnv]; exact hkn slot text hmem,
            heF _ henv,
            storeInv_staticWorld_agree p.terms.phys.store p.terms.phys.store
              (TermArenasEq.refl _) rfl hagEnv (.inr hccEq) p.envRows
              p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK hsi, hlocs⟩
    poolPhys := fun st hst => by
      obtain ⟨hin, hnm⟩ := hc.poolPhys st hst
      exact ⟨hin, by dsimp only; rw [hnamesEq]; exact hnm⟩
    entry := ⟨⟨⟨(indexMap_commit_ok_local him hT.1).mono fun _ h => NameOK.mono hxK h,
        indexMap_commit_ok_local him1 hT.2.1,
        indexMap_commit_ok_local him2 hT.2.2⟩,
      hc.entry.1.2.1,
      DepClosed.grow hc.entry.1.2.2 hxN (fun n ⟨d, hn⟩ => by
        refine ⟨d, ?_⟩
        unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility at hn ⊢
        dsimp only
        obtain ⟨r0, hr0, hn⟩ := bind_eq_ok hn
        obtain ⟨b, hb, hr0⟩ := bind_eq_ok hr0
        have hb' : parse.views.ModuleViews.visible mv n = .ok b := by
          unfold parse.views.ModuleViews.visible at hb ⊢
          have hcurEq : mv.current = sFl.views.current := by rw [hmvEq]
          have hclEq : mv.closures = sFl.views.closures := by rw [hmvEq]
          rw [hcurEq, (hlookOm n).1]
          simpa only [parse.views.ModuleViews.includes, hclEq] using hb
        rw [hb', bind_ok]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hr0
          obtain ⟨e, -, hr0⟩ := bind_eq_ok hr0
          cases Result.ok_injective hr0
          cases Result.ok_injective hn
        | true =>
          simp only [↓reduceIte] at hr0 ⊢
          cases Result.ok_injective hr0
          simp only [bind_ok] at hn ⊢
          exact (Layered.Check.env_get_rows hrowsE n d).mpr
            ((Layered.Check.env_get_rows p.envRows n d).mp hn)) rfl rfl rfl⟩,
      hc.entry.2⟩
    literals := ⟨fun hpk nm hm' => hspelled nm (hc.literals.cached hpk nm hm'),
      fun root nm hd hl => hspelled nm (hc.literals.memo root nm hd hl)⟩
    stringPackageSafe :=
      ⟨fun hsp0 nm hnm => by
        obtain ⟨text, h, d, hst, hcell, hsp1, hdecl, huns, hpart0, hdn⟩ := hc.stringPackageSafe.1 hsp0 nm hnm
        refine ⟨text, h, d, hst, ?_, ?_, ?_, huns, hpart0, ?_⟩
        · dsimp only; rw [hnamesEq]; exact hcell
        · rw [hspell]; exact hsp1
        · dsimp only; rw [lookupDeclInMap_agree hagEnv]; exact hdecl
        · unfold DenotesName at hdn ⊢; dsimp only; rw [hkeysEq]; exact hdn,
       fun e x hdm htc => hc.stringPackageSafe.2 e x hdm htc⟩
    natLitVisible := hc.natLitVisible.of_transport (fun i x hx => by dsimp only; rw [hkeysEq]; exact hx)
      (fun _ h => h) (fun _ _ _ hc' => hc')
      (fun h d hd => ⟨d, (lookupDeclInMap_agree hagEnv h).trans hd⟩)
      (fun h _ _ hv => by
        have hcurEq : mv.current = sFl.views.current := by rw [hmvEq]
        have hclEq : mv.closures = sFl.views.closures := by rw [hmvEq]
        change parse.views.ModuleViews.visible mv h = Result.ok true
        unfold parse.views.ModuleViews.visible at hv ⊢
        rw [hcurEq, (hlookOm h).1]
        simpa only [parse.views.ModuleViews.includes, hclEq] using hv)
    declsClosed := declsClosed_of_agree hc.declsClosed rfl (lookupDeclInMap_agree hagEnv) hspelled hpsE
    fingerprints := FingerprintsValidFor.mono hc.fingerprints hfpAgree
    constant := ⟨hc.constant.1, by dsimp only; rw [he5Eq]; exact hc.constant.2⟩ }

/-- Lifted `commit_checkpoint` simulation under `RepM` over `BodyRun` and `SimpleReplies`. -/
theorem commit_checkpoint_repM_sim
    {blake3 : List UInt8 → Model.Digest}
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hkind : s.transaction = some cp.owner →
      ∃ m ms sm srest, k.marks = m :: ms ∧ g.marks = sm :: srest ∧
        m.kind = .session ∧ sm.cp = cp)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s cp) used rest (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        s.transaction = some cp.owner ∧
        g'.marks = g.marks.tail ∧
        k' = { k.flushed with marks := k.marks.tail } ∧
        Model.KM.Step blake3 k (.session .commit) .ok k' ∧
        RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        g'.marks = g.marks ∧
        Model.KM.Step blake3 k (.session .commit) .err k' ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at hrun
  obtain ⟨rOwn, hOwn, hrun⟩ := BodyRun.lift_bind hrun
  cases rOwn with
  | Err errOwn =>
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    have hfin' := Prod.mk.inj (Result.ok_injective hfin)
    rw [← hfin'.1, ← hfin'.2]
    refine ⟨k, g, ArenasExtend.refl _, (fun h => by cases h), fun _ _ =>
      ⟨rfl, .sessionRefusedBefore (.inr (.inr (.inr (.inl rfl)))), fun _ => ⟨rfl, hrep⟩,
        fun hf => by rw [hrep.notFailed.2] at hf; cases hf⟩⟩
  | Ok uOwn =>
    cases uOwn
    have htx : s.transaction = some cp.owner := by
      unfold parse.transaction.Input.owns_checkpoint at hOwn
      obtain ⟨b, hb, hOwn⟩ := bind_eq_ok hOwn
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOwn
        obtain ⟨_, _, hOwn⟩ := bind_eq_ok hOwn
        cases Result.ok_injective hOwn
      | true =>
        cases hst : s.transaction with
        | none =>
          simp [hst, core.option.Option.Insts.CoreCmpPartialEqOption.eq] at hb
        | some v =>
          simp only [hst, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
            core.cmp.impls.PartialEqU64.eq, Result.ok.injEq] at hb
          rw [of_decide_eq_true hb]
    obtain ⟨m, ms, sm, srest, hkMarks, hgMarks, hmKind, hmCp⟩ := hkind htx
    have hmarkViewIso : cp.views.current.isSome = m.view.isSome := by
      have hv := (hrep.marks.markViews 0 sm m (by rw [hgMarks]; rfl) (by rw [hkMarks]; rfl)).1
      rwa [hmCp] at hv
    obtain ⟨closes, hcl, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨⟨_, _⟩, vis, hrun⟩ := BodyRun.lift_bind hrun
    cases commitVisibility vis
    cases closes with
    | true =>
      have hcpNone : cp.views.current = none := by
        cases hcc : cp.views.current with
        | none => rfl
        | some _ =>
          simp [hcc, core.option.Option.is_none] at hcl
      have hmViewNone : m.view = none := by
        rw [hcpNone] at hmarkViewIso
        cases hmv : m.view with
        | none => rfl
        | some _ => simp [hmv] at hmarkViewIso
      have hsCurSome : s.views.current.isSome = true := by
        simp only [hcpNone, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
          parse.views.Input.in_module, core.option.Option.is_some, Result.ok.injEq] at hcl
        exact hcl
      have hkViewSome : ∃ v, k.view = some v := by
        cases hkv : k.view with
        | some v => exact ⟨v, rfl⟩
        | none =>
          have := hrep.views.viewMatch.1.mpr hkv
          rw [this] at hsCurSome
          cases hsCurSome
      obtain ⟨v, hv⟩ := hkViewSome
      have hkRoot : k.isRoot = true := by
        cases hkr : k.isRoot with
        | true => rfl
        | false =>
          exfalso
          obtain ⟨mk, hmkMem, hmkKind⟩ := hinv.nonRootViewModMark hkr (by rw [hv]; rfl)
          rw [hkMarks] at hmkMem
          rcases List.mem_cons.mp hmkMem with rfl | hmkTail
          · rw [hmKind] at hmkKind; cases hmkKind
          · have htail := hinv.sessionNoneNoMod 0 m (by rw [hkMarks]; rfl) hmKind hmViewNone
              mk (by rw [hkMarks]; exact hmkTail)
            rw [htail] at hmkKind; cases hmkKind
      have hvRoot : v.root = true := by
        have hvok := hinv.viewOK
        rw [hv] at hvok
        exact hvok.1.trans hkRoot
      obtain ⟨idx, curOrd, _, hrv, hcur, hloc⟩ := hrep.views.rootViewMatch v hv hvRoot
      simp only [↓reduceDIte] at hrun
      obtain ⟨sel, u1, u2, rfl, hsel, hrun⟩ := BodyRun.bind hrun
      obtain ⟨b1, w1, w2, rfl, hrvRun, hsel⟩ := BodyRun.bind hsel
      have hb1 : b1 = true := in_root_view_body_true hrv hcur hloc hrvRun
      subst hb1
      obtain ⟨hselOk, -⟩ := BodyRun.lift hsel
      simp only [↓reduceIte] at hselOk
      obtain ⟨eErr, _, hselOk⟩ := bind_eq_ok hselOk
      cases Result.ok_injective hselOk
      obtain ⟨hfin, -⟩ := BodyRun.lift hrun
      have hfin' := Prod.mk.inj (Result.ok_injective hfin)
      rw [← hfin'.1, ← hfin'.2]
      exact ⟨k, g, ArenasExtend.refl _, (fun h => by cases h), fun _ _ =>
        ⟨rfl, .sessionRefusedBefore (.inr (.inr (.inr (.inl rfl)))), fun _ => ⟨rfl, hrep⟩,
          fun hf => by rw [hrep.notFailed.2] at hf; cases hf⟩⟩
    | false =>
      have hnoClose : cp.views.current.isSome ∨ s.views.current = none := by
        cases hcc : cp.views.current with
        | some _ => exact .inl rfl
        | none =>
          right
          simp only [hcc, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
            parse.views.Input.in_module, core.option.Option.is_some, Result.ok.injEq] at hcl
          cases hsC : s.views.current with
          | none => rfl
          | some _ => rw [hsC] at hcl; cases hcl
      have hmViewGuard : m.view = none → k.view = none := by
        intro hmv
        rcases hnoClose with hcpS | hsN
        · rw [hmarkViewIso, hmv] at hcpS; cases hcpS
        · exact hrep.views.viewMatch.1.mp hsN
      simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
      obtain ⟨sel, hsel, hrun⟩ := BodyRun.lift_bind hrun
      cases Result.ok_injective hsel
      obtain ⟨⟨r1, sFl⟩, u1, u2, rfl, hfl, hrun⟩ := BodyRun.bind hrun
      obtain ⟨rs1, hq1, hq2⟩ := SimpleReplies.split hq
      obtain ⟨kFl, hstepFl, hExtFl, _, hViewsFl, hOkFl, hErrFl⟩ :=
        flush_repM_local (blake3 := blake3) hrep hinv hq1 hfl
      cases r1 with
      | Err errFl =>
        obtain ⟨hfin, -⟩ := BodyRun.lift hrun
        have hfin' := Prod.mk.inj (Result.ok_injective hfin)
        rw [← hfin'.1, ← hfin'.2]
        obtain ⟨hkFl, hfailFl⟩ := hErrFl errFl rfl
        subst hkFl
        exact ⟨{ k with failed := true }, g, hExtFl, (fun h => by cases h),
          fun _ _ => ⟨rfl, .sessionRefusedInFlush (.inr (.inr rfl)),
            (fun hf => by cases hf), fun _ => ⟨rfl, hfailFl⟩⟩⟩
      | Ok uFl =>
        cases uFl
        obtain ⟨hkFl, _, hJobsEmpty, hrepFl⟩ := hOkFl rfl
        subst hkFl
        have hFlushOK : k.toK.FlushOK := by cases hstepFl; assumption
        obtain ⟨s2, hs2, hrun⟩ := BodyRun.lift_bind hrun
        cases Result.ok_injective hs2
        obtain ⟨e5, w1, w2, rfl, hctRun, hrun⟩ := BodyRun.bind hrun
        have hlegal2 := SimpleReplies.allLegal hq2
        have hlw1 : AllReplies (LegalReply pureSessionProgram.closures o) w1 :=
          fun r hr => hlegal2 r (List.mem_append_left _ hr)
        have hct : env.Environment.commit_transaction sFl.env = .ok e5 :=
          commit_transaction_twin_src_local hlw1 (BodyRun.truncate hctRun)
        obtain ⟨im, him, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨im1, him1, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨im2, him2, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨mv, hmv, hrun⟩ := BodyRun.lift_bind hrun
        obtain ⟨s3, hs3, hrun⟩ := BodyRun.lift_bind hrun
        cases Result.ok_injective hs3
        obtain ⟨hfin, -⟩ := BodyRun.lift hrun
        have hfinShape : r = .Ok () ∧
            ∃ undo,
              (cp.parent = none → undo.val = []) ∧
              (cp.parent ≠ none → undo = sFl.dependency_undo) ∧
              s' = { sFl with
                env := e5, names := im, levels := im1, exprs := im2, views := finishViewCommit mv cp.parent,
                transaction := cp.parent, dependency_undo := undo, transaction_failed := false } := by
          dsimp only at hfin
          cases hpar : cp.parent with
          | none =>
            simp only [hpar, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hfin
            obtain ⟨v, hv, hfin⟩ := bind_eq_ok hfin
            simp only [parse.views.ModuleViews.clear_unexposed_undo, alloc.vec.Vec.clear, bind_ok] at hfin
            have hvNil : v.val = [] := by
              unfold alloc.vec.Vec.clear at hv
              cases Result.ok_injective hv
              rfl
            have hfin' := Prod.mk.inj (Result.ok_injective hfin)
            exact ⟨hfin'.1.symm, v, (fun _ => hvNil), (fun h => absurd rfl h), hfin'.2.symm⟩
          | some par =>
            simp only [hpar, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hfin
            have hfin' := Prod.mk.inj (Result.ok_injective hfin)
            exact ⟨hfin'.1.symm, sFl.dependency_undo, (fun h => by cases h), (fun _ => rfl), hfin'.2.symm⟩
        obtain ⟨hrOk, undo, hundoNone, hundoSome, hs'Eq⟩ := hfinShape
        subst hrOk
        subst hs'Eq
        have he5Eq := env_commit_exact hct
        have hjEnv : EnvJournaled sFl.env (srest.reverse.map (·.e0) ++ [sm.e0]) := by
          have := hrepFl.marks.journaled
          rw [hgMarks] at this
          simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using this
        obtain ⟨hjourEnv, hagEnv, hnamesEq, hkeysEq, hccEq⟩ :=
          env_commit_journaled hjEnv hct
        obtain ⟨_, -, hkF, hrF, hpsF, heF⟩ := env_commit_frame (rows := g.rows) hct
        have hnoCloseFl : cp.views.current.isSome ∨ sFl.views.current = none := by
          rw [hViewsFl]; exact hnoClose
        obtain ⟨mMod, mOrd, mArt, om, mCop, mCopOf, hmMod, hmOrd, hmArt, hom, hmCop, hmCopOf, hmvEq⟩ :=
          views_commit_open_fields hnoCloseFl hmv
        have huMod := map_commit_undo_local hmMod
        have huOrd := map_commit_undo_local hmOrd
        have huArt := map_commit_undo_local hmArt
        have huCop := map_commit_undo_local hmCop
        have huCopOf := map_commit_undo_local hmCopOf
        obtain ⟨huOm, -, -⟩ := Layered.Session.owner_commit_frame hom
        have hlookMod : ∀ x, lookupModU32 mv.modules x = lookupModU32 sFl.views.modules x := fun x => by
          rw [hmvEq]; dsimp only; rw [huMod]; exact map_get_of_undo_eq x
        have hlookOrd : ∀ x, lookupStrU32 mv.ordinals_by_name x = lookupStrU32 sFl.views.ordinals_by_name x := fun x => by
          rw [hmvEq]; dsimp only; rw [huOrd]; exact map_get_of_undo_eq x
        have hlookArt : ∀ x, lookupArtifactMap mv.artifacts x = lookupArtifactMap sFl.views.artifacts x := fun x => by
          rw [hmvEq]; dsimp only; rw [huArt]; exact map_get_of_undo_eq x
        have hlookCop : ∀ x, lookupCopiesMap mv.copies x = lookupCopiesMap sFl.views.copies x := fun x => by
          rw [hmvEq]; dsimp only; rw [huCop]; exact map_get_of_undo_eq x
        have hlookCopOf : ∀ x, lookupModU32 mv.copy_of x = lookupModU32 sFl.views.copy_of x := fun x => by
          rw [hmvEq]; dsimp only; rw [huCopOf]; exact map_get_of_undo_eq x
        have hlenMod : Layered.Session.mapLen mv.modules = Layered.Session.mapLen sFl.views.modules := by
          rw [hmvEq]; dsimp only; rw [huMod]; exact mapLen_of_undo_eq
        have hlenArt : Layered.Session.mapLen mv.artifacts = Layered.Session.mapLen sFl.views.artifacts := by
          rw [hmvEq]; dsimp only; rw [huArt]; exact mapLen_of_undo_eq
        have hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner sFl.views.owners n ∧
            storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row sFl.views.owners n := fun n => by
          rw [hmvEq]; dsimp only; rw [huOm]; exact owner_of_undo_eq n
        let sOut : parse.Input := { sFl with
          env := e5, names := im, levels := im1, exprs := im2, views := mv,
          transaction := cp.parent, dependency_undo := undo, transaction_failed := false }
        have hExt2 : ArenasExtend sFl sOut := by
          refine ⟨Layered.Check.TermsPrefix.refl _, ?_, TermArenasExtend.refl _,
            ArenaExtends.refl _, ?_, ?_⟩
          · unfold NamesPrefix; dsimp only [sOut]; rw [hnamesEq, hkeysEq]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
          · dsimp only [sOut]; rw [hnamesEq]; exact ArenaExtends.refl _
          · dsimp only [sOut]; rw [hkeysEq]; exact ArenaExtends.refl _
        have hExt2Back : ArenasExtend sOut sFl := by
          refine ⟨Layered.Check.TermsPrefix.refl _, ?_, TermArenasExtend.refl _,
            ArenaExtends.refl _, ?_, ?_⟩
          · unfold NamesPrefix; dsimp only [sOut]; rw [hnamesEq, hkeysEq]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
          · dsimp only [sOut]; rw [hnamesEq]; exact ArenaExtends.refl _
          · dsimp only [sOut]; rw [hkeysEq]; exact ArenaExtends.refl _
        let k' : Model.KM := { k.flushed with marks := ms }
        let g' : RepGhost := ⟨g.rows, srest⟩
        have hpacked' : RepPacked sOut g'.rows :=
          repPacked_commit_open hrepFl.packed he5Eq hnamesEq hkeysEq (hrF hrepFl.packed.envRows)
            (hkF hrepFl.packed.keys.keys) hlookOm
        have hviewsFl' : RepViews sFl k' g'.rows := repViews_same_marks hrepFl.views
        have hviews' : RepViews sOut k' g'.rows :=
          repViews_commit_open hviewsFl' hrepFl.packed.envRows.names hagEnv he5Eq hmvEq huMod huOrd huOm huCopOf
            hlookMod hlookOrd hlookArt hlookCop hlookCopOf hlenMod hlenArt hlookOm hnamesEq hExt2 hExt2Back
        have hmarks' : RepMarksM sOut k' g' ctr :=
          repMarks_commit_open hrepFl.marks (by simpa [Model.KM.flushed] using hkMarks) hgMarks hmCp
            him him1 him2 hmMod hmOrd hmArt hom hmCop hmCopOf hmvEq hjourEnv hnamesEq hkeysEq he5Eq
            hundoNone hundoSome
        have hcaches' : RepCaches sOut g' :=
          repCaches_commit_open hrepFl hJobsEmpty him him1 him2 hmvEq he5Eq hagEnv hnamesEq hkeysEq
            hccEq hlookOm (hrF hrepFl.packed.envRows) (hpsF hrepFl.partialShape) (heF sFl.t)
        have hjobs' : RepJobs sOut k'.toK g' :=
          RepJobs.of_empty hJobsEmpty
            { lenEq := by
                have := hrepFl.jobs.model.lenEq
                rw [hJobsEmpty] at this ⊢
                simpa [k', Model.KM.toK, Model.KM.flushed] using this
              entries := fun j hj => by rw [hJobsEmpty] at hj; cases hj }
        have hId' : DeclIdentityOK sOut k'.toK.entries g'.rows :=
          DeclIdentityOK.of_arenasExtend hExt2 hrepFl.identityOK
        have hrep' : RepM sOut k' g' ctr :=
          ⟨⟨rfl, hrepFl.notFailed.2⟩, hpacked',
            hpsF hrepFl.partialShape,
            heF _ _ hrepFl.live,
            hviews', hmarks', hcaches', hjobs', hId', hrepFl.prefixSafeRowRefs⟩
        exact ⟨k', g', hExtFl.trans hExt2,
          fun _ => ⟨htx, by simp [g', hgMarks], by simp [k', hkMarks],
            .commit hrep.notFailed.2 hFlushOK hkMarks hmKind hmViewGuard,
            NameNativeModuleProof.finishViewCommit_rep hrep' cp.parent⟩,
          fun _ h => by cases h⟩

/-- Failed-input refusal for `Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint`:
when `s.transaction_failed = true`, every exit returns `.Err _` with `s' = s` (either at
`owns_checkpoint`, at the root-view guard, or inside `flush`). -/
theorem failedCommitCheckpointRun {s s' : parse.Input} {cp : parse.transaction.Checkpoint}
    {used rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfail : s.transaction_failed = true)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s cp)
      used rest (r, s')) :
    (∃ err, r = .Err err) ∧ s' = s := by
  have hflushFail : ∀ {q₁ r₁ : Cursor pureSignature} {ret₁ : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      {out₁ : parse.Input},
      BodyRun (Twin.Body.Kernel.parse.Input.flush s) q₁ r₁ (ret₁, out₁) →
      ∃ err, ret₁ = .Err err ∧ out₁ = s := by
    intro q₁ r₁ ret₁ out₁ hfl
    change (Twin.Body.Kernel.parse.Input.flush s).eval (Twin.Body.Kernel.parse.Input.flush s).entry (q₁ ++ r₁) =
      .ok ((ret₁, out₁), r₁) at hfl
    simp only [Twin.Body.Kernel.parse.Input.flush, Twin.Body.Kernel.parse.Input.flush_with_order] at hfl
    obtain ⟨ready, hready, hfl⟩ := body_bind_lift_ok hfl
    unfold parse.transaction.Input.transaction_ready at hready
    simp only [hfail, ↓reduceIte] at hready
    obtain ⟨err, _, hready⟩ := bind_eq_ok hready
    have hrErr : ready = .Err err := (Result.ok_injective hready).symm
    subst hrErr
    obtain ⟨hret, hout⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hfl).1)
    exact ⟨err, hret.symm, hout.symm⟩
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at hrun
  obtain ⟨rOwn, _, hrun⟩ := BodyRun.lift_bind hrun
  cases rOwn with
  | Err err =>
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨hr, hs⟩ := Prod.mk.inj (Result.ok_injective hfin)
    exact ⟨⟨err, hr.symm⟩, hs.symm⟩
  | Ok u =>
    cases u
    obtain ⟨closes, _, hrun⟩ := BodyRun.lift_bind hrun
    obtain ⟨⟨_, _⟩, vis, hrun⟩ := BodyRun.lift_bind hrun
    cases commitVisibility vis
    cases closes with
    | true =>
      simp only [↓reduceDIte] at hrun
      obtain ⟨sel, _, _, _, hsel, hrun⟩ := BodyRun.bind hrun
      obtain ⟨b1, _, _, _, _, hsel⟩ := BodyRun.bind hsel
      cases b1 with
      | true =>
        obtain ⟨hselOk, -⟩ := BodyRun.lift hsel
        simp only [↓reduceIte] at hselOk
        obtain ⟨eErr, _, hselOk⟩ := bind_eq_ok hselOk
        cases Result.ok_injective hselOk
        obtain ⟨hfin, -⟩ := BodyRun.lift hrun
        obtain ⟨hr, hs⟩ := Prod.mk.inj (Result.ok_injective hfin)
        exact ⟨⟨eErr, hr.symm⟩, hs.symm⟩
      | false =>
        obtain ⟨hselOk, -⟩ := BodyRun.lift hsel
        simp only [Bool.false_eq_true, ↓reduceIte] at hselOk
        cases Result.ok_injective hselOk
        dsimp only at hrun
        obtain ⟨⟨r1, sFl⟩, _, _, _, hfl, hrun2⟩ := BodyRun.bind hrun
        obtain ⟨err, hr1, hsFl⟩ := hflushFail hfl
        rw [hr1, hsFl] at hrun2
        dsimp only at hrun2
        obtain ⟨hfin, -⟩ := BodyRun.lift hrun2
        obtain ⟨hr, hs⟩ := Prod.mk.inj (Result.ok_injective hfin)
        exact ⟨⟨err, hr.symm⟩, hs.symm⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
      obtain ⟨sel, hsel, hrun1⟩ := BodyRun.lift_bind hrun
      cases Result.ok_injective hsel
      dsimp only at hrun1
      obtain ⟨⟨r1, sFl⟩, _, _, _, hfl, hrun2⟩ := BodyRun.bind hrun1
      obtain ⟨err, hr1, hsFl⟩ := hflushFail hfl
      rw [hr1, hsFl] at hrun2
      dsimp only at hrun2
      obtain ⟨hfin, -⟩ := BodyRun.lift hrun2
      obtain ⟨hr, hs⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact ⟨⟨err, hr.symm⟩, hs.symm⟩

/-! ### 4. Artifact-commit helpers and Target 3: `commit_artifact_checkpoint_sim` -/

private theorem mbody_bind_lift_ok {I : Type} {In Out : I → Type} {α β : Type}
    {r : Result α} {k : α → MBody pureSignature I In Out β}
    {calls : ∀ i (_ : In i), Cursor pureSignature → Result (Out i × Cursor pureSignature)}
    {q rest : Cursor pureSignature} {out : β}
    (h : ((MBody.lift r).bind k).evalWith calls ((MBody.lift r).bind k).entry q = .ok (out, rest)) :
    ∃ a, r = .ok a ∧ (k a).evalWith calls (k a).entry q = .ok (out, rest) := by
  obtain ⟨a, mid, ha, hk⟩ := MBody.evalWith_bind_ok h
  obtain ⟨ha', rfl⟩ := MBody.evalWith_lift_ok ha
  exact ⟨a, ha', hk⟩

private theorem mbody_bind_ofBody_ok {I : Type} {In Out : I → Type} {α β : Type}
    {b : Body pureSignature α} {k : α → MBody pureSignature I In Out β}
    {calls : ∀ i (_ : In i), Cursor pureSignature → Result (Out i × Cursor pureSignature)}
    {q rest : Cursor pureSignature} {out : β}
    (h : ((MBody.ofBody b).bind k).evalWith calls ((MBody.ofBody b).bind k).entry q = .ok (out, rest)) :
    ∃ a mid, b.eval b.entry q = .ok (a, mid) ∧ (k a).evalWith calls (k a).entry mid = .ok (out, rest) := by
  obtain ⟨a, mid, ha, hk⟩ := MBody.evalWith_bind_ok h
  exact ⟨a, mid, MBody.evalWith_ofBody_ok ha, hk⟩

private theorem release_batch_transaction {s s' : parse.Input} {b : parse.Batch}
    (h : parse.Input.release_batch s b = .ok s') : s'.transaction = s.transaction := by
  unfold parse.Input.release_batch at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem pooled_store_transaction {s s' : parse.Input} {st : nbe.Store}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.pooled_store s).eval
      (Twin.Body.Kernel.parse.Input.pooled_store s).entry q = .ok ((st, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.pooled_store.eq_body] at h
  obtain ⟨⟨popped, stores⟩, _, h⟩ := body_bind_lift_ok h
  cases popped with
  | none =>
    obtain ⟨_, _, h⟩ := body_bind_lift_ok h
    obtain ⟨_, _, _, h⟩ := body_bind_ok h
    obtain ⟨hfin, -⟩ := body_lift_ok h
    cases (Prod.mk.inj (Result.ok_injective hfin)).2
    rfl
  | some val =>
    obtain ⟨hfin, -⟩ := body_lift_ok h
    cases (Prod.mk.inj (Result.ok_injective hfin)).2
    rfl

private theorem join_abandoned_loop_transaction
    {iter : alloc.vec.into_iter.IntoIter parse.Dispatched} {s s' : parse.Input}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.join_abandoned_loop iter s).eval
      (Twin.Body.Kernel.parse.Input.join_abandoned_loop iter s).entry q = .ok (s', rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.join_abandoned_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input)
      _ (out : parse.Input) _ => out.transaction = args.2.transaction)
    _ ?_ () (iter, s) q s' rest h
  intro _ args calls ih start out tail run
  obtain ⟨it, st⟩ := args
  dsimp only at run ⊢
  obtain ⟨⟨item, it'⟩, _, run⟩ := mbody_bind_lift_ok run
  cases item with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hfin
    rfl
  | some val =>
    obtain ⟨_, _, _, run⟩ := mbody_bind_ofBody_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨out4, _, run⟩ := mbody_bind_lift_ok run
    rcases hst : out4.2.1 with _ | store
    · rw [hst] at run
      dsimp only at run
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)
    · rw [hst] at run
      dsimp only at run
      obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)

private theorem join_abandoned_transaction {s s' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.join_abandoned s dispatched).eval
      (Twin.Body.Kernel.parse.Input.join_abandoned s dispatched).entry q = .ok (s', rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.join_abandoned.eq_body] at h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  exact join_abandoned_loop_transaction h

private theorem dispatch_loop1_transaction
    {iter : core.ops.range.Range Usize} {s s' : parse.Input}
    {work : parse.Input.dispatch_batch.closure_1}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1
      iter s work dispatched).eval
      (Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1
        iter s work dispatched).entry q = .ok ((r, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.dispatch_loop.i2535383966.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : core.ops.range.Range Usize × parse.Input ×
      parse.Input.dispatch_batch.closure_1 × alloc.vec.Vec parse.Dispatched)
      _ (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input) _ =>
      out.2.transaction = args.2.1.transaction)
    _ ?_ () (iter, s, work, dispatched) q (r, s') rest h
  intro _ args calls ih start out tail run
  obtain ⟨it, st, wk, disp⟩ := args
  dsimp only at run ⊢
  obtain ⟨⟨item, it'⟩, _, run⟩ := mbody_bind_lift_ok run
  cases item with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hfin
    rfl
  | some val =>
    obtain ⟨forked, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨⟨store, st2⟩, _, hpool, run⟩ := mbody_bind_ofBody_ok run
    have htx2 : st2.transaction = st.transaction := by
      simpa using pooled_store_transaction hpool
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨resRun, _, _, run⟩ := mbody_bind_ofBody_ok run
    cases resRun with
    | Ok handle =>
      obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).trans htx2
    | Err err =>
      obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
      obtain ⟨st6, _, hjoin, run⟩ := mbody_bind_ofBody_ok run
      have htx6 : st6.transaction = st2.transaction := by
        simpa using join_abandoned_transaction hjoin
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      exact htx6.trans htx2

private theorem dispatch_loop3_transaction
    {iter : core.ops.range.Range Usize} {s s' : parse.Input}
    {work : parse.Input.dispatch_batch.closure_3}
    {dispatched : alloc.vec.Vec parse.Dispatched}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1
      iter s work dispatched).eval
      (Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1
        iter s work dispatched).entry q = .ok ((r, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.dispatch_loop.i777748072.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : core.ops.range.Range Usize × parse.Input ×
      parse.Input.dispatch_batch.closure_3 × alloc.vec.Vec parse.Dispatched)
      _ (out : core.result.Result (alloc.vec.Vec parse.Dispatched) String × parse.Input) _ =>
      out.2.transaction = args.2.1.transaction)
    _ ?_ () (iter, s, work, dispatched) q (r, s') rest h
  intro _ args calls ih start out tail run
  obtain ⟨it, st, wk, disp⟩ := args
  dsimp only at run ⊢
  obtain ⟨⟨item, it'⟩, _, run⟩ := mbody_bind_lift_ok run
  cases item with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hfin
    rfl
  | some val =>
    obtain ⟨forked, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨⟨store, st2⟩, _, hpool, run⟩ := mbody_bind_ofBody_ok run
    have htx2 : st2.transaction = st.transaction := by
      simpa using pooled_store_transaction hpool
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨resRun, _, _, run⟩ := mbody_bind_ofBody_ok run
    cases resRun with
    | Ok handle =>
      obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
      exact (ih () _ _ _ _ (MBody.evalWith_call_ok run)).trans htx2
    | Err err =>
      obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
      obtain ⟨st6, _, hjoin, run⟩ := mbody_bind_ofBody_ok run
      have htx6 : st6.transaction = st2.transaction := by
        simpa using join_abandoned_transaction hjoin
      obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
      obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
      cases Result.ok_injective hfin
      exact htx6.trans htx2

private theorem dispatch1_transaction {s s' : parse.Input} {workers : Usize}
    {work : parse.Input.dispatch_batch.closure_1}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Twin.Bodies.L009_1
      s workers work).eval
      (Twin.Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Twin.Bodies.L009_1
        s workers work).entry q = .ok ((r, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.dispatch.i957972759.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at h
  exact dispatch_loop1_transaction h

private theorem dispatch3_transaction {s s' : parse.Input} {workers : Usize}
    {work : parse.Input.dispatch_batch.closure_3}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched) String}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L009_1
      s workers work).eval
      (Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L009_1
        s workers work).entry q = .ok ((r, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at h
  exact dispatch_loop3_transaction h

private theorem dispatch_batch_transaction {s s' : parse.Input} {p : Usize × Usize} {u : Bool}
    {r : core.result.Result (alloc.vec.Vec parse.Dispatched × parse.Batch) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.dispatch_batch s p u).eval
      (Twin.Body.Kernel.parse.Input.dispatch_batch s p u).entry q = .ok ((r, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.dispatch_batch.eq_body] at h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨a12, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨self1, disp⟩, _, hdisp, h⟩ := body_bind_ok h
  have htx1 : self1.transaction = s.transaction := by
    by_cases h1 : a12 = 1#usize
    · rw [dite_eq_left h1] at hdisp
      obtain ⟨⟨d1, s2⟩, _, hd1, htail⟩ := body_bind_ok hdisp
      have htx2 : s2.transaction = s.transaction := by simpa using dispatch1_transaction hd1
      obtain ⟨hfin, -⟩ := body_lift_ok htail
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact htx2
    · rw [dite_eq_right h1] at hdisp
      obtain ⟨_, _, hdisp⟩ := body_bind_lift_ok hdisp
      obtain ⟨_, _, _, hdisp⟩ := body_bind_ok hdisp
      obtain ⟨_, _, hdisp⟩ := body_bind_lift_ok hdisp
      obtain ⟨⟨d1, s2⟩, _, hd1, htail⟩ := body_bind_ok hdisp
      have htx2 : s2.transaction = s.transaction := by simpa using dispatch3_transaction hd1
      obtain ⟨hfin, -⟩ := body_lift_ok htail
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact htx2
  obtain ⟨hfin, -⟩ := body_lift_ok h
  cases disp with
  | Ok _ =>
    cases (Prod.mk.inj (Result.ok_injective hfin)).2
    exact htx1
  | Err _ =>
    obtain ⟨s2, hrel, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    cases (Prod.mk.inj (Result.ok_injective hfin)).2
    exact (release_batch_transaction hrel).trans htx1

private theorem settle_batch_loop_transaction
    {iter : alloc.vec.into_iter.IntoIter parse.Dispatched} {s : parse.Input} {b : parse.Batch}
    {seen : alloc.vec.Vec Bool} {cov : Usize} {okFlag : Bool}
    {earliest panic1 : Option (Usize × error_ast.Error error.Diagnostic)}
    {out : parse.Input × alloc.vec.Vec Bool × Usize × Bool ×
      Option (Usize × error_ast.Error error.Diagnostic) ×
      Option (Usize × error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.settle_batch_loop iter s b seen cov okFlag earliest panic1).eval
      (Twin.Body.Kernel.parse.Input.settle_batch_loop iter s b seen cov okFlag earliest panic1).entry q =
      .ok (out, rest)) :
    out.1.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.settle_batch_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : alloc.vec.into_iter.IntoIter parse.Dispatched × parse.Input ×
      parse.Batch × alloc.vec.Vec Bool × Usize × Bool ×
      Option (Usize × error_ast.Error error.Diagnostic) ×
      Option (Usize × error_ast.Error error.Diagnostic))
      _ (res : parse.Input × alloc.vec.Vec Bool × Usize × Bool ×
        Option (Usize × error_ast.Error error.Diagnostic) ×
        Option (Usize × error_ast.Error error.Diagnostic)) _ =>
      res.1.transaction = args.2.1.transaction)
    _ ?_ () (iter, s, b, seen, cov, okFlag, earliest, panic1) q out rest h
  intro _ args calls ih start res tail run
  obtain ⟨it, st, bt, sn, cv, okF, ea, pa⟩ := args
  dsimp only at run ⊢
  obtain ⟨⟨item, it'⟩, _, run⟩ := mbody_bind_lift_ok run
  cases item with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hfin
    rfl
  | some val =>
    obtain ⟨_, _, _, run⟩ := mbody_bind_ofBody_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
    obtain ⟨⟨optCov, _⟩, _, run⟩ := mbody_bind_lift_ok run
    cases optCov with
    | none =>
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)
    | some v =>
      obtain ⟨_, _, run⟩ := mbody_bind_lift_ok run
      exact ih () _ _ _ _ (MBody.evalWith_call_ok run)

private theorem recheck_transaction {s s' : parse.Input} {b : parse.Batch}
    {seen : Slice Bool} {before : Usize}
    {errOpt : Option (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.recheck s b seen before).eval
      (Twin.Body.Kernel.parse.Input.recheck s b seen before).entry q = .ok ((errOpt, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.recheck.eq_body] at h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨_, st2⟩, _, hpool, h⟩ := body_bind_ok h
  have htx2 : st2.transaction = s.transaction := by simpa using pooled_store_transaction hpool
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨rc, _⟩, _, _, h⟩ := body_bind_ok h
  obtain ⟨hfin, -⟩ := body_lift_ok h
  cases rc with
  | Ok p =>
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    cases (Prod.mk.inj (Result.ok_injective hfin)).2
    exact htx2
  | Err _ =>
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    cases (Prod.mk.inj (Result.ok_injective hfin)).2
    exact htx2

private theorem release_batch_tail_transaction {s s' : parse.Input} {b : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rest : Cursor pureSignature} :
    ∀ {st0 : parse.Input} {q0 : Cursor pureSignature}
    {r0 : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    st0.transaction = s.transaction →
    let tail := (Body.lift (st0.release_batch b)).bind fun a =>
      (Twin.Body.Kernel.core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1.i355998548.LeapRefinement.Host.Twin.Bodies.L040_0
        r0 a.t).bind fun a_4 =>
        Body.lift (let (r1, c) := a_4; Result.ok (r1, { a with t := c }))
    tail.eval tail.entry q0 = .ok ((r, s'), rest) →
    s'.transaction = s.transaction := by
  intro st0 q0 r0 htx0 tail ht
  unfold tail at ht
  obtain ⟨sRel, hrel, ht⟩ := body_bind_lift_ok ht
  obtain ⟨⟨_, _⟩, _, _, ht⟩ := body_bind_ok ht
  obtain ⟨hfin, -⟩ := body_lift_ok ht
  cases (Prod.mk.inj (Result.ok_injective hfin)).2
  exact (release_batch_transaction hrel).trans htx0

private theorem settle_batch_transaction {s s' : parse.Input}
    {dispatched : alloc.vec.Vec parse.Dispatched} {b : parse.Batch}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.settle_batch s dispatched b).eval
      (Twin.Body.Kernel.parse.Input.settle_batch s dispatched b).entry q = .ok ((r, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.settle_batch.eq_body] at h
  obtain ⟨jobsSlice, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨resLoop, _, hloop, h⟩ := body_bind_ok h
  have htx1 : resLoop.1.transaction = s.transaction := settle_batch_loop_transaction hloop
  rcases resLoop with ⟨stL, seenL, covL, okL, earliestL, panicL⟩
  dsimp only at htx1 h
  cases panicL with
  | some p =>
    dsimp only at h
    exact release_batch_tail_transaction htx1 h
  | none =>
    dsimp only at h
    cases earliestL with
    | some e =>
      dsimp only at h
      by_cases hreord : b.reordered = true
      · rw [dite_eq_left hreord] at h
        by_cases hpos : e.1 > 0#usize
        · rw [dite_eq_left hpos] at h
          obtain ⟨⟨_, stR⟩, _, hrec, h⟩ := body_bind_ok h
          have htxR : stR.transaction = s.transaction := (recheck_transaction hrec).trans htx1
          obtain ⟨_, _, h⟩ := body_bind_lift_ok h
          exact release_batch_tail_transaction htxR h
        · rw [dite_eq_right hpos] at h
          exact release_batch_tail_transaction htx1 h
      · rw [dite_eq_right hreord] at h
        exact release_batch_tail_transaction htx1 h
    | none =>
      dsimp only at h
      by_cases hcovOk : okL = true
      · rw [dite_eq_left hcovOk] at h
        by_cases hcovLen : covL = jobsSlice.len
        · rw [dite_eq_left hcovLen] at h
          obtain ⟨_, _, h⟩ := body_bind_lift_ok h
          obtain ⟨aAll, _, h⟩ := body_bind_lift_ok h
          by_cases ha1 : aAll.1 = true
          · rw [dite_eq_left ha1] at h
            exact release_batch_tail_transaction htx1 h
          · rw [dite_eq_right ha1] at h
            obtain ⟨_, _, h⟩ := body_bind_lift_ok h
            exact release_batch_tail_transaction htx1 h
        · rw [dite_eq_right hcovLen] at h
          obtain ⟨_, _, h⟩ := body_bind_lift_ok h
          exact release_batch_tail_transaction htx1 h
      · rw [dite_eq_right hcovOk] at h
        obtain ⟨_, _, h⟩ := body_bind_lift_ok h
        exact release_batch_tail_transaction htx1 h

private theorem guarded_check_queued_transaction {s s' : parse.Input}
    {f : parse.Input.check_queued_with_order.closure}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L042_0 s f).eval
      (Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L042_0 s f).entry q =
      .ok ((r, s'), rest)) :
    s'.transaction = s.transaction := by
  rw [Twin.Body.Kernel.parse.Input.guarded.i1379490956.LeapRefinement.Host.Twin.Bodies.L042_0.eq_body] at h
  obtain ⟨⟨rG, sG⟩, _, hcall, hfin⟩ := body_bind_ok h
  rw [Twin.Body.Kernel.parse.Input.check_queued_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleMut2InputResultTupleErrorDiagnostic.call_once.eq_body] at hcall
  obtain ⟨⟨rD, sD⟩, _, hdisp, hcall⟩ := body_bind_ok hcall
  have htxD : sD.transaction = s.transaction := by simpa using dispatch_batch_transaction hdisp
  have htxG : sG.transaction = s.transaction := by
    cases rD with
    | Err err =>
      obtain ⟨hf, -⟩ := body_lift_ok hcall
      cases (Prod.mk.inj (Result.ok_injective hf)).2
      exact htxD
    | Ok db =>
      exact (settle_batch_transaction hcall).trans htxD
  obtain ⟨hf, -⟩ := body_lift_ok hfin
  cases (Prod.mk.inj (Result.ok_injective hf)).2
  exact htxG

private theorem flush_bodyRun_transaction {s s' : parse.Input}
    {used rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    s'.transaction = s.transaction := by
  change (Twin.Body.Kernel.parse.Input.flush s).eval
    (Twin.Body.Kernel.parse.Input.flush s).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.Input.flush.eq_body, Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at hrun
  obtain ⟨rdy, _, hrun⟩ := body_bind_lift_ok hrun
  cases rdy with
  | Err err =>
    obtain ⟨hfin, -⟩ := body_lift_ok hrun
    cases (Prod.mk.inj (Result.ok_injective hfin)).2
    rfl
  | Ok _ =>
    obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
    obtain ⟨⟨rChk, sMid⟩, _, hchk, hrun⟩ := body_bind_ok hrun
    have htxMid : sMid.transaction = s.transaction := by
      rw [Twin.Body.Kernel.parse.Input.check_queued_with_order.eq_body] at hchk
      obtain ⟨empty, _, hchk⟩ := body_bind_lift_ok hchk
      by_cases hemp : empty = true
      · rw [dite_eq_left hemp] at hchk
        obtain ⟨hfin, -⟩ := body_lift_ok hchk
        cases (Prod.mk.inj (Result.ok_injective hfin)).2
        rfl
      · rw [dite_eq_right hemp] at hchk
        exact guarded_check_queued_transaction hchk
    obtain ⟨post, _, _, hrun⟩ := body_bind_ok hrun
    obtain ⟨hfin, -⟩ := body_lift_ok hrun
    unfold parse.transaction.Input.transaction_result at hfin
    obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
    split at hfin
    · cases (Prod.mk.inj (Result.ok_injective hfin)).2
      exact htxMid
    · cases (Prod.mk.inj (Result.ok_injective hfin)).2
      exact htxMid

private theorem rollback_bodyRun_owned_not_failed {s s' : parse.Input}
    {cp : parse.transaction.Checkpoint}
    {used rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hown : s.transaction = some cp.owner)
    (hrun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s cp) used rest (r, s')) :
    r = .Ok () ∧ s'.transaction_failed = false := by
  change (Twin.Body.Kernel.parse.transaction.Input.rollback s cp).eval
    (Twin.Body.Kernel.parse.transaction.Input.rollback s cp).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.transaction.Input.rollback.eq_body] at hrun
  obtain ⟨rOwn, hOwn, hrun⟩ := body_bind_lift_ok hrun
  have hrOwn : rOwn = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at hOwn
    rw [hown] at hOwn
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, bind_ok] at hOwn
    exact (Result.ok_injective hOwn).symm
  subst hrOwn
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
  obtain ⟨hfin, -⟩ := body_lift_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
  exact ⟨rfl, rfl⟩

private theorem replace_view_declaration_body_names {e e' : env.Environment}
    {d : alloc.sync.Arc env.Decl} {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.env.Environment.replace_view_declaration e d).eval
      (Twin.Body.Kernel.env.Environment.replace_view_declaration e d).entry q = .ok (e', rest)) :
    e'.names = e.names ∧ e'.name_keys = e.name_keys := by
  rw [Twin.Body.Kernel.env.Environment.replace_view_declaration.eq_body] at h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨hfin, -⟩ := body_lift_ok h
  cases Result.ok_injective hfin
  exact ⟨rfl, rfl⟩

private theorem restore_partial_loop_body_names
    {iter : alloc.vec.drain.Drain (alloc.sync.Arc env.Decl) alloc.alloc.Global}
    {e e' : env.Environment} {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions_loop iter e).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions_loop iter e).entry q =
      .ok (e', rest)) :
    e'.names = e.names ∧ e'.name_keys = e.name_keys := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions_loop.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (args : alloc.vec.drain.Drain (alloc.sync.Arc env.Decl) alloc.alloc.Global ×
      env.Environment) _ (out : env.Environment) _ =>
      out.names = args.2.names ∧ out.name_keys = args.2.name_keys)
    _ ?_ () (iter, e) q e' rest h
  intro _ args calls ih start out tail run
  obtain ⟨it, ev⟩ := args
  dsimp only at run ⊢
  obtain ⟨⟨item, it'⟩, _, run⟩ := mbody_bind_lift_ok run
  cases item with
  | none =>
    obtain ⟨hfin, -⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective hfin
    exact ⟨rfl, rfl⟩
  | some d =>
    obtain ⟨ev1, _, hrep, run⟩ := mbody_bind_ofBody_ok run
    have h1 := replace_view_declaration_body_names hrep
    have h2 := ih () _ _ _ _ (MBody.evalWith_call_ok run)
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

private theorem refresh_context_body_storage {s s' : parse.Input} {force : Bool}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.views.Input.refresh_context s force).eval
      (Twin.Body.Kernel.parse.views.Input.refresh_context s force).entry q = .ok (s', rest)) :
    s'.t = s.t ∧ s'.env = s.env ∧ s'.jobs = s.jobs ∧ s'.clique = s.clique ∧ s'.views = s.views := by
  rw [Twin.Body.Kernel.parse.views.Input.refresh_context.eq_body] at h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨hfin, -⟩ := body_lift_ok h
  unwind hfin
  all_goals
    cases Result.ok_injective hfin
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem restore_partial_input_body_storage {s s' : parse.Input}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.parse.views.Input.restore_partial_definitions s).eval
      (Twin.Body.Kernel.parse.views.Input.restore_partial_definitions s).entry q = .ok (s', rest)) :
    s'.t = s.t ∧ s'.env.names = s.env.names ∧ s'.env.name_keys = s.env.name_keys ∧
      s'.jobs = s.jobs ∧ s'.clique = s.clique := by
  rw [Twin.Body.Kernel.parse.views.Input.restore_partial_definitions.eq_body] at h
  obtain ⟨b, _, h⟩ := body_bind_lift_ok h
  by_cases hb : b = true
  · rw [dite_eq_left hb] at h
    obtain ⟨⟨mv, ev⟩, _, hmv, h⟩ := body_bind_ok h
    rw [Twin.Body.Kernel.parse.views.ModuleViews.restore_partial_definitions.eq_body] at hmv
    obtain ⟨_, _, hmv⟩ := body_bind_lift_ok hmv
    obtain ⟨ev2, _, hloop, hmv⟩ := body_bind_ok hmv
    obtain ⟨hfin, -⟩ := body_lift_ok hmv
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
    have hnames := restore_partial_loop_body_names hloop
    rw [Twin.Body.Kernel.parse.transaction.Input.clear_checking_stores_for_mask.eq_body] at h
    have hrc := refresh_context_body_storage h
    exact ⟨hrc.1, by rw [hrc.2.1]; exact hnames.1, by rw [hrc.2.1]; exact hnames.2,
      hrc.2.2.1, hrc.2.2.2.1⟩
  · rw [dite_eq_right hb] at h
    obtain ⟨hfin, -⟩ := body_lift_ok h
    cases Result.ok_injective hfin
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem commit_transaction_body_names {e e' : env.Environment}
    {q rest : Cursor pureSignature}
    (h : (Twin.Body.Kernel.env.Environment.commit_transaction e).eval
      (Twin.Body.Kernel.env.Environment.commit_transaction e).entry q = .ok (e', rest)) :
    e'.names = e.names ∧ e'.name_keys = e.name_keys := by
  rw [Twin.Body.Kernel.env.Environment.commit_transaction.eq_body] at h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, h⟩ := body_bind_lift_ok h
  obtain ⟨_, _, _, h⟩ := body_bind_ok h
  obtain ⟨hfin, -⟩ := body_lift_ok h
  dsimp only at hfin
  obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
  obtain ⟨_, _, hfin⟩ := bind_eq_ok hfin
  cases Result.ok_injective hfin
  exact ⟨rfl, rfl⟩

private noncomputable def commitCheckpointAfterFlush
    (flushed : parse.Input) (cp : parse.transaction.Checkpoint) (closes hadOpaque : Bool) :
    Body pureSignature (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input) :=
  (if closes = true then Twin.Body.Kernel.parse.views.Input.restore_partial_definitions flushed
    else Body.lift (.ok flushed)).bind fun restored =>
  (Twin.Body.Kernel.env.Environment.commit_transaction restored.env).bind fun environment =>
  (Body.lift restored.names.commit).bind fun names =>
  (Body.lift restored.levels.commit).bind fun levels =>
  (Body.lift restored.exprs.commit).bind fun exprs =>
  (Body.lift (restored.views.commit cp.views)).bind fun views =>
  let committed := { restored with env := environment, names, levels, exprs, views }
  (if closes = true then
      (Body.lift committed.clear_dependencies).bind fun cleared =>
        Twin.Body.Kernel.parse.views.Input.refresh_context cleared hadOpaque
    else Body.lift (.ok committed)).bind fun prepared =>
  Body.lift (if core.option.Option.is_none cp.parent = true then do
    let undo ← alloc.vec.Vec.clear alloc.alloc.Global prepared.dependency_undo
    let views ← parse.views.ModuleViews.clear_unexposed_undo prepared.views
    .ok (.Ok (), { prepared with views, transaction := cp.parent, dependency_undo := undo, transaction_failed := false })
  else .ok (.Ok (), { prepared with transaction := cp.parent, transaction_failed := false }))

/-- The successful flush continuation commits the checkpoint and preserves its arena storage
and queued work. A mark outside a view leaves the returned input outside a view. -/
theorem commit_checkpoint_after_flush (flushed : parse.Input) (cp : parse.transaction.Checkpoint) (closes : Bool) {hadOpaque : Bool}
    {out : parse.Input} {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {used rest : Cursor pureSignature}
    (run : BodyRun (commitCheckpointAfterFlush flushed cp closes hadOpaque) used rest (status, out)) :
    status = .Ok () ∧ out.transaction = cp.parent ∧ out.transaction_failed = false ∧
      ArenasExtend flushed out ∧ out.jobs = flushed.jobs ∧ out.clique = flushed.clique ∧
      (cp.views.current = none → out.views.current = none) := by
  unfold commitCheckpointAfterFlush at run
  obtain ⟨restored, _, _, _, restore, run⟩ := BodyRun.bind run
  obtain ⟨terms, names, keys, jobs, clique⟩ : restored.t = flushed.t ∧
      restored.env.names = flushed.env.names ∧ restored.env.name_keys = flushed.env.name_keys ∧
      restored.jobs = flushed.jobs ∧ restored.clique = flushed.clique := by
    cases closes with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at restore
      cases Result.ok_injective (BodyRun.lift restore).1
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at restore
      exact restore_partial_input_body_storage restore
  obtain ⟨environment, _, _, _, commitEnv, run⟩ := BodyRun.bind run
  obtain ⟨names', keys'⟩ := commit_transaction_body_names commitEnv
  iterate 3 obtain ⟨_, _, run⟩ := BodyRun.lift_bind run
  obtain ⟨views, viewsAt, run⟩ := BodyRun.lift_bind run
  obtain ⟨prepared, _, _, _, prepare, run⟩ := BodyRun.bind run
  obtain ⟨terms', environment', jobs', clique', views'⟩ : prepared.t = restored.t ∧
      prepared.env = environment ∧ prepared.jobs = restored.jobs ∧
      prepared.clique = restored.clique ∧ prepared.views = views := by
    cases closes with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at prepare
      cases Result.ok_injective (BodyRun.lift prepare).1
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at prepare
      obtain ⟨cleared, clear, refresh⟩ := BodyRun.lift_bind prepare
      obtain ⟨_, rfl, _⟩ := EnterViewProof.clear_dependencies_fields clear
      exact refresh_context_body_storage refresh
  have finish := (BodyRun.lift run).1
  have growth : ArenasExtend flushed prepared :=
    (EnterViewProof.arenasExtend_of_eq (terms'.trans terms)
      ((congrArg (·.names) environment').trans (names'.trans names))
      ((congrArg (·.name_keys) environment').trans (keys'.trans keys))).1
  have inactive (mark : cp.views.current = none) : prepared.views.current = none :=
    (congrArg (·.current) views').trans (views_commit_mark_inactive viewsAt mark)
  split at finish
  · simp only [parse.views.ModuleViews.clear_unexposed_undo, alloc.vec.Vec.clear, bind_ok] at finish
    cases Result.ok_injective finish
    exact ⟨rfl, rfl, rfl, growth, jobs'.trans jobs, clique'.trans clique, inactive⟩
  · cases Result.ok_injective finish
    exact ⟨rfl, rfl, rfl, growth, jobs'.trans jobs, clique'.trans clique, inactive⟩


/-- Commit-side helper: `commit_artifact_checkpoint` on the active owned checkpoint `cp` over
`BodyRun` and `SimpleReplies` flushes and commits `cp`, or on error rolls back `cp` cleanly
without leaving the input poisoned. -/
theorem commit_artifact_checkpoint_sim
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hown : ∃ m, g.marks.head? = some m ∧ m.cp = cp)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint s cp)
      used rest (r, s')) :
    (r = .Ok () → ArenasExtend s s' ∧ k.toK.FlushOK) ∧
    (∀ err, r = .Err err → s'.transaction_failed = false) := by
  obtain ⟨m, hmHead, hmCp⟩ := hown
  have htx : s.transaction = some cp.owner := by
    cases hkf : k.failed with
    | true =>
      simp only [hkf, ↓reduceIte] at hrep
      rw [hrep.marks.transaction, hmHead, Option.map_some, hmCp]
    | false =>
      simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hrep
      rw [hrep.marks.transaction, hmHead, Option.map_some, hmCp]
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at hrun
  obtain ⟨⟨r0, s1⟩, u1, u2, rfl, hcc, hcont⟩ := BodyRun.bind hrun
  obtain ⟨rs1, hq1, _⟩ := SimpleReplies.split hq
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at hcc
  obtain ⟨rOwn, hOwn, hcc⟩ := BodyRun.lift_bind hcc
  have hrOwn : rOwn = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at hOwn
    rw [htx] at hOwn
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, bind_ok] at hOwn
    exact (Result.ok_injective hOwn).symm
  subst hrOwn
  obtain ⟨closes, _, hcc⟩ := BodyRun.lift_bind hcc
  obtain ⟨⟨_, _⟩, vis, hcc⟩ := BodyRun.lift_bind hcc
  cases commitVisibility vis
  obtain ⟨sel, v1, v2, rfl, hsel, hcc⟩ := BodyRun.bind hcc
  obtain ⟨rsSel, _, hqSelRest⟩ := SimpleReplies.split hq1
  cases sel with
  | inr pair =>
    obtain ⟨hfin, -⟩ := BodyRun.lift hcc
    have hpairEq : pair = (r0, s1) := Result.ok_injective hfin
    have hpairErr : ∃ e, pair = (.Err e, s) := by
      cases closes with
      | true =>
        simp only [↓reduceDIte] at hsel
        obtain ⟨b1, w1, w2, rfl, _, hb1⟩ := BodyRun.bind hsel
        obtain ⟨hres, -⟩ := BodyRun.lift hb1
        split at hres
        · obtain ⟨e, _, hres⟩ := bind_eq_ok hres
          cases Result.ok_injective hres
          exact ⟨e, rfl⟩
        · cases Result.ok_injective hres
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at hsel
        obtain ⟨hres, -⟩ := BodyRun.lift hsel
        cases Result.ok_injective hres
    obtain ⟨e, he⟩ := hpairErr
    rw [he] at hpairEq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpairEq.symm
    obtain ⟨⟨rRb, s2⟩, _, _, _, hrb, htail⟩ := BodyRun.bind hcont
    obtain ⟨hrRb, hnf2⟩ := rollback_bodyRun_owned_not_failed htx hrb
    subst hrRb
    obtain ⟨hfin2, -⟩ := BodyRun.lift htail
    have hfin2' := Prod.mk.inj (Result.ok_injective hfin2)
    rw [← hfin2'.1, ← hfin2'.2]
    exact ⟨(fun h => by cases h), fun _ _ => hnf2⟩
  | inl _ =>
    obtain ⟨⟨r1, sFl⟩, f1, f2, rfl, hfl, hcc⟩ := BodyRun.bind hcc
    obtain ⟨rsFl, hqFl, _⟩ := SimpleReplies.split hqSelRest
    cases r1 with
    | Err errFl =>
      obtain ⟨hfin, -⟩ := BodyRun.lift hcc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
      have htxFl : sFl.transaction = some cp.owner := (flush_bodyRun_transaction hfl).trans htx
      obtain ⟨⟨rRb, s2⟩, _, _, _, hrb, htail⟩ := BodyRun.bind hcont
      obtain ⟨hrRb, hnf2⟩ := rollback_bodyRun_owned_not_failed htxFl hrb
      subst hrRb
      obtain ⟨hfin2, -⟩ := BodyRun.lift htail
      have hfin2' := Prod.mk.inj (Result.ok_injective hfin2)
      rw [← hfin2'.1, ← hfin2'.2]
      exact ⟨(fun h => by cases h), fun _ _ => hnf2⟩
    | Ok u =>
      cases u
      cases hkf : k.failed with
      | true =>
        simp only [hkf, ↓reduceIte] at hrep
        have hfl' := hfl
        change (Twin.Body.Kernel.parse.Input.flush s).eval
          (Twin.Body.Kernel.parse.Input.flush s).entry (f1 ++ _) = .ok ((.Ok (), sFl), _) at hfl'
        rw [Twin.Body.Kernel.parse.Input.flush.eq_body, Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at hfl'
        obtain ⟨rdy, hrdy, hfl'⟩ := body_bind_lift_ok hfl'
        unfold parse.transaction.Input.transaction_ready at hrdy
        simp only [hrep.failed.1, ↓reduceIte] at hrdy
        obtain ⟨e, _, hrdy⟩ := bind_eq_ok hrdy
        cases Result.ok_injective hrdy
        obtain ⟨hfin, -⟩ := body_lift_ok hfl'
        cases (Prod.mk.inj (Result.ok_injective hfin)).1
      | false =>
        simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hrep
        obtain ⟨kFl, hstepFl, hExt1, _, _, _, _⟩ :=
          flush_repM_local (blake3 := fun _ => Vector.replicate 32 0) hrep hinv hqFl hfl
        have hFlushOK : k.toK.FlushOK := by
          cases hstepFl with
          | flush _ hok => exact hok
        obtain ⟨rfl, _, _, growth, _, _, _⟩ := commit_checkpoint_after_flush sFl cp closes hcc
        obtain ⟨hfin2, -⟩ := BodyRun.lift hcont
        have hfin2' := Prod.mk.inj (Result.ok_injective hfin2)
        rw [← hfin2'.1, ← hfin2'.2]
        exact ⟨fun _ => ⟨hExt1.trans growth, hFlushOK⟩, fun _ h => by cases h⟩


end ModuleCheckpointSection

end Layered.Stateful

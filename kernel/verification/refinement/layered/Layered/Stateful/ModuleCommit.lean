import Layered.Stateful.Module
import Layered.Stateful.ModuleFlush
import Layered.Stateful.ModuleEncode
import Layered.Stateful.ModuleBegin
import LeapRefinement.Transfer.Twin.ArtifactEncode
import SessionTheory.ListLemmas

/-!
# Module inner commit and publication encoding (`commit_module_inner_for_encode_sim`, `commit_encodes`)

Simulation proofs for closing the inner module checkpoint (`commit_artifact_checkpoint`) and
encoding + publishing a module artifact (`commit_module_artifact`).
-/

namespace Layered.Stateful

open ModuleRollbackProof (rollbackModel)

section

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical
open Leap.Statement Leap.Host Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
open Leap.Host.Accessors (GetKind)
open EnterViewProof (EnvNonDeclEq arenasExtend_of_eq mapLen_insert_u32_fresh findRow_of_mem_nodup)

private theorem cursor_after {α : Type} {own : Option InputId} {b : Body pureSignature α}
    {q mid : Cursor pureSignature} {r : α}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : b.eval b.entry q = .ok (r, mid)) :
    AllReplies (LegalReply pureClosures own) mid := by
  obtain ⟨u, hu⟩ := body_prefix _ _ h
  exact allReplies_suffix (hu ▸ hq)

/-! ### 7. Local flush/commit helpers and Theorem 2 (`commit_module_inner_for_encode_sim`) -/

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
      exact (dispatch_loop_1_root_view_local hd1).trans rfl
    · obtain ⟨_, _, hdisp⟩ := BodyRun.lift_bind hdisp
      obtain ⟨_, _, _, rfl, _, hdisp⟩ := BodyRun.bind hdisp
      obtain ⟨_, _, hdisp⟩ := BodyRun.lift_bind hdisp
      obtain ⟨⟨d1, s2⟩, hd1, hret⟩ := BodyRun.bind_lift hdisp
      obtain ⟨h2, _⟩ := Prod.mk.inj (Result.ok_injective hret)
      rw [← h2]
      erw [Leap.Host.Twin.Body.Kernel.parse.Input.dispatch.i3750508433.LeapRefinement.Host.Twin.Bodies.L009_1.eq_body] at hd1
      exact (dispatch_loop_3_root_view_local hd1).trans rfl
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

private theorem flushPhysical_congr_blocks {s : parse.Input} {blks : alloc.vec.Vec (alloc.vec.Vec U32)}
    {rows : U32 → Option env.Decl} (h : FlushPhysical s rows) :
    FlushPhysical { s with views := { s.views with installed_blocks := blks } } rows :=
  ⟨h.terms, h.termNames, h.envRows, h.keys, h.envNames, h.envHandles, h.quotValid,
    h.unleased, h.compactNone, h.levelMapBase, h.hintIndex, h.depsTail,
    h.nameMapFlat, h.declsFlat, h.closuresFlat⟩

private theorem flushInput_congr_blocks {s : parse.Input} {blks : alloc.vec.Vec (alloc.vec.Vec U32)}
    {k : Model.K} {g : RepGhost}
    (h : FlushInput s k g) :
    FlushInput { s with views := { s.views with installed_blocks := blks } } k g := by
  let s1 : parse.Input := { s with views := { s.views with installed_blocks := blks } }
  have hsp : ∀ text, parse.views.Input.spelling s1 text = parse.views.Input.spelling s text := fun text => by
    unfold parse.views.Input.spelling parse.views.ModuleViews.visible parse.views.ModuleViews.includes
    rfl
  have hgd : ∀ n, parse.views.Input.get_dependency s1 n = parse.views.Input.get_dependency s n := fun n => by
    unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
      parse.views.ModuleViews.visible parse.views.ModuleViews.includes
    rfl
  have hfp : FingerprintsAgree s s1 :=
    ⟨fun _ _ x => x, fun _ _ x => x, fun _ _ x => x, fun n d hd => by
      unfold parse.views.Input.declaration_identity at hd ⊢; exact hd⟩
  have hpe : ∀ reader ctx, PoolEligible s1 reader ctx → PoolEligible s reader ctx := by
    intro reader ctx hp
    cases hp with
    | captured => exact .captured
    | queued hj => exact .queued hj
  have hDeclEq : Layered.Check.Declared s1 = Layered.Check.Declared s := by
    funext n; exact propext (by unfold Layered.Check.Declared; rw [hgd])
  have hExt : ArenasExtend s s1 := (arenasExtend_of_eq rfl rfl rfl).1
  refine {
    notFailed := h.notFailed
    phys := flushPhysical_congr_blocks h.phys
    partialShape := h.partialShape
    live := h.live
    journaled := h.journaled
    caches := {
      cached := ⟨h.caches.cached.1, h.caches.cached.2.1, h.caches.cached.2.2.1,
        fun text ht o hs => h.caches.cached.2.2.2 text ht o (by rw [hsp] at hs; exact hs)⟩
      packageHolder := h.caches.packageHolder
      baseHolder := h.caches.baseHolder
      pool := fun st hst => by
        rcases h.caches.pool st hst with h0 | ⟨tag, h1, h2, h3, h4, h5, h6⟩
        · exact .inl h0
        · exact .inr ⟨tag, h1, h2, h3, h4, h5, fun reader ctx hp ht => h6 reader ctx (hpe reader ctx hp) ht⟩
      poolPhys := h.caches.poolPhys
      entry := ⟨⟨h.caches.entry.1.1, h.caches.entry.1.2.1, by
          have := h.caches.entry.1.2.2
          unfold Layered.Check.DepClosed at this ⊢
          rw [hDeclEq]
          exact this⟩, h.caches.entry.2⟩
      literals := ⟨h.caches.literals.cached, h.caches.literals.memo⟩
      stringPackageSafe := ⟨fun hs nm hnm => by
          obtain ⟨text, hn, d, hst, hcell, hsp', hrow, hns, hnp, hdn⟩ := h.caches.stringPackageSafe.1 hs nm hnm
          exact ⟨text, hn, d, hst, hcell, by rw [hsp]; exact hsp', hrow, hns, hnp, hdn⟩,
        h.caches.stringPackageSafe.2⟩
      natLitVisible := h.caches.natLitVisible.of_transport (ArenaExtends.refl _) (fun _ h => h)
        (fun _ _ _ hc => hc) (fun _ d hd => ⟨d, hd⟩) (fun _ _ _ hv => hv)
      declsClosed := h.caches.declsClosed
      fingerprints := h.caches.fingerprints.mono hfp
      constant := h.caches.constant }
    jobs := ⟨fun job hj =>
        have h0 := h.jobs.jobs job hj
        ⟨h0.row, h0.safe, h0.params, h0.dead, h0.known, h0.env, h0.closed⟩,
      h.jobs.gens, h.jobs.gensCached,
      ⟨h.jobs.model.lenEq, fun j hj => by
        obtain ⟨e, he, hchk, ⟨r, her, hgr, hdnR⟩, hbody, hment, hres, hspE⟩ := h.jobs.model.entries j hj
        refine ⟨e, he, hchk, ⟨r, her, hgr, hdnR.mono hExt⟩, ?_, hment, hres, hspE⟩
        unfold JobBodyMatches at hbody ⊢
        cases hdecl : e.decl with
        | «axiom» _ u => rw [hdecl] at hbody; dsimp only at hbody ⊢; cases u <;> exact hbody
        | definition _ _ _ sf =>
          rw [hdecl] at hbody; dsimp only at hbody ⊢
          cases sf with
          | safe => obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, h2.mono hExt, h3⟩
          | _ => exact hbody
        | «theorem» _ _ =>
          rw [hdecl] at hbody; dsimp only at hbody ⊢
          obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, h2.mono hExt, h3⟩
        | «opaque» _ _ uf =>
          rw [hdecl] at hbody; dsimp only at hbody ⊢
          cases uf with
          | false => obtain ⟨vh, h1, h2, h3⟩ := hbody; exact ⟨vh, h1, h2.mono hExt, h3⟩
          | true => exact hbody
        | _ => rw [hdecl] at hbody; exact hbody⟩⟩ }

private theorem flush_repM_without_blocks
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s sFl0 : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.Input.flush
      { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } })
      used rest (r, sFl0)) :
    ArenasExtend s sFl0 ∧
    sFl0.root_view = s.root_view ∧
    sFl0.views = { s.views with installed_blocks := alloc.vec.Vec.new _ } ∧
    (r = .Ok () →
      k.toK.FlushOK ∧ ArenasExtend sFl0 s ∧ sFl0.jobs.val = [] ∧
      RepM { sFl0 with views := s.views } k.flushed g ctr) ∧
    (∀ err, r = .Err err →
      RepMFailed { sFl0 with views := s.views } { k with failed := true } g ctr) := by
  let s0 : parse.Input := { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
  obtain ⟨entry, rows⟩ := module_supplier hrep hinv
  have entry0 : FlushInput s0 k.toK g := flushInput_congr_blocks entry
  have hExt0 : ArenasExtend s s0 := (arenasExtend_of_eq rfl rfl rfl).1
  have rows0 : SafeRowsFor s0 k.toK g :=
    ⟨fun r hr => let ⟨h, d, hd, hdn⟩ := rows.complete r hr; ⟨h, d, hd, hdn.mono hExt0⟩,
     fun h d hd hu hp => let ⟨r, hr, hdn⟩ := rows.sound h d hd hu hp; ⟨r, hr, hdn.mono hExt0⟩⟩
  have legal := (poolHandleFrame (flush_balanced s0) hrun hq).2
  have hrootView : sFl0.root_view = s.root_view := (flush_body_root_view_local hrun).trans rfl
  have hflWO : BodyRun (Twin.Body.Kernel.parse.Input.flush_with_order s0 false) used rest (r, sFl0) := by
    change (Twin.Body.Kernel.parse.Input.flush s0).eval
      (Twin.Body.Kernel.parse.Input.flush s0).entry (used ++ rest) = .ok ((r, sFl0), rest) at hrun
    rw [Twin.Body.Kernel.parse.Input.flush.eq_body] at hrun
    exact hrun
  have post := flush_with_order_simP entry0 rows0 hinv.base legal hflWO
  let sFl : parse.Input := { sFl0 with views := s.views }
  have hsFlEq : sFl = { sFl0 with views := { sFl0.views with installed_blocks := s.views.installed_blocks } } := by
    dsimp only [sFl]
    congr 1
    rw [post.frame.views]
  have hframe : FlushFrame s sFl g := {
    growth := post.frame.growth
    physical := by rw [hsFlEq]; exact flushPhysical_congr_blocks post.frame.physical
    termsBacking := post.frame.termsBacking
    envBacking := post.frame.envBacking
    mapKeep := post.frame.mapKeep
    env := post.frame.env
    decls := post.frame.decls
    nameMap := post.frame.nameMap
    nameIntern := post.frame.nameIntern
    views := rfl
    journals := post.frame.journals
    transaction := post.frame.transaction
    readers := post.frame.readers
    dependencyUndo := post.frame.dependencyUndo
    dependencies := post.frame.dependencies
    root := post.frame.root
    threads := post.frame.threads
    baseVerdicts := post.frame.baseVerdicts
    recordingDeps := post.frame.recordingDeps
    written := post.frame.written
    baseHolder := post.frame.baseHolder
    hintChains := post.frame.hintChains
    image := post.frame.image
    extendsImage := fun img hsb hext =>
      EnterViewProof.extendingBaseOK_transport
        (post.frame.extendsImage img hsb (EnterViewProof.extendingBaseOK_transport hext rfl (EnvNonDeclEq.refl _)))
        rfl (EnvNonDeclEq.refl _)
    strings := post.frame.strings }
  refine ⟨post.frame.growth, hrootView, post.frame.views, ?_, ?_⟩
  · intro hr
    obtain ⟨checks, back, empty, ready⟩ := post.success hr
    have readyFl : FlushInput sFl k.toK.flushed g := by
      rw [hsFlEq]
      exact flushInput_congr_blocks ready
    exact ⟨checks, back, empty, hframe.moduleReady hrep hrootView readyFl⟩
  · intro err hr
    exact hframe.modulePoisoned hrep hrootView (post.refusal err hr)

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
      storage.packed.OwnerMap.declaration_row om n ∧
    storage.packed.OwnerMap.lookup_entry { om with undo := u' } n =
      storage.packed.OwnerMap.lookup_entry om n := ⟨rfl, rfl, rfl⟩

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

private theorem repMarksModelM_tail_clearDeps {k : Model.KM} {g : RepGhost}
    {m : Model.Mark} {ms : List Model.Mark} {sm : SavedMark} {srest : List SavedMark}
    {rows' : U32 → Option env.Decl}
    (h : RepMarksModelM k g) (hk : k.marks = m :: ms) (hg : g.marks = sm :: srest) :
    RepMarksModelM { k with marks := ms } ⟨rows', srest.map EnterViewProof.clearMarkDeps⟩ where
  lenEq := by have := h.lenEq; rw [hk, hg] at this; simp only [List.length_map]; exact Nat.succ.inj this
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
    have hi0 : i < srest.length := by simpa using hi
    have hi' : i + 1 < g.marks.length := by rw [hg]; exact Nat.succ_lt_succ hi0
    have h0 := h.markIdentity (i + 1) hi'
    have hgGet : g.marks[i + 1]'hi' = srest[i]'hi0 := by simp [hg]
    have hkGet : k.marks[i + 1]'(h.lenEq ▸ hi') = ms[i]'(by
        have := h.lenEq; rw [hk, hg] at this; exact Nat.succ.inj this ▸ hi0) := by simp [hk]
    have h1 := DeclIdentityOK.of_arenasExtend (s₀ := (srest[i]'hi0).inpC)
      (s := (EnterViewProof.clearMarkDeps (srest[i]'hi0)).inpC)
      (arenasExtend_of_eq rfl rfl rfl).1 (by simpa only [hgGet, hkGet, Model.KM.toK] using h0)
    simpa only [List.getElem_map, EnterViewProof.clearMarkDeps, Model.KM.toK] using h1
  markChecked := fun i hi => by
    have hi0 : i < srest.length := by simpa using hi
    have hi' : i + 1 < g.marks.length := by rw [hg]; exact Nat.succ_lt_succ hi0
    have h0 := h.markChecked (i + 1) hi'
    have hkGet : k.marks[i + 1]'(h.lenEq ▸ hi') = ms[i]'(by
        have := h.lenEq; rw [hk, hg] at this; exact Nat.succ.inj this ▸ hi0) := by simp [hk]
    simpa only [hkGet] using h0

private theorem list_map_eq_self {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x (List.mem_cons_self ..),
      list_map_eq_self (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem maskRow_nil_map (l : List Model.Row) : l.map (Model.maskRow []) = l :=
  list_map_eq_self fun _ _ => rfl

private theorem repPacked_congr_other {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (p : RepPacked s rows)
    (ht : s'.t = s.t) (henv : s'.env = s.env)
    (hown : s'.views.owners = s.views.owners)
    (hdep : s'.dependencies = s.dependencies) :
    RepPacked s' rows := by
  refine {
    envRows := by rw [henv]; exact p.envRows
    keys := by rw [henv]; exact p.keys
    bounded := ⟨by rw [ht]; exact p.bounded.packed, by rw [ht]; exact p.bounded.extra,
      by rw [ht]; exact p.bounded.levelArgs, by rw [ht]; exact p.bounded.wideMasks,
      by rw [ht]; exact p.bounded.nats, by rw [ht]; exact p.bounded.strs,
      by rw [ht]; exact p.bounded.freeBounds, by rw [ht]; exact p.bounded.levels,
      by rw [henv]; exact p.bounded.names, by rw [henv]; exact p.bounded.nameKeys⟩
    terms := by rw [ht]; exact p.terms
    termNames := by rw [ht, henv]; exact p.termNames
    envNames := by rw [henv]; exact p.envNames
    envHandles := by rw [ht]; exact p.envHandles
    quotValid := p.quotValid
    unleased := by unfold Unleased; rw [ht, henv]; exact p.unleased
    compactNone := by rw [henv]; exact p.compactNone
    packedNodesBase := by rw [ht]; exact p.packedNodesBase
    extraBase := by rw [ht]; exact p.extraBase
    levelArgsBase := by rw [ht]; exact p.levelArgsBase
    wideMasksBase := by rw [ht]; exact p.wideMasksBase
    natsBase := by rw [ht]; exact p.natsBase
    strsBase := by rw [ht]; exact p.strsBase
    freeBoundsBase := by rw [ht]; exact p.freeBoundsBase
    levelsBase := by rw [ht]; exact p.levelsBase
    namesBase := by rw [henv]; exact p.namesBase
    nameKeysBase := by rw [henv]; exact p.nameKeysBase
    levelMapFlat := by rw [ht]; exact p.levelMapFlat
    nameMapFlat := by rw [henv]; exact p.nameMapFlat
    nameInternFlat := by rw [henv]; exact p.nameInternFlat
    declsFlat := by rw [henv]; exact p.declsFlat
    baseCoherence := by
      obtain ⟨img, hsb, hext⟩ := p.baseCoherence
      refine ⟨img, ?_, fun img1 himg => ?_⟩
      · unfold SingleBaseImage at hsb ⊢; rw [ht, henv]; exact hsb
      · obtain ⟨w⟩ := hext img1 himg
        exact ⟨{ w with
          packedLe := by rw [ht]; exact w.packedLe
          extraLe := by rw [ht]; exact w.extraLe
          levelArgsLe := by rw [ht]; exact w.levelArgsLe
          wideMasksLe := by rw [ht]; exact w.wideMasksLe
          natsLe := by rw [ht]; exact w.natsLe
          strsLe := by rw [ht]; exact w.strsLe
          levelsLe := by rw [ht]; exact w.levelsLe
          namesLe := by rw [henv]; exact w.namesLe
          prefixKeys := by rw [henv]; exact w.prefixKeys
          prefixDisplay := by rw [henv]; exact w.prefixDisplay
          prefixLevels := by rw [ht]; exact w.prefixLevels
          prefixNodes := by rw [ht]; exact w.prefixNodes
          prefixPacked := by rw [ht]; exact w.prefixPacked
          prefixExtra := by rw [ht]; exact w.prefixExtra
          prefixLevelArgs := by rw [ht]; exact w.prefixLevelArgs
          prefixWideMasks := by rw [ht]; exact w.prefixWideMasks
          prefixNats := by rw [ht]; exact w.prefixNats
          prefixStrs := by rw [ht]; exact w.prefixStrs
          declsFlat := by rw [henv]; exact w.declsFlat }⟩
    ownerMapOK := by rw [hown]; exact p.ownerMapOK
    hintsOK := by rw [ht, henv]; exact p.hintsOK
    hintChains := by rw [ht]; exact p.hintChains
    hintBasesUnpacked := by rw [ht]; exact p.hintBasesUnpacked
    depsTail := by rw [hdep]; exact p.depsTail }

private theorem rollback_congr_installed_blocks {s : parse.Input}
    {cp : parse.transaction.Checkpoint} {blks : alloc.vec.Vec (alloc.vec.Vec U32)}
    (hown : s.transaction = some cp.owner) (hblks0 : cp.views.blocks = 0#usize) :
    parse.transaction.Input.rollback s cp =
      parse.transaction.Input.rollback { s with views := { s.views with installed_blocks := blks } } cp := by
  have htrunc : alloc.vec.Vec.truncate alloc.alloc.Global s.views.installed_blocks cp.views.blocks =
      alloc.vec.Vec.truncate alloc.alloc.Global blks cp.views.blocks := by
    rw [hblks0]
    unfold alloc.vec.Vec.truncate
    congr 1
  have hmv : ∀ t e, parse.views.ModuleViews.rollback s.views t e cp.views =
      parse.views.ModuleViews.rollback { s.views with installed_blocks := blks } t e cp.views := by
    intro t e
    unfold parse.views.ModuleViews.rollback
    simp only [htrunc]
  have howns : ∀ x : parse.Input, x.transaction = some cp.owner →
      parse.transaction.Input.owns_checkpoint x cp = .ok (.Ok ()) := by
    intro x hx
    unfold parse.transaction.Input.owns_checkpoint
    rw [hx]
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU64.eq]
  unfold parse.transaction.Input.rollback parse.transaction.Input.clear_checking_stores
    declaration.identical.Input.forget_fingerprints
  rw [howns s hown, howns { s with views := { s.views with installed_blocks := blks } } hown, bind_ok, bind_ok]
  simp only [Std.bind_assoc, bind_ok]
  apply congrArg (Std.bind _); funext v
  apply congrArg (Std.bind _); funext v0
  apply congrArg (Std.bind _); funext hm
  apply congrArg (Std.bind _); funext t
  apply congrArg (Std.bind _); funext t1
  apply congrArg (Std.bind _); funext fp
  apply congrArg (Std.bind _); funext e
  apply congrArg (Std.bind _); funext im
  apply congrArg (Std.bind _); funext im1
  apply congrArg (Std.bind _); funext im2
  apply congrArg (Std.bind _); funext p
  apply congrArg (Std.bind _); funext nm
  apply congrArg (Std.bind _); funext nm1
  apply congrArg (Std.bind _); funext nm2
  apply congrArg (Std.bind _); funext v2
  apply congrArg (Std.bind _); funext v3
  apply congrArg (Std.bind _); funext nm3
  rw [hmv]

private theorem default_u32_map_empty {m : storage.Map U32 U32}
    (h : storage.Map.Insts.CoreDefaultDefault.default U32 U32 = .ok m) :
    m.flat = none ∧ ∀ x, lookupModU32 m x = .ok none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  refine ⟨rfl, fun x => ?_⟩
  unfold lookupModU32
  rw [map_get_overlay U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash lawfulEq_u32]
  simp [fmLook, KernelModel.FiniteMap.empty]

private theorem views_commit_close_fields {v mv : parse.views.ModuleViews}
    {mark : parse.views.ViewsMark}
    (hmNone : mark.current = none) (hvSome : v.current.isSome = true)
    (hcall : parse.views.ModuleViews.commit v mark = .ok mv) :
    ∃ m m1 m2 om m3 m4 loc' mint' gen',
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
      loc'.flat = none ∧ (∀ x, lookupModU32 loc' x = .ok none) ∧
      mint'.flat = none ∧ (∀ x, lookupModU32 mint' x = .ok none) ∧
      mv = { v with
        modules := m, ordinals_by_name := m1, owners := om, artifacts := m2,
        next_row := 0#u32, direct_imports := alloc.vec.Vec.new _,
        installed_blocks := alloc.vec.Vec.new _, copies := m3, copy_of := m4,
        current := none, current_opaque := none, «local» := loc', minted := mint', generation := gen' } := by
  unfold parse.views.ModuleViews.commit at hcall
  obtain ⟨m, hm, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m1, hm1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m2, hm2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨om, hom, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m3, hm3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨m4, hm4, hcall⟩ := bind_eq_ok hcall
  simp only [hmNone, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
    core.option.Option.is_some, hvSome] at hcall
  obtain ⟨vDir, hvDir, hcall⟩ := bind_eq_ok hcall
  obtain ⟨vBlk, hvBlk, hcall⟩ := bind_eq_ok hcall
  have hvDirEq : vDir = alloc.vec.Vec.new _ := by
    unfold alloc.vec.Vec.clear at hvDir; exact (Result.ok_injective hvDir).symm
  have hvBlkEq : vBlk = alloc.vec.Vec.new _ := by
    unfold alloc.vec.Vec.clear at hvBlk; exact (Result.ok_injective hvBlk).symm
  subst hvDirEq; subst hvBlkEq
  unfold parse.views.ModuleViews.clear_view at hcall
  obtain ⟨i, _, hcall⟩ := bind_eq_ok hcall
  by_cases h1 : (i != 0#usize) = true
  · rw [ite_eq_left h1] at hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨gen', _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨loc', hloc', hcall⟩ := bind_eq_ok hcall
    obtain ⟨mint', hmint', hcall⟩ := bind_eq_ok hcall
    have hmv := (Result.ok_injective hcall).symm
    obtain ⟨hlf, hle⟩ := default_u32_map_empty hloc'
    obtain ⟨hmf, hme⟩ := default_u32_map_empty hmint'
    exact ⟨m, m1, m2, om, m3, m4, loc', mint', gen', hm, hm1, hm2, hom, hm3, hm4, hlf, hle, hmf, hme, hmv⟩
  · rw [ite_eq_right h1] at hcall
    obtain ⟨i1, _, hcall⟩ := bind_eq_ok hcall
    by_cases h2 : (i1 != 0#usize) = true
    · rw [ite_eq_left h2] at hcall
      obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨gen', _, hcall⟩ := bind_eq_ok hcall
      obtain ⟨loc', hloc', hcall⟩ := bind_eq_ok hcall
      obtain ⟨mint', hmint', hcall⟩ := bind_eq_ok hcall
      have hmv := (Result.ok_injective hcall).symm
      obtain ⟨hlf, hle⟩ := default_u32_map_empty hloc'
      obtain ⟨hmf, hme⟩ := default_u32_map_empty hmint'
      exact ⟨m, m1, m2, om, m3, m4, loc', mint', gen', hm, hm1, hm2, hom, hm3, hm4, hlf, hle, hmf, hme, hmv⟩
    · rw [ite_eq_right h2] at hcall
      obtain ⟨loc', hloc', hcall⟩ := bind_eq_ok hcall
      obtain ⟨mint', hmint', hcall⟩ := bind_eq_ok hcall
      have hmv := (Result.ok_injective hcall).symm
      obtain ⟨hlf, hle⟩ := default_u32_map_empty hloc'
      obtain ⟨hmf, hme⟩ := default_u32_map_empty hmint'
      exact ⟨m, m1, m2, om, m3, m4, loc', mint', v.generation, hm, hm1, hm2, hom, hm3, hm4, hlf, hle, hmf, hme, hmv⟩

/-! ### Section 7C: Unmasking, close-commit invariants, and `InnerCommitPostExtra` -/

/-- Restore saved partial definitions over the live row table. -/
def unmaskedRows (pds : List env.Decl) (rows : U32 → Option env.Decl) (h : U32) : Option env.Decl :=
  match pds.find? (fun d => decide (d.«name» = h)) with
  | some d => some d
  | none => rows h

private theorem nodup_map_eq_of_key_eq {α β : Type} {f : α → β} {L : List α}
    (hnd : (L.map f).Nodup) {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hfeq : f x = f y) : x = y := by
  induction L with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (hfeq ▸ List.mem_map_of_mem hy') hnd.1
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd (hfeq.symm ▸ List.mem_map_of_mem hx') hnd.1
      · exact ih hnd.2 hx' hy'

private theorem unmaskedRows_of_not_mem {pds : List env.Decl} {rows : U32 → Option env.Decl} {h : U32}
    (hout : ∀ d ∈ pds, d.«name» ≠ h) : unmaskedRows pds rows h = rows h := by
  unfold unmaskedRows
  have hnone : pds.find? (fun d => decide (d.«name» = h)) = none := by
    rw [List.find?_eq_none]
    intro d hd hdec
    exact hout d hd (of_decide_eq_true hdec)
  rw [hnone]

private theorem unmaskedRows_of_mem {pds : List env.Decl} {rows : U32 → Option env.Decl}
    (hnd : (pds.map (·.«name»)).Nodup) {d : env.Decl} (hd : d ∈ pds) :
    unmaskedRows pds rows d.«name» = some d := by
  unfold unmaskedRows
  cases hf : pds.find? (fun x => decide (x.«name» = d.«name»)) with
  | none =>
    exact absurd (decide_eq_true rfl) (List.find?_eq_none.mp hf d hd)
  | some d1 =>
    have hmem1 : d1 ∈ pds := List.mem_of_find?_eq_some hf
    have hkeq : d1.«name» = d.«name» := by simpa using List.find?_some hf
    have heq := nodup_map_eq_of_key_eq hnd hmem1 hd hkeq
    rw [heq]

private theorem unmaskedRows_same_dom {pds : List env.Decl} {rows : U32 → Option env.Decl}
    (hnd : (pds.map (·.«name»)).Nodup)
    (hin : ∀ d ∈ pds, ∃ d', rows d.«name» = some d') :
    ∀ h, (unmaskedRows pds rows h).isSome ↔ (rows h).isSome := by
  intro h
  by_cases hmem : ∃ d ∈ pds, d.«name» = h
  · obtain ⟨d, hd, rfl⟩ := hmem
    rw [unmaskedRows_of_mem hnd hd]
    obtain ⟨d', hd'⟩ := hin d hd
    rw [hd']
    simp
  · push Not at hmem
    rw [unmaskedRows_of_not_mem hmem]

private theorem termClosed_lt_termLen {t : term.Terms} {e : U32}
    (hphys : TermsPhysOK t) (hcl : TermClosed t e) : e.val < termLen t.scope := by
  obtain ⟨raw, hraw, _⟩ := hcl
  have hcell : ∃ x, termCell t.scope e.val = some x := by cases hraw <;> exact ⟨_, ‹_›⟩
  obtain ⟨x, hx⟩ := hcell
  by_contra hge
  have hnone := hphys.store.terms.store.packed.past e.val (Nat.le_of_not_lt hge)
  unfold termCell at hx
  simp [hnone] at hx

private theorem declHandlesIn_of_maskedDeclOK {t : term.Terms} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {d : env.Decl}
    (hphys : TermsPhysOK t) (hmd : MaskedDeclOK t ev rows d) :
    DeclHandlesIn t d := by
  refine ⟨termClosed_lt_termLen hphys hmd.tyClosed, ?_⟩
  cases hk : d.kind with
  | Definition vh hints => exact termClosed_lt_termLen hphys (hmd.valueClosed vh hints hk).toTermClosed
  | Axiom => trivial
  | Opaque => trivial
  | Inductive _ _ _ _ _ _ _ _ _ => have := hmd.plain; rw [hk] at this; exact this.elim
  | Constructor _ _ _ => have := hmd.plain; rw [hk] at this; exact this.elim
  | Recursor _ _ _ _ _ _ _ => have := hmd.plain; rw [hk] at this; exact this.elim
  | Quot _ => have := hmd.plain; rw [hk] at this; exact this.elim

private theorem restore_partial_definitions_unmask_full
    {o : Option InputId} {used rest : Cursor pureSignature}
    {sFl sFl0 s2_0 : parse.Input} {kFl : Model.KM} {g : RepGhost}
    (packed : RepPacked sFl g.rows) (partialShape : PartialShape sFl.env)
    (live : EnvOK sFl.t sFl.env synthetic.Context.LIVE g.rows)
    (context : ContextWellFormed sFl) (declsClosed : DeclsClosed sFl.t sFl.env)
    (identity : DeclIdentityOK sFl kFl.toK.entries g.rows)
    (closures : FlatBaseOK GetKind.VecU64.kind.record sFl.views.closures)
    (maskedNodup : (sFl.views.partial_definitions.val.map (·.«name»)).Nodup)
    (maskedExact : List.Forall₂
      (fun (raw : env.Decl) (m : Model.MaskedDef) =>
        DenotesRow sFl raw m.original ∧
        ∃ d', g.rows raw.«name» = some d' ∧ DenotesName sFl raw.«name» m.actualName ∧
          d'.kind = .Axiom ∧ d'.unsafe_ = true ∧ raw.ty = d'.ty)
      sFl.views.partial_definitions.val kFl.masked)
    (maskedDeclOK : ∀ d ∈ sFl.views.partial_definitions.val, MaskedDeclOK sFl.t sFl.env g.rows d)
    (maskedFlags : ∀ m ∈ kFl.masked, m.original.partialFlag = true ∧ m.original.unsafeFlag = false)
    (hsFl0 : sFl0 = { sFl with views := { sFl.views with installed_blocks := alloc.vec.Vec.new _ } })
    (hMaskedId : ∀ d ∈ sFl.views.partial_definitions.val,
      DeclIdentityOK sFl kFl.toK.entries (fun h => if h = d.«name» then some d else none))
    (hMaskedTy : ∀ d ∈ sFl.views.partial_definitions.val, ∀ d', g.rows d.«name» = some d' → d.ty = d'.ty)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) used)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.views.Input.restore_partial_definitions sFl0)
      used rest s2_0) :
    let rows2 := unmaskedRows sFl.views.partial_definitions.val g.rows
    s2_0 = { sFl0 with
      env := s2_0.env
      views := { sFl0.views with partial_definitions := s2_0.views.partial_definitions }
      context := s2_0.context
      generations := s2_0.generations } ∧
    s2_0.views.partial_definitions.val = [] ∧
    EnvRows s2_0.env rows2 ∧
    EnvNonDeclEq s2_0.env sFl.env ∧
    NameKeysOK s2_0.env ∧
    (∀ snaps, EnvJournaled sFl.env snaps → EnvJournaled s2_0.env snaps) ∧
    Layered.Session.mapLen s2_0.env.decls = Layered.Session.mapLen sFl.env.decls ∧
    RowsKept sFl.env s2_0.env ∧
    PartialShape s2_0.env ∧
    EnvOK sFl.t s2_0.env synthetic.Context.LIVE rows2 ∧
    DeclsClosed sFl.t s2_0.env ∧
    EnvHandlesIn sFl.t rows2 ∧
    EnvNamesIn rows2 (arenaLen s2_0.env.names) ∧
    QuotKindValid rows2 ∧
    DeclIdentityOK s2_0 kFl.toK.entries rows2 ∧
    ContextWellFormed s2_0 ∧
    sFl.generations.val ≤ s2_0.generations.val ∧
    ((s2_0.env = sFl.env ∧ s2_0.context = sFl.context ∧ s2_0.generations = sFl.generations) ∨
      (sFl.generations.val < s2_0.context.generation.val ∧ s2_0.context.generation = s2_0.generations)) := by
  subst hsFl0
  dsimp only
  let pds := sFl.views.partial_definitions.val
  let rows2 := unmaskedRows pds g.rows
  have hndPds : (pds.map (·.«name»)).Nodup := maskedNodup
  have hpdsInfo : ∀ d ∈ pds,
      ∃ (m : Model.MaskedDef) (d' : env.Decl),
        m ∈ kFl.masked ∧ DenotesRow sFl d m.original ∧
        g.rows d.«name» = some d' ∧ DenotesName sFl d.«name» m.actualName ∧
        d'.kind = .Axiom ∧ d'.unsafe_ = true ∧
        m.original.partialFlag = true ∧ m.original.unsafeFlag = false ∧
        d.«partial» = true ∧ d.unsafe_ = false := by
    intro d hd
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    have hlen : pds.length = kFl.masked.length := maskedExact.length_eq
    have hltP : i < pds.length := (List.getElem?_eq_some_iff.mp hi).1
    have hltM : i < kFl.masked.length := hlen ▸ hltP
    let m := kFl.masked[i]'hltM
    have hmAt : kFl.masked[i]? = some m := List.getElem?_eq_getElem hltM
    have hpair := List.Forall₂.getElem? maskedExact hi hmAt
    obtain ⟨hdenD, d', hrowD', hdenNm, hkD', huD'⟩ := hpair
    have hmMem : m ∈ kFl.masked := List.getElem_mem hltM
    have hpartFlag := maskedFlags m hmMem
    exact ⟨m, d', hmMem, hdenD, hrowD', hdenNm, hkD', huD'.1, hpartFlag.1, hpartFlag.2,
      hdenD.partialEq.trans hpartFlag.1, hdenD.unsafeEq.trans hpartFlag.2⟩
  have hdomSame : ∀ h, (rows2 h).isSome ↔ (g.rows h).isSome :=
    unmaskedRows_same_dom hndPds (fun d hd => let ⟨_, d', _, _, hrow, _⟩ := hpdsInfo d hd; ⟨d', hrow⟩)
  rw [Twin.Body.Kernel.parse.views.Input.restore_partial_definitions.eq_body] at hrun
  obtain ⟨b, hb, hrun⟩ := BodyRun.lift_bind hrun
  have hbDef : b = !(pds.isEmpty) := by
    unfold parse.views.Input.has_partial_axioms at hb
    obtain ⟨b0, hb0, hb⟩ := bind_eq_ok hb
    have hb0Eq : b0 = pds.isEmpty := by
      unfold alloc.vec.Vec.is_empty at hb0
      exact (Result.ok_injective hb0).symm
    subst hb0Eq
    exact (Result.ok_injective hb).symm
  cases hbVal : b with
  | false =>
    simp only [hbVal, Bool.false_eq_true, ↓reduceDIte] at hrun
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    have hs2Eq : s2_0 = { sFl with views := { sFl.views with installed_blocks := alloc.vec.Vec.new _ } } :=
      (Result.ok_injective hfin).symm
    have hpdsNil : pds = [] := by
      rw [hbVal] at hbDef
      cases hp : pds with
      | nil => rfl
      | cons _ _ => simp [hp] at hbDef
    have hrows2Eq : rows2 = g.rows := by
      funext h; simp [rows2, unmaskedRows, hpdsNil]
    subst hs2Eq
    refine ⟨rfl, hpdsNil, by change EnvRows sFl.env rows2; rw [hrows2Eq]; exact packed.envRows,
      EnvNonDeclEq.refl _, packed.keys.keys, fun _ h => h, rfl,
      fun m d hd => ⟨d, hd, RowKept.refl d⟩,
      partialShape, by change EnvOK sFl.t sFl.env synthetic.Context.LIVE rows2; rw [hrows2Eq]; exact live,
      declsClosed,
      by change EnvHandlesIn sFl.t rows2; rw [hrows2Eq]; exact packed.envHandles,
      by change EnvNamesIn rows2 (arenaLen sFl.env.names); rw [hrows2Eq]; exact packed.envNames,
      by change QuotKindValid rows2; rw [hrows2Eq]; exact packed.quotValid,
      by change DeclIdentityOK { sFl with views := { sFl.views with installed_blocks := alloc.vec.Vec.new _ } } kFl.toK.entries rows2
         rw [hrows2Eq]
         exact DeclIdentityOK.of_arenasExtend (s₀ := sFl) (arenasExtend_of_eq rfl rfl rfl).1 identity,
      context, le_refl _, .inl ⟨rfl, rfl, rfl⟩⟩
  | true =>
    simp only [hbVal, ↓reduceDIte] at hrun
    obtain ⟨⟨mv1, e1⟩, u1, u2, rfl, hrestRun, hccRun⟩ := BodyRun.bind hrun
    have hq1 : AllReplies (LegalReply pureSessionProgram.closures o) u1 :=
      fun r hr => hq r (List.mem_append_left _ hr)
    have hq2 : AllReplies (LegalReply pureSessionProgram.closures o) u2 :=
      fun r hr => hq r (List.mem_append_right _ hr)
    have hfmD : ∀ fm, (alloc.sync.Arc.deref sFl.env.decls).flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
      fun fm hfm => (packed.declsFlat.flatOK fm hfm).1
    have hrestSrc : parse.views.ModuleViews.restore_partial_definitions
        { sFl.views with installed_blocks := alloc.vec.Vec.new _ } sFl.env = .ok (mv1, e1) :=
      restore_partial_definitions_packed_src hfmD hq1 (BodyRun.truncate hrestRun)
    have hsim := Layered.Stateful.restore_partial_definitions_sim
      (mv := { sFl.views with installed_blocks := alloc.vec.Vec.new _ })
      (rows₀ := rows2) packed.envRows packed.keys.keys
      (fun h hout => (unmaskedRows_of_not_mem hout).symm)
      (fun d hd => unmaskedRows_of_mem hndPds hd) hrestSrc
    obtain ⟨he1Names, he1Keys, hkeys1, hrows1, hmv1PdsEmpty⟩ := hsim
    -- Extract `EnvNonDeclEq`, `EnvJournaled`, `mapLen`, and `mv1` record shape from `hrestSrc`
    have hrestExtra : EnvNonDeclEq e1 sFl.env ∧
        (∀ snaps, EnvJournaled sFl.env snaps → EnvJournaled e1 snaps) ∧
        Layered.Session.mapLen e1.decls = Layered.Session.mapLen sFl.env.decls ∧
        mv1 = { sFl.views with installed_blocks := alloc.vec.Vec.new _, partial_definitions := mv1.partial_definitions } := by
      unfold parse.views.ModuleViews.restore_partial_definitions at hrestSrc
      obtain ⟨⟨iter, drained⟩, hdrain, hrestSrc⟩ := bind_eq_ok hrestSrc
      obtain ⟨e1', hloop, hfin⟩ := bind_eq_ok hrestSrc
      obtain ⟨hmv1, he1Eq⟩ := Prod.mk.inj (Result.ok_injective hfin)
      subst he1Eq
      have hrem : iter.remaining = pds := by
        unfold alloc.vec.Vec.drain core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds
          core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound
          core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound at hdrain
        simp only [bind_ok] at hdrain
        split at hdrain
        · obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective hdrain)
          rw [← h1]; simp [pds]
        · exact absurd hdrain (by simp)
      obtain ⟨hnd1, hj1, hlen1⟩ := EnterViewProof.restore_partial_definitions_loop_full iter sFl.env e1' hloop
        g.rows packed.envRows (fun d hd => by
          rw [hrem] at hd
          obtain ⟨_, d', _, _, hrow, _⟩ := hpdsInfo d hd
          exact ⟨d', hrow⟩)
      exact ⟨hnd1, hj1, hlen1, by rw [← hmv1]⟩
    obtain ⟨hnd1, hj1, hlen1, hmv1Eq⟩ := hrestExtra
    -- `clear_checking_stores_for_mask` (`refresh_context _ true`)
    have hccRun' : BodyRun (Twin.Body.Kernel.parse.views.Input.refresh_context
        { sFl with env := e1, views := mv1 } true) u2 rest s2_0 := by
      change (Twin.Body.Kernel.parse.transaction.Input.clear_checking_stores_for_mask
        { sFl with env := e1, views := mv1 }).eval _ (u2 ++ rest) = .ok (s2_0, rest) at hccRun
      rw [Twin.Body.Kernel.parse.transaction.Input.clear_checking_stores_for_mask.eq_body] at hccRun
      exact hccRun
    have hfmN1 : ∀ m, env.Environment.impl.name_map e1 = .ok m → ∀ fm, m.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro m hm fm hfm
      unfold env.Environment.impl.name_map at hm
      cases Result.ok_injective hm
      exact (packed.nameMapFlat.flatOK fm (hnd1.2.1 ▸ hfm)).1
    have hfmD1 : ∀ m, env.Environment.impl.decls e1 = .ok m → ∀ fm, m.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro m hm fm hfm
      unfold env.Environment.impl.decls at hm
      cases Result.ok_injective hm
      exact (packed.declsFlat.flatOK fm (hnd1.2.2.2.2.2.2.1 ▸ hfm)).1
    have hclo1 : FlatBaseOK GetKind.VecU64.kind.record mv1.closures := by
      rw [hmv1Eq]; exact closures
    have hrcSrc : parse.views.Input.refresh_context { sFl with env := e1, views := mv1 } true = .ok s2_0 :=
      Leap.Host.Transfer.parse.views.Input.refresh_context_src hfmN1 hfmD1 (fun _ _ => hclo1) hq2 (BodyRun.truncate hccRun')
    obtain ⟨hs2Shape, hgenGt, hgenEq, hcached2⟩ := EnterViewProof.refresh_context_true_gen_gt hrcSrc
    have hs2Eq : s2_0 = { sFl with
        env := e1
        views := { sFl.views with installed_blocks := alloc.vec.Vec.new _, partial_definitions := mv1.partial_definitions }
        context := s2_0.context
        generations := s2_0.generations } := by
      rw [hs2Shape]; dsimp only; rw [hmv1Eq]
    have hs2Env : s2_0.env = e1 := by rw [hs2Eq]
    have hs2Pds : s2_0.views.partial_definitions = mv1.partial_definitions := by rw [hs2Eq]
    have hrows2_mem : ∀ d ∈ pds, rows2 d.«name» = some d :=
      fun d hd => unmaskedRows_of_mem hndPds hd
    have hrows2_not_mem : ∀ h, (∀ d ∈ pds, d.«name» ≠ h) → rows2 h = g.rows h :=
      fun h hout => unmaskedRows_of_not_mem hout
    have hkept : RowsKept sFl.env e1 := by
      intro m d' hd'
      rw [packed.envRows.map m] at hd'
      have hrm : g.rows m = some d' := Result.ok_injective hd'
      by_cases hmem : ∃ d ∈ pds, d.«name» = m
      · obtain ⟨d, hdMem, hdEq⟩ := hmem
        subst hdEq
        obtain ⟨_, d0, _, _, hrow0, _, hk0, hu0, _, _, hpartD, _⟩ := hpdsInfo d hdMem
        rw [hrm] at hrow0; cases Option.some.inj hrow0
        refine ⟨d, by rw [hrows1.map d.«name», hrows2_mem d hdMem], ⟨?_, ?_⟩⟩
        · intro hsafe; rw [hsafe.1] at hu0; cases hu0
        · intro _
          refine ⟨(fun hsafe => by rw [hsafe.2] at hpartD; cases hpartD),
            hMaskedTy d hdMem d' hrm,
            (fun hnotPlain _ => absurd (by rw [hk0]; trivial : plainKind d'.kind) hnotPlain)⟩
      · push Not at hmem
        exact ⟨d', by rw [hrows1.map m, hrows2_not_mem m hmem, hrm], RowKept.refl d'⟩
    have hps1 : PartialShape e1 := by
      intro m d hd hpart
      rw [hrows1.map m] at hd
      have hrm : rows2 m = some d := Result.ok_injective hd
      by_cases hmem : ∃ d0 ∈ pds, d0.«name» = m
      · obtain ⟨d0, hd0Mem, rfl⟩ := hmem
        rw [hrows2_mem d0 hd0Mem] at hrm
        have hdeq : d = d0 := (Option.some.inj hrm).symm; subst d
        exact (maskedDeclOK d0 hd0Mem).plain
      · push Not at hmem
        rw [hrows2_not_mem m hmem] at hrm
        exact partialShape m d (by rw [packed.envRows.map m, hrm]) hpart
    have hlive1 : EnvOK sFl.t e1 synthetic.Context.LIVE rows2 := {
      table := hrows1
      tyClosed := fun n d hd => by
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          exact (maskedDeclOK d0 hd0).tyClosed
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.tyClosed n d hd
      valueClosed := fun n d val hints hd hk => by
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          exact (maskedDeclOK d0 hd0).valueClosed val hints hk
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.valueClosed n d val hints hd hk
      rhsClosed := fun n d np ni nm nmin rules k ind r hd hk hr => by
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          have hp := (maskedDeclOK d0 hd0).plain; rw [hk] at hp; exact hp.elim
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.rhsClosed n d np ni nm nmin rules k ind r hd hk hr
      resLevel := fun n d np ni ctors rec refl nst all res idx hd hk => by
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          have hp := (maskedDeclOK d0 hd0).plain; rw [hk] at hp; exact hp.elim
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.resLevel n d np ni ctors rec refl nst all res idx hd hk
      ctorFields := fun n d parent cparams fields hd hk => by
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          have hp := (maskedDeclOK d0 hd0).plain; rw [hk] at hp; exact hp.elim
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.ctorFields n d parent cparams fields hd hk
      reservedSafe := fun n d text hd hcell hres => by
        rw [hnd1.1] at hcell
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          obtain ⟨t0, ht0, hnotRes⟩ := (maskedDeclOK d0 hd0).nameText
          rw [ht0] at hcell; cases Option.some.inj hcell
          exact absurd hres hnotRes
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.reservedSafe n d text hd hcell hres
      reservedNamed := fun text n hres hsol => by
        rw [hnd1.1]
        rw [Layered.Check.resolve_name_map hnd1.2.1 synthetic.Context.LIVE text] at hsol
        exact live.reservedNamed text n hres hsol
      rowsNamed := fun n d hd => by
        rw [hnd1.1]
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          obtain ⟨t0, ht0, _⟩ := (maskedDeclOK d0 hd0).nameText
          by_contra hge
          have hnone := live.namesWF.past d0.«name».val (Nat.le_of_not_lt hge)
          rw [hnone] at ht0; cases ht0
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.rowsNamed n d hd
      namesWF := by rw [hnd1.1]; exact live.namesWF
      declsFlat := fun fm hfm => by
        simp only [alloc.sync.Arc.deref] at hfm ⊢
        rw [hnd1.2.2.2.2.2.2.1] at hfm
        exact live.declsFlat fm hfm
      nameMapFlat := fun fm hfm => by
        simp only [alloc.sync.Arc.deref] at hfm ⊢
        rw [hnd1.2.1] at hfm
        exact live.nameMapFlat fm hfm
      quotKind := fun n d q hd hk => by
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
          have hp := (maskedDeclOK d0 hd0).plain; rw [hk] at hp; exact hp.elim
        · push Not at hmem
          rw [hrows2_not_mem n hmem] at hd
          exact live.quotKind n d q hd hk }
    have hspelled1 : ∀ nm, Spelled sFl.env nm → Spelled e1 nm := by
      rintro nm ⟨n, d, hng, hden, hld⟩
      rw [packed.envRows.map n] at hld
      have hrm : g.rows n = some d := Result.ok_injective hld
      obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp ((hdomSame n).mpr (by simp [hrm]))
      exact ⟨n, d1, by unfold nameGet; rw [hnd1.2.1]; exact hng,
        by rw [hnd1.2.2.1]; exact hden, by rw [hrows1.map n, hd1]⟩
    have hdc1 : DeclsClosed sFl.t e1 := by
      refine ⟨hps1, ?_, ?_, ?_, ?_⟩
      · intro m d hd root hroot n hreach
        rw [hrows1.map m] at hd
        have hrm : rows2 m = some d := Result.ok_injective hd
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = m
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hrm; have hdeq : d = d0 := (Option.some.inj hrm).symm; subst d
          have hsome := (maskedDeclOK d0 hd0).consts root hroot n hreach
          obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp ((hdomSame n).mpr hsome)
          exact ⟨d1, by rw [hrows1.map n, hd1]⟩
        · push Not at hmem
          rw [hrows2_not_mem m hmem] at hrm
          obtain ⟨d0, hd0⟩ := declsClosed.consts m d
            (by rw [packed.envRows.map m, hrm]) root hroot n hreach
          rw [packed.envRows.map n] at hd0
          have hnSome : (g.rows n).isSome := by rw [Result.ok_injective hd0]; rfl
          obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp ((hdomSame n).mpr hnSome)
          exact ⟨d1, by rw [hrows1.map n, hd1]⟩
      · intro m d hd n hn
        rw [hrows1.map m] at hd
        have hrm : rows2 m = some d := Result.ok_injective hd
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = m
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hrm; have hdeq : d = d0 := (Option.some.inj hrm).symm; subst d
          have hp := (maskedDeclOK d0 hd0).plain
          cases hk : d0.kind <;> rw [hk] at hp <;> simp [declMeta, plainKind, hk] at hp hn
        · push Not at hmem
          rw [hrows2_not_mem m hmem] at hrm
          obtain ⟨d0, hd0⟩ := declsClosed.blockMeta m d
            (by rw [packed.envRows.map m, hrm]) n hn
          rw [packed.envRows.map n] at hd0
          have hnSome : (g.rows n).isSome := by rw [Result.ok_injective hd0]; rfl
          obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp ((hdomSame n).mpr hnSome)
          exact ⟨d1, by rw [hrows1.map n, hd1]⟩
      · intro m d hd root hroot e k hbel hcell nm hnm
        rw [hrows1.map m] at hd
        have hrm : rows2 m = some d := Result.ok_injective hd
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = m
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hrm; have hdeq : d = d0 := (Option.some.inj hrm).symm; subst d
          exact hspelled1 nm ((maskedDeclOK d0 hd0).nat root hroot e k hbel hcell nm hnm)
        · push Not at hmem
          rw [hrows2_not_mem m hmem] at hrm
          exact hspelled1 nm (declsClosed.nat m d
            (by rw [packed.envRows.map m, hrm]) root hroot e k hbel hcell nm hnm)
      · intro m d hd root hroot e x hbel hcell nm hnm
        rw [hrows1.map m] at hd
        have hrm : rows2 m = some d := Result.ok_injective hd
        by_cases hmem : ∃ d0 ∈ pds, d0.«name» = m
        · obtain ⟨d0, hd0, rfl⟩ := hmem
          rw [hrows2_mem d0 hd0] at hrm; have hdeq : d = d0 := (Option.some.inj hrm).symm; subst d
          exact hspelled1 nm ((maskedDeclOK d0 hd0).str root hroot e x hbel hcell nm hnm)
        · push Not at hmem
          rw [hrows2_not_mem m hmem] at hrm
          exact hspelled1 nm (declsClosed.str m d
            (by rw [packed.envRows.map m, hrm]) root hroot e x hbel hcell nm hnm)
    have hhandles1 : EnvHandlesIn sFl.t rows2 := by
      intro n d hd
      by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
      · obtain ⟨d0, hd0, rfl⟩ := hmem
        rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
        exact declHandlesIn_of_maskedDeclOK packed.terms.phys (maskedDeclOK d0 hd0)
      · push Not at hmem
        rw [hrows2_not_mem n hmem] at hd
        exact packed.envHandles n d hd
    have hnames1 : EnvNamesIn rows2 (arenaLen e1.names) := by
      intro n d hd
      rw [hnd1.1]
      by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
      · obtain ⟨d0, hd0, rfl⟩ := hmem
        rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
        obtain ⟨m, _, _, hden0, _⟩ := hpdsInfo d0 hd0
        have hp := (maskedDeclOK d0 hd0).plain
        have hltName : ∀ h nm, DenotesName sFl h nm → h.val < arenaLen sFl.env.names := fun h nm hdn => by
          have hcellSome : ∃ k0, arenaCell sFl.env.name_keys h.val = some k0 := by
            cases hdn with
            | root hc => exact ⟨_, hc⟩
            | str hc _ _ => exact ⟨_, hc⟩
            | num hc _ => exact ⟨_, hc⟩
          obtain ⟨k0, hk0⟩ := hcellSome
          have hltK : h.val < arenaLen sFl.env.name_keys := by
            by_contra hge
            have hnone := packed.keys.keys.tables.2.1.past h.val (Nat.le_of_not_lt hge)
            rw [hnone] at hk0; cases hk0
          rw [packed.keys.keys.tables.2.2.1]; exact hltK
        refine ⟨hltName _ _ hden0.«name», fun p hpMem => ?_, ?_⟩
        · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpMem
          have hlt : i < m.original.params.length :=
            hden0.params.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
          exact hltName p (m.original.params[i]'hlt)
            (List.Forall₂.getElem? hden0.params hi (List.getElem?_eq_getElem hlt))
        · cases hk : d0.kind <;> rw [hk] at hp <;> simp [plainKind] at hp ⊢
      · push Not at hmem
        rw [hrows2_not_mem n hmem] at hd
        exact packed.envNames n d hd
    have hquot1 : QuotKindValid rows2 := by
      intro n d str hd hk
      by_cases hmem : ∃ d0 ∈ pds, d0.«name» = n
      · obtain ⟨d0, hd0, rfl⟩ := hmem
        rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
        have hp := (maskedDeclOK d0 hd0).plain; rw [hk] at hp; exact hp.elim
      · push Not at hmem
        rw [hrows2_not_mem n hmem] at hd
        exact packed.quotValid n d str hd hk
    have hext2 : ArenasExtend sFl s2_0 :=
      (arenasExtend_of_eq (by rw [hs2Eq]) (by rw [hs2Env, hnd1.1]) (by rw [hs2Env, hnd1.2.2.1])).1
    have hid2 : DeclIdentityOK s2_0 kFl.toK.entries rows2 := by
      intro h d hd
      by_cases hmem : ∃ d0 ∈ pds, d0.«name» = h
      · obtain ⟨d0, hd0, rfl⟩ := hmem
        rw [hrows2_mem d0 hd0] at hd; have hdeq : d = d0 := (Option.some.inj hd).symm; subst d
        have h0 := hMaskedId d0 hd0
        have h1 := DeclIdentityOK.of_arenasExtend hext2 h0
        exact h1 d0.«name» d0 (by simp)
      · push Not at hmem
        rw [hrows2_not_mem h hmem] at hd
        exact DeclIdentityOK.of_arenasExtend hext2 identity h d hd
    dsimp only at hgenGt
    refine ⟨by rw [hs2Env, hs2Pds]; exact hs2Eq, by rw [hs2Pds]; exact hmv1PdsEmpty, by rw [hs2Env]; exact hrows1,
      by rw [hs2Env]; exact hnd1, by rw [hs2Env]; exact hkeys1,
      fun snaps hj => by rw [hs2Env]; exact hj1 snaps hj,
      by rw [hs2Env]; exact hlen1, by rw [hs2Env]; exact hkept,
      by rw [hs2Env]; exact hps1, by rw [hs2Env]; exact hlive1,
      by rw [hs2Env]; exact hdc1, hhandles1, by rw [hs2Env]; exact hnames1,
      hquot1, hid2, .of_cached hcached2, by rw [← hgenEq]; omega, .inr ⟨hgenGt, hgenEq⟩⟩

private theorem repPacked_commit_close
    {sFl s2 sOut : parse.Input} {rows1 rows2 : U32 → Option env.Decl}
    (p : RepPacked sFl rows1)
    (ht2 : s2.t = sFl.t) (htOut : sOut.t = sFl.t)
    (hnd2 : EnvNonDeclEq s2.env sFl.env)
    (he5Eq : sOut.env = { s2.env with
      decls := { s2.env.decls with undo := sOut.env.decls.undo }
      name_map := { s2.env.name_map with undo := sOut.env.name_map.undo }
      name_intern := { s2.env.name_intern with undo := sOut.env.name_intern.undo } })
    (hrowsOut : EnvRows sOut.env rows2)
    (hkeysOut : NameKeysOK sOut.env)
    (henvNames : EnvNamesIn rows2 (arenaLen sFl.env.names))
    (henvHandles : EnvHandlesIn sFl.t rows2)
    (hquotValid : QuotKindValid rows2)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner sOut.views.owners n =
        storage.packed.OwnerMap.owner sFl.views.owners n ∧
      storage.packed.OwnerMap.declaration_row sOut.views.owners n =
        storage.packed.OwnerMap.declaration_row sFl.views.owners n)
    (hdepFalse : ∀ j, memoFlag sOut.dependencies j = false) :
    RepPacked sOut rows2 := by
  have ⟨hN, hNM, hNK, hNI, hC, _, hDF, hDL, hNL, hSDU⟩ := hnd2
  have hnamesOut : sOut.env.names = sFl.env.names := by rw [he5Eq]; exact hN
  have hkeysEqOut : sOut.env.name_keys = sFl.env.name_keys := by rw [he5Eq]; exact hNK
  have hnmFlat : sOut.env.name_map.flat = sFl.env.name_map.flat := by rw [he5Eq]; dsimp only; rw [hNM]
  have hniFlat : sOut.env.name_intern.flat = sFl.env.name_intern.flat := by rw [he5Eq]; dsimp only; rw [hNI]
  have hdFlat : sOut.env.decls.flat = sFl.env.decls.flat := by rw [he5Eq]; dsimp only; exact hDF
  have hcompact : sOut.env.compact_name_intern = sFl.env.compact_name_intern := by rw [he5Eq]; exact hC
  have hdl : sOut.env.decls_ledger.holders = sFl.env.decls_ledger.holders := by rw [he5Eq]; exact hDL
  have hnl : sOut.env.names_ledger = sFl.env.names_ledger := by rw [he5Eq]; exact hNL
  have hsdu : sOut.env.saved_decls_undo = sFl.env.saved_decls_undo := by rw [he5Eq]; exact hSDU
  refine {
    envRows := hrowsOut
    keys := ⟨hkeysOut, by rw [hnamesOut]; exact p.keys.displayUtf8⟩
    bounded := ⟨by rw [htOut]; exact p.bounded.packed, by rw [htOut]; exact p.bounded.extra,
      by rw [htOut]; exact p.bounded.levelArgs, by rw [htOut]; exact p.bounded.wideMasks,
      by rw [htOut]; exact p.bounded.nats, by rw [htOut]; exact p.bounded.strs,
      by rw [htOut]; exact p.bounded.freeBounds, by rw [htOut]; exact p.bounded.levels,
      by rw [hnamesOut]; exact p.bounded.names, by rw [hkeysEqOut]; exact p.bounded.nameKeys⟩
    terms := by rw [htOut]; exact p.terms
    termNames := by rw [htOut, hnamesOut]; exact p.termNames
    envNames := by rw [hnamesOut]; exact henvNames
    envHandles := by rw [htOut]; exact henvHandles
    quotValid := hquotValid
    unleased := by
      have hu := p.unleased
      unfold Unleased at hu ⊢
      rw [htOut, hnamesOut, hkeysEqOut, hdl, hnl, hsdu]
      exact hu
    compactNone := by rw [hcompact]; exact p.compactNone
    packedNodesBase := by rw [htOut]; exact p.packedNodesBase
    extraBase := by rw [htOut]; exact p.extraBase
    levelArgsBase := by rw [htOut]; exact p.levelArgsBase
    wideMasksBase := by rw [htOut]; exact p.wideMasksBase
    natsBase := by rw [htOut]; exact p.natsBase
    strsBase := by rw [htOut]; exact p.strsBase
    freeBoundsBase := by rw [htOut]; exact p.freeBoundsBase
    levelsBase := by rw [htOut]; exact p.levelsBase
    namesBase := by rw [hnamesOut]; exact p.namesBase
    nameKeysBase := by rw [hkeysEqOut]; exact p.nameKeysBase
    levelMapFlat := by rw [htOut]; exact p.levelMapFlat
    nameMapFlat := p.nameMapFlat.of_flat_eq hnmFlat (fun key hkey => by
      have hget : lookupStrU32 sOut.env.name_map key = lookupStrU32 sFl.env.name_map key := by
        unfold lookupStrU32; rw [he5Eq]; dsimp only; rw [hnd2.2.1]; exact map_get_of_undo_eq key
      simpa only [hget] using p.nameMapFlat.total key hkey)
    nameInternFlat := p.nameInternFlat.of_flat_eq hniFlat (fun key hkey => by
      have hget : lookupNameKeyMap sOut.env.name_intern key = lookupNameKeyMap sFl.env.name_intern key := by
        unfold lookupNameKeyMap; rw [he5Eq]; dsimp only; rw [hnd2.2.2.2.1]; exact map_get_of_undo_eq key
      simpa only [hget] using p.nameInternFlat.total key hkey)
    declsFlat := p.declsFlat.of_flat_eq hdFlat (fun key _ => ⟨rows2 key, hrowsOut.map key⟩)
    baseCoherence := by
      obtain ⟨img, hsb, hext⟩ := p.baseCoherence
      have hsb2 := EnterViewProof.singleBaseImage_transport hsb ht2 hnd2
      refine ⟨img, ?_, fun img1 himg => ?_⟩
      · unfold SingleBaseImage at hsb2 ⊢
        rw [htOut, ← ht2, he5Eq]; exact hsb2
      · obtain ⟨w⟩ := EnterViewProof.extendingBaseOK_transport (hext img1 himg) ht2 hnd2
        exact ⟨{ w with
          packedLe := by rw [htOut, ← ht2]; exact w.packedLe
          extraLe := by rw [htOut, ← ht2]; exact w.extraLe
          levelArgsLe := by rw [htOut, ← ht2]; exact w.levelArgsLe
          wideMasksLe := by rw [htOut, ← ht2]; exact w.wideMasksLe
          natsLe := by rw [htOut, ← ht2]; exact w.natsLe
          strsLe := by rw [htOut, ← ht2]; exact w.strsLe
          levelsLe := by rw [htOut, ← ht2]; exact w.levelsLe
          namesLe := by rw [he5Eq]; exact w.namesLe
          prefixKeys := by rw [he5Eq]; exact w.prefixKeys
          prefixDisplay := by rw [he5Eq]; exact w.prefixDisplay
          prefixLevels := by rw [htOut, ← ht2]; exact w.prefixLevels
          prefixNodes := by rw [htOut, ← ht2]; exact w.prefixNodes
          prefixPacked := by rw [htOut, ← ht2]; exact w.prefixPacked
          prefixExtra := by rw [htOut, ← ht2]; exact w.prefixExtra
          prefixLevelArgs := by rw [htOut, ← ht2]; exact w.prefixLevelArgs
          prefixWideMasks := by rw [htOut, ← ht2]; exact w.prefixWideMasks
          prefixNats := by rw [htOut, ← ht2]; exact w.prefixNats
          prefixStrs := by rw [htOut, ← ht2]; exact w.prefixStrs
          declsFlat := by rw [he5Eq]; exact w.declsFlat }⟩
    ownerMapOK := fun n => by rw [(hlookOm n).1, (hlookOm n).2]; exact p.ownerMapOK n
    hintsOK := by rw [htOut, hnamesOut]; exact p.hintsOK
    hintChains := by rw [htOut]; exact p.hintChains
    hintBasesUnpacked := by rw [htOut]; exact p.hintBasesUnpacked
    depsTail := fun j _ => hdepFalse j }

/-- Auxiliary post-inner-commit invariants preserved by `commit_module_inner_for_encode_sim_strong`
and consumed by `commit_outer_publication_sim` to rebuild `RepViews` on the closed view. -/
structure InnerCommitPostExtra (s s' : parse.Input) (k' : Model.KM) (g' : RepGhost) : Prop where
  rootViewEq : s'.root_view = s.root_view
  jobsEmpty : s'.jobs.val = []
  dirImportsEmpty : s'.views.direct_imports.val = []
  blocksEmpty : s'.views.installed_blocks.val = []
  partialEmpty : s'.views.partial_definitions.val = []
  localEmpty : ∀ x, lookupModU32 s'.views.«local» x = .ok none
  copiesRouting : ∀ disp cs, lookupCopiesMap s'.views.copies disp = .ok (some cs) →
    ∀ c ∈ cs.val, c.val < arenaLen s'.env.names ∧
      (c = disp ∨ lookupModU32 s'.views.copy_of c = .ok (some disp))
  quotientDisplay : ∀ h raw r qk fam eqName,
    g'.rows h = some raw → DenotesRow s' raw r → r.kind = .quotient qk fam eqName → qk ≠ .type →
    (DenotesName s' h (Model.quotName qk) ∧ ∀ cs, lookupCopiesMap s'.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName s' disp (Model.quotName qk) ∧
        lookupCopiesMap s'.views.copies disp = .ok (some cs) ∧ h ∈ cs.val
  quotientCopyOwners :
    (∀ key cs, lookupCopiesMap s'.views.copies key = .ok (some cs) →
      key.val < arenaLen s'.env.names ∧
      ∃ dn, DenotesName s' key dn ∧
        (s'.root = false → ∀ qk : Model.QuotKind, qk ≠ .type → dn = Model.quotName qk →
          (g'.rows key).isSome ∨ k'.ownerOf `Quot ≠ none)) ∧
    (s'.root = false → ∀ disp actual qk,
      lookupModU32 s'.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName s' disp (Model.quotName qk) →
      (g'.rows disp).isSome ∨ (qk ≠ .type ∧ k'.ownerOf `Quot ≠ none))
  eqCopyIsEqName : ∀ c disp cn,
    lookupModU32 s'.views.copy_of c = .ok (some disp) →
    DenotesName s' disp `Eq → DenotesName s' c cn → MultiProcess.IsEqName cn
  anonNotCopied : ∀ disp actual,
    lookupModU32 s'.views.copy_of actual = .ok (some disp) →
    actual ≠ disp → ¬ DenotesName s' disp .anonymous
  repeatedFlatOK : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord s'.views.repeated
  copiesRepeated : ∀ d cs, lookupCopiesMap s'.views.copies d = .ok (some cs) →
    ∃ idx : Nat, idx < s'.views.repeated.len.val ∧
      storage.Base.get U32.Insts.Leap_kernelStoragePageRecord s'.views.repeated
        ⟨BitVec.ofNat System.Platform.numBits idx⟩ = .ok (some d)
  declarationCounts : ∃ nd no,
    Layered.Session.mapLen s'.env.decls = .ok nd ∧
    storage.packed.OwnerMap.impl.len s'.views.owners = .ok no ∧
    nd.val = k'.effectiveRows.length ∧ no.val ≤ nd.val
  ownerSupport : ∀ h, g'.rows h = none → s'.views.owners.lookup_entry h = .ok none
  copyRoutesDistinct : ∀ c disp, lookupModU32 s'.views.copy_of c = .ok (some disp) → c ≠ disp
  modulesAgree : ∀ x, lookupModU32 s'.views.modules x = lookupModU32 s.views.modules x
  ordinalsAgree : ∀ q, lookupStrU32 s'.views.ordinals_by_name q = lookupStrU32 s.views.ordinals_by_name q
  namesEq : s'.views.names = s.views.names
  copyOfAgree : ∀ x, lookupModU32 s'.views.copy_of x = lookupModU32 s.views.copy_of x
  artifactsFlatEq : s'.views.artifacts.flat = s.views.artifacts.flat
  arenasBack : ArenasExtend s' s

private theorem repViews_same_marks_failed {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    {mks : List Model.Mark} {fl : Bool} (h : RepViews s k rows) :
    RepViews s { k with marks := mks, failed := fl } rows :=
  { h with rootEq := h.rootEq }

/-- View-layer inputs consumed by the shared physical close proof `repViewsPrePublish_commit_close_core`.
Omits `viewMatch`, `installed_blocks`, `rootQuotEqTether`, `rootEqCandidates`, and `fixedSupportLocal`,
so both the writer (from `RepViews`) and the importer (on the real empty-block post-replay state)
share one physical close proof. -/
structure RepViewsCloseInput (s : parse.Input) (k : Model.KM) (M : Model.ModuleArg)
    (rows : U32 → Option env.Decl) : Prop where
  rootEq : s.root = k.isRoot
  nativesByIdx : ∀ idx : U32,
    ∃ o, parse.views.Input.native_module_name s idx = .ok o ∧
      o.bind strToUTF8? = k.nativeNameOf (UInt32.ofNat idx.val)
  nativesValid : ∀ idx raw,
    parse.views.Input.native_module_name s idx = .ok (some raw) → (strToUTF8? raw).isSome
  nativesByName : ∀ (raw : Str) (nm : String), strToUTF8? raw = some nm →
    ∃ o, parse.views.Input.native_module_index s raw = .ok o ∧
      o.map (fun i => UInt32.ofNat i.val) = k.nativeIdxOf nm
  artifactsMatch : ∀ idx : U32,
    ∃ o, lookupArtifactMap s.views.artifacts idx = .ok o ∧
      (o.isSome ↔ (k.artifactOf (UInt32.ofNat idx.val)).isSome) ∧
      ∀ rawArt art, o = some rawArt → k.artifactOf (UInt32.ofNat idx.val) = some art →
        InstalledArtifactMatches s rawArt art
  registryMatch :
    s.views.names.len = s.views.closures.len ∧
    s.views.parents.len = s.views.closures.len ∧
    s.views.identities.len = s.views.closures.len ∧
    (∃ n, Layered.Session.mapLen s.views.artifacts = .ok n ∧ n.val = k.artifacts.length) ∧
    (∃ n, Layered.Session.mapLen s.views.modules = .ok n ∧
      n.val = k.artifacts.length + (if k.view.isSome then 1 else 0)) ∧
    (∀ idx : U32,
      (∃ ord : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
        ord.val < s.views.closures.len.val) ↔
      ((k.artifactOf (UInt32.ofNat idx.val)).isSome ∨
        ∃ v, k.view = some v ∧ v.module = UInt32.ofNat idx.val)) ∧
    (∀ idx₁ idx₂ ord₁ ord₂ : U32,
      lookupModU32 s.views.modules idx₁ = .ok (some ord₁) →
      lookupModU32 s.views.modules idx₂ = .ok (some ord₂) →
      (ord₁ = ord₂ ↔ idx₁ = idx₂) ∧
      (parse.views.ModuleViews.includes s.views ord₁ ord₂ = .ok true ↔
        UInt32.ofNat idx₂.val ∈ Model.closureOfAt k (UInt32.ofNat idx₁.val))) ∧
    (∀ (idx ord : U32) (art : Model.Installed),
      lookupModU32 s.views.modules idx = .ok (some ord) →
      k.artifactOf (UInt32.ofNat idx.val) = some art →
      ∃ rawNm,
        storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s.views.names ⟨BitVec.ofNat System.Platform.numBits ord.val⟩ = .ok (some rawNm) ∧
        strToUTF8? rawNm = some art.name ∧
        lookupStrU32 s.views.ordinals_by_name rawNm = .ok (some ord)) ∧
    (∀ (v : Model.View) (nm : String) (idx curOrd : U32),
      k.view = some v →
      k.nativeNameOf v.module = some nm →
      UInt32.ofNat idx.val = v.module →
      lookupModU32 s.views.modules idx = .ok (some curOrd) →
      ∃ rawNm,
        storage.Base.get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
          s.views.names ⟨BitVec.ofNat System.Platform.numBits curOrd.val⟩ = .ok (some rawNm) ∧
        strToUTF8? rawNm = some nm ∧
        lookupStrU32 s.views.ordinals_by_name rawNm = .ok (some curOrd))
  ownersMatch :
    (parse.views.Input.has_unowned_declarations s = .ok false ↔ Model.NoUnowned k) ∧
    ∀ h raw r, rows h = some raw → DenotesRow s raw r →
      ∃ o, storage.packed.OwnerMap.owner s.views.owners h = .ok o ∧
        (o = none ↔ k.ownerOf r.name = none) ∧
        (∀ ord, o = some ord →
          ∃ idx : U32, lookupModU32 s.views.modules idx = .ok (some ord) ∧
            k.ownerOf r.name = some (UInt32.ofNat idx.val))
  effectiveForward : ∀ r ∈ k.effectiveRows, ∃ h raw, rows h = some raw ∧ DenotesRow s raw r
  effectiveBackward : ∀ h raw, rows h = some raw →
    ∃ r ∈ k.effectiveRows, DenotesRow s raw r
  maskedExact : List.Forall₂
    (fun (raw : env.Decl) (m : Model.MaskedDef) =>
      DenotesRow s raw m.original ∧
      ∃ d', rows raw.«name» = some d' ∧ DenotesName s raw.«name» m.actualName ∧
        d'.kind = .Axiom ∧ d'.unsafe_ = true ∧ raw.ty = d'.ty)
    s.views.partial_definitions.val k.masked
  maskedNodup : (s.views.partial_definitions.val.map (·.«name»)).Nodup
  maskedDeclOK : ∀ d ∈ s.views.partial_definitions.val, MaskedDeclOK s.t s.env rows d
  maskOwners : ∀ m ∈ k.masked, k.ownerOf m.actualName ≠ some M.index
  fixedUnrelocated : Model.FixedNamesUnrelocated k
  writerDisplay : WriterFixedCopyDisplay s k M.index rows
  viewsBases :
    FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.views.names ∧
    FlatBaseOK alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord s.views.closures
  copyOfFlatNone : s.views.copy_of.flat = none
  nativeIndicesFlatNone : s.views.native_indices.flat = none
  ordinalsByNameFlatNone : s.views.ordinals_by_name.flat = none
  identitiesFlatOK : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord s.views.identities
  closureSupport :
    ∀ idx₁ ord₁ ord₂ : U32,
      lookupModU32 s.views.modules idx₁ = .ok (some ord₁) →
      parse.views.ModuleViews.includes s.views ord₁ ord₂ = .ok true →
      ∃ idx₂ : U32, lookupModU32 s.views.modules idx₂ = .ok (some ord₂) ∧
        UInt32.ofNat idx₂.val ∈ Model.closureOfAt k (UInt32.ofNat idx₁.val)
  copyOfPlacement : ∀ c disp, lookupModU32 s.views.copy_of c = .ok (some disp) →
    c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
    ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ ViewNamePlacement dn cn
  copiesRouting : ∀ disp cs, lookupCopiesMap s.views.copies disp = .ok (some cs) →
    ∀ c ∈ cs.val, c.val < arenaLen s.env.names ∧
      (c = disp ∨ lookupModU32 s.views.copy_of c = .ok (some disp))
  copyOfInstalled : ∀ c disp, lookupModU32 s.views.copy_of c = .ok (some disp) → (rows c).isSome
  quotientDisplay : ∀ h raw r qk fam eqName,
    rows h = some raw → DenotesRow s raw r → r.kind = .quotient qk fam eqName → qk ≠ .type →
    (DenotesName s h (Model.quotName qk) ∧ ∀ cs, lookupCopiesMap s.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName s disp (Model.quotName qk) ∧
        lookupCopiesMap s.views.copies disp = .ok (some cs) ∧ h ∈ cs.val
  quotientCopyOwners :
    (∀ key cs, lookupCopiesMap s.views.copies key = .ok (some cs) →
      key.val < arenaLen s.env.names ∧
      ∃ dn, DenotesName s key dn ∧
        (s.root = false → ∀ qk : Model.QuotKind, qk ≠ .type → dn = Model.quotName qk →
          (rows key).isSome ∨ k.ownerOf `Quot ≠ none)) ∧
    (s.root = false → ∀ disp actual qk,
      lookupModU32 s.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName s disp (Model.quotName qk) →
      (rows disp).isSome ∨ (qk ≠ .type ∧ k.ownerOf `Quot ≠ none))
  eqCopyIsEqName : ∀ c disp cn,
    lookupModU32 s.views.copy_of c = .ok (some disp) →
    DenotesName s disp `Eq → DenotesName s c cn → MultiProcess.IsEqName cn
  anonNotCopied : ∀ disp actual,
    lookupModU32 s.views.copy_of actual = .ok (some disp) →
    actual ≠ disp → ¬ DenotesName s disp .anonymous
  repeatedFlatOK : FlatBaseOK U32.Insts.Leap_kernelStoragePageRecord s.views.repeated
  copiesRepeated : ∀ d cs, lookupCopiesMap s.views.copies d = .ok (some cs) →
    ∃ idx : Nat, idx < s.views.repeated.len.val ∧
      storage.Base.get U32.Insts.Leap_kernelStoragePageRecord s.views.repeated
        ⟨BitVec.ofNat System.Platform.numBits idx⟩ = .ok (some d)
  declarationCounts : ∃ nd no,
    Layered.Session.mapLen s.env.decls = .ok nd ∧
    storage.packed.OwnerMap.impl.len s.views.owners = .ok no ∧
    nd.val = k.effectiveRows.length ∧ no.val ≤ nd.val
  ownerSupport : ∀ h, rows h = none → s.views.owners.lookup_entry h = .ok none
  copyRoutesDistinct : ∀ c disp, lookupModU32 s.views.copy_of c = .ok (some disp) → c ≠ disp

/-- Shared physical close proof for `commit_artifact_checkpoint` closing an active non-root
module view. It derives `RepViewsPrePublish` and `InnerCommitPostExtra` on the closed view.
The writer and importer both use this proof to reconstruct the view state before artifact publication. -/
theorem repViewsPrePublish_commit_close_core
    {sFl sOut : parse.Input} {kFl : Model.KM} {M : Model.ModuleArg}
    {v : Model.View} {mOut : Model.Mark} {ms : List Model.Mark}
    {rows rows2 : U32 → Option env.Decl} {gMarks' : List SavedMark}
    (hv : RepViewsCloseInput sFl kFl M rows)
    (hrowNames : ∀ h raw, rows h = some raw → raw.«name» = h)
    (hkeys : NameKeysOK sFl.env)
    (hartNoneM : kFl.artifactOf M.index = none)
    (hmaskedFind : ∀ m ∈ kFl.masked, ∃ r, Model.findRow kFl.toK.entries m.actualName = some r ∧ r = m.original)
    (hndAll : ((Model.allRows kFl.toK.entries).map (·.name)).Nodup)
    (hnative : kFl.nativeNameOf M.index = some M.name)
    (hview : kFl.view = some v ∧ v.module = M.index ∧ v.root = false ∧
      (∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf kFl M))
    (hrows2Def : rows2 = unmaskedRows sFl.views.partial_definitions.val rows)
    (htEq : sOut.t = sFl.t) (hrootEq : sOut.root = sFl.root) (hrootViewEq : sOut.root_view = sFl.root_view)
    (hnamesEq : sOut.env.names = sFl.env.names) (hkeysEq : sOut.env.name_keys = sFl.env.name_keys)
    (hrowsOut : EnvRows sOut.env rows2)
    (hlenDecls : Layered.Session.mapLen sOut.env.decls = Layered.Session.mapLen sFl.env.decls)
    (hcurOut : sOut.views.current = none)
    (hdirOut : sOut.views.direct_imports.val = [])
    (hblkOut : sOut.views.installed_blocks.val = [])
    (hpdsOut : sOut.views.partial_definitions.val = [])
    (hlocFlat : sOut.views.«local».flat = none)
    (hlocEmpty : ∀ x, lookupModU32 sOut.views.«local» x = .ok none)
    (hmintFlat : sOut.views.minted.flat = none)
    (hmintEmpty : ∀ x, lookupModU32 sOut.views.minted x = .ok none)
    (hcopOfFlat : sOut.views.copy_of.flat = sFl.views.copy_of.flat)
    (hordFlat : sOut.views.ordinals_by_name.flat = sFl.views.ordinals_by_name.flat)
    (hartFlat : sOut.views.artifacts.flat = sFl.views.artifacts.flat)
    (hviewsBase : sOut.views.names = sFl.views.names ∧ sOut.views.closures = sFl.views.closures ∧
      sOut.views.parents = sFl.views.parents ∧ sOut.views.identities = sFl.views.identities ∧
      sOut.views.native_modules = sFl.views.native_modules ∧
      sOut.views.native_indices = sFl.views.native_indices ∧
      sOut.views.repeated = sFl.views.repeated)
    (hlookMod : ∀ x, lookupModU32 sOut.views.modules x = lookupModU32 sFl.views.modules x)
    (hlookOrd : ∀ x, lookupStrU32 sOut.views.ordinals_by_name x = lookupStrU32 sFl.views.ordinals_by_name x)
    (hlookArt : ∀ x, lookupArtifactMap sOut.views.artifacts x = lookupArtifactMap sFl.views.artifacts x)
    (hlookCop : ∀ x, lookupCopiesMap sOut.views.copies x = lookupCopiesMap sFl.views.copies x)
    (hlookCopOf : ∀ x, lookupModU32 sOut.views.copy_of x = lookupModU32 sFl.views.copy_of x)
    (hlenMod : Layered.Session.mapLen sOut.views.modules = Layered.Session.mapLen sFl.views.modules)
    (hlenArt : Layered.Session.mapLen sOut.views.artifacts = Layered.Session.mapLen sFl.views.artifacts)
    (huOm : sOut.views.owners = { sFl.views.owners with undo := sOut.views.owners.undo })
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner sOut.views.owners n =
        storage.packed.OwnerMap.owner sFl.views.owners n ∧
      storage.packed.OwnerMap.declaration_row sOut.views.owners n =
        storage.packed.OwnerMap.declaration_row sFl.views.owners n)
    (hjobsEmpty : sOut.jobs.val = []) :
    let k' : Model.KM := { kFl with view := none, masked := [], marks := mOut :: ms }
    RepViewsPrePublish sOut k' M rows2 ∧
    InnerCommitPostExtra sFl sOut k' ⟨rows2, gMarks'⟩ := by
  dsimp only
  let k' : Model.KM := { kFl with view := none, masked := [], marks := mOut :: ms }
  obtain ⟨hkv, hvMod, hvRoot, hvClo⟩ := hview
  obtain ⟨hExtF, hExtB⟩ := arenasExtend_of_eq htEq hnamesEq hkeysEq
  have hincEq : ∀ o1 o2, parse.views.ModuleViews.includes sOut.views o1 o2 =
      parse.views.ModuleViews.includes sFl.views o1 o2 := fun o1 o2 => by
    unfold parse.views.ModuleViews.includes; rw [hviewsBase.2.1]
  have hndPds : (sFl.views.partial_definitions.val.map (·.«name»)).Nodup := hv.maskedNodup
  have hdomSame : ∀ h, (rows2 h).isSome ↔ (rows h).isSome := by
    rw [hrows2Def]
    refine unmaskedRows_same_dom hndPds (fun d hd => ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    have hlt : i < kFl.masked.length := hv.maskedExact.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨_, d', hrow, _⟩ := List.Forall₂.getElem? hv.maskedExact hi (List.getElem?_eq_getElem hlt)
    exact ⟨d', hrow⟩
  -- Effective rows of `k'` (= `Model.allRows kFl.toK.entries`) correspond exactly to `rows2`!
  have hk'Eff : k'.effectiveRows = Model.allRows kFl.toK.entries := by
    simp only [k', Model.KM.effectiveRows, Model.KM.toK]
    exact List.map_id _
  have hUnownedEq : parse.views.Input.has_unowned_declarations sOut =
      parse.views.Input.has_unowned_declarations sFl := by
    unfold parse.views.Input.has_unowned_declarations env.Environment.impl.decls
      storage.Map.impl.len storage.packed.OwnerMap.impl.len
    simp only [alloc.sync.Arc.deref, bind_ok]
    change (Layered.Session.mapLen sOut.env.decls >>= fun i =>
      (if core.option.Option.is_none sOut.views.owners.base then
        std.collections.hash.map.HashMap.len sOut.views.owners.«local»
      else Result.ok sOut.views.owners.len) >>= fun i1 => Result.ok (i != i1)) = _
    rw [hlenDecls, huOm]
    rfl
  have heffBack : ∀ h raw, rows2 h = some raw → ∃ r ∈ k'.effectiveRows, DenotesRow sOut raw r := by
    intro h raw hr2
    rw [hrows2Def] at hr2
    by_cases hmem : ∃ d ∈ sFl.views.partial_definitions.val, d.«name» = h
    · obtain ⟨d, hd, rfl⟩ := hmem
      rw [unmaskedRows_of_mem hndPds hd] at hr2; cases Option.some.inj hr2
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
      have hlt : i < kFl.masked.length := hv.maskedExact.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
      let m := kFl.masked[i]'hlt
      have hmAt : kFl.masked[i]? = some m := List.getElem?_eq_getElem hlt
      obtain ⟨hdenD, _⟩ := List.Forall₂.getElem? hv.maskedExact hi hmAt
      obtain ⟨r, hfind, hreq⟩ := hmaskedFind m (List.getElem_mem hlt)
      have hrMem : r ∈ Model.allRows kFl.toK.entries := by
        unfold Model.findRow at hfind
        exact List.mem_of_find?_eq_some hfind
      exact ⟨r, by rw [hk'Eff]; exact hrMem, (hreq ▸ hdenD).mono hExtF⟩
    · push Not at hmem
      rw [unmaskedRows_of_not_mem hmem] at hr2
      obtain ⟨rEff, hrEffMem, hdenEff⟩ := hv.effectiveBackward h raw hr2
      unfold Model.KM.effectiveRows at hrEffMem
      obtain ⟨r, hrAll, hrMask⟩ := List.mem_map.mp hrEffMem
      -- `r` cannot be masked, otherwise its handle would be in `partial_definitions`
      have hnotMasked : ∀ m ∈ kFl.masked, m.actualName ≠ r.name := by
        intro m hm hnmEq
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
        have hlt : i < sFl.views.partial_definitions.val.length :=
          hv.maskedExact.length_eq.symm ▸ (List.getElem?_eq_some_iff.mp hi).1
        let d := sFl.views.partial_definitions.val[i]'hlt
        obtain ⟨_, _, _, hdenD, _⟩ := List.Forall₂.getElem? hv.maskedExact (List.getElem?_eq_getElem hlt) hi
        have hrawNm : raw.«name» = h := hrowNames h raw hr2
        have hrEffNm : rEff.name = r.name := by
          rw [← hrMask]; unfold Model.maskRow; split <;> rfl
        have hdenRaw : DenotesName sFl h m.actualName := by
          rw [hnmEq, ← hrEffNm, ← hrawNm]; exact hdenEff.«name»
        have heqH : d.«name» = h := DenotesName.inj hkeys hdenD hdenRaw
        exact hmem d (List.getElem_mem hlt) heqH
      have hmaskId : Model.maskRow kFl.masked r = r := by
        unfold Model.maskRow
        have hfalse : kFl.masked.any (fun m => m.actualName == r.name) = false := by
          rw [List.any_eq_false]
          intro m hm hbeq; exact hnotMasked m hm (by simpa using hbeq)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [hmaskId] at hrMask
      subst hrMask
      exact ⟨r, by rw [hk'Eff]; exact hrAll, hdenEff.mono hExtF⟩
  have heffFwd : ∀ r ∈ k'.effectiveRows, ∃ h raw, DenotesName sOut h r.name ∧ rows2 h = some raw ∧ DenotesRow sOut raw r := by
    intro r hr
    rw [hk'Eff] at hr
    by_cases hmasked : ∃ m ∈ kFl.masked, m.actualName = r.name
    · obtain ⟨m, hm, hnm⟩ := hmasked
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      have hlt : i < sFl.views.partial_definitions.val.length :=
        hv.maskedExact.length_eq.symm ▸ (List.getElem?_eq_some_iff.mp hi).1
      let d := sFl.views.partial_definitions.val[i]'hlt
      have hdMem : d ∈ sFl.views.partial_definitions.val := List.getElem_mem hlt
      obtain ⟨hdenD, _, _, hdenNm, _⟩ := List.Forall₂.getElem? hv.maskedExact (List.getElem?_eq_getElem hlt) hi
      obtain ⟨r0, hfind, hreq⟩ := hmaskedFind m hm
      have hfindR : Model.findRow kFl.toK.entries r.name = some r :=
        findRow_of_mem_nodup hndAll hr
      have hfindM : Model.findRow kFl.toK.entries m.actualName = some r := by
        rw [hnm]; exact hfindR
      have hrEq : r0 = r := Option.some.inj (hfind.symm.trans hfindM)
      have hdenR : DenotesRow sOut d r := ((hrEq ▸ hreq) ▸ hdenD).mono hExtF
      exact ⟨d.«name», d, hdenR.«name», by rw [hrows2Def, unmaskedRows_of_mem hndPds hdMem], hdenR⟩
    · push Not at hmasked
      have hmaskId : Model.maskRow kFl.masked r = r := by
        unfold Model.maskRow
        have hfalse : kFl.masked.any (fun m => m.actualName == r.name) = false := by
          rw [List.any_eq_false]
          intro m hm hbeq; exact hmasked m hm (by simpa using hbeq)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      have hrEff : r ∈ kFl.effectiveRows := by
        unfold Model.KM.effectiveRows
        exact List.mem_map.mpr ⟨r, hr, hmaskId⟩
      obtain ⟨h, raw, hrow, hden⟩ := hv.effectiveForward r hrEff
      have hout : ∀ d ∈ sFl.views.partial_definitions.val, d.«name» ≠ h := by
        intro d hd heq
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
        have hlt : i < kFl.masked.length := hv.maskedExact.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
        let m := kFl.masked[i]'hlt
        obtain ⟨_, _, _, hdenNm, _⟩ := List.Forall₂.getElem? hv.maskedExact hi (List.getElem?_eq_getElem hlt)
        rw [heq] at hdenNm
        have hnmEq := DenotesName.functional hdenNm (hrowNames h raw hrow ▸ hden.«name»)
        exact hmasked m (List.getElem_mem hlt) hnmEq
      have hdenOut := hden.mono hExtF
      exact ⟨h, raw, hrowNames h raw hrow ▸ hdenOut.«name»,
        by rw [hrows2Def, unmaskedRows_of_not_mem hout, hrow], hdenOut⟩
  -- Registry helper: `kFl.closureOfAt` agrees with `if idx = M.index then ... else k'.closureOfAt`
  have hcloAgree : ∀ (idx₁ idx₂ : U32),
      (UInt32.ofNat idx₂.val ∈ Model.closureOfAt kFl (UInt32.ofNat idx₁.val)) ↔
      (if UInt32.ofNat idx₁.val = M.index then
        UInt32.ofNat idx₂.val = M.index ∨ UInt32.ofNat idx₂.val ∈ Model.closureOf' k' (M.imports.map Prod.fst)
       else
        UInt32.ofNat idx₂.val ∈ Model.closureOfAt k' (UInt32.ofNat idx₁.val)) := by
    intro idx₁ idx₂
    unfold Model.closureOfAt
    rw [hkv]
    dsimp only [k']
    by_cases h1 : UInt32.ofNat idx₁.val = M.index
    · rw [ite_eq_left h1]
      have hbeq : (v.module == UInt32.ofNat idx₁.val) = true := by rw [h1, hvMod]; simp
      rw [ite_eq_left hbeq, hvClo]
      simp [Model.closureOf, Model.closureOf']
    · rw [ite_eq_right h1]
      have hbeq : (v.module == UInt32.ofNat idx₁.val) = false := by
        rw [hvMod]; exact beq_false_of_ne (Ne.symm h1)
      rw [ite_eq_right (by simp [hbeq])]
  -- Registry `modules` domain helper
  have hmodDom : ∀ idx : U32,
      ((kFl.artifactOf (UInt32.ofNat idx.val)).isSome ∨
        (∃ v0, kFl.view = some v0 ∧ v0.module = UInt32.ofNat idx.val)) ↔
      ((k'.artifactOf (UInt32.ofNat idx.val)).isSome ∨ UInt32.ofNat idx.val = M.index) := by
    intro idx
    simp only [hkv, Option.some.injEq, exists_eq_left', hvMod, eq_comm]; rfl
  -- Build `RepViewsPrePublish` and `InnerCommitPostExtra`
  refine ⟨{
    rootFlag := by rw [hrootEq]; exact hv.rootEq
    viewClosed := ⟨hcurOut, rfl⟩
    pendingUnpublished := hartNoneM
    nativesByIdx := fun idx => by
      unfold parse.views.Input.native_module_name; rw [hviewsBase.2.2.2.2.1]; exact hv.nativesByIdx idx
    nativesValid := fun idx raw hraw => by
      unfold parse.views.Input.native_module_name at hraw; rw [hviewsBase.2.2.2.2.1] at hraw
      exact hv.nativesValid idx raw hraw
    nativesByName := fun raw nm hnm => by
      unfold parse.views.Input.native_module_index; rw [hviewsBase.2.2.2.2.2.1]; exact hv.nativesByName raw nm hnm
    artifactsMatch := fun idx => by
      rw [hlookArt idx]
      obtain ⟨o0, ho0, his, hinst⟩ := hv.artifactsMatch idx
      cases o0 with
      | none =>
        left
        refine ⟨ho0, ?_⟩
        cases ha : k'.artifactOf (UInt32.ofNat idx.val) with
        | none => rfl
        | some _ => change kFl.artifactOf (UInt32.ofNat idx.val) = some _ at ha; rw [ha] at his; simp at his
      | some rawArt =>
        right
        cases ha : k'.artifactOf (UInt32.ofNat idx.val) with
        | none => change kFl.artifactOf (UInt32.ofNat idx.val) = none at ha; rw [ha] at his; simp at his
        | some art =>
          obtain ⟨a1, a2, a3, a4, a5, ⟨cnt, c1, c2, c3, c4, c5, c6⟩, tbl, ns, ls, ts, br, b1, b2, b3, b4, b5⟩ :=
            hinst rawArt art rfl ha
          exact ⟨rawArt, art, ho0, rfl, a1, a2, a3, a4, a5,
            ⟨cnt, c1, c2,
              fun i nm hi hnm => let ⟨h, hh, hd⟩ := c3 i nm hi hnm; ⟨h, hh, hd.mono hExtF⟩,
              fun i h hh => let ⟨nm, hnm, hd, hlt⟩ := c4 i h hh; ⟨nm, hnm, hd.mono hExtF, by rw [hnamesEq]; exact hlt⟩,
              fun i h hh => by rw [hnamesEq]; exact c5 i h hh,
              fun i h poly hh => by rw [htEq]; exact c6 i h poly hh⟩,
            tbl, ns, ls, ts, br, b1, by rw [hnamesEq]; exact b2, b3,
            fun r hr ru hru => by
              obtain ⟨h, d, d1, d2, d3, od, hod1, hod2⟩ := b4 r hr ru hru
              exact ⟨h, d, d1, d2, d3, od, by rw [hlookCopOf]; exact hod1, hod2⟩,
            by rw [htEq]; exact b5⟩
    registryMatch := by
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, _⟩ := hv.registryMatch
      rw [hkv] at r5; simp only [Option.isSome_some, ↓reduceIte] at r5
      rw [hviewsBase.1, hviewsBase.2.1, hviewsBase.2.2.1, hviewsBase.2.2.2.1, hlenArt, hlenMod]
      refine ⟨r1, r2, r3, r4, r5,
        fun idx => by simp only [hlookMod]; exact (r6 idx).trans (hmodDom idx),
        fun idx₁ idx₂ ord₁ ord₂ h1 h2 => by
          rw [hlookMod] at h1 h2
          have ⟨h12, hinc⟩ := r7 idx₁ idx₂ ord₁ ord₂ h1 h2
          exact ⟨h12, by rw [hincEq]; exact hinc.trans (hcloAgree idx₁ idx₂)⟩,
        fun idx ord art h1 h2 => by
          rw [hlookMod] at h1
          obtain ⟨rawNm, hget, hutf, hord⟩ := r8 idx ord art h1 h2
          exact ⟨rawNm, hget, hutf, by rw [hlookOrd]; exact hord⟩⟩
    ownersMatch := by
      rw [hUnownedEq]
      refine ⟨hv.ownersMatch.1, fun h raw r hr2 hden => ?_⟩
      -- Get original row in `sFl` with the same name `r.name`
      have hrawNm : raw.«name» = h := hrowsOut.names h raw hr2
      obtain ⟨raw0, hrow0, r0, hden0, hr0Nm⟩ : ∃ raw0, rows h = some raw0 ∧
          ∃ r0, DenotesRow sFl raw0 r0 ∧ r0.name = r.name := by
        rw [hrows2Def] at hr2
        by_cases hmem : ∃ d ∈ sFl.views.partial_definitions.val, d.«name» = h
        · obtain ⟨d, hd, hdeq⟩ := hmem
          subst hdeq
          rw [unmaskedRows_of_mem hndPds hd] at hr2
          have hreq : raw = d := (Option.some.inj hr2).symm; subst raw
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
          have hlt : i < kFl.masked.length := hv.maskedExact.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
          obtain ⟨_, d', hrow', _⟩ := List.Forall₂.getElem? hv.maskedExact hi (List.getElem?_eq_getElem hlt)
          obtain ⟨r0, _, hden0⟩ := hv.effectiveBackward d.«name» d' hrow'
          have hd'Nm : d'.«name» = d.«name» := hrowNames d.«name» d' hrow'
          exact ⟨d', hrow', r0, hden0, DenotesName.functional (hd'Nm ▸ hden0.«name») ((hden.«name»).mono hExtB)⟩
        · push Not at hmem
          rw [unmaskedRows_of_not_mem hmem] at hr2
          exact ⟨raw, hr2, r, hden.mono hExtB, rfl⟩
      obtain ⟨o, hownO, hnoneO, hsomeO⟩ := hv.ownersMatch.2 h raw0 r0 hrow0 hden0
      rw [(hlookOm h).1]
      refine ⟨o, hownO, by rw [← hr0Nm]; exact hnoneO, fun ord ho => ?_⟩
      obtain ⟨idx, hidxMod, hidxOwn⟩ := hsomeO ord ho
      exact ⟨idx, by rw [hlookMod]; exact hidxMod, by rw [← hr0Nm]; exact hidxOwn⟩
    effectiveForward := heffBack
    effectiveBackward := heffFwd
    fixedUnrelocated := hv.fixedUnrelocated
    writerDisplay := fun h d cn hr2 hden hown fn hfn hcopy => by
      have hout : ∀ d0 ∈ sFl.views.partial_definitions.val, d0.«name» ≠ h := by
        intro d0 hd0 heq
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd0
        have hlt : i < kFl.masked.length := hv.maskedExact.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
        let m := kFl.masked[i]'hlt
        obtain ⟨_, _, _, hdenNm, _⟩ := List.Forall₂.getElem? hv.maskedExact hi (List.getElem?_eq_getElem hlt)
        rw [heq] at hdenNm
        have hcnEq : m.actualName = cn := DenotesName.functional hdenNm (hden.mono hExtB)
        have hneOwn := hv.maskOwners m (List.getElem_mem hlt)
        rw [hcnEq] at hneOwn
        exact hneOwn hown
      rw [hrows2Def, unmaskedRows_of_not_mem hout] at hr2
      obtain ⟨disp, hcop, hdenD⟩ := hv.writerDisplay h d cn hr2 (hden.mono hExtB)
        hown fn hfn hcopy
      exact ⟨disp, by rw [hlookCopOf]; exact hcop, hdenD.mono hExtF⟩
    viewsBases := ⟨by rw [hviewsBase.1]; exact hv.viewsBases.1, by rw [hviewsBase.2.1]; exact hv.viewsBases.2⟩
    localFlatNone := hlocFlat
    copyMapsUnpacked := ⟨hmintFlat, hcopOfFlat.trans hv.copyOfFlatNone⟩
    nativeIndicesFlatNone := by rw [hviewsBase.2.2.2.2.2.1]; exact hv.nativeIndicesFlatNone
    ordinalsByNameFlatNone := hordFlat.trans hv.ordinalsByNameFlatNone
    identitiesFlatOK := by rw [hviewsBase.2.2.2.1]; exact hv.identitiesFlatOK
    closureSupport := fun idx₁ ord₁ ord₂ h1 hinc => by
      rw [hlookMod] at h1; rw [hincEq] at hinc
      obtain ⟨idx₂, h2, hclo⟩ := hv.closureSupport idx₁ ord₁ ord₂ h1 hinc
      exact ⟨idx₂, by rw [hlookMod]; exact h2, (hcloAgree idx₁ idx₂).mp hclo⟩
    copyOfPlacement := fun c disp h => by
      rw [hlookCopOf] at h
      obtain ⟨hc, hd, cn, dn, hcn, hdn, hp⟩ := hv.copyOfPlacement c disp h
      exact ⟨by rw [hnamesEq]; exact hc, by rw [hnamesEq]; exact hd, cn, dn, hcn.mono hExtF, hdn.mono hExtF, hp⟩
    copyOfInstalled := fun c disp h => by
      rw [hlookCopOf] at h
      exact (hdomSame c).mpr (hv.copyOfInstalled c disp h)
    mintedEmpty := hmintEmpty
    pendingName := fun idx ord hidx hmod => by
      rw [hlookMod] at hmod
      obtain ⟨rawNm, hget, hutf, hord⟩ := hv.registryMatch.2.2.2.2.2.2.2.2 v M.name idx ord hkv
        (hvMod ▸ hnative) (hidx.trans hvMod.symm) hmod
      exact ⟨rawNm, by rw [hviewsBase.1]; exact hget, hutf, by rw [hlookOrd]; exact hord⟩ },
  { rootViewEq := hrootViewEq
    jobsEmpty := hjobsEmpty
    dirImportsEmpty := hdirOut
    blocksEmpty := hblkOut
    partialEmpty := hpdsOut
    localEmpty := hlocEmpty
    copiesRouting := fun disp cs h c hc => by
      rw [hlookCop] at h
      obtain ⟨hlt, hsrc⟩ := hv.copiesRouting disp cs h c hc
      exact ⟨by rw [hnamesEq]; exact hlt, hsrc.elim Or.inl (fun hco => Or.inr (by rw [hlookCopOf]; exact hco))⟩
    quotientDisplay := fun h raw r qk fam eqName hr2 hden hkind hne => by
      dsimp only at hr2
      -- Quotient row cannot be masked (`partialFlag = false`!)
      have hout : ∀ d ∈ sFl.views.partial_definitions.val, d.«name» ≠ h := by
        intro d hd heq
        rw [hrows2Def, ← heq, unmaskedRows_of_mem hndPds hd] at hr2
        have hreq : raw = d := (Option.some.inj hr2).symm; subst raw
        have hp := (hv.maskedDeclOK d hd).plain
        cases hkRaw : d.kind <;> rw [hkRaw] at hp
        · have hkDen := hden.kind; rw [hkRaw, hkind] at hkDen; simp [DenotesKind] at hkDen
        · have hkDen := hden.kind; rw [hkRaw, hkind] at hkDen; simp [DenotesKind] at hkDen
        · have hkDen := hden.kind; rw [hkRaw, hkind] at hkDen; simp [DenotesKind] at hkDen
        · exact hp.elim
        · exact hp.elim
        · exact hp.elim
        · exact hp.elim
      rw [hrows2Def, unmaskedRows_of_not_mem hout] at hr2
      rcases hv.quotientDisplay h raw r qk fam eqName hr2 (hden.mono hExtB) hkind hne with
        ⟨h1, hnoCop⟩ | ⟨disp, cs, hd, hcop, hmem⟩
      · exact Or.inl ⟨h1.mono hExtF, fun cs hcs => hnoCop cs (by rw [← hlookCop]; exact hcs)⟩
      · exact Or.inr ⟨disp, cs, hd.mono hExtF, by rw [hlookCop]; exact hcop, hmem⟩
    quotientCopyOwners := ⟨
      fun key cs hcs => by
        rw [hlookCop] at hcs
        obtain ⟨hb, dn, hdn, hnr⟩ := hv.quotientCopyOwners.1 key cs hcs
        refine ⟨by rw [hnamesEq]; exact hb, dn, hdn.mono hExtF, fun hr qk hne hdnEq => ?_⟩
        rcases hnr (hrootEq ▸ hr) qk hne hdnEq with hdom | hown
        · exact Or.inl ((hdomSame key).mpr hdom)
        · exact Or.inr hown,
      fun hr disp actual qk hco hne hdn => by
        rw [hlookCopOf] at hco
        rcases hv.quotientCopyOwners.2 (hrootEq ▸ hr) disp actual qk hco hne (hdn.mono hExtB) with
          hdom | hown
        · exact Or.inl ((hdomSame disp).mpr hdom)
        · exact Or.inr hown⟩
    eqCopyIsEqName := fun c disp cn hco hdd hdc => by
      rw [hlookCopOf] at hco
      exact hv.eqCopyIsEqName c disp cn hco (hdd.mono hExtB) (hdc.mono hExtB)
    anonNotCopied := fun disp actual hco hne hdn => by
      rw [hlookCopOf] at hco
      exact hv.anonNotCopied disp actual hco hne (hdn.mono hExtB)
    repeatedFlatOK := by rw [hviewsBase.2.2.2.2.2.2]; exact hv.repeatedFlatOK
    copiesRepeated := fun d cs hcs => by
      rw [hlookCop] at hcs
      rw [hviewsBase.2.2.2.2.2.2]
      exact hv.copiesRepeated d cs hcs
    declarationCounts := by
      obtain ⟨nd, no, hndL, hnoL, hndVal, hle⟩ := hv.declarationCounts
      have heffLen : k'.effectiveRows.length = kFl.effectiveRows.length := by
        simp only [k', Model.KM.effectiveRows, Model.KM.toK, List.length_map]
      refine ⟨nd, no, by rw [hlenDecls]; exact hndL, ?_, by rw [heffLen]; exact hndVal, hle⟩
      unfold storage.packed.OwnerMap.impl.len at hnoL ⊢
      rw [huOm]; exact hnoL
    ownerSupport := fun h hr2 => by
      dsimp only at hr2
      rw [huOm]
      apply hv.ownerSupport h
      cases h0 : rows h with
      | none => rfl
      | some d =>
        have hsome := (hdomSame h).mpr (by simp [h0])
        rw [hr2] at hsome; cases hsome
    copyRoutesDistinct := fun c disp h => by
      rw [hlookCopOf] at h; exact hv.copyRoutesDistinct c disp h
    modulesAgree := hlookMod
    ordinalsAgree := hlookOrd
    namesEq := hviewsBase.1
    copyOfAgree := hlookCopOf
    artifactsFlatEq := hartFlat
    arenasBack := hExtB }⟩

private theorem repViewsCloseInput_of_views
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {v : Model.View}
    {rows : U32 → Option env.Decl} (hv : RepViews s k rows)
    (hnative : k.nativeNameOf M.index = some M.name)
    (hkv : k.view = some v) (hvMod : v.module = M.index) :
    RepViewsCloseInput s k M rows :=
  { rootEq := hv.rootEq
    nativesByIdx := hv.nativesByIdx
    nativesValid := hv.nativesValid
    nativesByName := hv.nativesByName
    artifactsMatch := hv.artifactsMatch
    registryMatch := hv.registryMatch
    ownersMatch := hv.ownersMatch
    effectiveForward := hv.effectiveForward
    effectiveBackward := hv.effectiveBackward
    maskedExact := hv.maskedExact
    maskedNodup := hv.maskedNodup
    maskedDeclOK := hv.maskedDeclOK
    maskOwners := fun m hm => hvMod ▸ hv.maskOwners v hkv m hm
    fixedUnrelocated := hv.fixedUnrelocated
    writerDisplay := hvMod ▸ hv.writerDisplay v hkv (by rw [hvMod, hnative]; rfl)
    viewsBases := hv.viewsBases
    copyOfFlatNone := hv.copyMapsUnpacked.2
    nativeIndicesFlatNone := hv.nativeIndicesFlatNone
    ordinalsByNameFlatNone := hv.ordinalsByNameFlatNone
    identitiesFlatOK := hv.identitiesFlatOK
    closureSupport := hv.closureSupport
    copyOfPlacement := hv.displayRouting.1
    copiesRouting := hv.displayRouting.2.2.2
    copyOfInstalled := hv.copyOfInstalled
    quotientDisplay := hv.quotientDisplay
    quotientCopyOwners := ⟨hv.quotientCopyOwners.1, fun hr disp actual qk hco =>
      hv.quotientCopyOwners.2 hr disp actual qk (.inr (.inr hco))⟩
    eqCopyIsEqName := fun c disp cn hco => hv.eqCopyIsEqName c disp cn (.inl hco)
    anonNotCopied := fun disp actual hco => hv.anonNotCopied disp actual (.inr (.inr hco))
    repeatedFlatOK := hv.repeatedFlatOK
    copiesRepeated := hv.copiesRepeated
    declarationCounts := hv.declarationCounts
    ownerSupport := hv.ownerSupport
    copyRoutesDistinct := hv.copyRoutesDistinct.1 }

private theorem repMarks_commit_close
    {sFl s2 sOut : parse.Input} {kFl : Model.KM} {g : RepGhost} {ctr : Nat}
    {cp : parse.transaction.Checkpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {rows2 : U32 → Option env.Decl}
    {mMod mCopOf : storage.Map U32 U32}
    {mOrd : storage.Map (alloc.sync.Arc Str) U32}
    {mArt : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {mCop : storage.Map U32 (alloc.vec.Vec U32)}
    {om : storage.packed.OwnerMap}
    (hmFl : RepMarksM sFl kFl g ctr)
    (hkMarks : kFl.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (tailInactive : ∀ m ∈ mOut :: ms, m.view = none) (hmCp : smIn.cp = cp)
    (ht2 : s2.t = sFl.t) (htEq : sOut.t = sFl.t)
    (hnd2 : EnvNonDeclEq s2.env sFl.env)
    (he5Eq : sOut.env = { s2.env with
      decls := { s2.env.decls with undo := sOut.env.decls.undo }
      name_map := { s2.env.name_map with undo := sOut.env.name_map.undo }
      name_intern := { s2.env.name_intern with undo := sOut.env.name_intern.undo } })
    (hjourEnv : EnvJournaled sOut.env ((smOut :: srest).reverse.map (·.e0)))
    (him : parse.IndexMap.commit sFl.names = .ok sOut.names)
    (him1 : parse.IndexMap.commit sFl.levels = .ok sOut.levels)
    (him2 : parse.IndexMap.commit sFl.exprs = .ok sOut.exprs)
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
    (hviewsField : sOut.views.modules = mMod ∧ sOut.views.ordinals_by_name = mOrd ∧
      sOut.views.artifacts = mArt ∧ sOut.views.owners = om ∧
      sOut.views.copies = mCop ∧ sOut.views.copy_of = mCopOf ∧
      sOut.views.names = sFl.views.names ∧ sOut.views.closures = sFl.views.closures ∧
      sOut.views.parents = sFl.views.parents ∧ sOut.views.identities = sFl.views.identities ∧
      sOut.views.repeated = sFl.views.repeated ∧
      sOut.views.native_modules = sFl.views.native_modules ∧
      sOut.views.native_indices = sFl.views.native_indices ∧
      sOut.views.current = none ∧ sOut.views.installed_blocks.val = [])
    (htx : sOut.transaction = cp.parent)
    (hdepUndo : sOut.dependency_undo = sFl.dependency_undo)
    (hdepFalse : ∀ j, memoFlag sOut.dependencies j = false)
    (hconst : sOut.base_verdicts = sFl.base_verdicts ∧ sOut.root = sFl.root ∧ sOut.threads = sFl.threads) :
    RepMarksM sOut { kFl with view := none, masked := [], marks := mOut :: ms }
      ⟨rows2, (smOut :: srest).map EnterViewProof.clearMarkDeps⟩ ctr := by
  let tailG := smOut :: srest
  let tailK := mOut :: ms
  have htailViewNone : ∀ (i : Nat) (mk' : Model.Mark), tailK[i]? = some mk' → mk'.view = none :=
    fun _ _ found => tailInactive _ (List.mem_of_getElem? found)
  have htailCurNone : ∀ m' ∈ tailG, m'.inpC.views.current = none ∧ m'.inpC.views.installed_blocks.val = [] := by
    intro m' hm'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm'
    have hlt : i < tailG.length := (List.getElem?_eq_some_iff.mp hi).1
    have hlenEq : tailG.length = tailK.length := by
      have := hmFl.model.lenEq; rw [hgMarks, hkMarks] at this; exact Nat.succ.inj this
    have hltK : i < tailK.length := hlenEq ▸ hlt
    let mk' := tailK[i]'hltK
    have hmkAt : tailK[i]? = some mk' := List.getElem?_eq_getElem hltK
    have hmkNone : mk'.view = none := htailViewNone i mk' hmkAt
    obtain ⟨hiso, hrv⟩ := hmFl.markViews (i + 1) m' mk' (by rw [hgMarks]; exact hi) (by rw [hkMarks]; exact hmkAt)
    have hcurEq : m'.cp.views.current = m'.inpC.views.current :=
      (hmFl.mark (i + 1) m' (by rw [hgMarks]; exact hi)).viewsMark.2.2.2.1
    have hcurNone : m'.inpC.views.current = none := by
      rw [hmkNone, hcurEq] at hiso
      cases hc : m'.inpC.views.current with
      | none => rfl
      | some _ => rw [hc] at hiso; cases hiso
    have hblksNil : m'.inpC.views.installed_blocks.val = [] :=
      (hrv.viewMatch.2.1 hmkNone).2
    exact ⟨hcurNone, hblksNil⟩
  have hpar : cp.parent = some smOut.cp.owner := by
    have := hmFl.parents 0 smIn (by rw [hgMarks]; rfl)
    rw [hmCp] at this
    rw [this, hgMarks]; rfl
  have hownJ : ModuleCodec.OwnerJournaled sFl.views.owners
      (tailG.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) ++
        [ModuleCodec.ownerSnapshot smIn.inpC.views.owners]) := by
    have := hmFl.ownerUndo.1
    rw [hgMarks] at this
    simpa only [tailG, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using this
  obtain ⟨hownJ', -, hownBase⟩ := ModuleCodec.owner_journal_commit hownJ hom
  have hchain := hmFl.chain
  have hnchain := hmFl.nameChain
  have hvchain := hmFl.viewChain
  rw [hgMarks] at hchain hnchain hvchain
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hchain hnchain hvchain
  refine {
    mark := fun i m' hi => by
      simp only [List.getElem?_map] at hi
      cases h0 : tailG[i]? with
      | none => rw [h0] at hi; cases hi
      | some m0 =>
        rw [h0] at hi; cases Option.some.inj hi
        have hm0 := hmFl.mark (i + 1) m0 (by rw [hgMarks]; exact h0)
        rw [hgMarks] at hm0
        rw [show (smIn :: tailG).length - 1 - (i + 1) = (tailG.map EnterViewProof.clearMarkDeps).length - 1 - i by
          simp only [List.length_cons, List.length_map]; omega] at hm0
        exact EnterViewProof.markOKM_clearMarkDeps hm0
    readers := by
      have hr := hmFl.readers; rw [hgMarks] at hr
      simp only [List.length_map]
      exact ⟨indexIdle_commit hr.1 him, indexIdle_commit hr.2.1 him1, indexIdle_commit hr.2.2 him2⟩
    transaction := by
      rw [htx, hpar]; rfl
    parents := fun i m' hi => by
      simp only [List.getElem?_map] at hi ⊢
      cases h0 : tailG[i]? with
      | none => rw [h0] at hi; cases hi
      | some m0 =>
        rw [h0] at hi; cases Option.some.inj hi
        have hp := hmFl.parents (i + 1) m0 (by rw [hgMarks]; exact h0)
        rw [hgMarks] at hp
        dsimp only [EnterViewProof.clearMarkDeps]
        rw [hp]
        change Option.map (fun x => x.cp.owner) tailG[i + 1]? = _
        cases tailG[i + 1]? <;> rfl
    owners := by
      have ho := hmFl.owners; rw [hgMarks] at ho
      have hmap : (tailG.map EnterViewProof.clearMarkDeps).map (·.cp.owner) = tailG.map (·.cp.owner) := by
        simp [List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      refine ⟨hmap ▸ (List.nodup_cons.mp ho.1).2, fun m' hm' => ?_⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      exact ho.2 m0 (List.mem_cons_of_mem _ hm0)
    journaled := by
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (·.e0) = tailG.reverse.map (·.e0) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev]; exact hjourEnv
    modules := by
      have hvc := viewMapJournaled_commit (hgMarks ▸ hmFl.modules)
        (by rw [← hviewsField.1] at hmMod; exact hmMod)
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (fun m => mapSnap m.inpC.views.modules) =
          tailG.reverse.map (fun m => mapSnap m.inpC.views.modules) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      exact ⟨by rw [hrev]; exact hvc.1, fun m' hm' => by
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'; exact hvc.2 m0 hm0⟩
    ordinals := by
      have hvc := viewMapJournaled_commit (hgMarks ▸ hmFl.ordinals)
        (by rw [← hviewsField.2.1] at hmOrd; exact hmOrd)
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (fun m => mapSnap m.inpC.views.ordinals_by_name) =
          tailG.reverse.map (fun m => mapSnap m.inpC.views.ordinals_by_name) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      exact ⟨by rw [hrev]; exact hvc.1, fun m' hm' => by
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'; exact hvc.2 m0 hm0⟩
    artifacts := by
      have hvc := viewMapJournaled_commit (hgMarks ▸ hmFl.artifacts)
        (by rw [← hviewsField.2.2.1] at hmArt; exact hmArt)
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (fun m => mapSnap m.inpC.views.artifacts) =
          tailG.reverse.map (fun m => mapSnap m.inpC.views.artifacts) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      exact ⟨by rw [hrev]; exact hvc.1, fun m' hm' => by
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'; exact hvc.2 m0 hm0⟩
    copies := by
      have hvc := viewMapJournaled_commit (hgMarks ▸ hmFl.copies)
        (by rw [← hviewsField.2.2.2.2.1] at hmCop; exact hmCop)
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (fun m => mapSnap m.inpC.views.copies) =
          tailG.reverse.map (fun m => mapSnap m.inpC.views.copies) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      exact ⟨by rw [hrev]; exact hvc.1, fun m' hm' => by
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'; exact hvc.2 m0 hm0⟩
    copyOf := by
      have hvc := viewMapJournaled_commit (hgMarks ▸ hmFl.copyOf)
        (by rw [← hviewsField.2.2.2.2.2.1] at hmCopOf; exact hmCopOf)
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (fun m => mapSnap m.inpC.views.copy_of) =
          tailG.reverse.map (fun m => mapSnap m.inpC.views.copy_of) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      exact ⟨by rw [hrev]; exact hvc.1, fun m' hm' => by
        obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'; exact hvc.2 m0 hm0⟩
    ownerUndo := by
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map
          (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) =
          tailG.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) := by
        simp [List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hviewsField.2.2.2.1, hrev]
      refine ⟨hownJ', fun m' hm' => ?_, fun hemp => by simp at hemp⟩
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      exact hownBase.trans (hmFl.ownerUndo.2.1 m0 (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm0))
    repeatedWF := by rw [hviewsField.2.2.2.2.2.2.2.2.2.2.1]; exact hmFl.repeatedWF
    parentsIdentitiesWF := by
      rw [hviewsField.2.2.2.2.2.2.2.2.1, hviewsField.2.2.2.2.2.2.2.2.2.1]; exact hmFl.parentsIdentitiesWF
    viewChain := by
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (·.inpC.views) =
          srest.reverse.map (·.inpC.views) ++ [smOut.inpC.views] := by
        simp [tailG, List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev]
      rw [List.append_assoc, List.pairwise_append] at hvchain
      rw [List.pairwise_append]
      refine ⟨hvchain.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have h0 := hvchain.2.2 a ha sFl.views (by simp)
      have haTail : a ∈ tailG.reverse.map (·.inpC.views) := by
        simpa [tailG, List.reverse_cons, List.map_append] using ha
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp haTail
      obtain ⟨hcur0, hblk0⟩ := htailCurNone m0 (List.mem_reverse.mp hm0)
      refine ⟨h0.lengths,
        by rw [hviewsField.2.2.2.2.2.2.2.1]; exact h0.closures,
        by rw [hviewsField.2.2.2.2.2.2.1]; exact h0.names,
        by rw [hviewsField.2.2.2.2.2.2.2.2.1]; exact h0.parents,
        by rw [hviewsField.2.2.2.2.2.2.2.2.2.1]; exact h0.identities,
        by rw [hviewsField.2.2.2.2.2.2.2.2.2.2.1]; exact h0.repeated,
        by rw [hviewsField.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hblk0]; simp,
        fun hact => by rw [hcur0] at hact; cases hact⟩
    chain := by
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (·.inpC.t) =
          srest.reverse.map (·.inpC.t) ++ [smOut.inpC.t] := by
        simp [tailG, List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev, htEq]
      exact pairwise_drop_mid hchain (fun _ h => h)
    nameChain := by
      have hrev : (tailG.map EnterViewProof.clearMarkDeps).reverse.map (·.inpC.env) =
          srest.reverse.map (·.inpC.env) ++ [smOut.inpC.env] := by
        simp [tailG, List.map_reverse, List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hrev]
      exact pairwise_drop_mid hnchain (fun a ha =>
        ⟨by show arenaVals a.names <+: arenaVals sOut.env.names; rw [he5Eq]; exact hnd2.1 ▸ ha.1,
         by show arenaVals a.name_keys <+: arenaVals sOut.env.name_keys; rw [he5Eq]; exact hnd2.2.2.1 ▸ ha.2⟩)
    depUndo := fun m' hm' => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      refine ⟨by rw [hdepUndo]; exact (hmFl.depUndo m0 (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm0)).1,
        fun j => by dsimp only [EnterViewProof.clearMarkDeps]; rw [EnterViewProof.memoFlag_clear_pages, hdepFalse j]; rfl⟩
    outermost := fun hemp => by simp at hemp
    depUndoDesc := by
      have hd := hmFl.depUndoDesc; rw [hgMarks] at hd
      have hmap : (tailG.map EnterViewProof.clearMarkDeps).map (·.cp.dependency_undo.val) =
          tailG.map (·.cp.dependency_undo.val) := by
        simp [List.map_map, Function.comp_def, EnterViewProof.clearMarkDeps]
      rw [hmap]; exact (List.pairwise_cons.mp hd).2
    outermostUndo := fun m' hlast => by
      simp only [List.getLast?_map] at hlast
      cases h0 : tailG.getLast? with
      | none => rw [h0] at hlast; cases hlast
      | some m0 =>
        rw [h0] at hlast; cases Option.some.inj hlast
        exact hmFl.outermostUndo m0 (by rw [hgMarks, List.getLast?_cons_cons]; exact h0)
    constant := fun m' hm' => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      rw [hconst.1, hconst.2.1, hconst.2.2]
      exact hmFl.constant m0 (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm0)
    natives := fun m' hm' => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      rw [hviewsField.2.2.2.2.2.2.2.2.2.2.2.1, hviewsField.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact hmFl.natives m0 (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm0)
    savedBaseLen := fun m' hm' => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      rw [htEq]; exact hmFl.savedBaseLen m0 (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm0)
    savedPackedHints := fun m' hm' => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      rw [htEq]; exact hmFl.savedPackedHints m0 (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm0)
    savedBaseImage := fun m' hm' img hi => by
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm'
      have hsb2 := EnterViewProof.singleBaseImage_transport
        (hmFl.savedBaseImage m0 (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm0) img hi) ht2 hnd2
      unfold SingleBaseImage at hsb2 ⊢
      rw [htEq, ← ht2, he5Eq]; exact hsb2
    model := by
      have hmTail := repMarksModelM_tail_clearDeps (rows' := rows2) hmFl.model hkMarks hgMarks
      exact RepMarksModelM.of_same_entries_marks hmTail rfl rfl rfl
    markViews := fun i m' mk' hm' hmk' => by
      simp only [List.getElem?_map] at hm'
      cases h0 : tailG[i]? with
      | none => rw [h0] at hm'; cases hm'
      | some m0 =>
        rw [h0] at hm'; cases Option.some.inj hm'
        obtain ⟨hiso, hrv⟩ := hmFl.markViews (i + 1) m0 mk' (by rw [hgMarks]; exact h0) (by rw [hkMarks]; exact hmk')
        refine ⟨hiso, ?_⟩
        have h1 := repViews_same_marks_failed (mks := mOut :: ms) (fl := kFl.failed) hrv
        exact EnterViewProof.repViews_clearMarkDeps h1
    rootView := fun i m' mk' _ hmk' hv => by
      rw [htailViewNone i mk' hmk'] at hv; cases hv }

/-- Cache data read between the empty-queue flush and the context refresh at module close. -/
structure ModuleCloseCaches (s : parse.Input) (g : RepGhost) : Prop where
  context : ContextWellFormed s
  declsClosed : DeclsClosed s.t s.env
  rollback : RepCachesFailed s
  packageHolder : HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2
  pool : ∀ st ∈ s.stores.val, StorePoolEntryOK s g.rows st
  poolPhys : ∀ st ∈ s.stores.val, StorePhysOK st s.t.scope s.env.names
  entry : EntryPhys s
  fingerprints : FingerprintsValidFor s s.fingerprints

private theorem ModuleCloseCaches.of_caches {s : parse.Input} {g : RepGhost}
    (caches : RepCaches s g) : ModuleCloseCaches s g :=
  ⟨.of_cached caches.cached, caches.declsClosed, ⟨caches.baseHolder, caches.constant⟩,
    caches.packageHolder, caches.pool, caches.poolPhys, caches.entry, caches.fingerprints⟩

private theorem repCaches_commit_close
    {sFl s2 sOut : parse.Input} {g : RepGhost}
    {rows2 : U32 → Option env.Decl} {marks' : List SavedMark}
    (packedFl : RepPacked sFl g.rows) (cachesFl : ModuleCloseCaches sFl g)
    (htEq : sOut.t = sFl.t)
    (hnd2 : EnvNonDeclEq s2.env sFl.env)
    (hag5 : EnvAgrees sOut.env s2.env)
    (hnamesOut : sOut.env.names = sFl.env.names)
    (hkeysOut : sOut.env.name_keys = sFl.env.name_keys)
    (hrowsOut : EnvRows sOut.env rows2)
    (hdomSame : ∀ h, (rows2 h).isSome ↔ (g.rows h).isSome)
    (hkept2 : RowsKept sFl.env s2.env)
    (hdcOut : DeclsClosed sFl.t sOut.env)
    (hjobsEmpty : sOut.jobs.val = [])
    (him : parse.IndexMap.commit sFl.names = .ok sOut.names)
    (him1 : parse.IndexMap.commit sFl.levels = .ok sOut.levels)
    (him2 : parse.IndexMap.commit sFl.exprs = .ok sOut.exprs)
    (hrecFalse : sOut.recording_deps = false)
    (hdepFalse : ∀ j, memoFlag sOut.dependencies j = false)
    (hstrFalse : sOut.string_package = false)
    (hcachedOut : CachedContextOK sOut)
    (hgenLe : sFl.generations.val ≤ sOut.generations.val)
    (hpoolCompat :
      (EnvAgrees sOut.env sFl.env ∧ sOut.env.checking_cache = sFl.env.checking_cache ∧
        (∀ ctx, EnvOK sFl.t sFl.env ctx g.rows → EnvOK sFl.t sOut.env ctx rows2) ∧
        (sOut.context = sFl.context ∨ sFl.generations.val < sOut.context.generation.val)) ∨
      sFl.generations.val < sOut.context.generation.val)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner sOut.views.owners n =
        storage.packed.OwnerMap.owner sFl.views.owners n ∧
      storage.packed.OwnerMap.declaration_row sOut.views.owners n =
        storage.packed.OwnerMap.declaration_row sFl.views.owners n)
    (hbaseEq : sOut.views.base = sFl.views.base)
    (hidEq : sOut.views.identities = sFl.views.identities)
    (hfieldsSame : sOut.stores = sFl.stores ∧ sOut.package_verdicts = sFl.package_verdicts ∧
      sOut.base_verdicts = sFl.base_verdicts ∧ sOut.fingerprints = sFl.fingerprints ∧
      sOut.clique = sFl.clique ∧ sOut.env.written = sFl.env.written) :
    RepCaches sOut ⟨rows2, marks'⟩ := by
  have hc := cachesFl
  have p := packedFl
  have hHold : ∀ {hs vs}, HolderOK sFl.t sFl.env hs vs → HolderOK sOut.t sOut.env hs vs := by
    intro hs vs hh
    have h1 := EnterViewProof.holderOK_transport hh hnd2 hkept2
    have hwN2 : ArenaWF s2.env.names := by rw [hnd2.1]; exact p.keys.keys.tables.1
    have hwK2 : ArenaWF s2.env.name_keys := by rw [hnd2.2.2.1]; exact p.keys.keys.tables.2.1
    have hwNOut : ArenaWF sOut.env.names := by rw [hnamesOut]; exact p.keys.keys.tables.1
    have hwKOut : ArenaWF sOut.env.name_keys := by rw [hkeysOut]; exact p.keys.keys.tables.2.1
    rw [htEq]
    exact Layered.Session.HolderOK.agree h1 (TermArenasExtend.refl _) (fun _ _ x => x) hag5 hwN2 hwNOut hwK2 hwKOut
  have hfpAgree : FingerprintsAgree sFl sOut := by
    refine ⟨by rw [htEq]; exact fun _ _ h => h,
      by rw [htEq]; exact fun _ _ h => h,
      fun n k hk => by unfold env.Environment.name_key at hk ⊢; rw [hkeysOut]; exact hk,
      fun n d hd => ?_⟩
    unfold parse.views.Input.declaration_identity at hd ⊢
    rw [(hlookOm n).2]
    obtain ⟨o, ho, hd⟩ := bind_eq_ok hd
    rw [ho, bind_ok]
    cases o with
    | none =>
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
            PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord sOut.env.decls n = .ok b := by
          unfold storage.Map.contains_key at hb ⊢
          have hpMap : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
              U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
              (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
              sFl.env.decls n = .ok (g.rows n) := p.envRows.map n
          have hoMap : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
              U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
              (core.borrow.Borrow.Blanket U32) PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
              sOut.env.decls n = .ok (rows2 n) := hrowsOut.map n
          rw [hpMap, bind_ok] at hb
          rw [hoMap, bind_ok]
          have heq : (rows2 n).isSome = (g.rows n).isSome := by
            cases h1 : (g.rows n).isSome <;> cases h2 : (rows2 n).isSome <;> simp_all
          simpa only [core.option.Option.is_some, heq] using hb
        rw [hb', bind_ok]; exact hd
    | some _ =>
      rw [hidEq]; exact hd
  have hT := hc.entry.1.1
  have hxK : ArenaExtends sFl.env.name_keys sOut.env.name_keys := fun i x h => by rw [hkeysOut]; exact h
  refine {
    cached := hcachedOut
    packageHolder := by rw [hfieldsSame.2.1]; exact hHold hc.packageHolder
    baseHolder := by rw [hfieldsSame.2.2.1]; exact hHold hc.rollback.baseHolder
    pool := fun st hst => by
      rw [hfieldsSame.1] at hst
      rcases hc.pool st hst with ⟨hg0, hh, hall⟩ | ⟨tag, hg0, hl0, hle, hh, hnb, hread⟩
      · exact .inl ⟨hg0, hHold hh, hall⟩
      · refine .inr ⟨tag, hg0, hl0, le_trans hle hgenLe, hHold hh,
          fun n hn => by rw [hnamesOut]; exact hnb n hn,
          fun reader ctx hel htag => ?_⟩
        cases hel with
        | queued hj' => rw [hjobsEmpty] at hj'; cases hj'
        | captured =>
          rcases hpoolCompat with ⟨hag, hcc, heF, hctxEq | hgt⟩ | hgt
          · have hrowsEq : rows2 = g.rows := by
              funext h
              have h1 := hrowsOut.map h
              have h2 := p.envRows.map h
              have h3 := lookupDeclInMap_agree hag h
              rw [h1, h2] at h3
              exact Result.ok_injective h3
            rw [hctxEq] at htag ⊢
            obtain ⟨htag', jobRows, G, hjr, hkn, henv, hsi, hlocs⟩ := hread sFl.env sFl.context .captured htag
            obtain rfl := hjr rfl
            have hwN : ArenaWF sOut.env.names := by rw [hnamesOut]; exact p.keys.keys.tables.1
            have hwK : ArenaWF sOut.env.name_keys := by rw [hkeysOut]; exact p.keys.keys.tables.2.1
            have hsiOut : StoreInv (staticWorld sOut.t sOut.env sFl.context sFl.context.known) G st sOut.env := by
              rw [htEq]
              exact storeInv_staticWorld_agree p.terms.phys.store p.terms.phys.store
                (TermArenasEq.refl _) rfl hag (.inr hcc) p.envRows
                p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK hsi
            refine ⟨htag', rows2, G, fun _ => rfl,
              fun slot text hmem => by rw [resolve_agree hag]; exact hkn slot text hmem,
              by rw [htEq]; exact heF _ henv,
              hsiOut,
              hlocs⟩
          · rw [← htag] at hgt; omega
          · rw [← htag] at hgt; omega
    poolPhys := fun st hst => by
      rw [hfieldsSame.1] at hst
      obtain ⟨hin, hnm⟩ := hc.poolPhys st hst
      exact ⟨by rw [htEq]; exact hin, by rw [hnamesOut]; exact hnm⟩
    entry := ⟨⟨⟨(indexMap_commit_ok_local him hT.1).mono fun _ h => NameOK.mono hxK h,
        by rw [htEq]; exact indexMap_commit_ok_local him1 hT.2.1,
        by rw [htEq]; exact indexMap_commit_ok_local him2 hT.2.2⟩,
      hrecFalse,
      by simp only [Layered.Check.DepClosed, hrecFalse, Bool.false_eq_true, ↓reduceIte]
         exact EnterViewProof.closedB_of_all_false hdepFalse⟩,
      by rw [hfieldsSame.2.2.2.2.1]; exact hc.entry.2⟩
    literals := ⟨(fun h => by rw [hstrFalse] at h; cases h),
      (fun root _ hdm _ => by
        simp only [DepMarked, hrecFalse, Bool.false_eq_true, ↓reduceIte, MarkedB, hdepFalse] at hdm)⟩
    stringPackageSafe := ⟨(fun h => by rw [hstrFalse] at h; cases h),
      (fun _ _ hdm _ => by
        simp only [DepMarked, hrecFalse, Bool.false_eq_true, ↓reduceIte, MarkedB, hdepFalse] at hdm)⟩
    natLitVisible := NatLiteralVisibleOK.of_all_false hrecFalse hdepFalse
    declsClosed := by rw [htEq]; exact hdcOut
    fingerprints := by rw [hfieldsSame.2.2.2.1]; exact FingerprintsValidFor.mono hc.fingerprints hfpAgree
    constant := ⟨hrecFalse, by rw [hfieldsSame.2.2.2.2.2]; exact hc.rollback.constant.2⟩ }

/-- Helper: `refresh_context` only passes `transaction_failed` through untouched on `.ok` runs. -/
private theorem refresh_context_congr_failed_ok {s s' : parse.Input} {force : Bool} (b : Bool)
    (hcall : parse.views.Input.refresh_context s force = .ok s') :
    parse.views.Input.refresh_context { s with transaction_failed := b } force =
      .ok { s' with transaction_failed := b } := by
  have hloop : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (arr res : Array (Option U32) 25#usize),
      parse.views.Input.refresh_context_loop it s arr = .ok res →
      parse.views.Input.refresh_context_loop it { s with transaction_failed := b } arr = .ok res := by
    intro it
    induction hlen : (sliceRest it.iter).length using Nat.strongRecOn generalizing it with
    | ind n ih =>
      intro arr res hl
      rw [parse.views.Input.refresh_context_loop] at hl ⊢
      obtain ⟨⟨o, it1⟩, hnext, hl⟩ := bind_eq_ok hl
      rw [hnext, bind_ok]
      simp only [Std.uncurry_apply_pair] at hl ⊢
      cases o with
      | none => exact hl
      | some idxText =>
        obtain ⟨idx, text⟩ := idxText
        simp only [Std.uncurry_apply_pair] at hl ⊢
        have hsp : parse.views.Input.spelling { s with transaction_failed := b } text =
            parse.views.Input.spelling s text := by
          unfold parse.views.Input.spelling parse.views.ModuleViews.visible parse.views.ModuleViews.includes; rfl
        obtain ⟨o1, ho1, hl⟩ := bind_eq_ok hl
        obtain ⟨arr1, harr1, hl⟩ := bind_eq_ok hl
        rw [hsp, ho1, bind_ok, harr1, bind_ok]
        have hlt : (sliceRest it1.iter).length < (sliceRest it.iter).length := by
          unfold core.iter.adapters.enumerate.IteratorEnumerate.next at hnext
          obtain ⟨⟨o0, iter1⟩, hn0, hnext⟩ := bind_eq_ok hnext
          cases o0 with
          | none =>
            have := (Prod.mk.inj (Result.ok_injective hnext)).1; cases this
          | some _ =>
            obtain ⟨_, _, hnext⟩ := bind_eq_ok hnext
            obtain ⟨_, hit1⟩ := Prod.mk.inj (Result.ok_injective hnext)
            subst hit1
            obtain ⟨ho0, hrest⟩ := slice_next_rest hn0
            cases hsr : sliceRest it.iter with
            | nil => rw [hsr] at ho0; cases ho0
            | cons _ tl => rw [hrest, hsr]; simp
        exact ih _ (by omega) it1 rfl arr1 res hl
  unfold parse.views.Input.refresh_context at hcall ⊢
  simp only [lift, bind_ok, Layered.Check.refreshed_mask_eq] at hcall ⊢
  obtain ⟨sl, hsl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  obtain ⟨names, hnames, hcall⟩ := bind_eq_ok hcall
  rw [hsl, bind_ok, hit, bind_ok, hloop it _ names hnames, bind_ok]
  cases force with
  | true =>
    simp only [↓reduceIte] at hcall ⊢
    obtain ⟨g1, hg1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨c, hc, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    rw [hg1, bind_ok, hc, bind_ok]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
    obtain ⟨eq, heq, hcall⟩ := bind_eq_ok hcall
    rw [heq, bind_ok]
    cases eq with
    | true =>
      simp only [↓reduceIte] at hcall ⊢
      cases Result.ok_injective hcall; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hcall ⊢
      obtain ⟨g1, hg1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨c, hc, hcall⟩ := bind_eq_ok hcall
      cases Result.ok_injective hcall
      rw [hg1, bind_ok, hc, bind_ok]

/-- Helper: `parse.transaction.Input.rollback` does not read `self.transaction_failed` when owned. -/
private theorem rollback_congr_failed_ok {s out : parse.Input} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (b : Bool)
    (hown : s.transaction = some cp.owner)
    (hcall : parse.transaction.Input.rollback s cp = .ok (r, out)) :
    parse.transaction.Input.rollback { s with transaction_failed := b } cp = .ok (r, out) := by
  have howns : ∀ x : parse.Input, x.transaction = some cp.owner →
      parse.transaction.Input.owns_checkpoint x cp = .ok (.Ok ()) := by
    intro x hx
    unfold parse.transaction.Input.owns_checkpoint
    rw [hx]
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU64.eq]
  unfold parse.transaction.Input.rollback parse.transaction.Input.clear_checking_stores
    declaration.identical.Input.forget_fingerprints at hcall ⊢
  rw [howns s hown, bind_ok] at hcall
  rw [howns { s with transaction_failed := b } hown, bind_ok]
  simp only [Std.bind_assoc, bind_ok] at hcall ⊢
  obtain ⟨v, hv, hcall⟩ := bind_eq_ok hcall; rw [hv, bind_ok]
  obtain ⟨v0, hv0, hcall⟩ := bind_eq_ok hcall; rw [hv0, bind_ok]
  obtain ⟨hm, hhm, hcall⟩ := bind_eq_ok hcall; rw [hhm, bind_ok]
  obtain ⟨t, ht, hcall⟩ := bind_eq_ok hcall; rw [ht, bind_ok]
  obtain ⟨t1, ht1, hcall⟩ := bind_eq_ok hcall; rw [ht1, bind_ok]
  obtain ⟨fp, hfp, hcall⟩ := bind_eq_ok hcall; rw [hfp, bind_ok]
  obtain ⟨e, he, hcall⟩ := bind_eq_ok hcall; rw [he, bind_ok]
  obtain ⟨im, him, hcall⟩ := bind_eq_ok hcall; rw [him, bind_ok]
  obtain ⟨im1, him1, hcall⟩ := bind_eq_ok hcall; rw [him1, bind_ok]
  obtain ⟨im2, him2, hcall⟩ := bind_eq_ok hcall; rw [him2, bind_ok]
  obtain ⟨⟨iter, v1⟩, hp, hcall⟩ := bind_eq_ok hcall; rw [hp, bind_ok]
  simp only [Std.uncurry_apply_pair] at hcall ⊢
  obtain ⟨nm, hnm, hcall⟩ := bind_eq_ok hcall; rw [hnm, bind_ok]
  obtain ⟨nm1, hnm1, hcall⟩ := bind_eq_ok hcall; rw [hnm1, bind_ok]
  obtain ⟨nm2, hnm2, hcall⟩ := bind_eq_ok hcall; rw [hnm2, bind_ok]
  obtain ⟨v2, hv2, hcall⟩ := bind_eq_ok hcall; rw [hv2, bind_ok]
  obtain ⟨v3, hv3, hcall⟩ := bind_eq_ok hcall; rw [hv3, bind_ok]
  obtain ⟨nm3, hnm3, hcall⟩ := bind_eq_ok hcall; rw [hnm3, bind_ok]
  obtain ⟨mv, hmv, hcall⟩ := bind_eq_ok hcall; rw [hmv, bind_ok]
  obtain ⟨s3, hs3, hcall⟩ := bind_eq_ok hcall
  have hs3' := refresh_context_congr_failed_ok b hs3
  rw [hs3', bind_ok]
  exact hcall

/-- Helper: build `Model.KM.Inv` for the dummy failed state used to invoke public `rollback_repM_sim`
on the outer `publication` mark after `commit_module_inner_for_encode_sim_strong` succeeds. -/
private theorem km_inv_dummy_outer {k : Model.KM} {mIn mOut : Model.Mark} {ms : List Model.Mark}
    (hinv : Model.KM.Inv k) (hmarks : k.marks = mIn :: mOut :: ms)
    (hmIn : mIn.kind = .modInner) (hmOut : mOut.kind = .modOuter)
    (hchecked : ∀ e ∈ k.entries.take mOut.len, e.checked = true) :
    let kBase : Model.KM := { k with
      entries := k.entries.take mOut.len
      marks := ms
      artifacts := k.artifactsAt mOut.artLen
      failed := false
      view := mOut.view
      masked := mOut.masked }
    let kDummy : Model.KM := { kBase with
      marks := { mOut with kind := .session } :: ms
      failed := true }
    Model.KM.Inv kDummy := by
  intro kBase kDummy
  have hinvBase : Model.KM.Inv kBase :=
    Model.KM.inv_truncateModule hinv hmarks hmIn
  have hmOutLen : mOut.len ≤ k.entries.length :=
    Model.KM.marks_len_le hinv mOut (by rw [hmarks]; simp)
  have hmOutArtLen : mOut.artLen ≤ k.artifacts.length :=
    (hinv.marksArtLen.2 mOut (by rw [hmarks]; simp)).1
  have hlenBase : kBase.entries.length = mOut.len := by
    simp [kBase, List.length_take, Nat.min_eq_left hmOutLen]
  have hartLenBase : kBase.artifacts.length = mOut.artLen := by
    simp [kBase, Model.KM.artifactsAt, List.length_drop, Nat.sub_sub_self hmOutArtLen]
  have hflBase : kBase.flushed = kBase := by
    cases k; simp only [kBase, Model.KM.flushed, Model.KM.mk.injEq, and_true]
    exact list_map_eq_self (fun e he => by have hc := hchecked e he; cases e with | mk e0 o => cases e0; simp_all)
  have hflOK : kBase.toK.FlushOK := by
    intro i e hi hchk
    have he := List.mem_of_getElem? hi
    simp only [Model.KM.toK, kBase, List.mem_map] at he
    obtain ⟨me, hme, rfl⟩ := he
    have hc := hchecked me hme
    exact absurd hc (by cases me; simp_all)
  have hcpStep : Model.KM.Step (fun _ => default) kBase (.session .checkpoint) .ok
      { kBase.flushed with marks := ⟨kBase.entries.length, kBase.artifacts.length, .session, kBase.view, kBase.masked⟩ :: kBase.marks } :=
    .checkpoint rfl hflOK
  have hinvCp := Model.KM.inv_step hinvBase hcpStep
  have hmkEq : ({ len := kBase.entries.length, artLen := kBase.artifacts.length, kind := .session, view := kBase.view, masked := kBase.masked } : Model.Mark) =
      { mOut with kind := .session } := by
    cases mOut; simp [hlenBase, hartLenBase, kBase]
  have hinvDummy0 : Model.KM.Inv { kBase with marks := { mOut with kind := .session } :: ms } := by
    simpa only [hflBase, hmkEq] using hinvCp
  exact Model.KM.inv_setFailed hinvDummy0

/-- Helper: outer rollback on `s'` after inner commit succeeds, proved via public `rollback_repM_sim`
using `RepMFailed` on the dummy `kDummy` state! -/
private theorem rollback_prepublish_outer
    {s s' sf : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g' : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smOut : SavedMark} {srest : List SavedMark}
    {rr : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep' : RepMPrePublish s' { k.flushed with view := none, masked := [], marks := mOut :: ms } M g' ctr)
    (hextra : InnerCommitPostExtra s s' { k.flushed with view := none, masked := [], marks := mOut :: ms } g')
    (hinv : Model.KM.Inv k)
    (hkMarks : k.marks = mIn :: mOut :: ms)
    (hgMarks : g'.marks = (smOut :: srest).map EnterViewProof.clearMarkDeps)
    (hmIn : mIn.kind = .modInner) (hmOut : mOut.kind = .modOuter)
    (hsmOutCp : smOut.cp = mcp.publication)
    (hcheckedOut : ∀ e ∈ k.entries.take mOut.len, e.checked = true)
    (hcall : parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf)) :
    rr = .Ok () ∧
    ArenasExtend smOut.inpC sf ∧ ArenasExtend sf smOut.inpC ∧
    ∃ gf, gf.marks = srest.map EnterViewProof.clearMarkDeps ∧
      RepM sf
        { k with
          entries := k.entries.take mOut.len
          marks := ms
          artifacts := k.artifactsAt mOut.artLen
          failed := false
          view := mOut.view
          masked := mOut.masked } gf ctr := by
  let k' : Model.KM := { k.flushed with view := none, masked := [], marks := mOut :: ms }
  let kBase : Model.KM := { k with
    entries := k.entries.take mOut.len
    marks := ms
    artifacts := k.artifactsAt mOut.artLen
    failed := false
    view := mOut.view
    masked := mOut.masked }
  let kDummy : Model.KM := { kBase with
    marks := { mOut with kind := .session } :: ms
    failed := true }
  have hinvDummy : Model.KM.Inv kDummy := km_inv_dummy_outer hinv hkMarks hmIn hmOut hcheckedOut
  have hmOutViewNone : mOut.view = none := by
    cases hv : mOut.view with
    | none => rfl
    | some _ =>
      exfalso
      have h1 := (hinv.marksView 1 mOut (by rw [hkMarks]; rfl) (by simp [hv])).2 mIn (by rw [hkMarks]; simp)
      rw [hmIn] at h1; cases h1.1
  have hmOutMaskNil : mOut.masked = [] := by
    have h1 := (hinv.marksViewOK mOut (by rw [hkMarks]; simp)).1
    rw [hmOutViewNone] at h1; exact h1
  have hmOutLen : mOut.len ≤ k.entries.length := Model.KM.marks_len_le hinv mOut (by rw [hkMarks]; simp)
  have hmOutArtLen : mOut.artLen ≤ k.artifacts.length :=
    (hinv.marksArtLen.2 mOut (by rw [hkMarks]; simp)).1
  have hflTakeOut : k.flushed.entries.take mOut.len = k.entries.take mOut.len := by
    simp only [Model.KM.flushed, ← List.map_take]
    exact list_map_eq_self (fun e he => by have hc := hcheckedOut e he; cases e with | mk e0 o => cases e0; simp_all)
  have hlenLeOut : ∀ mk ∈ mOut :: ms, mk.len ≤ mOut.len := by
    intro mk hmk
    have hd := hrep'.marks.model.markDesc
    rw [List.map_cons, List.pairwise_cons] at hd
    rcases List.mem_cons.mp hmk with rfl | htl
    · exact le_refl _
    · exact hd.1 mk.len (List.mem_map_of_mem htl)
  have hartLeOut : ∀ mk ∈ mOut :: ms, mk.artLen ≤ mOut.artLen := by
    intro mk hmk
    have hd := hrep'.marks.model.markArtDesc
    rw [List.map_cons, List.pairwise_cons] at hd
    rcases List.mem_cons.mp hmk with rfl | htl
    · exact le_refl _
    · exact hd.1 mk.artLen (List.mem_map_of_mem htl)
  have hdummyMarks : RepMarksM { s' with transaction_failed := true } kDummy g' ctr := {
    mark := hrep'.marks.mark
    readers := hrep'.marks.readers
    transaction := hrep'.marks.transaction
    parents := hrep'.marks.parents
    owners := hrep'.marks.owners
    journaled := hrep'.marks.journaled
    modules := hrep'.marks.modules
    ordinals := hrep'.marks.ordinals
    artifacts := hrep'.marks.artifacts
    copies := hrep'.marks.copies
    copyOf := hrep'.marks.copyOf
    ownerUndo := hrep'.marks.ownerUndo
    repeatedWF := hrep'.marks.repeatedWF
    parentsIdentitiesWF := hrep'.marks.parentsIdentitiesWF
    viewChain := hrep'.marks.viewChain
    chain := hrep'.marks.chain
    nameChain := hrep'.marks.nameChain
    depUndo := hrep'.marks.depUndo
    outermost := hrep'.marks.outermost
    depUndoDesc := hrep'.marks.depUndoDesc
    outermostUndo := hrep'.marks.outermostUndo
    constant := hrep'.marks.constant
    natives := hrep'.marks.natives
    savedBaseLen := hrep'.marks.savedBaseLen
    savedPackedHints := hrep'.marks.savedPackedHints
    savedBaseImage := hrep'.marks.savedBaseImage
    model := {
      lenEq := by simpa [kDummy] using hrep'.marks.model.lenEq
      markBounds := fun mk hmk => by
        simp only [kDummy, kBase, List.length_take, Nat.min_eq_left hmOutLen]
        rcases List.mem_cons.mp hmk with rfl | htl
        · exact le_refl _
        · exact hlenLeOut mk (List.mem_cons_of_mem _ htl)
      markDesc := by simpa [kDummy] using hrep'.marks.model.markDesc
      markArtBounds := fun mk hmk => by
        simp only [kDummy, kBase, Model.KM.artifactsAt, List.length_drop, Nat.sub_sub_self hmOutArtLen]
        rcases List.mem_cons.mp hmk with rfl | htl
        · exact le_refl _
        · exact hartLeOut mk (List.mem_cons_of_mem _ htl)
      markArtDesc := by simpa [kDummy] using hrep'.marks.model.markArtDesc
      markIdentity := fun i hi => by
        have h0 := hrep'.marks.model.markIdentity i hi
        have hiK' : i < k'.marks.length := hrep'.marks.model.lenEq ▸ hi
        have hiKD : i < kDummy.marks.length := by simpa [kDummy, k'] using hiK'
        have hlenEq : (k'.marks[i]'hiK').len = (kDummy.marks[i]'hiKD).len := by
          cases i <;> rfl
        have hleI : (k'.marks[i]'hiK').len ≤ mOut.len :=
          hlenLeOut _ (List.getElem_mem hiK')
        have htakeEq : kDummy.toK.entries.take (kDummy.marks[i]'hiKD).len =
            k'.toK.entries.take (k'.marks[i]'hiK').len := by
          rw [← hlenEq]
          simp only [kDummy, kBase, k', Model.KM.toK, ← List.map_take]
          have hflSub : k.flushed.entries.take (k'.marks[i]'hiK').len = k.entries.take (k'.marks[i]'hiK').len := by
            rw [← Nat.min_eq_left hleI, ← List.take_take, hflTakeOut, List.take_take, Nat.min_eq_left hleI]
          rw [List.take_take, Nat.min_eq_left hleI]
          exact congrArg (List.map Model.MEntry.toEntry) hflSub.symm
        simpa only [htakeEq] using h0
      markChecked := fun i hi e he => by
        have hiK' : i < k'.marks.length := hrep'.marks.model.lenEq ▸ hi
        have hiKD : i < kDummy.marks.length := by simpa [kDummy, k'] using hiK'
        have hleI : (kDummy.marks[i]'hiKD).len ≤ mOut.len := by
          cases i with
          | zero => exact le_refl _
          | succ j => exact hlenLeOut _ (List.mem_cons_of_mem _ (List.getElem_mem _))
        have he' : e ∈ k.entries.take mOut.len := by
          simp only [kDummy, kBase, List.take_take, Nat.min_eq_left hleI] at he
          exact List.mem_of_mem_take (by rw [List.take_take, Nat.min_eq_left hleI]; exact he)
        exact hcheckedOut e he' }
    markViews := fun i m' mk' hm' hmk' => by
      have hmkK' : ∃ mk0, k'.marks[i]? = some mk0 ∧ mk0.len = mk'.len ∧ mk0.artLen = mk'.artLen ∧
          mk0.view = mk'.view ∧ mk0.masked = mk'.masked := by
        cases i with
        | zero =>
          simp only [kDummy, List.getElem?_cons_zero, Option.some.injEq] at hmk'
          subst hmk'
          exact ⟨mOut, rfl, rfl, rfl, rfl, rfl⟩
        | succ j =>
          simp only [kDummy, List.getElem?_cons_succ] at hmk'
          exact ⟨mk', hmk', rfl, rfl, rfl, rfl⟩
      obtain ⟨mk0, hmk0, hlen0, hart0, hv0, hm0⟩ := hmkK'
      obtain ⟨hiso, hrv⟩ := hrep'.marks.markViews i m' mk0 hm' hmk0
      have hle0 : mk0.len ≤ mOut.len := hlenLeOut mk0 (List.mem_of_getElem? hmk0)
      have hleArt0 : mk0.artLen ≤ mOut.artLen := hartLeOut mk0 (List.mem_of_getElem? hmk0)
      have hentEq : kDummy.entries.take mk'.len = k'.entries.take mk0.len := by
        rw [← hlen0]
        simp only [kDummy, kBase, k', List.take_take, Nat.min_eq_left hle0]
        have hflSub : k.flushed.entries.take mk0.len = k.entries.take mk0.len := by
          rw [← Nat.min_eq_left hle0, ← List.take_take, hflTakeOut, List.take_take, Nat.min_eq_left hle0]
        exact hflSub.symm
      have hartEq : kDummy.artifactsAt mk'.artLen = k'.artifactsAt mk0.artLen := by
        rw [← hart0]
        simpa only [kDummy, kBase, k', Model.KM.artifactsAt, Model.KM.flushed] using
          Model.KM.artifactsAt_drop_of_le (k := k) hmOutArtLen hleArt0
      have hkmEq : ({ kDummy with
            entries := kDummy.entries.take mk'.len
            artifacts := kDummy.artifactsAt mk'.artLen
            view := mk'.view
            masked := mk'.masked } : Model.KM) =
          { k' with
            entries := k'.entries.take mk0.len
            artifacts := k'.artifactsAt mk0.artLen
            view := mk0.view
            masked := mk0.masked
            failed := true
            marks := kDummy.marks } := by
        rw [hentEq, hartEq, hv0, hm0]; rfl
      refine ⟨by rw [← hv0]; exact hiso, ?_⟩
      rw [hkmEq]
      exact repViews_same_marks_failed hrv
    rootView := fun i m' mk' hm' hmk' hv => by
      cases i with
      | zero =>
        simp only [kDummy, List.getElem?_cons_zero, Option.some.injEq] at hmk'
        subst hmk'; simp [hmOutViewNone] at hv
      | succ j =>
        simp only [kDummy, List.getElem?_cons_succ] at hmk'
        exact hrep'.marks.rootView (j + 1) m' mk' hm' hmk' hv }
  have hExtFailed : ArenasExtend s' { s' with transaction_failed := true } :=
    (arenasExtend_of_eq rfl rfl rfl).1
  have hpackedFailed : RepPacked { s' with transaction_failed := true } g'.rows :=
    repPacked_congr_other hrep'.packed rfl rfl rfl rfl
  have hrepDummy : RepMFailed { s' with transaction_failed := true } kDummy g' ctr := {
    failed := ⟨rfl, rfl⟩
    packed := hpackedFailed
    effectiveForward := fun r hr => by
      have hrAll : r ∈ Model.allRows k.flushed.toK.entries := by
        simp only [kDummy, kBase, hmOutMaskNil, Model.KM.effectiveRows, Model.KM.toK, maskRow_nil_map] at hr
        rw [← hflTakeOut] at hr
        unfold Model.allRows at hr ⊢
        obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
        obtain ⟨me, hme, rfl⟩ := List.mem_map.mp he
        exact List.mem_flatMap.mpr ⟨me.toEntry, List.mem_map_of_mem (List.mem_of_mem_take hme), hre⟩
      have hrEff' : r ∈ k'.effectiveRows := by
        simp only [k', Model.KM.effectiveRows, Model.KM.toK, maskRow_nil_map]
        exact hrAll
      obtain ⟨h, raw, _, hrow, hden⟩ := hrep'.views.effectiveBackward r hrEff'
      exact ⟨h, raw, hrow, hden.mono hExtFailed⟩
    routingBounds := ⟨(fun n h hh => by rw [hextra.localEmpty n] at hh; cases Result.ok_injective hh),
      fun d cs hcs h hh => (hextra.copiesRouting d cs hcs h hh).1,
      fun n d hcop => (hrep'.views.copyOfPlacement n d hcop).2.1,
      fun n d hmint => by rw [hrep'.views.mintedEmpty n] at hmint; cases Result.ok_injective hmint⟩
    marks := hdummyMarks
    caches := ⟨hrep'.caches.baseHolder, hrep'.caches.constant⟩
    localFlatNone := hrep'.views.localFlatNone
    closuresFlatOK := hrep'.views.viewsBases.2 }
  have htx : s'.transaction = some mcp.publication.owner := by
    rw [hrep'.marks.transaction, hgMarks]; simp [EnterViewProof.clearMarkDeps, hsmOutCp]
  have hcall' : parse.transaction.Input.rollback { s' with transaction_failed := true } mcp.publication = .ok (rr, sf) :=
    rollback_congr_failed_ok true htx hcall
  have hrrOk : rr = .Ok () := (ModuleRollbackProof.rollback_ok_iff_owner hcall').mpr htx
  subst hrrOk
  have hsmOutIdle : (EnterViewProof.clearMarkDeps smOut).cp.views.current = none := by
    have hmv := (hrep'.marks.markViews 0 (EnterViewProof.clearMarkDeps smOut) mOut (by rw [hgMarks]; rfl) rfl).1
    rw [hmOutViewNone] at hmv
    cases hc : (EnterViewProof.clearMarkDeps smOut).cp.views.current with
    | none => rfl
    | some _ => rw [hc] at hmv; cases hmv
  have hctrTail : ∀ m ∈ srest.map EnterViewProof.clearMarkDeps, m.cp.owner.val ≤ ctr := fun m hm =>
    hrep'.marks.owners.2 m (by rw [hgMarks]; exact List.mem_cons_of_mem _ hm)
  obtain ⟨rowsF, hrepOut, hExtF, hExtB, _⟩ := rollback_session_exact (blake3 := fun _ => default)
    (sm := EnterViewProof.clearMarkDeps smOut) (srest := srest.map EnterViewProof.clearMarkDeps)
    (rows := g'.rows) (mk := { mOut with kind := .session }) (ms := ms)
    (by simp only [kDummy, ↓reduceIte]; cases g'; cases hgMarks; exact hrepDummy)
    hinvDummy rfl rfl hctrTail (by rw [EnterViewProof.clearMarkDeps, hsmOutCp]; exact hcall')
  have hkOutEq : rollbackModel kDummy { mOut with kind := .session } ms = kBase := by
    have hdrop := Model.KM.artifactsAt_drop_of_le (k := k) hmOutArtLen (Nat.le_refl _)
    simp only [rollbackModel, kBase, kDummy, List.take_take, Nat.min_self, Model.KM.mk.injEq, true_and, and_true]
    simpa only [Model.KM.artifactsAt] using hdrop
  rw [hkOutEq] at hrepOut
  exact ⟨rfl, hExtF, hExtB, ⟨rowsF, srest.map EnterViewProof.clearMarkDeps⟩, rfl, hrepOut⟩

/-! ### Section 7D: Inner module commit and freeze frames -/

/-- Finish the physical close after a successful flush, restoring masked rows and
committing the inner checkpoint. The writer and importer supply the same physical
relations on the input to close. -/
theorem commit_close_after_flush_core
    {o : Option InputId} {sFl sFl0 s2_0 s4 s3 : parse.Input} {kFl : Model.KM}
    {M : Model.ModuleArg} {v : Model.View} {curOrd : U32}
    {g : RepGhost} {ctr : Nat} {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {e5 : env.Environment} {im im1 im2 : parse.IndexMap} {mv : parse.views.ModuleViews}
    {uRest rRest uCt rCt uClose rClose : Cursor pureSignature}
    (packed : RepPacked sFl g.rows) (partialShape : PartialShape sFl.env)
    (live : EnvOK sFl.t sFl.env synthetic.Context.LIVE g.rows)
    (caches : ModuleCloseCaches sFl g) (declIdentity : DeclIdentityOK sFl kFl.toK.entries g.rows)
    (marks : RepMarksM sFl kFl g ctr) (closeViews : RepViewsCloseInput sFl kFl M g.rows)
    (hnotFailed : kFl.failed = false)
    (hnoDeferred : deferredIndices kFl.toK.entries = [])
    (hJobsFlEmpty : sFl.jobs.val = [])
    (hartNoneM : kFl.artifactOf M.index = none)
    (hmaskedFind : ∀ m ∈ kFl.masked,
      ∃ r, Model.findRow kFl.toK.entries m.actualName = some r ∧ r = m.original)
    (maskedFlags : ∀ m ∈ kFl.masked, m.original.partialFlag = true ∧ m.original.unsafeFlag = false)
    (hndAll : ((Model.allRows kFl.toK.entries).map (·.name)).Nodup)
    (hnative : kFl.nativeNameOf M.index = some M.name)
    (hview : kFl.view = some v ∧ v.module = M.index ∧ v.root = false ∧
      (∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf kFl M))
    (hkMarks : kFl.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (tailInactive : ∀ m ∈ mOut :: ms, m.view = none)
    (hmInCpCurNone : smIn.cp.views.current = none)
    (hcur : sFl.views.current = some curOrd)
    (hsFl0Eq : sFl0 = { sFl with views := { sFl.views with installed_blocks := alloc.vec.Vec.new _ } })
    (hqRest : AllReplies (LegalReply pureSessionProgram.closures o) uRest)
    (hqCt : AllReplies (LegalReply pureSessionProgram.closures o) uCt)
    (hqClose : AllReplies (LegalReply pureSessionProgram.closures o) uClose)
    (hrestRun : BodyRun (Twin.Body.Kernel.parse.views.Input.restore_partial_definitions sFl0) uRest rRest s2_0)
    (hctRun : BodyRun (Twin.Body.Kernel.env.Environment.commit_transaction s2_0.env) uCt rCt e5)
    (him : parse.IndexMap.commit s2_0.names = .ok im)
    (him1 : parse.IndexMap.commit s2_0.levels = .ok im1)
    (him2 : parse.IndexMap.commit s2_0.exprs = .ok im2)
    (hmv : parse.views.ModuleViews.commit s2_0.views smIn.cp.views = .ok mv)
    (hs4 : parse.Input.clear_dependencies
      { s2_0 with env := e5, names := im, levels := im1, exprs := im2, views := mv } = .ok s4)
    {hadOpaque : Bool}
    (hrcRun : BodyRun (Twin.Body.Kernel.parse.views.Input.refresh_context s4 hadOpaque) uClose rClose s3) :
    let rows2 := unmaskedRows sFl.views.partial_definitions.val g.rows
    let k' : Model.KM := { kFl with view := none, masked := [], marks := mOut :: ms }
    let g' : RepGhost := ⟨rows2, (smOut :: srest).map EnterViewProof.clearMarkDeps⟩
    let sOut : parse.Input := { s3 with transaction := smIn.cp.parent, transaction_failed := false }
    RepMPrePublish sOut k' M g' ctr ∧
    InnerCommitPostExtra sFl sOut k' g' ∧
    ArenasExtend sFl sOut ∧
    sOut.env.name_keys = sFl.env.name_keys ∧
    (∀ i, lookupArtifactMap sOut.views.artifacts i = lookupArtifactMap sFl.views.artifacts i) ∧
    (∀ key, lookupCopiesMap sOut.views.copies key = lookupCopiesMap sFl.views.copies key) ∧
    (∀ h, (rows2 h).isSome ↔ (g.rows h).isSome) := by
  subst sFl0
  have hMaskedIdFl : ∀ d ∈ sFl.views.partial_definitions.val,
      DeclIdentityOK sFl kFl.toK.entries (fun h => if h = d.«name» then some d else none) := by
    intro d hd n raw hrow
    by_cases hEq : n = d.«name»
    · simp only [hEq, ↓reduceIte] at hrow
      cases Option.some.inj hrow
      have hid := (closeViews.maskedDeclOK d hd).identity
      simp [hid]
    · simp only [hEq, ↓reduceIte] at hrow
      cases hrow
  have hMaskedTy : ∀ d ∈ sFl.views.partial_definitions.val, ∀ d', g.rows d.«name» = some d' → d.ty = d'.ty := by
    intro d hd d' hrow
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    have hlt : i < kFl.masked.length :=
      closeViews.maskedExact.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨_, d'', hrow'', _, _, _, hty⟩ :=
      List.Forall₂.getElem? closeViews.maskedExact hi (List.getElem?_eq_getElem hlt)
    rw [hrow''] at hrow
    cases Option.some.inj hrow
    exact hty
  -- Step A: `restore_partial_definitions_unmask_full`
  obtain ⟨hs2Shape, hs2PdsEmpty, hrows2, hnd2, hkeys2, hj2, hlen2, hkept2, hps2, hlive2,
      hdc2, hhandles2, hnames2, hquot2, hid2, context2, hgenLe2, hcompat2⟩ :=
    restore_partial_definitions_unmask_full packed partialShape live caches.context caches.declsClosed declIdentity
      closeViews.viewsBases.2 closeViews.maskedNodup closeViews.maskedExact closeViews.maskedDeclOK
      maskedFlags rfl hMaskedIdFl hMaskedTy hqRest hrestRun

  have ⟨hN2, hNM2, hNK2, hNI2, hC2, hW2, hDF2, _, _, _⟩ := hnd2
  let rows2 := unmaskedRows sFl.views.partial_definitions.val g.rows
  have hndPds : (sFl.views.partial_definitions.val.map (·.«name»)).Nodup := closeViews.maskedNodup
  have hdomSame : ∀ h, (rows2 h).isSome ↔ (g.rows h).isSome := by
    refine unmaskedRows_same_dom hndPds (fun d hd => ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    have hlt : i < kFl.masked.length := closeViews.maskedExact.length_eq ▸ (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨_, d', hrow, _⟩ := List.Forall₂.getElem? closeViews.maskedExact hi (List.getElem?_eq_getElem hlt)
    exact ⟨d', hrow⟩
  -- Step B: `env.Environment.commit_transaction`
  have hctSrc : env.Environment.commit_transaction s2_0.env = .ok e5 :=
    commit_transaction_twin_src_local hqCt (BodyRun.truncate hctRun)
  have he5Eq := env_commit_exact hctSrc
  have hjEnv2 : EnvJournaled s2_0.env ((smOut :: srest).reverse.map (·.e0) ++ [smIn.e0]) := by
    have h0 := marks.journaled
    rw [hgMarks] at h0
    exact hj2 _ (by simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using h0)
  obtain ⟨hjourEnv, hagEnv5, hnames5, hkeys5, hcc5⟩ :=
    env_commit_journaled hjEnv2 hctSrc
  obtain ⟨_, -, hkF5, hrF5, hpsF5, heF5⟩ := env_commit_frame (rows := rows2) hctSrc
  have hrows5 : EnvRows e5 rows2 := hrF5 hrows2
  have hkeys5OK : NameKeysOK e5 := hkF5 hkeys2
  have hps5 : PartialShape e5 := hpsF5 hps2
  have hlive5 : EnvOK sFl.t e5 synthetic.Context.LIVE rows2 := heF5 sFl.t synthetic.Context.LIVE hlive2
  have hnames5Out : e5.names = sFl.env.names := hnames5.trans hnd2.1
  have hkeys5Out : e5.name_keys = sFl.env.name_keys := hkeys5.trans hnd2.2.2.1
  have hspelled5 : ∀ nm, Spelled s2_0.env nm → Spelled e5 nm := fun nm ⟨k0, d0, h1, h2, h3⟩ =>
    ⟨k0, d0, by rw [nameGet_agree hagEnv5]; exact h1, by rw [hkeys5]; exact h2,
      by rw [lookupDeclInMap_agree hagEnv5]; exact h3⟩
  have hdc5 : DeclsClosed sFl.t e5 :=
    declsClosed_of_agree hdc2 rfl (lookupDeclInMap_agree hagEnv5) hspelled5 hps5
  have hlen5 : Layered.Session.mapLen e5.decls = Layered.Session.mapLen sFl.env.decls := by
    have hlen5_2 : Layered.Session.mapLen e5.decls = Layered.Session.mapLen s2_0.env.decls := by
      rw [he5Eq]; exact mapLen_of_undo_eq
    exact hlen5_2.trans hlen2
  -- Step C: `ModuleViews.commit` (closing view!)
  have hs2ViewsBase : s2_0.views.modules = sFl.views.modules ∧
      s2_0.views.ordinals_by_name = sFl.views.ordinals_by_name ∧
      s2_0.views.artifacts = sFl.views.artifacts ∧
      s2_0.views.owners = sFl.views.owners ∧
      s2_0.views.copies = sFl.views.copies ∧
      s2_0.views.copy_of = sFl.views.copy_of ∧
      s2_0.views.names = sFl.views.names ∧
      s2_0.views.closures = sFl.views.closures ∧
      s2_0.views.parents = sFl.views.parents ∧
      s2_0.views.identities = sFl.views.identities ∧
      s2_0.views.repeated = sFl.views.repeated ∧
      s2_0.views.native_modules = sFl.views.native_modules ∧
      s2_0.views.native_indices = sFl.views.native_indices ∧
      s2_0.views.base = sFl.views.base ∧
      s2_0.views.current = some curOrd := by
    rw [hs2Shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcur⟩
  have hmvSome : s2_0.views.current.isSome = true := by rw [hs2ViewsBase.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl
  obtain ⟨mMod, mOrd, mArt, om, mCop, mCopOf, loc', mint', gen',
      hmMod, hmOrd, hmArt, hom, hmCop, hmCopOf, hlocFlat, hlocEmpty, hmintFlat, hmintEmpty, hmvEq⟩ :=
    views_commit_close_fields hmInCpCurNone hmvSome hmv
  rw [hs2ViewsBase.1] at hmMod
  rw [hs2ViewsBase.2.1] at hmOrd
  rw [hs2ViewsBase.2.2.1] at hmArt
  rw [hs2ViewsBase.2.2.2.1] at hom
  rw [hs2ViewsBase.2.2.2.2.1] at hmCop
  rw [hs2ViewsBase.2.2.2.2.2.1] at hmCopOf
  have huMod := map_commit_undo_local hmMod
  have huOrd := map_commit_undo_local hmOrd
  have huArt := map_commit_undo_local hmArt
  have huCop := map_commit_undo_local hmCop
  have huCopOf := map_commit_undo_local hmCopOf
  obtain ⟨huOm, -, -⟩ := Layered.Session.owner_commit_frame hom
  -- Step D: `clear_dependencies` and `refresh_context s4 false`
  obtain ⟨vDepsOk, hs4Eq, hdepFalse4⟩ := EnterViewProof.clear_dependencies_fields hs4
  have hfmN4 : ∀ m, env.Environment.impl.name_map s4.env = .ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro m hm fm hfm
    rw [hs4Eq] at hm; unfold env.Environment.impl.name_map at hm
    cases Result.ok_injective hm
    have hfl : e5.name_map.flat = sFl.env.name_map.flat := by rw [he5Eq]; dsimp only; rw [hnd2.2.1]
    exact (packed.nameMapFlat.flatOK fm (hfl ▸ hfm)).1
  have hfmD4 : ∀ m, env.Environment.impl.decls s4.env = .ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
    intro m hm fm hfm
    rw [hs4Eq] at hm; unfold env.Environment.impl.decls at hm
    cases Result.ok_injective hm
    have hfl : e5.decls.flat = sFl.env.decls.flat := by rw [he5Eq]; dsimp only; exact hDF2
    exact (packed.declsFlat.flatOK fm (hfl ▸ hfm)).1
  have hclo4 : FlatBaseOK GetKind.VecU64.kind.record s4.views.closures := by
    rw [hs4Eq]; dsimp only; rw [hmvEq]; dsimp only; rw [hs2ViewsBase.2.2.2.2.2.2.2.1]; exact closeViews.viewsBases.2
  have hrcSrc4 : parse.views.Input.refresh_context s4 hadOpaque = .ok s3 :=
    Leap.Host.Transfer.parse.views.Input.refresh_context_src hfmN4 hfmD4 (fun _ _ => hclo4) hqClose (BodyRun.truncate hrcRun)
  obtain ⟨hs3Shape, _, hgenLe3, hctx3⟩ := refresh_context_progress hrcSrc4
  have hcached3 : CachedContextOK s3 := by
    exact refresh_context_cached_of_wf (by rw [hs4Eq]; exact context2.1)
      (by rw [hs4Eq]; exact context2.2.1) (by rw [hs4Eq]; exact context2.2.2) hrcSrc4
  -- Define final output state `sOut` (which is definitionally the post-state!)
  let sOut : parse.Input := { s3 with transaction := smIn.cp.parent, transaction_failed := false }
  have hsOutT : sOut.t = sFl.t := by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape]
  have hsOutEnv : sOut.env = e5 := by dsimp only [sOut]; rw [hs3Shape, hs4Eq]
  have hsOutViews : sOut.views = mv := by dsimp only [sOut]; rw [hs3Shape, hs4Eq]
  have hsOutRoot : sOut.root = sFl.root := by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape]
  have hsOutRootView : sOut.root_view = sFl.root_view := by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape]
  have hsOutJobs : sOut.jobs.val = [] := by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape]; exact hJobsFlEmpty
  have hsOutDepFalse : ∀ j, memoFlag sOut.dependencies j = false := fun j => by
    dsimp only [sOut]; rw [hs3Shape]; exact hdepFalse4 j
  have hlookMod : ∀ x, lookupModU32 sOut.views.modules x = lookupModU32 sFl.views.modules x := fun x => by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huMod]; exact map_get_of_undo_eq x
  have hlookOrd : ∀ x, lookupStrU32 sOut.views.ordinals_by_name x = lookupStrU32 sFl.views.ordinals_by_name x := fun x => by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huOrd]; exact map_get_of_undo_eq x
  have hlookArt : ∀ x, lookupArtifactMap sOut.views.artifacts x = lookupArtifactMap sFl.views.artifacts x := fun x => by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huArt]; exact map_get_of_undo_eq x
  have hlookCop : ∀ x, lookupCopiesMap sOut.views.copies x = lookupCopiesMap sFl.views.copies x := fun x => by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huCop]; exact map_get_of_undo_eq x
  have hlookCopOf : ∀ x, lookupModU32 sOut.views.copy_of x = lookupModU32 sFl.views.copy_of x := fun x => by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huCopOf]; exact map_get_of_undo_eq x
  have hlookOm : ∀ n, storage.packed.OwnerMap.owner sOut.views.owners n =
        storage.packed.OwnerMap.owner sFl.views.owners n ∧
      storage.packed.OwnerMap.declaration_row sOut.views.owners n =
        storage.packed.OwnerMap.declaration_row sFl.views.owners n := fun n => by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huOm]
    exact ⟨(owner_of_undo_eq n).1, (owner_of_undo_eq n).2.1⟩
  have hlenMod : Layered.Session.mapLen sOut.views.modules = Layered.Session.mapLen sFl.views.modules := by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huMod]; exact mapLen_of_undo_eq
  have hlenArt : Layered.Session.mapLen sOut.views.artifacts = Layered.Session.mapLen sFl.views.artifacts := by
    rw [hsOutViews, hmvEq]; dsimp only; rw [huArt]; exact mapLen_of_undo_eq
  have hExtFlOut : ArenasExtend sFl sOut :=
    (arenasExtend_of_eq hsOutT (hsOutEnv ▸ hnames5Out) (hsOutEnv ▸ hkeys5Out)).1
  let k' : Model.KM := { kFl with view := none, masked := [], marks := mOut :: ms }
  let g' : RepGhost := ⟨rows2, (smOut :: srest).map EnterViewProof.clearMarkDeps⟩
  -- Build `RepPacked sOut rows2`
  have hpackedOut : RepPacked sOut rows2 :=
    repPacked_commit_close (sFl := sFl) (s2 := s2_0) (sOut := sOut)
      packed (by rw [hs2Shape]) hsOutT hnd2 (by rw [hsOutEnv]; exact he5Eq)
      (hsOutEnv ▸ hrows5) (hsOutEnv ▸ hkeys5OK)
      (hnd2.1 ▸ hnames2) hhandles2 hquot2 hlookOm hsOutDepFalse
  obtain ⟨hviewsOut, hextraFl⟩ :=
    repViewsPrePublish_commit_close_core (mOut := mOut) (ms := ms) (gMarks' := g'.marks)
      closeViews packed.envRows.names packed.keys.keys hartNoneM hmaskedFind hndAll hnative hview
      rfl hsOutT hsOutRoot hsOutRootView (hsOutEnv ▸ hnames5Out) (hsOutEnv ▸ hkeys5Out)
      (hsOutEnv ▸ hrows5) (hsOutEnv ▸ hlen5)
      (by rw [hsOutViews, hmvEq]) (by rw [hsOutViews, hmvEq]; rfl)
      (by rw [hsOutViews, hmvEq]; rfl) (by rw [hsOutViews, hmvEq]; exact hs2PdsEmpty)
      (by rw [hsOutViews, hmvEq]; exact hlocFlat) (fun x => by rw [hsOutViews, hmvEq]; exact hlocEmpty x)
      (by rw [hsOutViews, hmvEq]; exact hmintFlat) (fun x => by rw [hsOutViews, hmvEq]; exact hmintEmpty x)
      (by rw [hsOutViews, hmvEq]; dsimp only; rw [huCopOf])
      (by rw [hsOutViews, hmvEq]; dsimp only; rw [huOrd])
      (by rw [hsOutViews, hmvEq]; dsimp only; rw [huArt])
      (by
        rw [hsOutViews, hmvEq]
        rcases hs2ViewsBase with ⟨_, _, _, _, _, _, names, closures, parents, ids, repeated, natives, indices, _, _⟩
        exact ⟨names, closures, parents, ids, natives, indices, repeated⟩)
      hlookMod hlookOrd hlookArt hlookCop hlookCopOf hlenMod hlenArt
      (by rw [hsOutViews, hmvEq]; dsimp only; exact huOm) hlookOm hsOutJobs
  -- Build `RepMarksM sOut k' g' ctr`
  have hmarksOut : RepMarksM sOut k' g' ctr :=
    repMarks_commit_close marks hkMarks hgMarks tailInactive rfl
      (by rw [hs2Shape]) hsOutT hnd2 (by rw [hsOutEnv]; exact he5Eq)
      (hsOutEnv ▸ hjourEnv)
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq]; rw [hs2Shape] at him; exact him)
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq]; rw [hs2Shape] at him1; exact him1)
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq]; rw [hs2Shape] at him2; exact him2)
      hmMod hmOrd hmArt hom hmCop hmCopOf
      (by rw [hsOutViews, hmvEq]; dsimp only; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        hs2ViewsBase.2.2.2.2.2.2.1, hs2ViewsBase.2.2.2.2.2.2.2.1, hs2ViewsBase.2.2.2.2.2.2.2.2.1,
        hs2ViewsBase.2.2.2.2.2.2.2.2.2.1, hs2ViewsBase.2.2.2.2.2.2.2.2.2.2.1,
        hs2ViewsBase.2.2.2.2.2.2.2.2.2.2.2.1, hs2ViewsBase.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl, rfl⟩)
      rfl
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape])
      hsOutDepFalse
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape]; exact ⟨rfl, rfl, rfl⟩)
  -- Build `RepCaches sOut g'`
  have hpoolCompat :
      (EnvAgrees sOut.env sFl.env ∧ sOut.env.checking_cache = sFl.env.checking_cache ∧
        (∀ ctx, EnvOK sFl.t sFl.env ctx g.rows → EnvOK sFl.t sOut.env ctx rows2) ∧
        (sOut.context = sFl.context ∨ sFl.generations.val < sOut.context.generation.val)) ∨
      sFl.generations.val < sOut.context.generation.val := by
    rcases hcompat2 with ⟨he2Eq, hctx2Eq, hgen2Eq⟩ | ⟨hgt2, hge2⟩
    · left
      have hrows2Eq : rows2 = g.rows := by
        funext h
        have h1 := hrows2.map h
        have h2 := packed.envRows.map h
        rw [he2Eq, h2] at h1
        exact (Result.ok_injective h1).symm
      refine ⟨by rw [hsOutEnv, ← he2Eq]; exact hagEnv5,
        by rw [hsOutEnv, hcc5, he2Eq],
        fun ctx henv => by rw [hsOutEnv]; exact heF5 sFl.t ctx (by rw [he2Eq, hrows2Eq]; exact henv),
        ?_⟩
      rcases hctx3 with hcEq | hgt3
      · left; dsimp only [sOut]; rw [hcEq, hs4Eq, hctx2Eq]
      · right; dsimp only [sOut]; rw [hs4Eq, hgen2Eq] at hgt3; exact hgt3
    · right
      rcases hctx3 with hcEq | hgt3
      · dsimp only [sOut]; rw [hcEq, hs4Eq]; exact hgt2
      · dsimp only [sOut] at hgt2 ⊢; rw [hs4Eq] at hgt3; dsimp only at hgt3; rw [hge2] at hgt2; omega
  have hcachesOut : RepCaches sOut g' :=
    repCaches_commit_close packed caches hsOutT hnd2 (hsOutEnv ▸ hagEnv5)
      (hsOutEnv ▸ hnames5Out) (hsOutEnv ▸ hkeys5Out) (hsOutEnv ▸ hrows5) hdomSame hkept2
      (hsOutEnv ▸ hdc5) hsOutJobs
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq]; rw [hs2Shape] at him; exact him)
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq]; rw [hs2Shape] at him1; exact him1)
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq]; rw [hs2Shape] at him2; exact him2)
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq])
      hsOutDepFalse
      (by dsimp only [sOut]; rw [hs3Shape, hs4Eq])
      (by dsimp only [sOut]; exact hcached3)
      (by dsimp only [sOut] at hgenLe2 ⊢; rw [hs4Eq] at hgenLe3; dsimp only at hgenLe3; omega)
      hpoolCompat hlookOm
      (by rw [hsOutViews, hmvEq]; exact hs2ViewsBase.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (by rw [hsOutViews, hmvEq]; exact hs2ViewsBase.2.2.2.2.2.2.2.2.2.1)
      ⟨by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape],
       by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape],
       by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape],
       by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape],
       by dsimp only [sOut]; rw [hs3Shape, hs4Eq, hs2Shape],
       by rw [hsOutEnv, he5Eq]; exact hW2⟩
  have hjobsOut : RepJobs sOut k'.toK g' := by
    refine RepJobs.of_empty hsOutJobs ⟨?_, fun j hj => by rw [hsOutJobs] at hj; simp at hj⟩
    rw [hsOutJobs, List.length_nil]
    simpa [k', Model.KM.toK] using congrArg List.length hnoDeferred.symm
  -- Build `DeclIdentityOK sOut k'.toK.entries rows2`
  have hidOut : DeclIdentityOK sOut k'.toK.entries rows2 := by
    have hExt2Out : ArenasExtend s2_0 sOut :=
      (arenasExtend_of_eq (by rw [hsOutT, hs2Shape]) (by rw [hsOutEnv, hnames5]) (by rw [hsOutEnv, hkeys5])).1
    exact DeclIdentityOK.of_arenasExtend hExt2Out hid2
  -- Assemble `RepMPrePublish sOut k' M g' ctr`
  have hrepOut : RepMPrePublish sOut k' M g' ctr := {
    notFailed := ⟨rfl, hnotFailed⟩
    packed := hpackedOut
    partialShape := hsOutEnv ▸ hps5
    live := by rw [hsOutT, hsOutEnv]; exact hlive5
    views := hviewsOut
    marks := hmarksOut
    caches := hcachesOut
    jobs := hjobsOut
    identityOK := hidOut }
  exact ⟨hrepOut, hextraFl, hExtFlOut, hsOutEnv ▸ hkeys5Out, hlookArt, hlookCop, hdomSame⟩

/-- Exact double-rollback simulation for a paired `(modInner, modOuter)` module checkpoint on packed
`RepM`/`RepMFailed`, returning exact `gf.marks = srest` and bidirectional `ArenasExtend` against
`smOut.inpC` (unlike `rollback_module_artifact_sim` which existentially hides `gf.marks`). -/
theorem rollback_module_artifact_exact {blake3 : List UInt8 → Model.Digest}
    {s s2 sf : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {rr : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hkMarks : k.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (hmInKind : mIn.kind = .modInner) (hmOutKind : mOut.kind = .modOuter)
    (hsmInCp : smIn.cp = mcp.module) (hsmOutCp : smOut.cp = mcp.publication)
    (hinner : parse.transaction.Input.rollback s mcp.module = .ok (.Ok (), s2))
    (houter : parse.transaction.Input.rollback s2 mcp.publication = .ok (rr, sf)) :
    rr = .Ok () ∧
    ArenasExtend smOut.inpC sf ∧ ArenasExtend sf smOut.inpC ∧
    ∃ gf, gf.marks = srest ∧
      RepM sf
        { k with
          entries := k.entries.take mOut.len
          marks := ms
          artifacts := k.artifactsAt mOut.artLen
          failed := false
          view := mOut.view
          masked := mOut.masked } gf ctr := by
  have hcomb : parse.artifact.Input.rollback_module_artifact s mcp = .ok (rr, sf) := by
    unfold parse.artifact.Input.rollback_module_artifact
    rw [hinner, bind_ok]
    exact houter
  have hpm : RepPacked s g.rows ∧ RepMarksM s k g ctr := by
    cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep
    · exact ⟨hrep.packed, hrep.marks⟩
    · exact ⟨hrep.packed, hrep.marks⟩
  obtain ⟨hp, hm⟩ := hpm
  have htx1 : s.transaction = some mcp.module.owner := by
    rw [hm.transaction, hgMarks]; simp [hsmInCp]
  have hrrOk : rr = .Ok () := by
    have htx2 : s2.transaction = some mcp.publication.owner := by
      have hpar := hm.parents 0 smIn (by rw [hgMarks]; rfl)
      rw [hgMarks] at hpar
      have htxOut := (rollback_fields hinner).2.2.2.2.2.1
      rw [htxOut, ← hsmInCp, hpar]; simp [hsmOutCp]
    exact (ModuleRollbackProof.rollback_ok_iff_owner houter).mpr htx2
  subst hrrOk
  obtain ⟨kOut, gOut, hok, _⟩ := rollback_module_artifact_sim (blake3 := blake3) hrep hinv
    (fun _ => ⟨mIn, mOut, ms, smIn, smOut, srest, hkMarks, hgMarks, hmInKind, hmOutKind, hsmInCp, hsmOutCp⟩) hcomb
  obtain ⟨hstep, hrepOut⟩ := hok rfl
  let kBase : Model.KM := { k with
    entries := k.entries.take mOut.len
    marks := ms
    artifacts := k.artifactsAt mOut.artLen
    failed := false
    view := mOut.view
    masked := mOut.masked }
  have hkOutEq : kOut = kBase := by
    cases hstep with
    | rollbackModule hst _ _ =>
      rw [hkMarks] at hst
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using hst
      rfl
  subst hkOutEq
  -- Extract paired mark facts (`mIn.view = none`, `mOut.view = none`)
  have hpair : mIn.len = mOut.len ∧ mIn.view = none ∧ mOut.view = none := by
    have hp' := hinv.marksPaired; rw [hkMarks] at hp'
    cases hp' with
    | session hk _ => rw [hmInKind] at hk; cases hk
    | modPair _ _ hlen hvIn hvOut _ _ _ _ => exact ⟨hlen, hvIn, hvOut⟩
  obtain ⟨hInOutLen, hmInVNone, hmOutVNone⟩ := hpair
  have hidleIn : smIn.cp.views.current = none := by
    have h1 := (hm.markViews 0 smIn mIn (by rw [hgMarks]; rfl) (by rw [hkMarks]; rfl)).1
    rw [hmInVNone] at h1
    cases hc : smIn.cp.views.current with | none => rfl | some _ => rw [hc] at h1; cases h1
  have hidleOut : smOut.cp.views.current = none := by
    have h1 := (hm.markViews 1 smOut mOut (by rw [hgMarks]; rfl) (by rw [hkMarks]; rfl)).1
    rw [hmOutVNone] at h1
    cases hc : smOut.cp.views.current with | none => rfl | some _ => rw [hc] at h1; cases h1
  -- Step 1 (`s → s2` at `smIn`)
  have hm' : RepMarksM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; cases hgMarks; exact hm
  obtain ⟨hExt1F, _, _⟩ := rollback_arenas_extend hp hm' (hsmInCp.symm ▸ hinner)
  obtain ⟨⟨tf1, hfz1_call, hrw1_call⟩, henv1, ⟨iter1, nm1, hdrain1, hloop1, htrunc1⟩,
    _, _, htx1, _, _, _, _, _, hbase1, hroot1, hthreads1, _, _, _, hviewsRb1, _, _, _⟩ :=
    rollback_fields (hsmInCp.symm ▸ hinner)
  have hmk1 := hm'.mark 0 smIn rfl
  have hjEnv0 : EnvJournaled s.env (((smOut :: srest).reverse.map (·.e0)) ++ [smIn.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hm'.journaled
  have hst1 := hmk1.packed.keys.keys.tables
  have hnmLen1 : smIn.cp.names.val = (arenaVals smIn.e0.names).length := by
    rw [hmk1.names, ← hmk1.agrees.2.2.2.2.2.2.1, arenaVals_length hst1.1]
  have hnkLen1 : smIn.cp.names.val = (arenaVals smIn.e0.name_keys).length := by
    rw [hmk1.names, hst1.2.2.1, ← hmk1.agrees.2.2.2.2.2.2.2, arenaVals_length hst1.2.1]
  obtain ⟨hEnvJ1, hag1, hwNm2, hwNk2, _⟩ := env_rollback_journaled hjEnv0
    hp.keys.keys.tables.1 hp.keys.keys.tables.2.1 hnmLen1 hnkLen1 henv1
  obtain ⟨hModJ1, hOrdJ1, hArtJ1, hCopJ1, hCofJ1, hOwnJ1, hClo1, hId1, hNm1, hPar1, hRep1, hBlk1,
    hNatMod1, hNatIdx1, _⟩ := rollback_views_maps_journaled hm' rfl rfl hviewsRb1
  -- Step 2 (`s2 → sf` at `smOut`)
  obtain ⟨⟨tf2, hfz2, hrw2⟩, henv2, ⟨iter2, nm2, hdrain2, hloop2, htrunc2⟩,
    _, _, htx2, _, _, _, _, _, hbase2, hroot2, hthreads2, _, _, _, hviewsRb2, _, _, _⟩ :=
    rollback_fields (hsmOutCp.symm ▸ houter)
  have hmk2 := hm'.mark 1 smOut rfl
  have hjEnv1 : EnvJournaled s2.env ((srest.reverse.map (·.e0)) ++ [smOut.e0]) := by
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using hEnvJ1
  have hst2 := hmk2.packed.keys.keys.tables
  have hnmLen2 : smOut.cp.names.val = (arenaVals smOut.e0.names).length := by
    rw [hmk2.names, ← hmk2.agrees.2.2.2.2.2.2.1, arenaVals_length hst2.1]
  have hnkLen2 : smOut.cp.names.val = (arenaVals smOut.e0.name_keys).length := by
    rw [hmk2.names, hst2.2.2.1, ← hmk2.agrees.2.2.2.2.2.2.2, arenaVals_length hst2.2.1]
  obtain ⟨hEnvJ2, hag2, hwNmSf, hwNkSf, _⟩ := env_rollback_journaled hjEnv1
    hwNm2 hwNk2 hnmLen2 hnkLen2 henv2
  -- Extract view-map rollbacks for Step 2 (`s2 → sf`) directly from `hviewsRb2`!
  have hvpOutIn : ViewPrefixes smOut.inpC.views smIn.inpC.views := by
    have hpw := hm'.viewChain
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw
    rw [List.pairwise_append] at hpw
    have h1 := hpw.1
    rw [List.pairwise_append] at h1
    exact h1.2.2 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      smIn.inpC.views (by simp)
  have hvpOutS2 : ViewPrefixes smOut.inpC.views s2.views :=
    ⟨hvpOutIn.lengths, hClo1 ▸ hvpOutIn.closures, hNm1 ▸ hvpOutIn.names,
     hPar1 ▸ hvpOutIn.parents, hId1 ▸ hvpOutIn.identities, hRep1 ▸ hvpOutIn.repeated,
     hBlk1 ▸ hvpOutIn.blocks, fun hact => by
       have hc := hmk2.viewsMark.2.2.2.1; rw [hidleOut] at hc; rw [← hc] at hact; cases hact⟩
  -- Unpack `hviewsRb2` (same 25 lines as `rollback_views_maps_journaled`)
  have hrb2Views :
      ViewMapJournaled (·.modules) sf.views srest ∧
      ViewMapJournaled (·.ordinals_by_name) sf.views srest ∧
      ViewMapJournaled (·.artifacts) sf.views srest ∧
      ViewMapJournaled (·.copies) sf.views srest ∧
      ViewMapJournaled (·.copy_of) sf.views srest ∧
      (ModuleCodec.OwnerJournaled sf.views.owners (srest.reverse.map fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) ∧
        ∀ m ∈ srest, sf.views.owners.base = m.inpC.views.owners.base) ∧
      sf.views.closures = smOut.inpC.views.closures ∧
      sf.views.identities = smOut.inpC.views.identities ∧
      sf.views.names = smOut.inpC.views.names ∧
      sf.views.parents = smOut.inpC.views.parents ∧
      sf.views.repeated = smOut.inpC.views.repeated ∧
      sf.views.installed_blocks = smOut.inpC.views.installed_blocks ∧
      sf.views.native_modules = s.views.native_modules ∧
      sf.views.native_indices = s.views.native_indices := by
    unfold parse.views.ModuleViews.rollback at hviewsRb2
    obtain ⟨mMod, hmMod, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨mOrd, hmOrd, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨mArt, hmArt, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨mOwn, hmOwn, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨mCop, hmCop, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨mCof, hmCof, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨bClo, hbClo, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨bId, hbId, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨bNm, hbNm, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨bPar, hbPar, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨bRep, hbRep, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨vBlk, hvBlk, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨⟨_, _, _⟩, _, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨vDirPds, _, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    obtain ⟨cl, hcl, hviewsRb2⟩ := bind_eq_ok hviewsRb2
    have hclF : cl.modules = mMod ∧ cl.ordinals_by_name = mOrd ∧ cl.artifacts = mArt ∧
        cl.owners = mOwn ∧ cl.copies = mCop ∧ cl.copy_of = mCof ∧
        cl.closures = bClo ∧ cl.identities = bId ∧ cl.names = bNm ∧ cl.parents = bPar ∧
        cl.repeated = bRep ∧ cl.installed_blocks = vBlk ∧ cl.current = none ∧
        cl.native_modules = s2.views.native_modules ∧ cl.native_indices = s2.views.native_indices := by
      unfold parse.views.ModuleViews.clear_view at hcl
      unwind hcl
      all_goals cases Result.ok_injective hcl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hidleOut, rfl, rfl⟩
    have hno : ¬ core.option.Option.is_some cl.current = true := by
      simp [hclF.2.2.2.2.2.2.2.2.2.2.2.2.1, core.option.Option.is_some]
    rw [ite_eq_right hno] at hviewsRb2
    cases Result.ok_injective hviewsRb2
    have hvm2 := hmk2.viewsMark
    have hcloEq := base_truncate_restore hvpOutS2.closures (hvm2.1 ▸ hbClo)
    have hidEq := base_truncate_restore hvpOutS2.identities (by rw [hvpOutS2.lengths.2.2, ← hvm2.1]; exact hbId)
    have hnmEq := base_truncate_restore hvpOutS2.names (by rw [hvpOutS2.lengths.1, ← hvm2.1]; exact hbNm)
    have hparEq := base_truncate_restore hvpOutS2.parents (by rw [hvpOutS2.lengths.2.1, ← hvm2.1]; exact hbPar)
    have hrepEq := base_truncate_restore hvpOutS2.repeated (hvm2.2.2.1 ▸ hbRep)
    have hblkEq : vBlk = smOut.inpC.views.installed_blocks := by
      apply alloc.vec.Vec.ext
      unfold alloc.vec.Vec.truncate at hvBlk
      have eq := congrArg alloc.vec.Vec.val (Result.ok_injective hvBlk)
      rw [← eq, alloc.vec.Vec.from_val, hvm2.2.2.2.2.2]; exact hvpOutS2.blocks
    have hmod1 := hModJ1.1; simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hmod1
    have hmodJ := journaled_rollback _ _ _ _ lawfulKey_u32 hmod1 hmMod
    have hord1 := hOrdJ1.1; simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hord1
    have hordJ := journaled_rollback _ _ _ _ Check.lawfulKey_arcStr hord1 hmOrd
    have hart1 := hArtJ1.1; simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hart1
    have hartJ := journaled_rollback _ _ _ _ lawfulKey_u32 hart1 hmArt
    have hcop1 := hCopJ1.1; simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hcop1
    have hcopJ := journaled_rollback _ _ _ _ lawfulKey_u32 hcop1 hmCop
    have hcof1 := hCofJ1.1; simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hcof1
    have hcofJ := journaled_rollback _ _ _ _ lawfulKey_u32 hcof1 hmCof
    have hown1 := hOwnJ1.1; simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hown1
    have hownJ := ModuleCodec.owner_journal_rollback hown1 hmOwn
    exact ⟨⟨by dsimp only; rw [hclF.1]; exact hmodJ.1, fun m hm0 => by dsimp only; rw [hclF.1]; exact hmodJ.2.2.trans (hModJ1.2 m (List.mem_cons_of_mem _ hm0))⟩,
      ⟨by dsimp only; rw [hclF.2.1]; exact hordJ.1, fun m hm0 => by dsimp only; rw [hclF.2.1]; exact hordJ.2.2.trans (hOrdJ1.2 m (List.mem_cons_of_mem _ hm0))⟩,
      ⟨by dsimp only; rw [hclF.2.2.1]; exact hartJ.1, fun m hm0 => by dsimp only; rw [hclF.2.2.1]; exact hartJ.2.2.trans (hArtJ1.2 m (List.mem_cons_of_mem _ hm0))⟩,
      ⟨by dsimp only; rw [hclF.2.2.2.2.1]; exact hcopJ.1, fun m hm0 => by dsimp only; rw [hclF.2.2.2.2.1]; exact hcopJ.2.2.trans (hCopJ1.2 m (List.mem_cons_of_mem _ hm0))⟩,
      ⟨by dsimp only; rw [hclF.2.2.2.2.2.1]; exact hcofJ.1, fun m hm0 => by dsimp only; rw [hclF.2.2.2.2.2.1]; exact hcofJ.2.2.trans (hCofJ1.2 m (List.mem_cons_of_mem _ hm0))⟩,
      ⟨by rw [hclF.2.2.2.1]; exact hownJ.1, fun m hm0 => by rw [hclF.2.2.2.1]; exact hownJ.2.2.trans (hOwnJ1.2 m (List.mem_cons_of_mem _ hm0))⟩,
      hclF.2.2.2.2.2.2.1.trans hcloEq, hclF.2.2.2.2.2.2.2.1.trans hidEq,
      hclF.2.2.2.2.2.2.2.2.1.trans hnmEq, hclF.2.2.2.2.2.2.2.2.2.1.trans hparEq,
      hclF.2.2.2.2.2.2.2.2.2.2.1.trans hrepEq, hclF.2.2.2.2.2.2.2.2.2.2.2.1.trans hblkEq,
      hclF.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hNatMod1, hclF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hNatIdx1⟩
  obtain ⟨hModJ2, hOrdJ2, hArtJ2, hCopJ2, hCofJ2, hOwnJ2, hClo2, hId2, hNm2, hPar2, hRep2, hBlk2,
    hNatMod2, hNatIdx2⟩ := hrb2Views
  -- Extract `TermsPhysOK s2.t`, `TermNamesIn s2.t s2.env.names`, `SingleBaseImage` transport, and `TermsPrefix smOut.inpC.t sf.t`
  obtain ⟨hfz1Phys, _, hfz1Ar, hfz1Lv, _⟩ := terms_freeze_phys_frame hp.terms.phys hp.termNames hfz1_call
  have htpInS : TermsPrefix smIn.inpC.t s.t := by
    have hpw := hm'.chain
    rw [List.pairwise_append] at hpw
    exact hpw.2.2 _ (List.mem_map.mpr ⟨smIn, List.mem_reverse.mpr List.mem_cons_self, rfl⟩) s.t (by simp)
  have htpInTf1 : TermsPrefix smIn.inpC.t tf1 :=
    TermsPrefix.trans htpInS ⟨hfz1Ar.packed.symm ▸ List.prefix_refl _, hfz1Ar.extra.symm ▸ List.prefix_refl _,
      hfz1Ar.level_args.symm ▸ List.prefix_refl _, hfz1Ar.wide_masks.symm ▸ List.prefix_refl _,
      hfz1Ar.nats.symm ▸ List.prefix_refl _, hfz1Ar.strs.symm ▸ List.prefix_refl _,
      hfz1Lv.symm ▸ List.prefix_refl _⟩
  have hfz1Back := terms_freeze_backing hfz1_call
  have hrw1Back := terms_rewind_backing hrw1_call
  have hbl1 : tf1.scope.base_len.val ≤ termLen smIn.inpC.t.scope := by
    have h1 : tf1.scope.base_len = s.t.scope.base_len := hfz1Back.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := hm'.savedBaseLen smIn List.mem_cons_self
    have h3 := hmk1.packed.terms.phys.store.terms.freeBounds.baseLen
    rw [h1, h2]; exact h3
  obtain ⟨ht2Phys, htn2_in, _, _⟩ := terms_rewind_phys_frame hmk1.packed.terms.phys hmk1.packed.termNames
    hfz1Phys htpInTf1 hbl1 hmk1.terms hrw1_call
  have htn2 : TermNamesIn s2.t s2.env.names := by
    have hlenEq : arenaLen s2.env.names = arenaLen smIn.inpC.env.names := by
      rw [← arenaVals_length hwNm2, hag1.2.2.2.2.2.2.1, ← hmk1.agrees.2.2.2.2.2.2.1, arenaVals_length hst1.1]
    exact ⟨fun i u hu => hlenEq ▸ htn2_in.levels i u hu,
      fun i n hn => hlenEq ▸ htn2_in.nodes i n hn⟩
  have htpOutS2 : TermsPrefix smOut.inpC.t s2.t := by
    have hpw := hm'.chain
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw
    rw [List.pairwise_append] at hpw
    have h0 : TermsPrefix smOut.inpC.t smIn.inpC.t := by
      have h1 := hpw.1; rw [List.pairwise_append] at h1
      exact h1.2.2 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        smIn.inpC.t (by simp)
    exact TermsPrefix.trans h0 hExt1F.1
  obtain ⟨hfz2Phys, _, hfz2Ar, hfz2Lv, _⟩ := terms_freeze_phys_frame ht2Phys htn2 hfz2
  have htpOutTf2 : TermsPrefix smOut.inpC.t tf2 :=
    TermsPrefix.trans htpOutS2 ⟨hfz2Ar.packed.symm ▸ List.prefix_refl _, hfz2Ar.extra.symm ▸ List.prefix_refl _,
      hfz2Ar.level_args.symm ▸ List.prefix_refl _, hfz2Ar.wide_masks.symm ▸ List.prefix_refl _,
      hfz2Ar.nats.symm ▸ List.prefix_refl _, hfz2Ar.strs.symm ▸ List.prefix_refl _,
      hfz2Lv.symm ▸ List.prefix_refl _⟩
  have hfz2Back := terms_freeze_backing hfz2
  have hrw2Back := terms_rewind_backing hrw2
  have hbl2 : tf2.scope.base_len.val ≤ termLen smOut.inpC.t.scope := by
    have h1 : tf2.scope.base_len = s2.t.scope.base_len := hfz2Back.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : s2.t.scope.base_len = tf1.scope.base_len := hrw1Back.1
    have h3 : tf1.scope.base_len = s.t.scope.base_len := hfz1Back.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h4 := hm'.savedBaseLen smOut (List.mem_cons_of_mem _ List.mem_cons_self)
    have h5 := hmk2.packed.terms.phys.store.terms.freeBounds.baseLen
    rw [h1, h2, h3, h4]; exact h5
  obtain ⟨htfPhys, _, hteqSf, hlvlsSf⟩ := terms_rewind_phys_frame hmk2.packed.terms.phys hmk2.packed.termNames
    hfz2Phys htpOutTf2 hbl2 hmk2.terms hrw2
  have hbaseLenSf : sf.t.scope.base_len = s.t.scope.base_len := by
    rw [hrw2Back.1, hfz2Back.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrw1Back.1, hfz1Back.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hhintsSf : sf.t.scope.hints.packed = s.t.scope.hints.packed := by
    rw [hrw2Back.2.1, hfz2Back.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hrw1Back.2.1, hfz1Back.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have htpOutSf : TermsPrefix smOut.inpC.t sf.t :=
    ⟨hteqSf.packed.symm ▸ List.prefix_refl _,
     hteqSf.extra.symm ▸ List.prefix_refl _,
     hteqSf.level_args.symm ▸ List.prefix_refl _,
     hteqSf.wide_masks.symm ▸ List.prefix_refl _,
     hteqSf.nats.symm ▸ List.prefix_refl _,
     hteqSf.strs.symm ▸ List.prefix_refl _,
     hlvlsSf.symm ▸ List.prefix_refl _⟩
  have hdepsTail2 : MemoTailClear s2.dependencies :=
    rollback_depsTail hp.depsTail (hsmInCp.symm ▸ hinner)
  -- Transport `SingleBaseImage` across `s → s2 → sf`
  have hSingleStep1 := (ModuleRollbackProof.rollbackPackedImage hp hm' (hsmInCp.symm ▸ hinner)).1
  have hSingleStep2 : ∀ img, SingleBaseImage s2 img → SingleBaseImage sf img :=
    ModuleRollbackProof.rollbackImage ht2Phys htn2 hwNm2 hwNk2
      (hag2.2.1.trans (hjEnv1.2.1 smOut.e0 (by simp)))
      (hag2.2.2.2.1.trans (hjEnv1.2.2.2.1 smOut.e0 (by simp)))
      (hag2.2.2.2.2.2.1.trans (hjEnv1.2.2.2.2.2.1 smOut.e0 (by simp))) houter
  have hlenMs : srest.length = ms.length := by
    have hlen := hm'.model.lenEq; simp only [hkMarks, List.length_cons] at hlen; omega
  have horder : ∀ n ∈ ms, n.len ≤ mOut.len := fun n hn => by
    have hdesc := hm'.model.markDesc
    simp only [hkMarks, List.map_cons] at hdesc
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp hdesc).2).1 _ (List.mem_map_of_mem hn)
  have hmarksOut : RepMarksM sf kBase ⟨gOut.rows, srest⟩ ctr := {
    mark := fun i m hi => by
      have h0 := hm'.mark (i + 2) m hi
      simpa only [List.length_cons, show srest.length + 1 + 1 - 1 - (i + 2) = srest.length - 1 - i by omega] using h0
    readers := by
      have hlenG : gOut.marks.length = srest.length := hrepOut.marks.model.lenEq.trans hlenMs.symm
      rw [← hlenG]; exact hrepOut.marks.readers
    transaction := by
      have hp := hm'.parents 1 smOut rfl
      rw [htx2, hp]; cases srest <;> rfl
    parents := fun i m hi => hm'.parents (i + 2) m hi
    owners := by
      have hnd := (List.nodup_cons.mp (List.nodup_cons.mp hm'.owners.1).2).2
      exact ⟨hnd, fun m hm0 => hm'.owners.2 m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0))⟩
    journaled := hEnvJ2
    modules := hModJ2
    ordinals := hOrdJ2
    artifacts := hArtJ2
    copies := hCopJ2
    copyOf := hCofJ2
    ownerUndo := ⟨hOwnJ2.1, hOwnJ2.2, fun hnil => by
      dsimp only at hnil
      have hgNil : gOut.marks = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hrepOut.marks.model.lenEq, ← hlenMs, hnil]; rfl)
      exact hrepOut.marks.ownerUndo.2.2 hgNil⟩
    repeatedWF := hrepOut.marks.repeatedWF
    parentsIdentitiesWF := hrepOut.marks.parentsIdentitiesWF
    viewChain := by
      have hpw := hm'.viewChain
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw
      rw [List.pairwise_append] at hpw
      have hpw1 := hpw.1
      rw [List.pairwise_append] at hpw1
      have hpw2 := hpw1.1
      rw [List.pairwise_append] at hpw2
      rw [List.pairwise_append]
      refine ⟨hpw2.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have h0 := hpw2.2.2 a ha smOut.inpC.views (by simp)
      refine ⟨h0.lengths, by rw [hClo2]; exact h0.closures, by rw [hNm2]; exact h0.names,
        by rw [hPar2]; exact h0.parents, by rw [hId2]; exact h0.identities,
        by rw [hRep2]; exact h0.repeated, by rw [hBlk2]; exact h0.blocks, fun hact => ?_⟩
      obtain ⟨m0, hm0Rev, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mp hm0Rev)
      have hjK : j + 2 < k.marks.length := by rw [hkMarks]; simp [← hlenMs]; exact (List.getElem?_eq_some_iff.mp hj).1
      let mk0 := k.marks[j + 2]'hjK
      have hmk0At : k.marks[j + 2]? = some mk0 := List.getElem?_eq_getElem hjK
      have hmv0 := (hm'.markViews (j + 2) m0 mk0 hj hmk0At).1
      have hcur0 := (hm'.mark (j + 2) m0 hj).viewsMark.2.2.2.1
      have hmk0Act : mk0.view.isSome = true := by rw [← hmv0, hcur0]; exact hact
      have htopAct := (hinv.marksView (j + 2) mk0 hmk0At hmk0Act).2 mIn (by rw [hkMarks]; simp)
      rw [hmInKind] at htopAct; cases htopAct.1
    chain := by
      have hpw := hm'.chain
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw
      rw [List.pairwise_append] at hpw
      have hpw1 := hpw.1
      rw [List.pairwise_append] at hpw1
      have hpw2 := hpw1.1
      rw [List.pairwise_append] at hpw2
      rw [List.pairwise_append]
      refine ⟨hpw2.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      exact TermsPrefix.trans (hpw2.2.2 a ha smOut.inpC.t (by simp)) htpOutSf
    nameChain := by
      have hpw := hm'.nameChain
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw
      rw [List.pairwise_append] at hpw
      have hpw1 := hpw.1
      rw [List.pairwise_append] at hpw1
      have hpw2 := hpw1.1
      rw [List.pairwise_append] at hpw2
      rw [List.pairwise_append]
      refine ⟨hpw2.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have h0 := hpw2.2.2 a ha smOut.inpC.env (by simp)
      exact ⟨by show arenaVals a.names <+: arenaVals sf.env.names
                rw [hag2.2.2.2.2.2.2.1, ← hmk2.agrees.2.2.2.2.2.2.1]; exact h0.1,
        by show arenaVals a.name_keys <+: arenaVals sf.env.name_keys
           rw [hag2.2.2.2.2.2.2.2, ← hmk2.agrees.2.2.2.2.2.2.2]; exact h0.2⟩
    depUndo := fun m hm0 => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm0
      have hdesc1 : smOut.cp.dependency_undo.val ≤ smIn.cp.dependency_undo.val :=
        (List.pairwise_cons.mp hm'.depUndoDesc).1 _ (List.mem_map_of_mem List.mem_cons_self)
      have hdesc2 : m.cp.dependency_undo.val ≤ smOut.cp.dependency_undo.val :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hm'.depUndoDesc).2).1 _ (List.mem_map_of_mem hm0)
      have hdu1Out : DepUndoAt s2 smOut :=
        depUndoAt_rollback_outer (hm'.depUndo smOut (List.mem_cons_of_mem _ List.mem_cons_self))
          (hm'.depUndo smIn List.mem_cons_self) hdesc1 hmk1.memoLen hmk1.packed.depsTail
          hp.depsTail hdrain1 hloop1 htrunc1
      have hdu1M : DepUndoAt s2 m :=
        depUndoAt_rollback_outer (hm'.depUndo m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0)))
          (hm'.depUndo smIn List.mem_cons_self) (le_trans hdesc2 hdesc1) hmk1.memoLen hmk1.packed.depsTail
          hp.depsTail hdrain1 hloop1 htrunc1
      exact depUndoAt_rollback_outer hdu1M hdu1Out hdesc2 hmk2.memoLen hmk2.packed.depsTail
        hdepsTail2 hdrain2 hloop2 htrunc2
    outermost := fun hnil => by
      dsimp only at hnil
      have hgNil : gOut.marks = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hrepOut.marks.model.lenEq, ← hlenMs, hnil]; rfl)
      exact hrepOut.marks.outermost hgNil
    depUndoDesc := (List.pairwise_cons.mp (List.pairwise_cons.mp hm'.depUndoDesc).2).2
    outermostUndo := fun m hm0 => by
      cases hs : srest with
      | nil => rw [hs] at hm0; cases hm0
      | cons a t =>
        rw [hs] at hm0
        exact hm'.outermostUndo m (by simp [hs, hm0])
    constant := fun m hm0 => by
      have hc := hm'.constant m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0))
      rw [hbase2, hbase1, hroot2, hroot1, hthreads2, hthreads1]; exact hc
    natives := fun m hm0 => by
      have hn := hm'.natives m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0))
      rw [hNatMod2, hNatIdx2]; exact hn
    savedBaseLen := fun m hm0 => by
      rw [hbaseLenSf]
      exact hm'.savedBaseLen m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0))
    savedPackedHints := fun m hm0 => by
      rw [hhintsSf]
      exact hm'.savedPackedHints m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0))
    savedBaseImage := fun m hm0 img himg =>
      hSingleStep2 img (hSingleStep1 img
        (hm'.savedBaseImage m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm0)) img himg))
    model := {
      lenEq := hlenMs
      markBounds := fun n hn => by
        have hle := horder n hn
        have hmkle := hm'.model.markBounds mOut (by rw [hkMarks]; simp)
        simp only [kBase, List.length_take]; omega
      markDesc := by
        have hd := hm'.model.markDesc; simp only [hkMarks, List.map_cons] at hd
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
      markArtBounds := fun n hn => by
        have hordArt : n.artLen ≤ mOut.artLen := by
          have hd := hm'.model.markArtDesc; simp only [hkMarks, List.map_cons] at hd
          exact (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).1 n.artLen (List.mem_map_of_mem hn)
        have hmkle := hm'.model.markArtBounds mOut (by rw [hkMarks]; simp)
        simp only [kBase, Model.KM.artifactsAt, List.length_drop, Nat.sub_sub_self hmkle]
        exact hordArt
      markArtDesc := by
        have hd := hm'.model.markArtDesc; simp only [hkMarks, List.map_cons] at hd
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).2
      markIdentity := fun i hi => by
        dsimp only at hi
        have hi' : i + 2 < (smIn :: smOut :: srest).length := by simp only [List.length_cons]; omega
        have h0 := hm'.model.markIdentity (i + 2) hi'
        have hle := horder (ms[i]'(hlenMs ▸ hi)) (List.getElem_mem _)
        have htake : kBase.toK.entries.take (ms[i]'(hlenMs ▸ hi)).len =
            k.toK.entries.take (ms[i]'(hlenMs ▸ hi)).len := by
          simp only [kBase, Model.KM.toK, ← List.map_take, List.take_take, Nat.min_eq_left hle]
        have hget : k.marks[i + 2]'(hm'.model.lenEq ▸ hi') = ms[i]'(hlenMs ▸ hi) := by simp [hkMarks]
        simpa only [kBase, htake, hget, List.getElem_cons_succ] using h0
      markChecked := fun i hi e he => by
        dsimp only at hi
        have hi' : i + 2 < (smIn :: smOut :: srest).length := by simp only [List.length_cons]; omega
        have hle := horder (ms[i]'(hlenMs ▸ hi)) (List.getElem_mem _)
        have hget : k.marks[i + 2]'(hm'.model.lenEq ▸ hi') = ms[i]'(hlenMs ▸ hi) := by simp [hkMarks]
        have he' : e ∈ k.entries.take (k.marks[i + 2]'(hm'.model.lenEq ▸ hi')).len := by
          rw [hget]; simpa only [kBase, List.take_take, Nat.min_eq_left hle] using he
        exact hm'.model.markChecked (i + 2) hi' e he' }
    markViews := fun i m mk hm0 hmk0 => by
      obtain ⟨hiso, hrv⟩ := hm'.markViews (i + 2) m mk hm0 (by rw [hkMarks]; exact hmk0)
      have hle := horder mk (List.mem_of_getElem? hmk0)
      have hent : kBase.entries.take mk.len = k.entries.take mk.len := by
        simp only [kBase, List.take_take, Nat.min_eq_left hle]
      have hart : kBase.artifactsAt mk.artLen = k.artifactsAt mk.artLen := by
        have hordArt : mk.artLen ≤ mOut.artLen := by
          have hd := hm'.model.markArtDesc; simp only [hkMarks, List.map_cons] at hd
          exact (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).1 mk.artLen
            (List.mem_map_of_mem (List.mem_of_getElem? hmk0))
        have hmkle := hm'.model.markArtBounds mOut (by rw [hkMarks]; simp)
        simpa only [kBase, Model.KM.artifactsAt] using
          Model.KM.artifactsAt_drop_of_le (k := k) hmkle hordArt
      refine ⟨hiso, ?_⟩
      simpa only [kBase, hent, hart] using repViews_same_marks_failed (mks := ms) (fl := false) hrv
    rootView := fun i m mk hm0 hmk0 hv => by
      exfalso
      have h1 := (hinv.marksView (i + 2) mk (by rw [hkMarks]; exact hmk0) hv).2 mIn (by rw [hkMarks]; simp)
      rw [hmInKind] at h1; cases h1.1 }
  have hnmEq : arenaVals sf.env.names = arenaVals smOut.inpC.env.names :=
    hag2.2.2.2.2.2.2.1.trans hmk2.agrees.2.2.2.2.2.2.1.symm
  have hnkEq : arenaVals sf.env.name_keys = arenaVals smOut.inpC.env.name_keys :=
    hag2.2.2.2.2.2.2.2.trans hmk2.agrees.2.2.2.2.2.2.2.symm
  have hnpFwd : NamesPrefix smOut.inpC.env sf.env := ⟨hnmEq ▸ List.prefix_refl _, hnkEq ▸ List.prefix_refl _⟩
  have hnpBwd : NamesPrefix sf.env smOut.inpC.env := ⟨hnmEq ▸ List.prefix_refl _, hnkEq ▸ List.prefix_refl _⟩
  have htpBwd : TermsPrefix sf.t smOut.inpC.t :=
    ⟨hteqSf.packed ▸ List.prefix_refl _,
     hteqSf.extra ▸ List.prefix_refl _,
     hteqSf.level_args ▸ List.prefix_refl _,
     hteqSf.wide_masks ▸ List.prefix_refl _,
     hteqSf.nats ▸ List.prefix_refl _,
     hteqSf.strs ▸ List.prefix_refl _,
     hlvlsSf ▸ List.prefix_refl _⟩
  have hcellsFwd := termsCellsExtend_of_prefix hmk2.packed.terms.phys htfPhys htpOutSf
  have hcellsBwd := termsCellsExtend_of_prefix htfPhys hmk2.packed.terms.phys htpBwd
  have hExtFwd : ArenasExtend smOut.inpC sf :=
    ⟨htpOutSf, hnpFwd, hcellsFwd.1, hcellsFwd.2,
     fun i v hv => by rwa [arenaCell_eq_vals hwNmSf, hnmEq, ← arenaCell_eq_vals hst2.1],
     fun i v hv => by rwa [arenaCell_eq_vals hwNkSf, hnkEq, ← arenaCell_eq_vals hst2.2.1]⟩
  have hExtBwd : ArenasExtend sf smOut.inpC :=
    ⟨htpBwd, hnpBwd, hcellsBwd.1, hcellsBwd.2,
     fun i v hv => by rwa [arenaCell_eq_vals hst2.1, ← hnmEq, ← arenaCell_eq_vals hwNmSf],
     fun i v hv => by rwa [arenaCell_eq_vals hst2.2.1, ← hnkEq, ← arenaCell_eq_vals hwNkSf]⟩
  exact ⟨rfl, hExtFwd, hExtBwd, ⟨gOut.rows, srest⟩, rfl,
    { notFailed := hrepOut.notFailed
      packed := hrepOut.packed
      partialShape := hrepOut.partialShape
      live := hrepOut.live
      views := hrepOut.views
      marks := hmarksOut
      caches := { hrepOut.caches with }
      jobs := { hrepOut.jobs with model := { lenEq := hrepOut.jobs.model.lenEq, entries := hrepOut.jobs.model.entries } }
      identityOK := hrepOut.identityOK
      prefixSafeRowRefs := hrepOut.prefixSafeRowRefs }⟩

private theorem installed_unmasked {sFl sOut : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {v : Model.View} {idx : Model.ModIdx}
    (rep : RepM sFl k g ctr) (inv : k.Inv) (active : k.view = some v) (owner : v.module = idx)
    (back : ArenasExtend sOut sFl)
    (blocks : List.Forall₂
      (fun blk e => List.Forall₂ (fun h r => DenotesName sOut h r.name) blk.val e.wireRows)
      sFl.views.installed_blocks.val (k.entries.filter (·.owner == some idx))) :
    ∀ blk ∈ sFl.views.installed_blocks.val, ∀ h ∈ blk.val,
      unmaskedRows sFl.views.partial_definitions.val g.rows h = g.rows h := by
  intro blk present h member
  obtain ⟨entry, found, block⟩ := List.Forall₂.mem_left blocks present
  obtain ⟨row, inWire, denoted⟩ := List.Forall₂.mem_left block member
  obtain ⟨inEntries, owned⟩ := List.mem_filter.mp found
  have rowOwner := Model.KM.ownerOf_of_mem inv inEntries ((entry.wireRows_mem_iff row).mp inWire)
  rw [beq_iff_eq.mp owned, ← owner] at rowOwner
  apply unmaskedRows_of_not_mem
  intro d hd same
  obtain ⟨mask, inMask, _, _, _, named, _⟩ := List.Forall₂.mem_left rep.views.maskedExact hd
  rw [same] at named
  have eq := named.functional (denoted.mono back)
  exact rep.views.maskOwners v active mask inMask (eq.symm ▸ rowOwner)

private theorem unmasked_rec_display
    {sFl sOut : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrepFl : RepM sFl k g ctr)
    (hkeysOut : sOut.env.name_keys = sFl.env.name_keys)
    (hdomSame : ∀ h, (unmaskedRows sFl.views.partial_definitions.val g.rows h).isSome ↔ (g.rows h).isSome)
    (hlookCopOf : ∀ x, lookupModU32 sOut.views.copy_of x = lookupModU32 sFl.views.copy_of x)
    (hExtOutFl : ArenasExtend sOut sFl) :
    RecDisplaySuffixAt sOut (unmaskedRows sFl.views.partial_definitions.val g.rows)
      (sFl.views.installed_blocks.val.flatMap (·.val)) := by
  let rows2 := unmaskedRows sFl.views.partial_definitions.val g.rows
  have hndPds := hrepFl.views.maskedNodup
  intro x d par suf sufStr oh opar dnH dnPar hmem hx hpar hrec hcell hsuf hcoX hcoP hdnH hdnP
  have hxOld : g.rows x = some d := by
    have hout : ∀ d0 ∈ sFl.views.partial_definitions.val, d0.«name» ≠ x := by
      intro d0 hd0 heq
      rw [← heq] at hx
      change unmaskedRows sFl.views.partial_definitions.val g.rows d0.«name» = some d at hx
      rw [unmaskedRows_of_mem hndPds hd0] at hx
      cases Option.some.inj hx
      obtain ⟨_, _, _, _, _, _, _, hk⟩ := hrec
      have hp := (hrepFl.views.maskedDeclOK d hd0).plain
      rw [hk] at hp; exact hp.elim
    simpa only [unmaskedRows_of_not_mem hout] using hx
  have hparOld : ∃ dPar, g.rows par = some dPar := by
    obtain ⟨dP, hdP⟩ := hpar
    change rows2 par = some dP at hdP
    have present : (rows2 par).isSome := by rw [hdP]; rfl
    exact Option.isSome_iff_exists.mp ((hdomSame par).mp present)
  have hcellOld : arenaCell sFl.env.name_keys x.val = some (.Str par suf) := by
    rw [← hkeysOut]; exact hcell
  rw [hlookCopOf] at hcoX hcoP
  exact hrepFl.views.recDisplaySuffix x d par suf sufStr oh opar dnH dnPar hmem hxOld hparOld
    hrec hcellOld hsuf hcoX hcoP (hdnH.mono hExtOutFl) (hdnP.mono hExtOutFl)

private theorem commit_module_inner_for_encode_sim_strong
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hnative : k.nativeNameOf M.index = some M.name)
    (hview : ∃ v, k.view = some v ∧ v.module = M.index ∧ v.root = false ∧
      (∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf k M))
    (hmarks : k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
      mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
      mIn.view = none ∧ mIn.masked = [] ∧
      smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
      { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
      mcp.module) used rest (r, s')) :
    (r = .Ok () →
      let k' : Model.KM := { k.flushed with view := none, masked := [], marks := mOut :: ms }
      ∃ g',
        k.toK.FlushOK ∧
        ArenasExtend s s' ∧
        (∀ h, (∀ d ∈ s.views.partial_definitions.val, d.«name» ≠ h) →
          g'.rows h = g.rows h) ∧
        (∀ d ∈ s.views.partial_definitions.val, g'.rows d.«name» = some d) ∧
        (∀ blk ∈ s.views.installed_blocks.val, ∀ h ∈ blk.val, g'.rows h = g.rows h) ∧
        g'.marks = (smOut :: srest).map EnterViewProof.clearMarkDeps ∧
        (∀ i : U32, lookupArtifactMap s'.views.artifacts i =
          lookupArtifactMap s.views.artifacts i) ∧
        PrePublishInv k' M ∧
        RepMPrePublish s' k' M g' ctr ∧
        InnerCommitPostExtra s s' k' g' ∧
        List.Forall₂
          (fun blk e => List.Forall₂ (fun h r => DenotesName s' h r.name) blk.val e.wireRows)
          s.views.installed_blocks.val (k'.entries.filter (·.owner == some M.index)) ∧
        RecDisplaySuffixAt s' g'.rows (s.views.installed_blocks.val.flatMap (·.val)) ∧
        (∀ (sf : parse.Input) (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
          parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf) →
          rr = .Ok () ∧
          ArenasExtend smOut.inpC sf ∧ ArenasExtend sf smOut.inpC ∧
          ∃ gf, gf.marks = srest.map EnterViewProof.clearMarkDeps ∧
            RepM sf
              { k with
                entries := k.entries.take mOut.len
                marks := ms
                artifacts := k.artifactsAt mOut.artLen
                failed := false
                view := mOut.view
                masked := mOut.masked } gf ctr)) ∧
    (∀ err, r = .Err err →
      s'.transaction_failed = false ∧
      (∀ (o2 : Option InputId) (u2 rest2 : Cursor pureSignature) (sf : parse.Input)
          (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        AllReplies (LegalReply pureSessionProgram.closures o2) (u2 ++ rest2) →
        BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s' mcp.publication) u2 rest2 (rr, sf) →
        parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf)) ∧
      ∀ (sf : parse.Input) (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf) →
        rr = .Ok () ∧
        ArenasExtend smOut.inpC sf ∧ ArenasExtend sf smOut.inpC ∧
        ∃ gf, gf.marks = srest ∧
          RepM sf
            { k with
              entries := k.entries.take mOut.len
              marks := ms
              artifacts := k.artifactsAt mOut.artLen
              failed := false
              view := mOut.view
              masked := mOut.masked } gf ctr) := by
  obtain ⟨v, hkv, hvMod, hvRoot, hvClo⟩ := hview
  obtain ⟨hkMarks, hgMarks, hmInKind, hmOutKind, hmInView, hmInMask, hsmInCp, hsmOutCp⟩ := hmarks
  let s0 : parse.Input := { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
  have hcurSome : ∃ curOrd, s.views.current = some curOrd := by
    obtain ⟨curOrd, _, hcur, _⟩ := hrep.views.viewMatch.2.2.1 v hkv
    exact ⟨curOrd, hcur⟩
  obtain ⟨curOrd, hcur⟩ := hcurSome
  have hmInCpCurNone : mcp.module.views.current = none := by
    have h1 := (hrep.marks.markViews 0 smIn mIn (by rw [hgMarks]; rfl) (by rw [hkMarks]; rfl)).1
    rw [hmInView, hsmInCp] at h1
    cases hc : mcp.module.views.current with
    | none => rfl
    | some _ => rw [hc] at h1; cases h1
  have hmInCpBlks0 : mcp.module.views.blocks = 0#usize := by
    have hrv := (hrep.marks.markViews 0 smIn mIn (by rw [hgMarks]; rfl) (by rw [hkMarks]; rfl)).2
    have hblksNil : smIn.inpC.views.installed_blocks.val = [] := (hrv.viewMatch.2.1 hmInView).2
    have hvm := (hrep.marks.mark 0 smIn (by rw [hgMarks]; rfl)).viewsMark.2.2.2.2.2
    rw [hsmInCp, hblksNil, List.length_nil] at hvm
    exact UScalar.eq_of_val_eq hvm
  have hmOutViewNone : mOut.view = none := by
    cases hv : mOut.view with
    | none => rfl
    | some _ =>
      exfalso
      have h1 := (hinv.marksView 1 mOut (by rw [hkMarks]; rfl) (by simp [hv])).2 mIn (by rw [hkMarks]; simp)
      rw [hmInKind] at h1; cases h1.1
  have hmOutCpCurNone : mcp.publication.views.current = none := by
    have h1 := (hrep.marks.markViews 1 smOut mOut (by rw [hgMarks]; rfl) (by rw [hkMarks]; rfl)).1
    rw [hmOutViewNone, hsmOutCp] at h1
    cases hc : mcp.publication.views.current with
    | none => rfl
    | some _ => rw [hc] at h1; cases h1
  have hmOutLeIn : mOut.len ≤ mIn.len := by
    have hd := hrep.marks.model.markDesc
    rw [hkMarks, List.map_cons, List.pairwise_cons] at hd
    exact hd.1 mOut.len (by simp)
  -- Helper for the `.Err` branch: whenever `commit_checkpoint` returns `(.Err e, sMid0)` with
  -- `RepM` or `RepMFailed` on `sMid := { sMid0 with views := s.views }` (and `sMid0.views = s0.views`),
  -- the inner rollback restores `mIn`, and any subsequent outer rollback restores `mOut`!
  have hErrHelper : ∀ {u2 : Cursor pureSignature} {rs2 : ReplyState}
      {sMid0 s2 : parse.Input} {kMid : Model.KM}
      {rRb : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      {err0 : error_ast.Error error.Diagnostic},
      sMid0.views = s0.views →
      kMid.entries = k.entries → kMid.marks = k.marks → kMid.artifacts = k.artifacts →
      kMid.natives = k.natives → kMid.isRoot = k.isRoot →
      kMid.view = k.view → kMid.masked = k.masked →
      (if kMid.failed then RepMFailed { sMid0 with views := s.views } kMid g ctr
       else RepM { sMid0 with views := s.views } kMid g ctr) →
      Model.KM.Inv kMid →
      SimpleReplies pureSessionProgram.closures o rs2 u2 rs' →
      BodyRun (Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback sMid0 mcp.module) u2 rest (rRb, s2) →
      (match rRb with | .Ok _ => Result.ok (.Err err0, s2) | .Err _ => Result.ok (rRb, s2)) = Result.ok (r, s') →
      (r = .Ok () → False) ∧
      (∀ err, r = .Err err →
        s'.transaction_failed = false ∧
        (∀ (o2 : Option InputId) (u2 rest2 : Cursor pureSignature) (sf : parse.Input)
            (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
          AllReplies (LegalReply pureSessionProgram.closures o2) (u2 ++ rest2) →
          BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s' mcp.publication) u2 rest2 (rr, sf) →
          parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf)) ∧
        ∀ (sf : parse.Input) (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
          parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf) →
          rr = .Ok () ∧
          ArenasExtend smOut.inpC sf ∧ ArenasExtend sf smOut.inpC ∧
          ∃ gf, gf.marks = srest ∧
            RepM sf
              { k with
                entries := k.entries.take mOut.len
                marks := ms
                artifacts := k.artifactsAt mOut.artLen
                failed := false
                view := mOut.view
                masked := mOut.masked } gf ctr) := by
    intro u2 rs2 sMid0 s2 kMid rRb err0 hMidViews hMidEnt hMidMarks hMidArt hMidNat hMidRoot hMidView hMidMask hrepMid hinvMid hq2 hrbRun hfin
    let sMid : parse.Input := { sMid0 with views := s.views }
    have hMidPacked : RepPacked sMid g.rows ∧ RepMarksM sMid kMid g ctr := by
      cases hf : kMid.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrepMid
      · exact ⟨hrepMid.packed, hrepMid.marks⟩
      · exact ⟨hrepMid.packed, hrepMid.marks⟩
    have hMid0Packed : RepPacked sMid0 g.rows := by
      have hp := hMidPacked.1
      have hsame : sMid0 = { sMid with views := { sMid.views with installed_blocks := alloc.vec.Vec.new _ } } := by
        cases sMid0; dsimp only [sMid, s0] at hMidViews ⊢; congr 1
      rw [hsame]
      exact repPacked_congr_other hp rfl rfl rfl rfl
    have hMid0Marks : RepMarksM sMid0 kMid ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by
      have hm := hMidPacked.2
      have hsame : sMid0 = { sMid with views := { sMid.views with installed_blocks := alloc.vec.Vec.new _ } } := by
        cases sMid0; dsimp only [sMid, s0] at hMidViews ⊢; congr 1
      have hm' : RepMarksM sMid kMid ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; cases hgMarks; exact hm
      rw [hsame]
      exact { hm' with
        viewChain := by
          have hpw := hm'.viewChain
          rw [List.pairwise_append] at hpw ⊢
          refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          have h0 := hpw.2.2 a ha sMid.views (by simp)
          have haBlksNil : a.installed_blocks.val = [] := by
            obtain ⟨m0, hm0Rev, rfl⟩ := List.mem_map.mp ha
            have hm0Mem : m0 ∈ smIn :: smOut :: srest := List.mem_reverse.mp hm0Rev
            have hsmInNil : smIn.inpC.views.installed_blocks.val = [] :=
              ((hm'.markViews 0 smIn mIn rfl (by rw [hMidMarks, hkMarks]; rfl)).2.viewMatch.2.1 hmInView).2
            rcases List.mem_cons.mp hm0Mem with rfl | htail
            · exact hsmInNil
            · have hpw1 := hpw.1
              simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw1
              rw [List.pairwise_append] at hpw1
              have hm0In : m0.inpC.views ∈ srest.reverse.map (·.inpC.views) ++ [smOut.inpC.views] := by
                have h1 : m0.inpC.views ∈ (smOut :: srest).reverse.map (·.inpC.views) :=
                  List.mem_map.mpr ⟨m0, List.mem_reverse.mpr htail, rfl⟩
                simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using h1
              have hpre := (hpw1.2.2 m0.inpC.views hm0In smIn.inpC.views (by simp)).blocks
              rw [hsmInNil] at hpre
              simpa using hpre.symm
          exact ⟨h0.lengths, h0.closures, h0.names, h0.parents, h0.identities, h0.repeated,
            by rw [haBlksNil]; simp, h0.active⟩ }
    have hlocFlat0 : sMid0.views.«local».flat = none := by
      have hlocMid : sMid.views.«local».flat = none := by
        cases hf : kMid.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrepMid
        · exact hrepMid.views.localFlatNone
        · exact hrepMid.localFlatNone
      rw [hMidViews]; exact hlocMid
    have hlegal2 := SimpleReplies.allLegal hq2
    have hrbSrc0 : parse.transaction.Input.rollback sMid0 mcp.module = .ok (rRb, s2) :=
      hsmInCp ▸ rollback_body_packed_src hMid0Packed hMid0Marks (hMidMarks.trans hkMarks)
        (used := u2) (rest := []) (by rw [List.append_nil]; exact hlegal2)
        (by
          rw [hsmInCp]
          change (Twin.Body.Kernel.parse.transaction.Input.rollback sMid0 mcp.module).eval
            (Twin.Body.Kernel.parse.transaction.Input.rollback sMid0 mcp.module).entry (u2 ++ []) = .ok ((rRb, s2), [])
          rw [List.append_nil]
          exact BodyRun.truncate hrbRun)
    have htxMid : sMid.transaction = some mcp.module.owner := by
      rw [hMidPacked.2.transaction, hgMarks]; simp [hsmInCp]
    have hrbSrc : parse.transaction.Input.rollback sMid mcp.module = .ok (rRb, s2) := by
      have hsame : sMid0 = { sMid with views := { sMid.views with installed_blocks := alloc.vec.Vec.new _ } } := by
        cases sMid0; dsimp only [sMid, s0] at hMidViews ⊢; congr 1
      rw [rollback_congr_installed_blocks (blks := alloc.vec.Vec.new _) htxMid hmInCpBlks0, ← hsame]
      exact hrbSrc0
    -- Show `rRb = .Ok ()` via `owns_checkpoint`
    have hrRbOk : rRb = .Ok () := (ModuleRollbackProof.rollback_ok_iff_owner hrbSrc).mpr htxMid
    subst hrRbOk
    obtain ⟨hrEq, hs'Eq⟩ := Prod.mk.inj (Result.ok_injective hfin)
    subst hrEq; subst hs'Eq
    -- `s2.transaction_failed = false` directly from `rollback_fields hrbSrc`, and
    -- any outer rollback `s2 → sf` at `mcp.publication` is discharged by `rollback_module_artifact_exact`!
    have hfail2 : s2.transaction_failed = false := (rollback_fields hrbSrc).2.2.2.2.2.2.1
    have hrbOutTwin : ∀ (o2 : Option InputId) (u2 rest2 : Cursor pureSignature) (sf : parse.Input)
        (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        AllReplies (LegalReply pureSessionProgram.closures o2) (u2 ++ rest2) →
        BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s2 mcp.publication) u2 rest2 (rr, sf) →
        parse.transaction.Input.rollback s2 mcp.publication = .ok (rr, sf) := by
      intro o2 u2 rest2 sf rr hqOut hrb2Run
      have ⟨hpMid, hmMid, hlocFlatMid⟩ : RepPacked sMid g.rows ∧ RepMarksM sMid kMid g ctr ∧ sMid.views.«local».flat = none := by
        cases hf : kMid.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrepMid
        · exact ⟨hrepMid.packed, hrepMid.marks, hrepMid.views.localFlatNone⟩
        · exact ⟨hrepMid.packed, hrepMid.marks, hrepMid.localFlatNone⟩
      have hmMid' : RepMarksM sMid kMid ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; cases hgMarks; exact hmMid
      rw [← hsmOutCp] at hrb2Run ⊢
      exact rollback_body_packed_src_after_one hpMid hmMid' (hMidMarks.trans hkMarks)
        (hsmInCp ▸ hmInCpCurNone) (hsmOutCp ▸ hmOutCpCurNone)
        (hsmInCp.symm ▸ hrbSrc) hqOut hrb2Run
    refine ⟨fun h => (by cases h), fun err _ => ⟨hfail2, hrbOutTwin, fun sf rr houter => ?_⟩⟩
    have ⟨hrr, hExtF, hExtB, gf, hgfMarks, hrepSf⟩ := rollback_module_artifact_exact (blake3 := fun _ => default)
      hrepMid hinvMid (hMidMarks.trans hkMarks) hgMarks hmInKind hmOutKind hsmInCp hsmOutCp hrbSrc houter
    refine ⟨hrr, hExtF, hExtB, gf, hgfMarks, ?_⟩
    simpa only [Model.KM.artifactsAt, hMidEnt, hMidArt, hMidNat, hMidRoot] using hrepSf
  -- Peel `Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint`
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at hrun
  obtain ⟨⟨r1, sMid0⟩, u1, u2, rfl, hcpRun, hrun⟩ := BodyRun.bind hrun
  obtain ⟨rs1, hq1, hq2⟩ := SimpleReplies.split hq
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at hcpRun
  obtain ⟨rOwn, hOwn, hcpRun⟩ := BodyRun.lift_bind hcpRun
  have htx0 : s0.transaction = some mcp.module.owner := by
    change s.transaction = some mcp.module.owner
    rw [hrep.marks.transaction, hgMarks]; simp [hsmInCp]
  have hrOwnOk : rOwn = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at hOwn
    change (do
      let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 s0.transaction (some mcp.module.owner)
      if b = true then «ok» (core.result.Result.Ok ()) else _) = «ok» rOwn at hOwn
    rw [htx0] at hOwn
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, liftFun2, decide_true, bind_ok, ↓reduceIte] at hOwn
    exact (Result.ok_injective hOwn).symm
  subst hrOwnOk
  obtain ⟨closes, hcl, hcpRun⟩ := BodyRun.lift_bind hcpRun
  obtain ⟨⟨_, _⟩, vis, hcpRun⟩ := BodyRun.lift_bind hcpRun
  cases commitVisibility vis
  have hclosesTrue : closes = true := by
    simp only [hmInCpCurNone, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      parse.views.Input.in_module, core.option.Option.is_some, hcur, Option.isSome_some,
      Result.ok.injEq] at hcl
    exact hcl.symm
  subst hclosesTrue
  simp only [↓reduceDIte] at hcpRun
  obtain ⟨sel, u1a, u1b, rfl, hselRun, hcpRun⟩ := BodyRun.bind hcpRun
  obtain ⟨rs1a, hq1a, hq1b⟩ := SimpleReplies.split hq1
  obtain ⟨b1, _, _, _, hrvRun, hselTail⟩ := BodyRun.bind hselRun
  obtain ⟨hselOk, -⟩ := BodyRun.lift hselTail
  cases b1 with
  | true =>
    simp only [↓reduceIte] at hselOk
    obtain ⟨errRv, _, hselOk⟩ := bind_eq_ok hselOk
    cases Result.ok_injective hselOk
    obtain ⟨hcpFin, -⟩ := BodyRun.lift hcpRun
    obtain ⟨hr1Eq, hsMidEq⟩ := Prod.mk.inj (Result.ok_injective hcpFin)
    subst hr1Eq; subst hsMidEq
    obtain ⟨⟨rRb, s2⟩, hrbRun, hfin⟩ := BodyRun.bind_lift hrun
    have ⟨hNoOk, hErr⟩ := hErrHelper rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [hrep.notFailed.2, Bool.false_eq_true, ↓reduceIte]; exact hrep)
      hinv hq2 hrbRun hfin
    exact ⟨fun hr => absurd hr hNoOk, hErr⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hselOk
    cases Result.ok_injective hselOk
    obtain ⟨⟨rFl, sFl0⟩, u1b1, u1b2, rfl, hflRun, hcpRun⟩ := BodyRun.bind hcpRun
    obtain ⟨rs1b1, hq1b1, hq1b2⟩ := SimpleReplies.split hq1b
    obtain ⟨hExtFl, hrvFl, hFlViews, hFlOk, hFlErr⟩ :=
      flush_repM_without_blocks hrep hinv hq1b1 hflRun
    cases rFl with
    | Err errFl =>
      obtain ⟨hcpFin, -⟩ := BodyRun.lift hcpRun
      obtain ⟨hr1Eq, hsMidEq⟩ := Prod.mk.inj (Result.ok_injective hcpFin)
      subst hr1Eq; subst hsMidEq
      obtain ⟨⟨rRb, s2⟩, hrbRun, hfin⟩ := BodyRun.bind_lift hrun
      have hfailFl := hFlErr errFl rfl
      have hinvFail := Model.KM.inv_setFailed hinv
      have ⟨hNoOk, hErr⟩ := hErrHelper (kMid := { k with failed := true }) hFlViews rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only; simp only [↓reduceIte]; exact hfailFl)
        hinvFail hq2 hrbRun hfin
      exact ⟨fun hr => absurd hr hNoOk, hErr⟩
    | Ok uFl =>
      cases uFl
      obtain ⟨hFlushOK, hExtFlBack, hJobsFlEmpty, hrepFl⟩ := hFlOk rfl
      have hinvFl : Model.KM.Inv k.flushed := Model.KM.inv_flushed hinv hFlushOK
      let sFl : parse.Input := { sFl0 with views := s.views }
      have hsFl0Eq : sFl0 = { sFl with views := { sFl.views with installed_blocks := alloc.vec.Vec.new _ } } := by
        cases sFl0; dsimp only [sFl, s0] at hFlViews ⊢; congr 1
      -- Peel `restore_partial_definitions`, `commit_transaction`, `IndexMap.commit` × 3,
      -- `ModuleViews.commit`, `clear_dependencies`, `refresh_context false`!
      obtain ⟨s2_0, uRest, uRestTail, rfl, hrestRun, hcpRun⟩ := BodyRun.bind hcpRun
      obtain ⟨e5, uCt, uCtTail, rfl, hctRun, hcpRun⟩ := BodyRun.bind hcpRun
      obtain ⟨im, him, hcpRun⟩ := BodyRun.lift_bind hcpRun
      obtain ⟨im1, him1, hcpRun⟩ := BodyRun.lift_bind hcpRun
      obtain ⟨im2, him2, hcpRun⟩ := BodyRun.lift_bind hcpRun
      obtain ⟨mv, hmv, hcpRun⟩ := BodyRun.lift_bind hcpRun
      obtain ⟨s3, uClose, uCloseTail, rfl, hcloseRun, hcpRun⟩ := BodyRun.bind hcpRun
      obtain ⟨s4, hs4, hrcRun⟩ := BodyRun.lift_bind hcloseRun
      obtain ⟨hcpFin, -⟩ := BodyRun.lift hcpRun
      have hparSome : mcp.module.parent = some mcp.publication.owner := by
        have hp := hrep.marks.parents 0 smIn (by rw [hgMarks]; rfl)
        rw [hsmInCp, hgMarks] at hp
        simpa [hsmOutCp] using hp
      simp only [hparSome, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hcpFin
      obtain ⟨hr1Eq, hsMidEq⟩ := Prod.mk.inj (Result.ok_injective hcpFin)
      subst hr1Eq; subst hsMidEq
      obtain ⟨hOuterFin, -⟩ := BodyRun.lift hrun
      obtain ⟨hrEq, hs'Eq⟩ := Prod.mk.inj (Result.ok_injective hOuterFin)
      subst hrEq; subst hs'Eq
      have hlegal1b2 := SimpleReplies.allLegal hq1b2
      have hqRest : AllReplies (LegalReply pureSessionProgram.closures o) uRest :=
        fun x hx => hlegal1b2 x (List.mem_append_left _ hx)
      have hqCt : AllReplies (LegalReply pureSessionProgram.closures o) uCt :=
        fun x hx => hlegal1b2 x (List.mem_append_right _ (List.mem_append_left _ hx))
      have hqClose : AllReplies (LegalReply pureSessionProgram.closures o) uClose :=
        fun x hx => hlegal1b2 x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx)))
      have hkvFl : k.flushed.view = some v := hkv
      have hkMarksFl : k.flushed.marks = mIn :: mOut :: ms := hkMarks
      have hartNoneM : k.flushed.artifactOf M.index = none := by
        cases ha : k.flushed.artifactOf M.index with
        | none => rfl
        | some art =>
          have hvok := hinvFl.viewOK
          rw [hkvFl] at hvok
          unfold Model.KM.artifactOf at ha
          cases hf : k.flushed.artifacts.find? (fun p => p.1 == M.index) with
          | none => rw [hf] at ha; cases ha
          | some p =>
            have hmem := List.mem_of_find?_eq_some hf
            have hp1 : p.1 = M.index := by simpa using List.find?_some hf
            exact False.elim (hvok.2.2.1 p (by simpa [Model.KM.artifactsAt] using hmem) (hp1.trans hvMod.symm))
      have hmaskedFind : ∀ m ∈ k.flushed.masked, ∃ r, Model.findRow k.flushed.toK.entries m.actualName = some r ∧ r = m.original := by
        intro m hm
        have hvok := hinvFl.viewOK; rw [hkvFl] at hvok
        obtain ⟨r, hfind, hreq, _, _⟩ := hvok.2.2.2.2 m hm
        rw [List.take_length] at hfind
        exact ⟨r, hfind, hreq.symm⟩
      have htailInactive : ∀ m ∈ mOut :: ms, m.view = none := by
        intro m mem
        obtain ⟨i, found⟩ := List.getElem?_of_mem mem
        cases active : m.view with
        | none => rfl
        | some v =>
          exfalso
          have prior := (hinvFl.marksView (i + 1) m (by rw [hkMarksFl]; exact found)
            (by simp [active])).2 mIn (by rw [hkMarksFl]; simp)
          rw [hmInKind] at prior
          cases prior.1
      have hmaskedFlags : ∀ m ∈ k.flushed.masked,
          m.original.partialFlag = true ∧ m.original.unsafeFlag = false := by
        intro m mem
        have hvok := hinvFl.viewOK
        rw [hkvFl] at hvok
        obtain ⟨r, _, found, isPartial, safety⟩ := hvok.2.2.2.2 m mem
        exact ⟨found ▸ isPartial, found ▸ safety⟩
      have hnoDeferred : deferredIndices k.flushed.toK.entries = [] := by
        have h0 := hrepFl.jobs.model.lenEq
        rw [hJobsFlEmpty, List.length_nil] at h0
        exact List.eq_nil_of_length_eq_zero h0.symm
      dsimp only at hrestRun hrcRun
      obtain ⟨hrepOut, hextraFl, hExtFlOut, hkeysOut, hlookArt, _, hdomSame⟩ :=
        commit_close_after_flush_core hrepFl.packed hrepFl.partialShape hrepFl.live (.of_caches hrepFl.caches)
          hrepFl.identityOK hrepFl.marks (repViewsCloseInput_of_views hrepFl.views hnative hkv hvMod)
          hrepFl.notFailed.2 hnoDeferred hJobsFlEmpty
          hartNoneM hmaskedFind hmaskedFlags (Model.KM.allRows_names_nodup hinvFl) hnative
          ⟨hkv, hvMod, hvRoot, fun o => by
            rw [hvClo]; simp [Model.closureOf, Model.closureOf', Model.KM.flushed]⟩
          hkMarks hgMarks htailInactive (hsmInCp ▸ hmInCpCurNone) hcur hsFl0Eq hqRest hqCt hqClose
          hrestRun hctRun him him1 him2 (hsmInCp ▸ hmv) hs4 hrcRun
      let sOut : parse.Input := { s3 with transaction := mcp.module.parent, transaction_failed := false }
      let k' : Model.KM := { k.flushed with view := none, masked := [], marks := mOut :: ms }
      let rows2 := unmaskedRows sFl.views.partial_definitions.val g.rows
      let g' : RepGhost := ⟨rows2, (smOut :: srest).map EnterViewProof.clearMarkDeps⟩
      have hndPds := hrepFl.views.maskedNodup
      simp only [hsmInCp] at hrepOut hextraFl hExtFlOut hkeysOut hlookArt
      have hExtOutFl := hextraFl.arenasBack
      have hlookCopOf := hextraFl.copyOfAgree
      have hextra : InnerCommitPostExtra s sOut k' g' := {
        rootViewEq := hextraFl.rootViewEq.trans hrvFl
        jobsEmpty := hextraFl.jobsEmpty
        dirImportsEmpty := hextraFl.dirImportsEmpty
        blocksEmpty := hextraFl.blocksEmpty
        partialEmpty := hextraFl.partialEmpty
        localEmpty := hextraFl.localEmpty
        copiesRouting := hextraFl.copiesRouting
        quotientDisplay := hextraFl.quotientDisplay
        quotientCopyOwners := hextraFl.quotientCopyOwners
        eqCopyIsEqName := hextraFl.eqCopyIsEqName
        anonNotCopied := hextraFl.anonNotCopied
        repeatedFlatOK := hextraFl.repeatedFlatOK
        copiesRepeated := hextraFl.copiesRepeated
        declarationCounts := hextraFl.declarationCounts
        ownerSupport := hextraFl.ownerSupport
        copyRoutesDistinct := hextraFl.copyRoutesDistinct
        modulesAgree := hextraFl.modulesAgree
        ordinalsAgree := hextraFl.ordinalsAgree
        namesEq := hextraFl.namesEq
        copyOfAgree := hextraFl.copyOfAgree
        artifactsFlatEq := hextraFl.artifactsFlatEq
        arenasBack := ArenasExtend.trans hextraFl.arenasBack hExtFlBack }
      -- `PrePublishInv k' M`
      have hpreInv : PrePublishInv k' M :=
        ⟨k, v, mIn, mOut, ms, hinv, hrep.notFailed.2, hkv, hvMod, hvRoot, hvClo, hFlushOK,
          hkMarks, hmInKind, hmOutKind, hmInView, hmInMask, rfl⟩
      -- `List.Forall₂` on `installed_blocks`
      have hblksForall : List.Forall₂
          (fun blk e => List.Forall₂ (fun h r => DenotesName sOut h r.name) blk.val e.wireRows)
          s.views.installed_blocks.val (k'.entries.filter (·.owner == some M.index)) := by
        have hnatV : (k.flushed.nativeNameOf v.module).isSome := by
          change (k.nativeNameOf v.module).isSome; rw [hvMod, hnative]; rfl
        obtain ⟨_, _, _, _, _, _, _, _, hblks⟩ := hrepFl.views.viewMatch.2.2.1 v hkv
        have hbf := (hblks hnatV).2
        rw [hvMod] at hbf
        exact hbf.imp fun blk e hfl => hfl.imp fun h r hdn => hdn.mono hExtFlOut
      have hblkSameRow := installed_unmasked (sFl := sFl) hrepFl hinvFl hkvFl hvMod hExtOutFl hblksForall
      have hrecSuf := unmasked_rec_display (sFl := sFl) (sOut := sOut)
        hrepFl hkeysOut hdomSame hlookCopOf hExtOutFl
      -- Outer rollback conclusion
      have hcheckedOut : ∀ e ∈ k.entries.take mOut.len, e.checked = true := by
        have := hrep.marks.model.markChecked 1 (by rw [hgMarks]; simp)
        simpa [hkMarks] using this
      have hsOutEq : sOut =
          { s3 with transaction := some mcp.publication.owner, transaction_failed := false } := by
        dsimp only [sOut]
        rw [hparSome]
      refine ⟨fun _ => ⟨g', hFlushOK, hsOutEq ▸ ArenasExtend.trans hExtFl hExtFlOut,
        fun h hout => unmaskedRows_of_not_mem hout,
        fun d hd => unmaskedRows_of_mem hndPds hd,
        hblkSameRow, rfl, hsOutEq ▸ hlookArt, hpreInv, hsOutEq ▸ hrepOut, hsOutEq ▸ hextra,
        hsOutEq ▸ hblksForall, hsOutEq ▸ hrecSuf,
        fun sf rr hrbOut =>
          rollback_prepublish_outer (s' := sOut) hrepOut hextra hinv hkMarks rfl hmInKind hmOutKind
            hsmOutCp hcheckedOut (by rw [hsOutEq]; exact hrbOut)⟩,
        fun _ h => by cases h⟩

/-- Taking the writer's blocks and committing its inner checkpoint preserves artifact lookups and
the captured block rows. Masked rows are restored to their saved declarations. On success the
encoder receives the pre-publication representation. On either result, rolling back the outer
publication checkpoint restores the represented input. -/
theorem commit_module_inner_for_encode_sim
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {M : Model.ModuleArg} {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hnative : k.nativeNameOf M.index = some M.name)
    (hview : ∃ v, k.view = some v ∧ v.module = M.index ∧ v.root = false ∧
      (∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf k M))
    (hmarks : k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
      mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
      mIn.view = none ∧ mIn.masked = [] ∧
      smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
      { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
      mcp.module) used rest (r, s')) :
    (r = .Ok () →
      let k' : Model.KM := { k.flushed with view := none, masked := [], marks := mOut :: ms }
      ∃ g',
        k.toK.FlushOK ∧
        ArenasExtend s s' ∧
        (∀ h, (∀ d ∈ s.views.partial_definitions.val, d.«name» ≠ h) →
          g'.rows h = g.rows h) ∧
        (∀ d ∈ s.views.partial_definitions.val, g'.rows d.«name» = some d) ∧
        (∀ blk ∈ s.views.installed_blocks.val, ∀ h ∈ blk.val, g'.rows h = g.rows h) ∧
        g'.marks = (smOut :: srest).map EnterViewProof.clearMarkDeps ∧
        (∀ i : U32, lookupArtifactMap s'.views.artifacts i =
          lookupArtifactMap s.views.artifacts i) ∧
        PrePublishInv k' M ∧
        RepMPrePublish s' k' M g' ctr ∧
        List.Forall₂
          (fun blk e => List.Forall₂ (fun h r => DenotesName s' h r.name) blk.val e.wireRows)
          s.views.installed_blocks.val (k'.entries.filter (·.owner == some M.index)) ∧
        RecDisplaySuffixAt s' g'.rows (s.views.installed_blocks.val.flatMap (·.val)) ∧
        (∀ (sf : parse.Input) (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
          parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf) →
          rr = .Ok () ∧
          ∃ gf, gf.marks = srest.map EnterViewProof.clearMarkDeps ∧
            RepM sf
              { k with
                entries := k.entries.take mOut.len
                marks := ms
                artifacts := k.artifactsAt mOut.artLen
                failed := false
                view := mOut.view
                masked := mOut.masked } gf ctr)) ∧
    (∀ err, r = .Err err →
      s'.transaction_failed = false ∧
      ∀ (sf : parse.Input) (rr : core.result.Result Unit (error_ast.Error error.Diagnostic)),
        parse.transaction.Input.rollback s' mcp.publication = .ok (rr, sf) →
        rr = .Ok () ∧
        ∃ gf, gf.marks = srest ∧
          RepM sf
            { k with
              entries := k.entries.take mOut.len
              marks := ms
              artifacts := k.artifactsAt mOut.artLen
              failed := false
              view := mOut.view
              masked := mOut.masked } gf ctr) := by
  obtain ⟨hOk, hErr⟩ := commit_module_inner_for_encode_sim_strong hrep hinv hq hnative hview hmarks hrun
  refine ⟨fun hr => ?_, fun err herr => let ⟨h1, _, h2⟩ := hErr err herr; ⟨h1, fun sf rr h => let ⟨r1, _, _, gf, r2, r3⟩ := h2 sf rr h; ⟨r1, gf, r2, r3⟩⟩⟩
  obtain ⟨g', a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11, a12, a13⟩ := hOk hr
  exact ⟨g', a1, a2, a3, a4, a5, a6, a7, a8, a9, a11, a12, fun sf rr h => let ⟨r1, _, _, gf, r2, r3⟩ := a13 sf rr h; ⟨r1, gf, r2, r3⟩⟩

/-! ### 8. Target 3 (`commit_encodes`): BLAKE3 hash, `InstalledRows`, outer publish & full simulation -/

/-! #### 8A. `blake3M6_section_hash`, `InstalledRows.from_owned` Twin transfer, and `InstalledArtifactMatches` -/

private theorem blake3M6_section_hash (bs : Slice Std.U8) (h : Array Std.U8 32#usize)
    (hh : parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher.hash () bs = .ok h) :
    MultiProcess.digestOfArray h = MultiProcess.blake3 (MultiProcess.bytesOfU8List bs.val) := by
  unfold parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher.hash
    parse.artifact.io.section_hash at hh
  have hhEq := Result.ok_injective hh
  subst hhEq
  have hlen : (MultiProcess.bytesOfU8List bs.val).length ≤ Usize.max := by
    simpa only [MultiProcess.bytesOfU8List, List.length_map] using bs.property
  unfold MultiProcess.blake3
  rw [dite_eq_left hlen]
  congr 1
  apply congrArg parse.artifact.io.blake3Digest
  apply Slice.ext
  simp only [Slice.from_val, MultiProcess.bytesOfU8List, List.map_map]
  have hrt : (fun b : Std.U8 => MultiProcess.u8OfUInt8 (UInt8.ofNat b.val)) = id := by
    funext b; unfold MultiProcess.u8OfUInt8; apply UScalar.eq_of_val_eq
    have hb : b.val < 256 := b.hBounds
    change (UScalar.ofNatCore (UInt8.ofNat b.val).toNat _).val = b.val
    rw [UScalar.ofNatCore_val_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]
  simp only [Function.comp_def, hrt, List.map_id]

private theorem committed_display_name_lookup {s : parse.Input} {nm disp : U32}
    (h : parse.views.Input.committed_display_name s nm = .ok disp) :
    ∃ od, lookupModU32 s.views.copy_of nm = .ok od ∧ od.getD nm = disp := by
  unfold parse.views.Input.committed_display_name at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  have hdisp := Result.ok_injective h
  refine ⟨o, ho, ?_⟩
  cases o with
  | none =>
    simp only [core.option.OptionShared0T.copied] at ho1
    cases Result.ok_injective ho1
    exact hdisp
  | some d =>
    simp only [core.option.OptionShared0T.copied] at ho1
    cases Result.ok_injective ho1
    exact hdisp

private theorem installed_rows_pack_local {input : parse.Input} {rows : parse.artifact.arena.Rows}
    {addresses : Slice (Array U8 32#usize × U32)} {installed : parse.artifact.InstalledRows}
    (call : parse.artifact.InstalledRows.from_owned input rows addresses = .ok installed) :
    ∃ (displays : alloc.vec.Vec U32) (nameBound levelBound termBound : Usize),
      List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = .ok display)
        rows.declarations.val displays.val ∧
      verified_arena.Arena.len input.env.names = .ok nameBound ∧
      verified_arena.Arena.len input.t.u.levels = .ok levelBound ∧
      scope_backend.Storage.node_len input.t.scope = .ok termBound ∧
      storage.packed.MappedArtifactRows.from_owned rows.names.deref rows.levels.deref
        rows.level_parameters.deref rows.terms.deref rows.declarations.deref displays.deref
        addresses nameBound levelBound termBound = .ok installed := by
  have hloop : ∀ (i : Usize) (before after : alloc.vec.Vec U32),
      parse.artifact.InstalledRows.from_owned_loop input rows before i = .ok after →
      ∃ displays, after.val = before.val ++ displays ∧
        List.Forall₂ (fun key display => parse.views.Input.committed_display_name input key = .ok display)
          (rows.declarations.val.drop i.val) displays := by
    intro i before after
    generalize hrem : rows.declarations.val.length - i.val = rem
    induction rem using Nat.strong_induction_on generalizing i before after with
    | ind rem ih =>
      intro h
      rw [parse.artifact.InstalledRows.from_owned_loop] at h
      split at h
      · rename_i hMore
        obtain ⟨key, indexed, h⟩ := bind_eq_ok h
        obtain ⟨display, lookup, h⟩ := bind_eq_ok h
        obtain ⟨appended, pushed, h⟩ := bind_eq_ok h
        simp only [lift, bind_ok] at h
        have more : i.val < rows.declarations.val.length := by simpa [alloc.vec.Vec.len] using hMore
        let next := Std.Usize.wrapping_add i 1#usize
        have advanced : next.val = i.val + 1 := by
          rw [Std.Usize.wrapping_add_val_eq]
          have hlen := rows.declarations.property
          have h1 : (1#usize : Usize).val = 1 := rfl
          have hltSz : i.val + 1 < UScalar.size .Usize := by
            have hltMax : i.val + 1 ≤ Usize.max := by omega
            have hmax : Usize.max + 1 = UScalar.size .Usize := by
              simp only [Usize.max, UScalar.size, Usize.numBits, UScalarTy.Usize_numBits_eq]
              have := Nat.one_le_two_pow (n := System.Platform.numBits)
              omega
            omega
          rw [h1]; exact Nat.mod_eq_of_lt hltSz
        obtain ⟨displays, afterEq, paired⟩ := ih _ (by omega) next appended after rfl h
        have hKey : rows.declarations.val[i.val]'more = key := by
          rw [alloc.vec.Vec.index_slice_index] at indexed
          unfold alloc.vec.Vec.index_usize at indexed
          rw [alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem more] at indexed
          exact Result.ok_injective indexed
        refine ⟨display :: displays, ?_, ?_⟩
        · rw [afterEq, Leap.Refinement.Models.vec_push_val pushed, List.append_assoc]; rfl
        · rw [List.drop_eq_getElem_cons more, hKey, ← advanced]
          exact .cons lookup paired
      · rename_i hDone
        cases Result.ok_injective h
        have done : rows.declarations.val.length ≤ i.val := by
          change ¬ (i.val < (alloc.vec.Vec.len rows.declarations).val) at hDone
          simpa [alloc.vec.Vec.len] using hDone
        rw [List.drop_eq_nil_of_le done]
        exact ⟨[], by simp, .nil⟩
  unfold parse.artifact.InstalledRows.from_owned at call
  obtain ⟨displays, readDisplays, call⟩ := bind_eq_ok call
  obtain ⟨listed, displayList, displayed⟩ := hloop 0#usize _ displays readDisplays
  simp only [env.Environment.impl.names, bind_ok] at call
  obtain ⟨names, nameBound, call⟩ := bind_eq_ok call
  obtain ⟨levels, levelBound, call⟩ := bind_eq_ok call
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨terms, termBound, call⟩ := bind_eq_ok call
  obtain ⟨value, packed, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  refine ⟨displays, names, levels, terms, ?_, nameBound, levelBound, termBound, packed⟩
  have hzero : (0#usize : Usize).val = 0 := rfl
  have hwith : (alloc.vec.Vec.with_capacity U32 (alloc.vec.Vec.len rows.declarations)).val = [] := rfl
  simpa only [displayList, hwith, List.nil_append, hzero, List.drop_zero] using displayed

private theorem natOfBytesLE_u8ListToUInt8_local :
    ∀ bs : List U8, Leap.Image.natOfBytesLE (Layered.Check.u8ListToUInt8 bs) =
      Leap.Image.leValue (bs.map U8.bv)
  | [] => rfl
  | b :: bs => by
    simp only [Layered.Check.u8ListToUInt8, List.map_cons, Leap.Image.natOfBytesLE,
      Leap.Image.leValue, UInt8.toNat_ofNat']
    have hb : b.val % 2 ^ 8 = b.bv.toNat := Nat.mod_eq_of_lt b.bv.isLt
    rw [hb]
    exact congrArg (fun x => b.bv.toNat + 256 * x) (natOfBytesLE_u8ListToUInt8_local bs)

private theorem u8ListToUInt8_to_le_bytes_local (w : U32) :
    Layered.Check.u8ListToUInt8 (core.num.U32.to_le_bytes w).val = Layered.Check.le32 w.val := by
  have hlen : (Layered.Check.u8ListToUInt8 (core.num.U32.to_le_bytes w).val).length = 4 := by
    simp only [Layered.Check.u8ListToUInt8, List.length_map]
    exact (core.num.U32.to_le_bytes w).property
  have hnat : Leap.Image.natOfBytesLE (Layered.Check.u8ListToUInt8 (core.num.U32.to_le_bytes w).val) = w.val := by
    rw [natOfBytesLE_u8ListToUInt8_local]
    have h : (core.num.U32.to_le_bytes w).val.map U8.bv = w.bv.toLEBytes := by
      simp [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    rw [h, Leap.Image.leValue_toLEBytes _ _ rfl]
    rfl
  generalize hbs : Layered.Check.u8ListToUInt8 (core.num.U32.to_le_bytes w).val = bs at hlen hnat ⊢
  rcases bs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp only [Leap.Image.natOfBytesLE] at hnat
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  simp only [Layered.Check.le32, List.cons.injEq, and_true]
  exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [UInt8.toNat_ofNat']; omega)),
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [UInt8.toNat_ofNat']; omega)),
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [UInt8.toNat_ofNat']; omega)),
    UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [UInt8.toNat_ofNat']; omega))⟩

private theorem u32_from_to_le_bytes_local (word : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes word) = word := by
  apply U32.bv_eq_imp_eq
  have octets : List.map U8.bv (core.num.U32.to_le_bytes word).val = word.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    change List.map id _ = _
    exact List.map_id _
  apply BitVec.eq_of_toNat_eq
  change (BitVec.fromLEBytes (List.map U8.bv (core.num.U32.to_le_bytes word).val)).toNat = word.bv.toNat
  rw [octets, BitVec.fromLEBytes_toLEBytes (by decide : 32 % 8 = 0), BitVec.toNat_cast]

private theorem artifact_id_prefix_local {s : Slice U8} {word : U32} {rest : List U8}
    (h : s.val = (core.num.U32.to_le_bytes word).val ++ rest) :
    storage.packed.artifact_id s = .ok word := by
  let enc := core.num.U32.to_le_bytes word
  have hlen : enc.val.length = 4 := enc.property
  have idxEq : ∀ (i : Usize) (x : U8), s.val[i.val]? = some x → Slice.index_usize s i = .ok x := by
    intro i x hx; simp only [Slice.index_usize, Slice.getElem?_Usize_eq, hx]
  have h0 : s.val[(0#usize : Usize).val]? = some (enc.val[0]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [enc, hlen]), List.getElem?_eq_getElem (by simp [enc, hlen])]; rfl
  have h1 : s.val[(1#usize : Usize).val]? = some (enc.val[1]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [enc, hlen]), List.getElem?_eq_getElem (by simp [enc, hlen])]; rfl
  have h2 : s.val[(2#usize : Usize).val]? = some (enc.val[2]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [enc, hlen]), List.getElem?_eq_getElem (by simp [enc, hlen])]; rfl
  have h3 : s.val[(3#usize : Usize).val]? = some (enc.val[3]'(by omega)) := by
    rw [h, List.getElem?_append_left (by simp [enc, hlen]), List.getElem?_eq_getElem (by simp [enc, hlen])]; rfl
  unfold storage.packed.artifact_id
  rw [idxEq _ _ h0, bind_ok, idxEq _ _ h1, bind_ok, idxEq _ _ h2, bind_ok, idxEq _ _ h3, bind_ok]
  have harr : Array.make 4#usize ([enc.val[0]'(by omega), enc.val[1]'(by omega),
      enc.val[2]'(by omega), enc.val[3]'(by omega)]) = enc := by
    apply Aeneas.Std.Array.ext
    change [enc.val[0]'(by omega), enc.val[1]'(by omega),
      enc.val[2]'(by omega), enc.val[3]'(by omega)] = enc.val
    have h4 : ∀ (xs : List U8) (hx : xs.length = 4),
        [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] = xs := by
      intro xs hx
      rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
      all_goals first | rfl | (simp at hx)
    exact h4 enc.val hlen
  rw [harr, u32_from_to_le_bytes_local]

private theorem usize_div_eq_local {a b : Usize} (hb : 0 < b.val) :
    (a / b : Result Usize) =
      .ok (UScalar.ofNatCore (a.val / b.val) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.hBounds)) := by
  have hne : b.val ≠ 0 := Nat.ne_of_gt hb
  have hbv : (b.bv != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h; exact hne (by change b.bv.toNat = 0; rw [h]; rfl)
  change UScalar.div a b = _
  unfold UScalar.div
  rw [ite_eq_left hbv]
  congr 1

private theorem packed_row_local {α : Type} (out : storage.packed.MappedArtifactRows)
    (bufArc : alloc.sync.Arc (alloc.vec.Vec U8)) (hdata : out.data = flat.Data.Bytes bufArc)
    (prefixBytes suffixBytes : List U8) (entries : List α) (encode : α → List U8)
    {width : Usize} (positive : 0 < width.val) (size : ∀ entry, (encode entry).length = width.val)
    (backing : (alloc.sync.Arc.deref bufArc).val = prefixBytes ++ entries.flatMap encode ++ suffixBytes)
    (table : core.ops.range.Range Usize)
    (hstart : table.start.val = prefixBytes.length)
    (hend : table.«end».val = prefixBytes.length + width.val * entries.length) (i : Usize) :
    ∃ o, out.row table width i = .ok o ∧ o.map (·.val) = entries[i.val]?.map encode := by
  have hflatLen : ∀ (l : List α), (l.flatMap encode).length = width.val * l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, size x, ih, Nat.mul_add, Nat.mul_one]; omega
  have hle : table.start.val ≤ table.«end».val := by omega
  have hdivVal : (table.«end».val - table.start.val) / width.val = entries.length := by
    rw [hend, hstart, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ positive]
  unfold storage.packed.MappedArtifactRows.row
  have hlenOk : core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len table =
      .ok (UScalar.ofNatCore (table.«end».val - table.start.val)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) table.«end».hBounds)) := rfl
  rw [hlenOk, bind_ok, usize_div_eq_local positive, bind_ok]
  by_cases within : i.val < entries.length
  · split
    · rename_i hge
      change i.val ≥ (table.«end».val - table.start.val) / width.val at hge
      rw [hdivVal] at hge; omega
    · simp only [lift, bind_ok]
      have hbackLen : prefixBytes.length + width.val * entries.length + suffixBytes.length =
          (alloc.sync.Arc.deref bufArc).val.length := by
        rw [backing]; simp only [List.length_append, hflatLen]
      have hEndLt : table.«end».val < UScalar.size .Usize := by
        have := table.«end».hBounds
        simp only [UScalar.size, UScalarTy.Usize_numBits_eq] at this ⊢; exact this
      have hmulBound : i.val * width.val < width.val * entries.length := by
        rw [Nat.mul_comm width.val entries.length]; exact Nat.mul_lt_mul_of_pos_right within positive
      have hmulVal : (Std.Usize.wrapping_mul i width).val = i.val * width.val := by
        rw [Std.Usize.wrapping_mul_val_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hstVal : (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)).val =
          prefixBytes.length + i.val * width.val := by
        rw [Std.Usize.wrapping_add_val_eq, hmulVal, hstart]; exact Nat.mod_eq_of_lt (by omega)
      have hendStep : (i.val + 1) * width.val ≤ width.val * entries.length := by
        rw [Nat.mul_comm width.val entries.length]; exact Nat.mul_le_mul_right width.val within
      have hstepEq : i.val * width.val + width.val = (i.val + 1) * width.val := by rw [Nat.succ_mul]
      have hi3Val : (Std.Usize.wrapping_add (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) width).val =
          prefixBytes.length + i.val * width.val + width.val := by
        rw [Std.Usize.wrapping_add_val_eq, hstVal]; exact Nat.mod_eq_of_lt (by omega)
      rw [hdata]
      simp only [flat.Data.bytes, lift, bind_ok]
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
        core.slice.index.SliceIndexRangeUsizeSlice.index
      dsimp only
      have hok :
          (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) ≤
            (Std.Usize.wrapping_add (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) width) ∧
          (Std.Usize.wrapping_add (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)) width).val ≤
            (alloc.sync.Arc.deref bufArc).deref.val.length := by
        refine ⟨?_, ?_⟩
        · change (Std.Usize.wrapping_add table.start (Std.Usize.wrapping_mul i width)).val ≤ _
          rw [hstVal, hi3Val]; omega
        · simp only [alloc.vec.Vec.deref, Slice.from_val, hi3Val]; omega
      rw [ite_eq_left hok, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [List.getElem?_eq_getElem within, Option.map_some, Option.map_some]
      simp only [Slice.from_val, List.slice, alloc.vec.Vec.deref, hstVal, hi3Val, Nat.add_sub_cancel_left]
      let before := (entries.take i.val).flatMap encode
      let after := (entries.drop (i.val + 1)).flatMap encode
      have splitEntries : entries = entries.take i.val ++ entries[i.val] :: entries.drop (i.val + 1) := by
        conv_lhs => rw [← List.take_append_drop i.val entries]
        rw [List.drop_eq_getElem_cons within]
      have entryBytes : (alloc.sync.Arc.deref bufArc).val =
          (prefixBytes ++ before) ++ encode entries[i.val] ++ (after ++ suffixBytes) := by
        have splitBytes := congrArg (fun xs => xs.flatMap encode) splitEntries
        simp only [List.flatMap_append, List.flatMap_cons] at splitBytes
        rw [backing, splitBytes]; simp only [before, after, List.append_assoc]
      have offsetEq : (prefixBytes ++ before).length = prefixBytes.length + i.val * width.val := by
        rw [List.length_append, hflatLen, List.length_take, Nat.min_eq_left within.le, Nat.mul_comm]
      rw [entryBytes, ← offsetEq, List.append_assoc, List.drop_left,
        List.take_append_of_le_length (size _).ge, List.take_of_length_le (size _).le]
  · split
    · rw [List.getElem?_eq_none (Nat.le_of_not_gt within)]; exact ⟨none, rfl, rfl⟩
    · rename_i hlt
      have hlt' : i.val < (table.«end».val - table.start.val) / width.val := Nat.lt_of_not_ge hlt
      rw [hdivVal] at hlt'; omega

private theorem from_owned_loop0_bytes :
    ∀ (it : core.slice.iter.Iter U32) (buf out : alloc.vec.Vec U8),
      storage.packed.MappedArtifactRows.from_owned_loop0 it buf = .ok out →
      out.val = buf.val ++ (sliceRest it).flatMap (fun w => (core.num.U32.to_le_bytes w).val) := by
  intro it
  induction hlen : (sliceRest it).length using Nat.strong_induction_on generalizing it with
  | ind n ih =>
    intro buf out h
    rw [storage.packed.MappedArtifactRows.from_owned_loop0] at h
    obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    cases hsr : sliceRest it with
    | nil =>
      rw [hsr] at ho; cases ho
      cases Result.ok_injective h; simp
    | cons w tl =>
      rw [hsr] at ho; cases ho
      rw [hsr] at hrest hlen
      simp only [lift, bind_ok] at h
      obtain ⟨buf1, hbuf1, h⟩ := bind_eq_ok h
      have hbuf1v : buf1.val = buf.val ++ (core.num.U32.to_le_bytes w).val := by
        simpa [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hbuf1
      have hrec := ih tl.length (by simp [← hlen]) it1 (by rw [hrest]; rfl) buf1 out h
      rw [hrec, hbuf1v, hrest, List.tail_cons, List.flatMap_cons, List.append_assoc]

private theorem from_owned_loop2_bytes :
    ∀ (it : core.slice.iter.Iter U32) (buf out : alloc.vec.Vec U8),
      storage.packed.MappedArtifactRows.from_owned_loop2 it buf = .ok out →
      out.val = buf.val ++ (sliceRest it).flatMap (fun w => (core.num.U32.to_le_bytes w).val) := by
  intro it
  induction hlen : (sliceRest it).length using Nat.strong_induction_on generalizing it with
  | ind n ih =>
    intro buf out h
    rw [storage.packed.MappedArtifactRows.from_owned_loop2] at h
    obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
    obtain ⟨ho, hrest⟩ := slice_next_rest hnext
    cases hsr : sliceRest it with
    | nil =>
      rw [hsr] at ho; cases ho
      cases Result.ok_injective h; simp
    | cons w tl =>
      rw [hsr] at ho; cases ho
      rw [hsr] at hrest hlen
      simp only [lift, bind_ok] at h
      obtain ⟨buf1, hbuf1, h⟩ := bind_eq_ok h
      have hbuf1v : buf1.val = buf.val ++ (core.num.U32.to_le_bytes w).val := by
        simpa [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hbuf1
      have hrec := ih tl.length (by simp [← hlen]) it1 (by rw [hrest]; rfl) buf1 out h
      rw [hrec, hbuf1v, hrest, List.tail_cons, List.flatMap_cons, List.append_assoc]

private theorem from_owned_loop1_bytes :
    ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter Bool))
      (buf out : alloc.vec.Vec U8),
      storage.packed.MappedArtifactRows.from_owned_loop1 it buf = .ok out →
      out.val = buf.val ++ ((sliceRest it.fst).zip (sliceRest it.snd)).flatMap
        (fun e => (core.num.U32.to_le_bytes e.1).val ++ [if e.2 then 1#u8 else 0#u8]) := by
  intro it
  induction hlen : (sliceRest it.fst).length using Nat.strong_induction_on generalizing it with
  | ind n ih =>
    intro buf out h
    rw [storage.packed.MappedArtifactRows.from_owned_loop1] at h
    obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext
    obtain ⟨⟨o1, f1⟩, hf1, hnext⟩ := bind_eq_ok hnext
    obtain ⟨ho1, hrf1⟩ := slice_next_rest hf1
    cases hsrf : sliceRest it.fst with
    | nil =>
      rw [hsrf] at ho1; cases ho1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnext)
      cases Result.ok_injective h; simp
    | cons w tl1 =>
      rw [hsrf] at ho1 hrf1 hlen; cases ho1
      obtain ⟨⟨o2, s1⟩, hs1, hnext⟩ := bind_eq_ok hnext
      obtain ⟨ho2, hrs1⟩ := slice_next_rest hs1
      cases hsrs : sliceRest it.snd with
      | nil =>
        rw [hsrs] at ho2; cases ho2
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnext)
        cases Result.ok_injective h; simp
      | cons p tl2 =>
        rw [hsrs] at ho2 hrs1; cases ho2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
        simp only [lift, bind_ok] at h
        obtain ⟨buf1, hbuf1, h⟩ := bind_eq_ok h
        obtain ⟨buf2, hbuf2, h⟩ := bind_eq_ok h
        have hbuf1v : buf1.val = buf.val ++ (core.num.U32.to_le_bytes w).val := by
          simpa [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hbuf1
        have hflag : core.convert.num.FromU8Bool.from p = if p then 1#u8 else 0#u8 := by
          cases p <;> rfl
        have hbuf2v : buf2.val = buf1.val ++ [if p then 1#u8 else 0#u8] := by
          rw [Leap.Refinement.Models.vec_push_val hbuf2, hflag]
        have hrec := ih tl1.length (by simp [← hlen]) ⟨f1, s1⟩ (by simp [hrf1]) buf2 out h
        rw [hrec, hbuf2v, hbuf1v, hrf1, hrs1]
        simp [List.append_assoc]

private theorem from_owned_loop3_bytes :
    ∀ (it : core.iter.adapters.zip.Zip
        (core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter U32))
        (core.slice.iter.Iter (Array Std.U8 32#usize × U32)))
      (buf out : alloc.vec.Vec U8),
      storage.packed.MappedArtifactRows.from_owned_loop3 it buf = .ok out →
      out.val = buf.val ++
        (((sliceRest it.fst.fst).zip (sliceRest it.fst.snd)).zip (sliceRest it.snd)).flatMap
          (fun e => (core.num.U32.to_le_bytes e.1.1).val ++ (core.num.U32.to_le_bytes e.1.2).val ++
            e.2.1.val ++ (core.num.U32.to_le_bytes e.2.2).val) := by
  intro it
  induction hlen : (sliceRest it.fst.fst).length using Nat.strong_induction_on generalizing it with
  | ind n ih =>
    intro buf out h
    rw [storage.packed.MappedArtifactRows.from_owned_loop3] at h
    obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext
    obtain ⟨⟨o12, it12⟩, hnext12, hnext⟩ := bind_eq_ok hnext
    unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at hnext12
    dsimp only [core.iter.traits.iterator.IteratorSliceIter] at hnext12
    obtain ⟨⟨o1, f1⟩, hf1, hnext12⟩ := bind_eq_ok hnext12
    obtain ⟨ho1, hrf1⟩ := slice_next_rest hf1
    cases hsr1 : sliceRest it.fst.fst with
    | nil =>
      rw [hsr1] at ho1; cases ho1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnext12)
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnext)
      cases Result.ok_injective h; simp
    | cons d tl1 =>
      rw [hsr1] at ho1 hrf1 hlen; cases ho1
      obtain ⟨⟨o2, f2⟩, hf2, hnext12⟩ := bind_eq_ok hnext12
      obtain ⟨ho2, hrf2⟩ := slice_next_rest hf2
      cases hsr2 : sliceRest it.fst.snd with
      | nil =>
        rw [hsr2] at ho2; cases ho2
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnext12)
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnext)
        cases Result.ok_injective h; simp
      | cons disp tl2 =>
        rw [hsr2] at ho2 hrf2; cases ho2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext12)
        obtain ⟨⟨o3, f3⟩, hf3, hnext⟩ := bind_eq_ok hnext
        obtain ⟨ho3, hrf3⟩ := slice_next_rest hf3
        cases hsr3 : sliceRest it.snd with
        | nil =>
          rw [hsr3] at ho3; cases ho3
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hnext)
          cases Result.ok_injective h; simp
        | cons addr tl3 =>
          rw [hsr3] at ho3 hrf3; cases ho3
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
          simp only [lift, bind_ok] at h
          obtain ⟨buf1, hbuf1, h⟩ := bind_eq_ok h
          obtain ⟨buf2, hbuf2, h⟩ := bind_eq_ok h
          obtain ⟨buf3, hbuf3, h⟩ := bind_eq_ok h
          obtain ⟨buf4, hbuf4, h⟩ := bind_eq_ok h
          have hb1 : buf1.val = buf.val ++ (core.num.U32.to_le_bytes d).val := by
            simpa [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hbuf1
          have hb2 : buf2.val = buf1.val ++ (core.num.U32.to_le_bytes disp).val := by
            simpa [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hbuf2
          have hb3 : buf3.val = buf2.val ++ addr.1.val := by
            simpa [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hbuf3
          have hb4 : buf4.val = buf3.val ++ (core.num.U32.to_le_bytes addr.2).val := by
            simpa [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hbuf4
          have hrec := ih tl1.length (by simp [← hlen]) ⟨⟨f1, f2⟩, f3⟩ (by simp [hrf1]) buf4 out h
          rw [hrec, hb4, hb3, hb2, hb1, hrf1, hrf2, hrf3]
          simp [List.append_assoc]

private theorem decode_owned_table_bytes
    {names levels terms decls displays : Slice U32} {params : Slice Bool}
    {addrs : Slice (Array U8 32#usize × U32)} {nameBound : Nat}
    {buf2 buf3 buf4 buf5 buf6 buf7 buf8 : alloc.vec.Vec U8} {i5 i8 i12 i15 : U32}
    (hdeclBnd : ∀ h ∈ decls.val, h.val < nameBound)
    (hdispBnd : ∀ d ∈ displays.val, d.val < nameBound)
    (hZipL : (levels.val.zip params.val).length = levels.val.length)
    (hZipD : ((decls.val.zip displays.val).zip addrs.val).length = decls.val.length)
    (hi5v : i5.val = names.val.length)
    (hi8v : i8.val = levels.val.length)
    (hi12v : i12.val = terms.val.length)
    (hi15v : i15.val = decls.val.length)
    (hB2 : buf2.val = (core.num.U32.to_le_bytes i5).val ++
      names.val.flatMap (fun w => (core.num.U32.to_le_bytes w).val))
    (hB3 : buf3.val = buf2.val ++ (core.num.U32.to_le_bytes i8).val)
    (hB4 : buf4.val = buf3.val ++ (levels.val.zip params.val).flatMap
      (fun e => (core.num.U32.to_le_bytes e.1).val ++ [if e.2 then 1#u8 else 0#u8]))
    (hB5 : buf5.val = buf4.val ++ (core.num.U32.to_le_bytes i12).val)
    (hB6 : buf6.val = buf5.val ++ terms.val.flatMap (fun w => (core.num.U32.to_le_bytes w).val))
    (hB7 : buf7.val = buf6.val ++ (core.num.U32.to_le_bytes i15).val)
    (hB8 : buf8.val = buf7.val ++ ((decls.val.zip displays.val).zip addrs.val).flatMap
      (fun e => (core.num.U32.to_le_bytes e.1.1).val ++ (core.num.U32.to_le_bytes e.1.2).val ++
        e.2.1.val ++ (core.num.U32.to_le_bytes e.2.2).val)) :
      Leap.Image.decodeArtifactTables nameBound (Layered.Check.u8ListToUInt8 (alloc.vec.Vec.deref buf8).val) =
        some (names.val.map (·.val),
          (levels.val.zip params.val).map (fun e => (e.1.val, if e.2 then 1 else 0)),
          terms.val.map (·.val),
          ((decls.val.zip displays.val).zip addrs.val).map
            (fun e => ⟨e.1.1.val, e.1.2.val, Layered.Check.u8ListToUInt8 e.2.1.val, e.2.2.val⟩)) := by
  let u8 := Layered.Check.u8ListToUInt8
  have hu8App : ∀ a b, u8 (a ++ b) = u8 a ++ u8 b := fun a b => List.map_append ..
  have hu8Flat : ∀ {α : Type} (l : List α) (f : α → List U8),
      u8 (l.flatMap f) = (l.map (fun x => u8 (f x))).flatten := by
    intro α l f; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, hu8App, ih]
  have hfm : ∀ {α β : Type} (l : List α) (f : α → List β),
      (l.map f).flatten = l.flatMap f := by
    intro α β l f; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
  let nChunks := names.val.map (fun w => Layered.Check.le32 w.val)
  let lChunks := (levels.val.zip params.val).map (fun e => Layered.Check.le32 e.1.val ++ [if e.2 then 1 else 0])
  let tChunks := terms.val.map (fun w => Layered.Check.le32 w.val)
  let dChunks := ((decls.val.zip displays.val).zip addrs.val).map
    (fun e => Layered.Check.le32 e.1.1.val ++ Layered.Check.le32 e.1.2.val ++ u8 e.2.1.val ++ Layered.Check.le32 e.2.2.val)
  have hBytesEq : u8 (alloc.vec.Vec.deref buf8).val =
      Layered.Check.le32 names.val.length ++ nChunks.flatten ++
      (Layered.Check.le32 levels.val.length ++ lChunks.flatten ++
      (Layered.Check.le32 terms.val.length ++ tChunks.flatten ++
      (Layered.Check.le32 decls.val.length ++ dChunks.flatten))) := by
    have hu8Le : ∀ w : U32, u8 (core.num.U32.to_le_bytes w).val = Layered.Check.le32 w.val :=
      u8ListToUInt8_to_le_bytes_local
    have hLMap : (levels.val.zip params.val).map
        (fun e => Layered.Check.le32 e.1.val ++ u8 [if e.2 then 1#u8 else 0#u8]) = lChunks :=
      List.map_congr_left fun e _ => by cases e.2 <;> rfl
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    rw [hB8, hB7, hB6, hB5, hB4, hB3, hB2]
    simp only [hu8App, hu8Le, hi5v, hi8v, hi12v, hi15v, hu8Flat, List.append_assoc]
    rw [hLMap]
    simp only [nChunks, tChunks, dChunks, List.append_assoc]
  have hNC : nChunks.flatten.length = 4 * names.val.length := by
    have : nChunks.flatten = names.val.flatMap (fun w => Layered.Check.le32 w.val) := hfm ..
    rw [this]; induction names.val with
    | nil => simp
    | cons _ xs ih => simp [List.flatMap_cons, Layered.Check.le32_length, ih]; omega
  have hLC : lChunks.flatten.length = 5 * levels.val.length := by
    have : lChunks.flatten = (levels.val.zip params.val).flatMap
        (fun e => Layered.Check.le32 e.1.val ++ [if e.2 then 1 else 0]) := hfm ..
    rw [this, ← hZipL]; induction (levels.val.zip params.val) with
    | nil => simp
    | cons _ xs ih => simp [List.flatMap_cons, Layered.Check.le32_length, ih]; omega
  have hTC : tChunks.flatten.length = 4 * terms.val.length := by
    have : tChunks.flatten = terms.val.flatMap (fun w => Layered.Check.le32 w.val) := hfm ..
    rw [this]; induction terms.val with
    | nil => simp
    | cons _ xs ih => simp [List.flatMap_cons, Layered.Check.le32_length, ih]; omega
  have hDC : dChunks.flatten.length = 44 * decls.val.length := by
    have : dChunks.flatten = ((decls.val.zip displays.val).zip addrs.val).flatMap
        (fun e => Layered.Check.le32 e.1.1.val ++ Layered.Check.le32 e.1.2.val ++ u8 e.2.1.val ++ Layered.Check.le32 e.2.2.val) := hfm ..
    rw [this, ← hZipD]; induction ((decls.val.zip displays.val).zip addrs.val) with
    | nil => simp
    | cons x xs ih =>
      have hlen32 : (u8 x.2.1.val).length = 32 := by
        simp only [u8, Layered.Check.u8ListToUInt8, List.length_map]; exact x.2.1.property
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        Layered.Check.le32_length, hlen32, ih]
      omega
  have hReadU32Tbl : ∀ (xs : List U32) (rest : List UInt8),
      xs.length < 2 ^ 32 →
      (xs.map (fun w => Layered.Check.le32 w.val)).flatten.length = 4 * xs.length →
      Leap.Image.readU32Table (Layered.Check.le32 xs.length ++
        (xs.map (fun w => Layered.Check.le32 w.val)).flatten ++ rest) =
        some (xs.map (·.val), rest) := by
    intro xs rest hlt hflen
    unfold Leap.Image.readU32Table
    rw [List.append_assoc, Layered.Check.cursor_bind_some
      (Layered.Check.readCount_le32 hlt (by rw [List.length_append, hflen]; omega))]
    exact Layered.Check.mapM_read_chunks (p := Leap.Image.readU32) (List.range xs.length)
      (xs.map (fun w => Layered.Check.le32 w.val)) (xs.map (·.val))
      (by simp) (by simp)
      (fun k hk hy r => by
        simp only [List.getElem_map]
        exact Layered.Check.readU32_le32 (xs[k]'(by simpa using hk)).hBounds r) rest
  have hReadLvlTbl : ∀ (rest : List UInt8),
      Leap.Image.readLevelTable (Layered.Check.le32 levels.val.length ++ lChunks.flatten ++ rest) =
        some ((levels.val.zip params.val).map (fun e => (e.1.val, if e.2 then 1 else 0)), rest) := by
    intro rest
    unfold Leap.Image.readLevelTable
    rw [List.append_assoc, Layered.Check.cursor_bind_some
      (Layered.Check.readCount_le32 (by rw [← hi8v]; exact i8.hBounds)
        (by rw [List.length_append, hLC]; omega))]
    exact Layered.Check.mapM_read_chunks
      (p := (do pure ((← Leap.Image.readU32), (← Leap.Image.readByte)) : Leap.Image.Cursor (Nat × Nat)))
      (List.range levels.val.length)
      lChunks ((levels.val.zip params.val).map (fun e => (e.1.val, if e.2 then 1 else 0)))
      (by simp [lChunks, hZipL]) (by simp [lChunks])
      (fun k hk hy r => by
        simp only [lChunks, List.getElem_map]
        rw [List.append_assoc, Layered.Check.cursor_bind_some
          (Layered.Check.readU32_le32 ((levels.val.zip params.val)[k]'(by simpa [lChunks] using hk)).1.hBounds _)]
        simp only [List.singleton_append]
        rw [Layered.Check.cursor_bind_some (Layered.Check.readByte_cons _ r)]
        cases ((levels.val.zip params.val)[k]'(by simpa [lChunks] using hk)).2 <;> rfl) rest
  have hReadRow : ∀ (e : (U32 × U32) × (Array U8 32#usize × U32)) (r : List UInt8),
      e.1.1.val < nameBound → e.1.2.val < nameBound →
      Leap.Image.readRow nameBound
        (Layered.Check.le32 e.1.1.val ++ Layered.Check.le32 e.1.2.val ++ u8 e.2.1.val ++ Layered.Check.le32 e.2.2.val ++ r) =
        some ((⟨e.1.1.val, e.1.2.val, u8 e.2.1.val, e.2.2.val⟩ : Leap.Image.BootRow), r) := by
    intro e r h1 h2
    unfold Leap.Image.readRow Leap.Image.readId
    simp only [List.append_assoc]
    rw [Layered.Check.cursor_bind_some (by
      rw [Layered.Check.cursor_bind_some (Layered.Check.readU32_le32 e.1.1.hBounds _)]
      have hnot : ¬ e.1.1.val ≥ nameBound := by omega
      simp [hnot]; rfl)]
    rw [Layered.Check.cursor_bind_some (by
      rw [Layered.Check.cursor_bind_some (Layered.Check.readU32_le32 e.1.2.hBounds _)]
      have hnot : ¬ e.1.2.val ≥ nameBound := by omega
      simp [hnot]; rfl)]
    have hlen32 : (u8 e.2.1.val).length = 32 := by
      simp only [u8, Layered.Check.u8ListToUInt8, List.length_map]; exact e.2.1.property
    rw [Layered.Check.cursor_bind_some (by simpa [hlen32] using Layered.Check.take_append (u8 e.2.1.val) _)]
    rw [Layered.Check.cursor_bind_some (Layered.Check.readU32_le32 e.2.2.hBounds r)]
    rfl
  unfold Leap.Image.decodeArtifactTables
  change ((((Leap.Image.readU32Table >>= fun ns => Leap.Image.readLevelTable >>= fun ls =>
    Leap.Image.readU32Table >>= fun ts => Leap.Image.readCount 44 >>= fun n =>
    (List.range n).mapM (fun _ => Leap.Image.readRow nameBound) >>= fun rows =>
    pure (ns, ls, ts, rows)) (u8 (alloc.vec.Vec.deref buf8).val))).bind
    fun p => if p.2 = [] then some p.1 else none) = _
  rw [hBytesEq]
  rw [Layered.Check.cursor_bind_some (hReadU32Tbl names.val _ (by rw [← hi5v]; exact i5.hBounds) hNC)]
  rw [Layered.Check.cursor_bind_some (hReadLvlTbl _)]
  rw [Layered.Check.cursor_bind_some (hReadU32Tbl terms.val _ (by rw [← hi12v]; exact i12.hBounds) hTC)]
  rw [Layered.Check.cursor_bind_some (Layered.Check.readCount_le32 (by rw [← hi15v]; exact i15.hBounds)
    (by rw [hDC]; omega))]
  have hRowsM := Layered.Check.mapM_read_chunks (p := Leap.Image.readRow nameBound)
    (List.range decls.val.length) dChunks
    (((decls.val.zip displays.val).zip addrs.val).map
      (fun e => (⟨e.1.1.val, e.1.2.val, u8 e.2.1.val, e.2.2.val⟩ : Leap.Image.BootRow)))
    (by simp [dChunks, hZipD]) (by simp [dChunks])
    (fun k hk hy r => by
      simp only [dChunks, List.getElem_map]
      have hk' : k < ((decls.val.zip displays.val).zip addrs.val).length := by simpa [dChunks] using hk
      let e := ((decls.val.zip displays.val).zip addrs.val)[k]'hk'
      have he1 : e.1.1 ∈ decls.val := by
        have := List.of_mem_zip (List.of_mem_zip (List.getElem_mem hk')).1
        exact this.1
      have he2 : e.1.2 ∈ displays.val := by
        have := List.of_mem_zip (List.of_mem_zip (List.getElem_mem hk')).1
        exact this.2
      exact hReadRow e r (hdeclBnd _ he1) (hdispBnd _ he2)) ([] : List UInt8)
  rw [List.append_nil] at hRowsM
  rw [Layered.Check.cursor_bind_some hRowsM]
  rfl

private theorem mappedArtifactRows_encoded_tables_decode
    {names levels terms decls displays : Slice U32} {params : Slice Bool}
    {addrs : Slice (Array U8 32#usize × U32)} {nb lb tb : Usize}
    {out : storage.packed.MappedArtifactRows} {nameBound : Nat}
    (hcall : storage.packed.MappedArtifactRows.from_owned names levels params terms decls
      displays addrs nb lb tb = .ok out)
    (hdeclBnd : ∀ h ∈ decls.val, h.val < nameBound)
    (hdispBnd : ∀ d ∈ displays.val, d.val < nameBound) :
    (levels.val.length = params.val.length ∧ decls.val.length = displays.val.length ∧
      decls.val.length = addrs.val.length) ∧
    (∀ i : Usize, out.name i = .ok (names.val[i.val]?.bind fun key => if key.val < nb.val then some key else none)) ∧
    (∀ i : Usize, out.level i = .ok ((levels.val.zip params.val)[i.val]?.bind fun kp =>
      if kp.1.val < lb.val then some kp else none)) ∧
    (∀ i : Usize, out.declaration i = .ok decls.val[i.val]?) ∧
    (∃ cnt, out.declaration_count = .ok cnt ∧ cnt.val = decls.val.length) ∧
    (∃ tblBytes, out.encoded_tables = .ok tblBytes ∧
      Leap.Image.decodeArtifactTables nameBound (Layered.Check.u8ListToUInt8 tblBytes.val) =
        some (names.val.map (·.val),
          (levels.val.zip params.val).map (fun e => (e.1.val, if e.2 then 1 else 0)),
          terms.val.map (·.val),
          ((decls.val.zip displays.val).zip addrs.val).map
            (fun e => ⟨e.1.1.val, e.1.2.val, Layered.Check.u8ListToUInt8 e.2.1.val, e.2.2.val⟩))) := by
  unfold storage.packed.MappedArtifactRows.from_owned at hcall
  obtain ⟨_, hEq1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, hEq2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, hEq3, hcall⟩ := bind_eq_ok hcall
  have hLen1 : levels.val.length = params.val.length := by
    unfold massert at hEq1; split at hEq1
    · rename_i h; simpa [Slice.len] using congrArg UScalar.val h
    · simp at hEq1
  have hLen2 : decls.val.length = displays.val.length := by
    unfold massert at hEq2; split at hEq2
    · rename_i h; simpa [Slice.len] using congrArg UScalar.val h
    · simp at hEq2
  have hLen3 : decls.val.length = addrs.val.length := by
    unfold massert at hEq3; split at hEq3
    · rename_i h; simpa [Slice.len] using congrArg UScalar.val h
    · simp at hEq3
  dsimp only [lift] at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨r0, hr0, hcall⟩ := bind_eq_ok hcall
  obtain ⟨i5, hi5, hcall⟩ := bind_eq_ok hcall
  rw [bind_ok, bind_ok] at hcall
  obtain ⟨buf1, hExt1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter0, hIter0, hcall⟩ := bind_eq_ok hcall
  obtain ⟨buf2, hLoop0, hcall⟩ := bind_eq_ok hcall
  obtain ⟨r1, hr1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨i8, hi8, hcall⟩ := bind_eq_ok hcall
  rw [bind_ok, bind_ok] at hcall
  obtain ⟨buf3, hExt2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨itL, hItL, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter1, hIter1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨buf4, hLoop1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨r2, hr2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨i12, hi12, hcall⟩ := bind_eq_ok hcall
  rw [bind_ok, bind_ok] at hcall
  obtain ⟨buf5, hExt3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter2, hIter2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨buf6, hLoop2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨r3, hr3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨i15, hi15, hcall⟩ := bind_eq_ok hcall
  rw [bind_ok, bind_ok] at hcall
  obtain ⟨buf7, hExt4, hcall⟩ := bind_eq_ok hcall
  obtain ⟨itD, hItD, hcall⟩ := bind_eq_ok hcall
  obtain ⟨z12, hZ12, hcall⟩ := bind_eq_ok hcall
  obtain ⟨iter3, hIter3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨buf8, hLoop3, hcall⟩ := bind_eq_ok hcall
  rw [bind_ok] at hcall
  have houtEq := Result.ok_injective hcall
  subst houtEq
  have hcast : ∀ {u : Usize} {r : core.result.Result U32 core.num.error.TryFromIntError} {w : U32} {msg : Str},
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from u = .ok r →
      core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r msg = .ok w →
      w.val = u.val := by
    intro u r w msg htr hexp
    unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar at htr
    split at htr
    · next hle =>
      cases Result.ok_injective htr
      simp only [core.result.Result.expect] at hexp
      cases Result.ok_injective hexp
      rw [UScalar.cast_val_eq]
      simp only [UScalar.max, UScalarTy.numBits] at hle ⊢
      exact Nat.mod_eq_of_lt (by omega)
    · cases Result.ok_injective htr
      simp [core.result.Result.expect] at hexp
  have hi5v : i5.val = names.val.length := by simpa [Slice.len] using hcast hr0 hi5
  have hi8v : i8.val = levels.val.length := by simpa [Slice.len] using hcast hr1 hi8
  have hi12v : i12.val = terms.val.length := by simpa [Slice.len] using hcast hr2 hi12
  have hi15v : i15.val = decls.val.length := by simpa [Slice.len] using hcast hr3 hi15
  have hB1 : buf1.val = (core.num.U32.to_le_bytes i5).val := by
    have := Layered.Check.ModuleCodec.append_bytes hExt1
    simpa only [Array.to_slice, Slice.from_val, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new,
      alloc.vec.Vec.from_val, List.nil_append] using this
  have hSR0 : sliceRest iter0 = names.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hIter0
    cases Result.ok_injective hIter0; rfl
  have hB2 : buf2.val = (core.num.U32.to_le_bytes i5).val ++
      names.val.flatMap (fun w => (core.num.U32.to_le_bytes w).val) := by
    rw [from_owned_loop0_bytes _ _ _ hLoop0, hB1, hSR0]
  have hB3 : buf3.val = buf2.val ++ (core.num.U32.to_le_bytes i8).val := by
    simpa only [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hExt2
  have hSR1 : sliceRest iter1.fst = levels.val ∧ sliceRest iter1.snd = params.val := by
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hItL hIter1
    cases Result.ok_injective hItL; cases Result.ok_injective hIter1; exact ⟨rfl, rfl⟩
  have hB4 : buf4.val = buf3.val ++ (levels.val.zip params.val).flatMap
      (fun e => (core.num.U32.to_le_bytes e.1).val ++ [if e.2 then 1#u8 else 0#u8]) := by
    rw [from_owned_loop1_bytes _ _ _ hLoop1, hSR1.1, hSR1.2]
  have hB5 : buf5.val = buf4.val ++ (core.num.U32.to_le_bytes i12).val := by
    simpa only [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hExt3
  have hSR2 : sliceRest iter2 = terms.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hIter2
    cases Result.ok_injective hIter2; rfl
  have hB6 : buf6.val = buf5.val ++ terms.val.flatMap (fun w => (core.num.U32.to_le_bytes w).val) := by
    rw [from_owned_loop2_bytes _ _ _ hLoop2, hSR2]
  have hB7 : buf7.val = buf6.val ++ (core.num.U32.to_le_bytes i15).val := by
    simpa only [Array.to_slice, Slice.from_val] using Layered.Check.ModuleCodec.append_bytes hExt4
  have hSR3 : sliceRest iter3.fst.fst = decls.val ∧ sliceRest iter3.fst.snd = displays.val ∧
      sliceRest iter3.snd = addrs.val := by
    simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hItD hZ12 hIter3
    cases Result.ok_injective hItD; cases Result.ok_injective hZ12; cases Result.ok_injective hIter3
    exact ⟨rfl, rfl, rfl⟩
  have hB8 : buf8.val = buf7.val ++ ((decls.val.zip displays.val).zip addrs.val).flatMap
      (fun e => (core.num.U32.to_le_bytes e.1.1).val ++ (core.num.U32.to_le_bytes e.1.2).val ++
        e.2.1.val ++ (core.num.U32.to_le_bytes e.2.2).val) := by
    rw [from_owned_loop3_bytes _ _ _ hLoop3, hSR3.1, hSR3.2.1, hSR3.2.2]
  have hflatLen : ∀ {α : Type} (l : List α) (f : α → List U8) (w : Nat),
      (∀ x ∈ l, (f x).length = w) → (l.flatMap f).length = w * l.length := by
    intro α l f w hf
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)),
        Nat.mul_add, Nat.mul_one]
      omega
  have hZipL : (levels.val.zip params.val).length = levels.val.length := by
    rw [List.length_zip, hLen1, Nat.min_self]
  have hZipD : ((decls.val.zip displays.val).zip addrs.val).length = decls.val.length := by
    rw [List.length_zip, List.length_zip, ← hLen2, ← hLen3, Nat.min_self, Nat.min_self]
  have hNbytesLen : (names.val.flatMap (fun w => (core.num.U32.to_le_bytes w).val)).length = 4 * names.val.length :=
    hflatLen _ _ 4 (fun w _ => (core.num.U32.to_le_bytes w).property)
  have hLbytesLen : ((levels.val.zip params.val).flatMap
      (fun e => (core.num.U32.to_le_bytes e.1).val ++ [if e.2 then 1#u8 else 0#u8])).length = 5 * (levels.val.zip params.val).length :=
    hflatLen _ _ 5 (fun e _ => by simp [(core.num.U32.to_le_bytes _).property])
  have hDbytesLen : (((decls.val.zip displays.val).zip addrs.val).flatMap
      (fun e => (core.num.U32.to_le_bytes e.1.1).val ++ (core.num.U32.to_le_bytes e.1.2).val ++
        e.2.1.val ++ (core.num.U32.to_le_bytes e.2.2).val)).length = 44 * decls.val.length := by
    rw [hflatLen _ _ 44 (fun e _ => by
      simp only [List.length_append, (core.num.U32.to_le_bytes _).property, e.2.1.property]; rfl), hZipD]
  have hB1Len : buf1.val.length = 4 := by rw [hB1]; exact (core.num.U32.to_le_bytes i5).property
  let outM : storage.packed.MappedArtifactRows :=
    { data := flat.Data.Bytes (alloc.sync.Arc.new buf8)
      names := { start := alloc.vec.Vec.len buf1, «end» := alloc.vec.Vec.len buf2 }
      levels := { start := alloc.vec.Vec.len buf3, «end» := alloc.vec.Vec.len buf4 }
      terms := { start := alloc.vec.Vec.len buf5, «end» := alloc.vec.Vec.len buf6 }
      declarations := { start := alloc.vec.Vec.len buf7, «end» := alloc.vec.Vec.len buf8 }
      name_bound := nb, level_bound := lb, term_bound := tb }
  refine ⟨⟨hLen1, hLen2, hLen3⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- `outM.name i`
    intro i
    obtain ⟨o, hrow, ho⟩ := packed_row_local outM (alloc.sync.Arc.new buf8) rfl buf1.val
      ((core.num.U32.to_le_bytes i8).val ++ (levels.val.zip params.val).flatMap (fun e => (core.num.U32.to_le_bytes e.1).val ++ [if e.2 then 1#u8 else 0#u8]) ++
        (core.num.U32.to_le_bytes i12).val ++ terms.val.flatMap (fun w => (core.num.U32.to_le_bytes w).val) ++
        (core.num.U32.to_le_bytes i15).val ++ ((decls.val.zip displays.val).zip addrs.val).flatMap
          (fun e => (core.num.U32.to_le_bytes e.1.1).val ++ (core.num.U32.to_le_bytes e.1.2).val ++
            e.2.1.val ++ (core.num.U32.to_le_bytes e.2.2).val))
      names.val (fun w => (core.num.U32.to_le_bytes w).val) (width := 4#usize) (by decide)
      (fun w => (core.num.U32.to_le_bytes w).property)
      (by change buf8.val = _; rw [hB8, hB7, hB6, hB5, hB4, hB3, hB2, ← hB1]; simp only [List.append_assoc])
      outM.names (by simp [outM, alloc.vec.Vec.len])
      (by simp [outM, alloc.vec.Vec.len, hB2, ← hB1, hNbytesLen]) i
    unfold storage.packed.MappedArtifactRows.name
    rw [hrow, bind_ok]
    cases hni : names.val[i.val]? with
    | none =>
      rw [hni, Option.map_none] at ho
      cases o with | none => rfl | some _ => cases ho
    | some key =>
      rw [hni, Option.map_some] at ho
      cases o with
      | none => cases ho
      | some raw =>
        have hraw : raw.val = (core.num.U32.to_le_bytes key).val := Option.some.inj ho
        dsimp only
        rw [artifact_id_prefix_local (rest := []) (by simpa using hraw), bind_ok]
        simp only [lift, bind_ok, core.bool.Bool.then_some, Option.bind_some]
        by_cases hlt : key.val < nb.val
        · have hlt' : (UScalar.cast .Usize key) < nb := by
            change (UScalar.cast .Usize key).val < nb.val; rwa [U32.cast_Usize_val_eq]
          simp [hlt, hlt']
        · have hlt' : ¬ ((UScalar.cast .Usize key) < nb) := by
            change ¬ ((UScalar.cast .Usize key).val < nb.val); rwa [U32.cast_Usize_val_eq]
          simp [hlt, hlt']
  · -- `outM.level i`
    intro i
    obtain ⟨o, hrow, ho⟩ := packed_row_local outM (alloc.sync.Arc.new buf8) rfl buf3.val
      ((core.num.U32.to_le_bytes i12).val ++ terms.val.flatMap (fun w => (core.num.U32.to_le_bytes w).val) ++
        (core.num.U32.to_le_bytes i15).val ++ ((decls.val.zip displays.val).zip addrs.val).flatMap
          (fun e => (core.num.U32.to_le_bytes e.1.1).val ++ (core.num.U32.to_le_bytes e.1.2).val ++
            e.2.1.val ++ (core.num.U32.to_le_bytes e.2.2).val))
      (levels.val.zip params.val) (fun e => (core.num.U32.to_le_bytes e.1).val ++ [if e.2 then 1#u8 else 0#u8])
      (width := 5#usize) (by decide) (fun e => by simp [(core.num.U32.to_le_bytes _).property])
      (by change buf8.val = _; rw [hB8, hB7, hB6, hB5, hB4]; simp only [List.append_assoc])
      outM.levels (by simp [outM, alloc.vec.Vec.len])
      (by simp [outM, alloc.vec.Vec.len, hB4, hLbytesLen]) i
    unfold storage.packed.MappedArtifactRows.level
    rw [hrow, bind_ok]
    cases hli : (levels.val.zip params.val)[i.val]? with
    | none =>
      rw [hli, Option.map_none] at ho
      cases o with | none => rfl | some _ => cases ho
    | some kp =>
      rw [hli, Option.map_some] at ho
      cases o with
      | none => cases ho
      | some raw =>
        have hraw : raw.val = (core.num.U32.to_le_bytes kp.1).val ++ [if kp.2 then 1#u8 else 0#u8] := Option.some.inj ho
        dsimp only
        rw [artifact_id_prefix_local hraw, bind_ok]
        simp only [lift, bind_ok, Option.bind_some]
        have hbit : Slice.index_usize raw 4#usize = .ok (if kp.2 then 1#u8 else 0#u8) := by
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq]
          rw [hraw, List.getElem?_append_right (by rw [(core.num.U32.to_le_bytes _).property])]
          simp [(core.num.U32.to_le_bytes _).property]
        rcases kp with ⟨kp1, kp2⟩
        dsimp only at hbit ⊢
        by_cases hlt : kp1.val < lb.val
        · have hge : ¬ ((UScalar.cast .Usize kp1) ≥ lb) := by
            change ¬ ((UScalar.cast .Usize kp1).val ≥ lb.val); rw [U32.cast_Usize_val_eq]; omega
          simp only [hge, ↓reduceIte]
          rw [hbit, bind_ok]
          cases kp2 with
          | false =>
            simp only [hlt, Bool.false_eq_true, ↓reduceIte]
            split
            · exfalso; rename_i hgt; exact absurd hgt (by decide)
            · simp only [bind_ok]; rfl
          | true =>
            simp only [hlt, ↓reduceIte]
            split
            · exfalso; rename_i hgt; exact absurd hgt (by decide)
            · simp only [bind_ok]; rfl
        · have hge : (UScalar.cast .Usize kp1) ≥ lb := by
            change (UScalar.cast .Usize kp1).val ≥ lb.val; rw [U32.cast_Usize_val_eq]; omega
          simp [hlt, hge]
  · -- `outM.declaration i`
    intro i
    obtain ⟨o, hrow, ho⟩ := packed_row_local outM (alloc.sync.Arc.new buf8) rfl buf7.val ([] : List U8)
      ((decls.val.zip displays.val).zip addrs.val)
      (fun e => (core.num.U32.to_le_bytes e.1.1).val ++ (core.num.U32.to_le_bytes e.1.2).val ++
        e.2.1.val ++ (core.num.U32.to_le_bytes e.2.2).val)
      (width := 44#usize) (by decide)
      (fun e => by simp [(core.num.U32.to_le_bytes _).property, e.2.1.property])
      (by change buf8.val = _; rw [hB8, List.append_nil])
      outM.declarations (by simp [outM, alloc.vec.Vec.len])
      (by
        have hw : (44#usize : Usize).val = 44 := rfl
        have hlen8 : (alloc.vec.Vec.len buf8).val = buf8.val.length := rfl
        change (alloc.vec.Vec.len buf8).val = buf7.val.length + (44#usize : Usize).val * ((decls.val.zip displays.val).zip addrs.val).length
        rw [hw, hlen8, hB8, List.length_append, hDbytesLen, hZipD]) i
    unfold storage.packed.MappedArtifactRows.declaration
    rw [hrow, bind_ok]
    cases hdi : decls.val[i.val]? with
    | none =>
      have hzi : ((decls.val.zip displays.val).zip addrs.val)[i.val]? = none := by
        apply List.getElem?_eq_none
        have := List.getElem?_eq_none_iff.mp hdi
        omega
      rw [hzi, Option.map_none] at ho
      cases o with | none => rfl | some _ => cases ho
    | some key =>
      have hlt := (List.getElem?_eq_some_iff.mp hdi).1
      have hltZ : i.val < ((decls.val.zip displays.val).zip addrs.val).length := by omega
      rw [List.getElem?_eq_getElem hltZ, Option.map_some] at ho
      cases o with
      | none => cases ho
      | some raw =>
        have hraw := Option.some.inj ho
        have hkeyEq : (((decls.val.zip displays.val).zip addrs.val)[i.val]'hltZ).1.1 = key := by
          have := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hdi)
          simpa [List.getElem_zip] using this
        rw [hkeyEq] at hraw
        dsimp only
        rw [artifact_id_prefix_local (by simpa [List.append_assoc] using hraw), bind_ok]
  · -- `declaration_count`
    unfold storage.packed.MappedArtifactRows.declaration_count
    have hlenRange : core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize.len
        outM.declarations =
        .ok (UScalar.ofNatCore (buf8.val.length - buf7.val.length)
          (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (alloc.vec.Vec.len buf8).hBounds)) := rfl
    rw [hlenRange, bind_ok, usize_div_eq_local (by decide : 0 < (44#usize : Usize).val)]
    refine ⟨_, rfl, ?_⟩
    change (buf8.val.length - buf7.val.length) / 44 = decls.val.length
    rw [hB8, List.length_append, Nat.add_sub_cancel_left, hDbytesLen]
    omega
  · -- `encoded_tables` + `decodeArtifactTables`
    have hTbl : storage.packed.MappedArtifactRows.encoded_tables outM =
        .ok (alloc.vec.Vec.deref buf8) := by
      unfold storage.packed.MappedArtifactRows.encoded_tables flat.Data.bytes
      simp only [outM, alloc.vec.Vec.deref, bind_ok, lift]
      have hStart : (alloc.vec.Vec.len buf1).wrapping_sub 4#usize = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hlen4 : (alloc.vec.Vec.len buf1).val = 4 := by simpa [alloc.vec.Vec.len] using hB1Len
        change (UScalar.wrapping_sub (alloc.vec.Vec.len buf1) 4#usize).val = 0
        rw [Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by change 4 ≤ (alloc.vec.Vec.len buf1).val; omega), hlen4]
        rfl
      rw [hStart]
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
        core.slice.index.SliceIndexRangeUsizeSlice.index
      simp only [alloc.sync.Arc.new, alloc.sync.Arc.deref]
      have hok : (0#usize : Usize) ≤ alloc.vec.Vec.len buf8 ∧
          (alloc.vec.Vec.len buf8).val ≤ (Slice.from buf8.val buf8.property).length :=
        ⟨Nat.zero_le _, by simp [alloc.vec.Vec.len, Slice.length, Slice.from_val]⟩
      simp only [hok, and_self, ↓reduceIte]
      congr 1; apply Slice.ext
      simp [Slice.from_val, List.slice, alloc.vec.Vec.len]
    refine ⟨alloc.vec.Vec.deref buf8, hTbl, ?_⟩
    exact decode_owned_table_bytes hdeclBnd hdispBnd hZipL hZipD hi5v hi8v hi12v hi15v hB2 hB3 hB4 hB5 hB6
      hB7 hB8

theorem installedRows_from_owned_matches
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {rawProv : parse.artifact.manifest.Provenance}
    {direct : alloc.vec.Vec U32} {rawHash : Array Std.U8 32#usize}
    {rows : parse.artifact.arena.Rows} {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {installed : parse.artifact.InstalledRows} {rawName : alloc.sync.Arc Str}
    (hrep : RepMPrePublish s k M g ctr)
    (hmodName : strToUTF8? rawMod.«name» = some M.name)
    (hmodTool : MultiProcess.digestOfArray rawMod.toolchain = M.toolchain)
    (hrawName : alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from rawMod.«name» = .ok rawName)
    (himpDir : direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst)
    (hpack : parse.artifact.InstalledRows.from_owned s rows (alloc.vec.Vec.deref addrs) = .ok installed)
    (hdeclsDen : List.Forall₂ (fun h r => DenotesName s h r.name) rows.declarations.val
      ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)))
    (hdeclBnd : ∀ h ∈ rows.declarations.val, h.val < arenaLen s.env.names)
    (hnameBnd : ∀ h ∈ rows.names.val, h.val < arenaLen s.env.names)
    (hlvlBnd : ∀ h ∈ rows.levels.val, h.val < arenaLen s.t.u.levels)
    (hlvlClosed : ∀ (i : Nat) (h : U32) (poly : Bool),
      rows.levels.val[i]? = some h → rows.level_parameters.val[i]? = some poly →
      poly = false → Layered.Terms.LevelClosedA (arenaCell s.t.u.levels) h) :
    InstalledArtifactMatches s
      ({ «name» := rawName, hash := rawHash, toolchain := rawMod.toolchain,
         provenance := rawProv, direct := direct, rows := installed } : parse.artifact.Installed)
      ⟨M.name, MultiProcess.digestOfArray rawHash, M.toolchain, MultiProcess.provenanceOfRaw rawProv, M.imports.map Prod.fst,
        Model.rowNamesOf (k.entries.filter (·.owner == some M.index))⟩ := by
  have hrawNameStr : strToUTF8? rawName = some M.name := by
    unfold alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from at hrawName
    cases Result.ok_injective hrawName; exact hmodName
  obtain ⟨displays, nb, lb, tb, hdispForall, hnbLen, hlbLen, _, hmapFrom⟩ :=
    installed_rows_pack_local hpack
  have hdispBnd : ∀ d ∈ displays.val, d.val < arenaLen s.env.names := by
    intro d hd
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
    have hltD : j < rows.declarations.val.length :=
      hdispForall.length_eq.symm ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hcd := List.Forall₂.getElem? hdispForall (List.getElem?_eq_getElem hltD) hj
    obtain ⟨od, hod, hgetD⟩ := committed_display_name_lookup hcd
    cases od with
    | none =>
      simp only [Option.getD_none] at hgetD; subst hgetD
      exact hdeclBnd _ (List.getElem_mem hltD)
    | some disp =>
      simp only [Option.getD_some] at hgetD; subst hgetD
      exact (hrep.views.copyOfPlacement _ _ hod).2.1
  obtain ⟨⟨hLen1, hLen2, hLen3⟩, hgetNames, hgetLevel, hgetDecls,
      ⟨cnt, hcnt, hcntVal⟩, ⟨tblBytes, htblBytes, hdecTbl⟩⟩ :=
    mappedArtifactRows_encoded_tables_decode hmapFrom
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hdeclBnd)
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hdispBnd)
  simp only [alloc.vec.Vec.deref, Slice.from_val] at hLen1 hLen2 hLen3 hgetNames hgetLevel hgetDecls hcntVal hdecTbl
  have hrowNamesLen : (Model.rowNamesOf (k.entries.filter (·.owner == some M.index))).length =
      rows.declarations.val.length := by
    unfold Model.rowNamesOf
    rw [List.length_map, ← hdeclsDen.length_eq]
  have hrowNamesAt : ∀ (i : Nat), (Model.rowNamesOf (k.entries.filter (·.owner == some M.index)))[i]? =
      ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows))[i]?.map (fun (r : Model.Row) => r.name) := by
    intro i; unfold Model.rowNamesOf; rw [List.getElem?_map]
  refine ⟨hrawNameStr, rfl, hmodTool, rfl, himpDir,
    ⟨cnt, hcnt, by rw [hcntVal, hrowNamesLen], ?_, ?_, ?_, ?_⟩,
    tblBytes, _, _, _, _, htblBytes, hdecTbl, ?_, ?_, ?_⟩
  · -- forward declaration lookup
    intro i nm hlt hnm
    have hltD : i.val < rows.declarations.val.length := hrowNamesLen ▸ hlt
    have hget := hgetDecls i
    rw [List.getElem?_eq_getElem hltD] at hget
    have hltW : i.val < ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)).length :=
      hdeclsDen.length_eq ▸ hltD
    have hdn := List.Forall₂.getElem? hdeclsDen (List.getElem?_eq_getElem hltD) (List.getElem?_eq_getElem hltW)
    rw [hrowNamesAt, List.getElem?_eq_getElem hltW, Option.map_some] at hnm
    cases Option.some.inj hnm
    exact ⟨rows.declarations.val[i.val]'hltD, hget, hdn⟩
  · -- backward declaration lookup
    intro i h hget
    have hsome : rows.declarations.val[i.val]? = some h := Result.ok_injective ((hgetDecls i).symm.trans hget)
    have hltD := (List.getElem?_eq_some_iff.mp hsome).1
    have hltW : i.val < ((k.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)).length :=
      hdeclsDen.length_eq ▸ hltD
    have hdn := List.Forall₂.getElem? hdeclsDen hsome (List.getElem?_eq_getElem hltW)
    refine ⟨_, ?_, hdn, hdeclBnd h (List.mem_of_getElem? hsome)⟩
    rw [hrowNamesAt, List.getElem?_eq_getElem hltW]; rfl
  · -- name lookup bound
    intro i h hget
    have hsome := Result.ok_injective ((hgetNames i).symm.trans hget)
    cases hni : rows.names.val[i.val]? with
    | none => simp [hni] at hsome
    | some key =>
      rw [hni, Option.bind_some] at hsome
      split at hsome
      · cases Option.some.inj hsome
        exact hnameBnd h (List.mem_of_getElem? hni)
      · cases hsome
  · -- level lookup bound + closedness
    intro i h poly hget
    have hsome := Result.ok_injective ((hgetLevel i).symm.trans hget)
    cases hzi : (rows.levels.val.zip rows.level_parameters.val)[i.val]? with
    | none => simp [hzi] at hsome
    | some kp =>
      rw [hzi, Option.bind_some] at hsome
      split at hsome
      · simp only [Option.some.injEq] at hsome
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsome
        have hltZ' := (List.getElem?_eq_some_iff.mp hzi).1
        have hltZ : i.val < rows.levels.val.length := by
          simpa only [List.length_zip, hLen1, Nat.min_self] using hltZ'
        have hkpEq : (rows.levels.val[i.val]'hltZ, rows.level_parameters.val[i.val]'(hLen1 ▸ hltZ)) = kp := by
          have h1 := Option.some.inj ((List.getElem?_eq_getElem hltZ').symm.trans hzi)
          simpa [List.getElem_zip] using h1
        have h1 : rows.levels.val[i.val]? = some kp.1 := by
          rw [List.getElem?_eq_getElem hltZ, ← hkpEq]
        have h2 : rows.level_parameters.val[i.val]? = some kp.2 := by
          rw [List.getElem?_eq_getElem (hLen1 ▸ hltZ), ← hkpEq]
        exact ⟨hlvlBnd kp.1 (List.mem_of_getElem? h1), fun hp => hlvlClosed i.val kp.1 kp.2 h1 h2 hp⟩
      · cases hsome
  · -- bootRows.length = art.rows.length
    simp only [List.length_map, List.length_zip, ← hLen2, ← hLen3, Nat.min_self, hrowNamesLen]
  · -- per-row agreement with `declaration` and `copy_of`
    intro r hr ru hru
    have hrD : r < rows.declarations.val.length := by
      simpa only [List.length_map, List.length_zip, ← hLen2, ← hLen3, Nat.min_self] using hr
    have hget := hgetDecls ru
    rw [hru, List.getElem?_eq_getElem hrD] at hget
    let h := rows.declarations.val[r]'hrD
    let d := displays.val[r]'(hLen2 ▸ hrD)
    have hcd := List.Forall₂.getElem? hdispForall (List.getElem?_eq_getElem hrD)
      (List.getElem?_eq_getElem (hLen2 ▸ hrD))
    obtain ⟨od, hod, hgetD⟩ := committed_display_name_lookup hcd
    refine ⟨h, d, hget, ?_, ?_, od, hod, hgetD⟩
    · simp [h, List.getElem_zip]
    · simp [d, List.getElem_zip]
  · -- decoded levels with flag 0 are `LevelClosedA`
    intro e he hzero
    obtain ⟨kp, hkpMem, rfl⟩ := List.mem_map.mp he
    have hpolyFalse : kp.2 = false := by
      cases hp : kp.2 with
      | false => rfl
      | true => rw [hp] at hzero; simp at hzero
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hkpMem
    have hltZ' := (List.getElem?_eq_some_iff.mp hi).1
    have hltZ : i < rows.levels.val.length := by
      simpa only [List.length_zip, hLen1, Nat.min_self] using hltZ'
    have hkpEq : (rows.levels.val[i]'hltZ, rows.level_parameters.val[i]'(hLen1 ▸ hltZ)) = kp := by
      have h1 := Option.some.inj ((List.getElem?_eq_getElem hltZ').symm.trans hi)
      simpa [List.getElem_zip] using h1
    have h1 : rows.levels.val[i]? = some kp.1 := by
      rw [List.getElem?_eq_getElem hltZ, ← hkpEq]
    have h2 : rows.level_parameters.val[i]? = some kp.2 := by
      rw [List.getElem?_eq_getElem (hLen1 ▸ hltZ), ← hkpEq]
    exact ⟨kp.1, rfl, hlvlClosed i kp.1 kp.2 h1 h2 hpolyFalse⟩

/-! #### 8B. Lightweight `flush` short-circuits, `rollback_module_artifact` Twin transfer, and outer publication commit -/

private theorem flush_when_failed_twin {s s' : parse.Input}
    {used rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfail : s.transaction_failed = true)
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    (∃ err, r = .Err err) ∧ s' = s := by
  change (Twin.Body.Kernel.parse.Input.flush s).eval
    (Twin.Body.Kernel.parse.Input.flush s).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.Input.flush.eq_body,
    Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at hrun
  obtain ⟨r0, hr0, hrun⟩ := body_bind_lift_ok hrun
  have hr0Err : ∃ e, r0 = .Err e := by
    unfold parse.transaction.Input.transaction_ready at hr0
    simp only [hfail, ↓reduceIte] at hr0
    obtain ⟨e, _, hr0⟩ := bind_eq_ok hr0
    exact ⟨e, (Result.ok_injective hr0).symm⟩
  obtain ⟨e, rfl⟩ := hr0Err
  obtain ⟨hfin, -⟩ := body_lift_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
  exact ⟨⟨e, rfl⟩, rfl⟩

theorem flush_when_empty_twin {s s' : parse.Input}
    {used rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnotFail : s.transaction_failed = false)
    (hjobs : s.jobs.val = []) (hclique : s.clique = none)
    (hrun : BodyRun (Twin.Body.Kernel.parse.Input.flush s) used rest (r, s')) :
    r = .Ok () ∧ s' = s := by
  change (Twin.Body.Kernel.parse.Input.flush s).eval
    (Twin.Body.Kernel.parse.Input.flush s).entry (used ++ rest) = .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.Input.flush.eq_body,
    Twin.Body.Kernel.parse.Input.flush_with_order.eq_body] at hrun
  obtain ⟨r0, hr0, hrun1⟩ := body_bind_lift_ok hrun
  have hr0Ok : r0 = .Ok () := by
    unfold parse.transaction.Input.transaction_ready at hr0
    simp only [hnotFail, Bool.false_eq_true, ↓reduceIte] at hr0
    exact (Result.ok_injective hr0).symm
  subst hr0Ok
  obtain ⟨i0, _, hrun2⟩ := body_bind_lift_ok hrun1
  obtain ⟨i1, _, hrun3⟩ := body_bind_lift_ok hrun2
  obtain ⟨⟨r1, s1⟩, _, hcq, hrun4⟩ := body_bind_ok hrun3
  have hcqEq : r1 = .Ok () ∧ s1 = s := by
    rw [Twin.Body.Kernel.parse.Input.check_queued_with_order.eq_body] at hcq
    obtain ⟨b, hb, hcq⟩ := body_bind_lift_ok hcq
    have hbTrue : b = true := by
      unfold alloc.vec.Vec.is_empty at hb
      simp only [hjobs] at hb
      exact (Result.ok_injective hb).symm
    subst hbTrue
    replace hcq := (body_dite_pos rfl).symm.trans hcq
    obtain ⟨hfin, -⟩ := body_lift_ok hcq
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hfin)
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨rfl, rfl⟩ := hcqEq
  obtain ⟨res, _, hat, hrun5⟩ := body_bind_ok hrun4
  have hresOk : res = .Ok () := by
    rw [Twin.Body.Kernel.core.result.Result.and_then.i3263203804.LeapRefinement.Host.Twin.Bodies.L043_0.eq_body] at hat
    dsimp only at hat
    obtain ⟨⟨r2, b2⟩, _, hclWrap, hrestHat⟩ := body_bind_ok hat
    obtain ⟨r3, _, hcl, hclFin⟩ := body_bind_ok hclWrap
    rw [Twin.Body.Kernel.parse.Input.flush_with_order.closure.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once.eq_body,
      Twin.Body.Kernel.parse.Input.clique_complete.eq_body] at hcl
    rw [hclique] at hcl; dsimp only at hcl
    have hr3 : r3 = .Ok () := (Result.ok_injective (body_lift_ok hcl).1).symm
    subst hr3
    obtain ⟨hr2, hb2⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hclFin).1)
    subst hr2; subst hb2
    have hfin := (body_lift_ok hrestHat).1
    exact (Result.ok_injective hfin).symm
  subst hresOk
  obtain ⟨hfin, -⟩ := body_lift_ok hrun5
  unfold parse.transaction.Input.transaction_result at hfin
  simp only [core.result.Result.is_err, Bool.false_eq_true, ↓reduceIte, bind_ok] at hfin
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hfin)
  exact ⟨h1.symm, h2.symm⟩

/-- Close a replayed module on the real import input. Import never records writer
blocks, and its replayed rows are already checked, so its successful flush
returns the same state. -/
theorem commit_import_inner_physical
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {M : Model.ModuleArg} {v : Model.View} {curOrd : U32}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    (packed : RepPacked s g.rows) (partialShape : PartialShape s.env)
    (live : EnvOK s.t s.env synthetic.Context.LIVE g.rows)
    (caches : ModuleCloseCaches s g) (declIdentity : DeclIdentityOK s k.toK.entries g.rows)
    (marks : RepMarksM s k g ctr) (closeViews : RepViewsCloseInput s k M g.rows)
    (healthy : s.transaction_failed = false) (modelHealthy : k.failed = false)
    (empty : s.jobs.val = []) (complete : s.clique = none)
    (noDeferred : deferredIndices k.toK.entries = [])
    (blocks : s.views.installed_blocks = alloc.vec.Vec.new _)
    (absent : k.artifactOf M.index = none)
    (maskedFind : ∀ m ∈ k.masked,
      ∃ r, Model.findRow k.toK.entries m.actualName = some r ∧ r = m.original)
    (maskedFlags : ∀ m ∈ k.masked, m.original.partialFlag = true ∧ m.original.unsafeFlag = false)
    (rowNames : ((Model.allRows k.toK.entries).map (·.name)).Nodup)
    (native : k.nativeNameOf M.index = some M.name)
    (active : k.view = some v ∧ v.module = M.index ∧ v.root = false ∧
      (∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf k M))
    (hkMarks : k.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (tailInactive : ∀ m ∈ mOut :: ms, m.view = none)
    (savedInactive : smIn.cp.views.current = none) (current : s.views.current = some curOrd)
    (replies : SimpleReplies pureSessionProgram.closures o rs used rs')
    (run : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint s smIn.cp)
      used rest (.Ok (), s')) :
    let rows2 := unmaskedRows s.views.partial_definitions.val g.rows
    let k' : Model.KM := { k with view := none, masked := [], marks := mOut :: ms }
    let g' : RepGhost := ⟨rows2, (smOut :: srest).map EnterViewProof.clearMarkDeps⟩
    RepMPrePublish s' k' M g' ctr ∧
    InnerCommitPostExtra s s' k' g' ∧
    ArenasExtend s s' ∧
    (∀ i, lookupArtifactMap s'.views.artifacts i = lookupArtifactMap s.views.artifacts i) ∧
    (∀ key, lookupCopiesMap s'.views.copies key = lookupCopiesMap s.views.copies key) ∧
    (∀ key, (rows2 key).isSome ↔ (g.rows key).isSome) := by
  have owner : s.transaction = some smIn.cp.owner := by
    rw [marks.transaction, hgMarks]; rfl
  have parent : smIn.cp.parent = some smOut.cp.owner := by
    have saved := marks.parents 0 smIn (by rw [hgMarks]; rfl)
    rw [hgMarks] at saved
    exact saved
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at run
  obtain ⟨⟨status, mid⟩, _, _, rfl, commit, finish⟩ := BodyRun.bind run
  obtain ⟨_, commitReplies, _⟩ := SimpleReplies.split replies
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at commit
  obtain ⟨check, checkAt, commit⟩ := BodyRun.lift_bind commit
  have checkOK : check = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at checkAt
    rw [owner] at checkAt
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, liftFun2, decide_true, bind_ok, ↓reduceIte] at checkAt
    exact (Result.ok_injective checkAt).symm
  subst checkOK
  obtain ⟨closes, closesAt, commit⟩ := BodyRun.lift_bind commit
  obtain ⟨⟨_, _⟩, vis, commit⟩ := BodyRun.lift_bind commit
  cases commitVisibility vis
  have closesTrue : closes = true := by
    simpa only [savedInactive, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      parse.views.Input.in_module, core.option.Option.is_some, current, Option.isSome_some,
      Result.ok.injEq] using closesAt.symm
  subst closesTrue
  simp only [↓reduceDIte] at commit
  obtain ⟨selection, _, _, rfl, guard, commit⟩ := BodyRun.bind commit
  obtain ⟨_, _, tailReplies⟩ := SimpleReplies.split commitReplies
  obtain ⟨inRootView, _, _, _, _, guard⟩ := BodyRun.bind guard
  have verdict := (BodyRun.lift guard).1
  cases viewAt : inRootView with
  | true =>
    rw [viewAt, ite_eq_left rfl] at verdict
    obtain ⟨err, _, result⟩ := bind_eq_ok verdict
    have refused : selection = .inr (.Err err, s) := (Result.ok_injective result).symm
    subst refused
    obtain ⟨statusEq, _⟩ := Prod.mk.inj (Result.ok_injective (BodyRun.lift commit).1)
    subst status
    obtain ⟨⟨rollbackStatus, recovered⟩, _, _, _, _, finish⟩ := BodyRun.bind finish
    cases rollbackStatus <;>
      cases (Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)).1
  | false =>
    rw [viewAt, ite_eq_right Bool.false_ne_true] at verdict
    have selected : selection = .inl () := (Result.ok_injective verdict).symm
    subst selected
    obtain ⟨⟨flushStatus, afterFlush⟩, flushUsed, afterFlushUsed, rfl, flush, commit⟩ := BodyRun.bind commit
    obtain ⟨_, _, tailReplies⟩ := SimpleReplies.split tailReplies
    obtain ⟨flushOK, flushSame⟩ := flush_when_empty_twin healthy empty complete flush
    subst flushStatus
    subst afterFlush
    dsimp only at commit
    obtain ⟨restored, restoreUsed, afterRestoreUsed, restoreSplit, restore, commit⟩ := BodyRun.bind commit
    rw [restoreSplit] at tailReplies
    obtain ⟨_, restoreReplies, tailReplies⟩ := SimpleReplies.split tailReplies
    obtain ⟨environment, commitUsed, afterEnvUsed, commitSplit, commitEnv, commit⟩ := BodyRun.bind commit
    rw [commitSplit] at tailReplies
    obtain ⟨_, envReplies, tailReplies⟩ := SimpleReplies.split tailReplies
    obtain ⟨_, namesAt, commit⟩ := BodyRun.lift_bind commit
    obtain ⟨_, levelsAt, commit⟩ := BodyRun.lift_bind commit
    obtain ⟨_, exprsAt, commit⟩ := BodyRun.lift_bind commit
    obtain ⟨_, viewsAt, commit⟩ := BodyRun.lift_bind commit
    obtain ⟨refreshed, refreshUsed, afterRefreshUsed, refreshSplit, refresh, commit⟩ := BodyRun.bind commit
    rw [refreshSplit] at tailReplies
    obtain ⟨_, refreshReplies, _⟩ := SimpleReplies.split tailReplies
    obtain ⟨_, clearAt, refresh⟩ := BodyRun.lift_bind refresh
    have final := (BodyRun.lift commit).1
    simp only [parent, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at final
    obtain ⟨statusEq, midEq⟩ := Prod.mk.inj (Result.ok_injective final)
    subst status
    subst mid
    obtain ⟨_, outEq⟩ := Prod.mk.inj (Result.ok_injective (BodyRun.lift finish).1)
    subst s'
    have clearedBlocks : s = { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } } := by
      rw [← blocks]
    obtain ⟨rep, extra, growth, _, artifact, copies, domain⟩ :=
      commit_close_after_flush_core packed partialShape live caches declIdentity marks closeViews
        modelHealthy noDeferred empty absent maskedFind maskedFlags rowNames native active
        hkMarks hgMarks tailInactive savedInactive current clearedBlocks (SimpleReplies.allLegal restoreReplies)
        (SimpleReplies.allLegal envReplies) (SimpleReplies.allLegal refreshReplies)
        restore commitEnv namesAt levelsAt exprsAt viewsAt clearAt refresh
    rw [parent] at rep extra growth artifact copies
    exact ⟨rep, extra, growth, artifact, copies, domain⟩

theorem rollback_module_artifact_twin_src {o : Option InputId}
    {used rest : Cursor pureSignature}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (hkind : s.transaction = some mcp.module.owner →
      ∃ mIn mOut ms smIn smOut srest,
        k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
        mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
        smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) (used ++ rest))
    (hrun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp)
      used rest (r, s')) :
    parse.artifact.Input.rollback_module_artifact s mcp = .ok (r, s') := by
  change (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).eval
    (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).entry (used ++ rest) =
    .ok ((r, s'), rest) at hrun
  rw [Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact.eq_body] at hrun
  unfold parse.artifact.Input.rollback_module_artifact
  obtain ⟨⟨r1, s1⟩, mid1, hrb1, hrun⟩ := body_bind_ok hrun
  by_cases htx : s.transaction = some mcp.module.owner
  · obtain ⟨mIn, mOut, ms, smIn, smOut, srest, hkMarks, hgMarks, hmInK, hmOutK, hsmInCp, hsmOutCp⟩ :=
      hkind htx
    have hmp := hinv.marksPaired
    rw [hkMarks] at hmp
    cases hmp with
    | session h => rw [hmInK] at h; cases h
    | modPair _ _ _ hmInV hmOutV _ _ _ _ =>
      have ⟨hp, hm, hlocFlat⟩ : RepPacked s g.rows ∧ RepMarksM s k g ctr ∧ s.views.«local».flat = none := by
        cases hf : k.failed <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hrep
        · exact ⟨hrep.packed, hrep.marks, hrep.views.localFlatNone⟩
        · exact ⟨hrep.packed, hrep.marks, hrep.localFlatNone⟩
      have hm1 : RepMarksM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by
        cases g; cases hgMarks; exact hm
      have hIdleIn : smIn.cp.views.current = none := by
        have hcur := (hm1.markViews 0 smIn mIn rfl (by rw [hkMarks]; rfl)).2.viewMatch.1.mpr hmInV
        exact (hm1.mark 0 smIn rfl).viewsMark.2.2.2.1.trans hcur
      have hIdleOut : smOut.cp.views.current = none := by
        have hcur := (hm1.markViews 1 smOut mOut rfl (by rw [hkMarks]; rfl)).2.viewMatch.1.mpr hmOutV
        exact (hm1.mark 1 smOut rfl).viewsMark.2.2.2.1.trans hcur
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hrb1
      have hrb1Src : parse.transaction.Input.rollback s mcp.module = .ok (r1, s1) := by
        rw [← hsmInCp] at hrb1 ⊢
        exact rollback_body_packed_src hp hm1 hkMarks (hu1 ▸ hq)
          (by unfold BodyRun; rw [← hu1]; exact hrb1)
      have hr1Ok : r1 = .Ok () := rollback_returns_ok_of_tx htx hrb1Src
      subst hr1Ok
      rw [hrb1Src, bind_ok]
      have hq1 := cursor_after hq hrb1
      obtain ⟨u2, hu2⟩ := body_prefix _ _ hrun
      have hrb2Src : parse.transaction.Input.rollback s1 mcp.publication = .ok (r, s') := by
        rw [← hsmOutCp] at hrun ⊢
        exact rollback_body_packed_src_after_one hp hm1 hkMarks hIdleIn hIdleOut
          (hsmInCp.symm ▸ hrb1Src) (hu2 ▸ hq1)
          (by unfold BodyRun; rw [← hu2]; exact hrun)
      exact hrb2Src
  · -- Unowned: `owns_checkpoint` returns `.Err` directly!
    rw [Twin.Body.Kernel.parse.transaction.Input.rollback.eq_body] at hrb1
    obtain ⟨ro, howns, hrb1⟩ := body_bind_lift_ok hrb1
    have hroErr : ∃ e, ro = .Err e := by
      unfold parse.transaction.Input.owns_checkpoint at howns
      cases hst : s.transaction with
      | none =>
        rw [hst] at howns
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          Bool.false_eq_true, ↓reduceIte, bind_ok] at howns
        obtain ⟨e, _, howns⟩ := bind_eq_ok howns
        exact ⟨e, (Result.ok_injective howns).symm⟩
      | some w =>
        have hne : w ≠ mcp.module.owner := fun h => htx (hst.trans (congrArg some h))
        rw [hst] at howns
        simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
          core.cmp.impls.PartialEqU64.eq, liftFun2, hne, decide_false,
          Bool.false_eq_true, ↓reduceIte, bind_ok] at howns
        obtain ⟨e, _, howns⟩ := bind_eq_ok howns
        exact ⟨e, (Result.ok_injective howns).symm⟩
    obtain ⟨e, rfl⟩ := hroErr
    obtain ⟨hr1Fin, -⟩ := body_lift_ok hrb1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr1Fin)
    obtain ⟨hfin, -⟩ := body_lift_ok hrun
    have hrb1Src : parse.transaction.Input.rollback s mcp.module = .ok (.Err e, s) := by
      unfold parse.transaction.Input.rollback; rw [howns, bind_ok]
    rw [hrb1Src, bind_ok]
    exact hfin

private theorem closureOfAt_publish_eq {k : Model.KM} {M : Model.ModuleArg} {art : Model.Installed}
    {artEntryLen : Nat}
    (hArtClosed : Model.ArtifactsClosed k.artifacts) (hfresh : k.artifactOf M.index = none)
    (hdir : art.direct = M.imports.map Prod.fst)
    {kFinal : Model.KM}
    (hkView : kFinal.view = none)
    (hkArts : kFinal.artifacts = (M.index, artEntryLen, art) :: k.artifacts) :
    (∀ o, o ∈ Model.closureOfAt kFinal M.index ↔
      o = M.index ∨ o ∈ Model.closureOf' k (M.imports.map Prod.fst)) ∧
    (∀ idx, idx ≠ M.index →
      ∀ o, o ∈ Model.closureOfAt kFinal idx ↔ o ∈ Model.closureReach k.artifacts ([idx])) := by
  have hnotMem : ∀ p ∈ k.artifacts, p.1 ≠ M.index := by
    intro p hp heq
    have hnone : k.artifacts.find? (fun q => q.1 == M.index) = none := by
      unfold Model.KM.artifactOf at hfresh
      simpa only [Option.map_eq_none_iff] using hfresh
    have hf := List.find?_eq_none.mp hnone p hp
    simp [heq] at hf
  constructor
  · intro o
    unfold Model.closureOfAt
    rw [hkView, hkArts]
    simp only [Model.closureOf']
    constructor
    · intro ho
      refine Model.closureReach_ind (P := fun x => x = M.index ∨ x ∈ Model.closureReach k.artifacts (M.imports.map Prod.fst))
        ?_ ?_ o ho
      · intro x hx; left; simpa using hx
      · intro m ts' art' d hart hP hd
        rcases List.mem_cons.mp hart with hhead | htail
        · obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj hhead
          right; exact Model.closureReach_self _ _ (hdir ▸ hd)
        · rcases hP with rfl | hreach
          · exact absurd rfl (hnotMem _ htail)
          · right; exact Model.closureReach_closed hreach htail hd
    · intro ho
      exact Model.closureOf_sub_cons hdir o (by
        rcases ho with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h')
  · intro idx hne o
    unfold Model.closureOfAt
    rw [hkView, hkArts]
    refine Model.closureReach_cons_of_not_mem (fun hmem => ?_) o
    rcases Model.mem_closureReach_seeds hArtClosed hmem with hs | ⟨p, hp, hp1⟩
    · simp only [List.mem_singleton] at hs; exact hne hs.symm
    · exact hnotMem p hp hp1

private theorem repViews_publish_open
    {s s1 : parse.Input} {k1 kFinal : Model.KM} {M : Model.ModuleArg}
    {g1 : RepGhost} {ctr artEntryLen : Nat}
    {rawMod : parse.artifact.Module} {rawArt : parse.artifact.Installed}
    {mArt : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {newArt : Model.Installed}
    (hrep1 : RepMPrePublish s1 k1 M g1 ctr)
    (hextra : InnerCommitPostExtra s s1 k1 g1)
    (hArtClosed : Model.ArtifactsClosed k1.artifacts)
    (hmodIdx : UInt32.ofNat rawMod.index.val = M.index)
    (hk1Mask : k1.masked = [])
    (hkFinalDef : kFinal = { k1 with
      marks := kFinal.marks,
      artifacts := (M.index, artEntryLen, newArt) :: k1.artifacts })
    (hnewArtName : newArt.name = M.name)
    (hnewArtDir : newArt.direct = M.imports.map Prod.fst)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
      s1.views.artifacts rawMod.index (alloc.sync.Arc.new rawArt) = .ok mArt)
    (hmatch : InstalledArtifactMatches s1 rawArt newArt)
    (hnoCopyM : ∀ e ∈ k1.entries, e.owner = some M.index →
      ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name)
    (hNoFixedCopy : ∀ disp actual nm,
      lookupModU32 s1.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName s1 disp nm → nm ∈ fixedSupportNames → False)
    (hRootTether : s1.root = true → ∀ fam eqName,
      (∃ r ∈ Model.logical k1.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam eqName) →
      k1.ownerOf fam = none →
      ∃ disp key dEq, DenotesName s1 disp `Eq ∧ DenotesName s1 key eqName ∧
        parse.views.Input.visible_constant s1 disp = .ok key ∧
        g1.rows key = some dEq ∧ NotAxiomOrDefinition dEq.kind ∧ dEq.kind ≠ .Opaque ∧
        s1.views.visible key = .ok true ∧
        (key ≠ disp → lookupModU32 s1.views.copy_of key = .ok (some disp)))
    (hRootEqCand : s1.root = true → ∀ disp key,
      DenotesName s1 disp `Eq →
      (g1.rows key).isSome →
      (key = disp ∨ lookupModU32 s1.views.copy_of key = .ok (some disp)) →
      (key = disp ∧ ∀ cs, lookupCopiesMap s1.views.copies disp ≠ .ok (some cs)) ∨
        ∃ cs, lookupCopiesMap s1.views.copies disp = .ok (some cs) ∧ key ∈ cs.val) :
    RepViews { s1 with views := { s1.views with artifacts := mArt } } kFinal g1.rows := by
  let sPub : parse.Input := { s1 with views := { s1.views with artifacts := mArt } }
  have hExt1Pub : ArenasExtend s1 sPub :=
    ⟨Layered.Check.TermsPrefix.refl _, NamesPrefix.refl _, TermArenasExtend.refl _,
      ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have hExtPub1 : ArenasExtend sPub s1 :=
    ⟨Layered.Check.TermsPrefix.refl _, NamesPrefix.refl _, TermArenasExtend.refl _,
      ArenaExtends.refl _, ArenaExtends.refl _, ArenaExtends.refl _⟩
  have hInstMono : ∀ {ra : parse.artifact.Installed} {a : Model.Installed},
      InstalledArtifactMatches s1 ra a → InstalledArtifactMatches sPub ra a := by
    intro ra a hm
    obtain ⟨a1, a2, a3, a4, a5, ⟨cnt, c1, c2, c3, c4, c5, c6⟩, tbl, ns, ls, ts, br, b1, b2, b3, b4⟩ := hm
    exact ⟨a1, a2, a3, a4, a5, ⟨cnt, c1, c2,
      fun i nm hi hnm => let ⟨h, hh, hd⟩ := c3 i nm hi hnm; ⟨h, hh, hd.mono hExt1Pub⟩,
      fun i h hh => let ⟨nm, hnm, hd, hlt⟩ := c4 i h hh; ⟨nm, hnm, hd.mono hExt1Pub, hlt⟩,
      c5, c6⟩, tbl, ns, ls, ts, br, b1, b2, b3, b4⟩
  have hkArtsEq : k1.artifacts = k1.artifacts := rfl
  have hkEntEq : k1.entries = k1.entries := rfl
  have hkNatEq : k1.natives = k1.natives := rfl
  have hkRootEq : k1.isRoot = k1.isRoot := rfl
  have hfreshFl : k1.artifactOf M.index = none := hrep1.views.pendingUnpublished
  have hkfArt : kFinal.artifacts = (M.index, artEntryLen, newArt) :: k1.artifacts := by
    rw [hkFinalDef]
  have hkfView : kFinal.view = none := by rw [hkFinalDef]; exact hrep1.views.viewClosed.2
  have hkfMask : kFinal.masked = [] := by rw [hkFinalDef]; exact hk1Mask
  have hkfEnt : kFinal.entries = k1.entries := by rw [hkFinalDef]
  have hkfNat : kFinal.natives = k1.natives := by rw [hkFinalDef]
  have hkfRoot : kFinal.isRoot = k1.isRoot := by rw [hkFinalDef]
  have hkfEff : kFinal.effectiveRows = k1.effectiveRows := by
    unfold Model.KM.effectiveRows Model.KM.toK
    rw [hkfEnt, hkfMask, hk1Mask]
  have hkfOwn : ∀ nm, kFinal.ownerOf nm = k1.ownerOf nm := fun nm => by
    unfold Model.KM.ownerOf; rw [hkfEnt]
  have hkfNoUn : Model.NoUnowned kFinal ↔ Model.NoUnowned k1 := by
    unfold Model.NoUnowned; rw [hkfEnt]
  have hkfNative : ∀ idx, kFinal.nativeNameOf idx = k1.nativeNameOf idx := fun idx => by
    unfold Model.KM.nativeNameOf; rw [hkfNat]
  have hkfNativeIdx : ∀ nm, kFinal.nativeIdxOf nm = k1.nativeIdxOf nm := fun nm => by
    unfold Model.KM.nativeIdxOf; rw [hkfNat]
  have hartGet : ∀ idx : U32,
      lookupArtifactMap mArt idx =
        if idx = rawMod.index then .ok (some (alloc.sync.Arc.new rawArt))
        else lookupArtifactMap s1.views.artifacts idx := by
    intro idx
    unfold lookupArtifactMap
    have hget := Layered.Check.map_get_insert (H := U32.Insts.CoreHashHash) (E := core.cmp.EqU32)
      (S := U32.Insts.Leap_kernelStorageStableHash) (H1 := U32.Insts.CoreHashHash)
      (E1 := core.cmp.EqU32) (S1 := U32.Insts.Leap_kernelStorageStableHash)
      (B := core.borrow.Borrow.Blanket U32) (P := PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord)
      (f := id) core.clone.CloneU32 Layered.Check.lawfulEq_u32 (fun _ => rfl)
      Layered.Check.lawfulEq_u32 hins idx
    by_cases hEq : idx = rawMod.index
    · subst hEq; simp only [↓reduceIte, id_eq] at hget ⊢; exact hget
    · simp only [hEq, ↓reduceIte, id_eq] at hget ⊢; exact hget
  have hidxIff : ∀ idx : U32, UInt32.ofNat idx.val = M.index ↔ idx = rawMod.index := by
    intro idx
    rw [← hmodIdx]
    constructor
    · intro h
      apply UScalar.eq_of_val_eq
      have h1 := congrArg UInt32.toNat h
      simp only [UInt32.toNat_ofNat'] at h1
      have hlt1 : idx.val < 2 ^ 32 := idx.hBounds
      have hlt2 : rawMod.index.val < 2 ^ 32 := rawMod.index.hBounds
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      exact h1
    · intro h; subst h; rfl
  have hkfArtOf : ∀ idx : U32,
      kFinal.artifactOf (UInt32.ofNat idx.val) =
        if idx = rawMod.index then some newArt else k1.artifactOf (UInt32.ofNat idx.val) := by
    intro idx
    unfold Model.KM.artifactOf
    rw [hkFinalDef, ← hkArtsEq, List.find?_cons]
    by_cases hEq : idx = rawMod.index
    · subst hEq
      simp only [↓reduceIte, hmodIdx, BEq.rfl]; rfl
    · have hmi : M.index ≠ UInt32.ofNat idx.val := fun heq => hEq ((hidxIff idx).mp heq.symm)
      have hbf : (M.index == UInt32.ofNat idx.val) = false := beq_false_of_ne hmi
      simp [hEq, hbf]
  have hartNone0 : lookupArtifactMap s1.views.artifacts rawMod.index = .ok none := by
    rcases hrep1.views.artifactsMatch rawMod.index with ⟨hn, _⟩ | ⟨_, _, _, ha, _⟩
    · exact hn
    · rw [hmodIdx, hrep1.views.pendingUnpublished] at ha; cases ha
  obtain ⟨nArt, hnArt, hnArtVal⟩ := hrep1.views.registryMatch.2.2.2.1
  obtain ⟨nMod, hnMod, hnModVal⟩ := hrep1.views.registryMatch.2.2.2.2.1
  have hltMax : nArt.val + 1 ≤ Usize.max := by
    have hnb : nMod.val ≤ Usize.max := by
      have := nMod.hBounds
      simp only [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq] at this ⊢
      have := Nat.one_le_two_pow (n := System.Platform.numBits)
      omega
    omega
  obtain ⟨nArt', hnArt', hnArt'Val⟩ :=
    mapLen_insert_u32_fresh PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
      hartNone0 hnArt hltMax hins
  obtain ⟨hcloM, hcloOther⟩ := closureOfAt_publish_eq hArtClosed hfreshFl hnewArtDir hkfView hkfArt
  have hcloAtK1 : ∀ idx, idx ≠ M.index →
      ∀ o, o ∈ Model.closureOfAt kFinal idx ↔ o ∈ Model.closureOfAt k1 idx := by
    intro idx hne o
    rw [hcloOther idx hne o]
    unfold Model.closureOfAt
    rw [hrep1.views.viewClosed.2]
  have hUnownedEq : parse.views.Input.has_unowned_declarations sPub =
      parse.views.Input.has_unowned_declarations s1 := rfl
  refine {
    rootEq := by
      change s1.root = kFinal.isRoot
      rw [hkfRoot]; exact hrep1.views.rootFlag
    nativesByIdx := fun idx => by
      change ∃ o, parse.views.Input.native_module_name s1 idx = .ok o ∧
        o.bind strToUTF8? = kFinal.nativeNameOf (UInt32.ofNat idx.val)
      simpa only [hkfNative] using hrep1.views.nativesByIdx idx
    nativesByName := fun raw nm hnm => by
      change ∃ o, parse.views.Input.native_module_index s1 raw = .ok o ∧
        o.map (fun i => UInt32.ofNat i.val) = kFinal.nativeIdxOf nm
      simpa only [hkfNativeIdx] using hrep1.views.nativesByName raw nm hnm
    artifactsMatch := fun idx => by
      change ∃ o, lookupArtifactMap mArt idx = .ok o ∧ _
      rw [hartGet idx, hkfArtOf idx]
      by_cases hEq : idx = rawMod.index
      · simp only [hEq, ↓reduceIte]
        refine ⟨some (alloc.sync.Arc.new rawArt), rfl, by simp, fun raw' art' hr' ha' => ?_⟩
        cases Option.some.inj hr'; cases Option.some.inj ha'
        exact hInstMono hmatch
      · simp only [hEq, ↓reduceIte]
        rcases hrep1.views.artifactsMatch idx with ⟨h1, h2⟩ | ⟨raw', art', h1, h2, hm⟩
        · exact ⟨none, h1, by simp [h2], fun _ _ h _ => by cases h⟩
        · refine ⟨some raw', h1, by simp [h2], fun r' a' hr' ha' => ?_⟩
          rw [h2] at ha'
          cases Option.some.inj hr'; cases Option.some.inj ha'
          exact hInstMono hm
    registryMatch := by
      refine ⟨hrep1.views.registryMatch.1, hrep1.views.registryMatch.2.1,
        hrep1.views.registryMatch.2.2.1,
        ⟨nArt', hnArt', by rw [hnArt'Val, hnArtVal, hkfArt]; rfl⟩,
        ⟨nMod, hnMod, by rw [hnModVal, hkfView, hkfArt]; simp⟩,
        ?_, ?_, ?_, fun v _ _ _ hv => by rw [hkfView] at hv; cases hv⟩
      · intro idx
        rw [hrep1.views.registryMatch.2.2.2.2.2.1 idx, hkfArtOf idx, hkfView]
        by_cases hEq : idx = rawMod.index
        · simp only [hEq, hmodIdx, ↓reduceIte, Option.isSome_some, or_true, true_or]
        · have hne : UInt32.ofNat idx.val ≠ M.index := fun h => hEq ((hidxIff idx).mp h)
          simp [hEq, hne]
      · intro idx₁ idx₂ ord₁ ord₂ h1 h2
        obtain ⟨hinj, hinc⟩ := hrep1.views.registryMatch.2.2.2.2.2.2.1 idx₁ idx₂ ord₁ ord₂ h1 h2
        refine ⟨hinj, ?_⟩
        change parse.views.ModuleViews.includes s1.views ord₁ ord₂ = .ok true ↔ _
        rw [hinc]
        by_cases hEq : UInt32.ofNat idx₁.val = M.index
        · rw [ite_eq_left hEq, hEq, hcloM]
        · rw [ite_eq_right hEq]
          exact (hcloAtK1 _ hEq _).symm
      · intro idx ord art h1 h2
        rw [hkfArtOf idx] at h2
        by_cases hEq : idx = rawMod.index
        · subst hEq
          simp only [↓reduceIte, Option.some.injEq] at h2
          subst h2
          rw [hnewArtName]
          exact hrep1.views.pendingName rawMod.index ord hmodIdx h1
        · simp only [hEq, ↓reduceIte] at h2
          exact hrep1.views.registryMatch.2.2.2.2.2.2.2 idx ord art h1 h2
    ownersMatch := by
      rw [hUnownedEq, hkfNoUn]
      exact ⟨hrep1.views.ownersMatch.1, fun h raw r hr hd => by
        simpa only [hkfOwn] using hrep1.views.ownersMatch.2 h raw r hr (hd.mono hExtPub1)⟩
    viewMatch := by
      refine ⟨by simp [hrep1.views.viewClosed.1, hkfView],
        (fun _ => ⟨hextra.dirImportsEmpty, hextra.blocksEmpty⟩),
        (fun v hv => by rw [hkfView] at hv; cases hv),
        (fun h nm _ _ => by
          unfold parse.views.ModuleViews.visible Model.Visible
          simp [hrep1.views.viewClosed.1, hkfView])⟩
    displayRouting := ⟨
      (fun c disp h => let ⟨h1, h2, cn, dn, hc, hd, hp⟩ := hrep1.views.copyOfPlacement c disp h
        ⟨h1, h2, cn, dn, hc.mono hExt1Pub, hd.mono hExt1Pub, hp⟩),
      (fun disp actual h => by rw [hextra.localEmpty] at h; cases Result.ok_injective h),
      (fun c disp h => by rw [hrep1.views.mintedEmpty] at h; cases Result.ok_injective h),
      hextra.copiesRouting⟩
    quotientDisplay := fun h raw r qk fam eqName hr hd hk hne =>
      (hextra.quotientDisplay h raw r qk fam eqName hr (hd.mono hExtPub1) hk hne).elim
        (fun ⟨h1, hnoCop⟩ => .inl ⟨h1.mono hExt1Pub, hnoCop⟩)
        (fun ⟨disp, cs, hd', hcop, hmem⟩ => .inr ⟨disp, cs, hd'.mono hExt1Pub, hcop, hmem⟩)
    quotientCopyOwners := ⟨
      fun key cs hcs => by
        obtain ⟨hb, dn, hdn, hnr⟩ := hextra.quotientCopyOwners.1 key cs hcs
        exact ⟨hb, dn, hdn.mono hExt1Pub, fun hr qk hne hdnEq => by
          simpa only [hkfOwn] using hnr hr qk hne hdnEq⟩,
      fun hr disp actual qk hrt hne hdn => by
        rcases hrt with h1 | h2 | h3
        · rw [hextra.localEmpty] at h1; cases Result.ok_injective h1
        · rw [hrep1.views.mintedEmpty] at h2; cases Result.ok_injective h2
        · simpa only [hkfOwn] using hextra.quotientCopyOwners.2 hr disp actual qk h3 hne (hdn.mono hExtPub1)⟩
    eqCopyIsEqName := fun c disp cn hrt hdd hdc => by
      rcases hrt with h1 | h2 | h3
      · exact hextra.eqCopyIsEqName c disp cn h1 (hdd.mono hExtPub1) (hdc.mono hExtPub1)
      · rw [hrep1.views.mintedEmpty] at h2; cases Result.ok_injective h2
      · rw [hextra.localEmpty] at h3; cases Result.ok_injective h3
    anonNotCopied := fun disp actual hrt hne hdn => by
      rcases hrt with h1 | h2 | h3
      · rw [hextra.localEmpty] at h1; cases Result.ok_injective h1
      · rw [hrep1.views.mintedEmpty] at h2; cases Result.ok_injective h2
      · exact hextra.anonNotCopied disp actual h3 hne (hdn.mono hExtPub1)
    rootQuotEqTether := fun hr fam eqName hlog hown => by
      have hlog1 : ∃ r ∈ Model.logical k1.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam eqName := by
        simpa only [Model.KM.toK, hkfEnt] using hlog
      have hown1 : k1.ownerOf fam = none := by
        rw [hkfView] at hown; simpa only [hkfOwn, Option.map_none] using hown
      obtain ⟨disp, key, dEq, hdd, hdk, hvc, hrow, hna, hno, hvis, hco⟩ :=
        hRootTether hr fam eqName hlog1 hown1
      exact ⟨disp, key, dEq, hdd.mono hExt1Pub, hdk.mono hExt1Pub, hvc, hrow, hna, hno, hvis, hco⟩
    eqMintedInstalledCopyOf := fun c disp h => by rw [hrep1.views.mintedEmpty] at h; cases Result.ok_injective h
    repeatedFlatOK := hextra.repeatedFlatOK
    copiesRepeated := hextra.copiesRepeated
    inactiveLocalEmpty := fun _ d => hextra.localEmpty d
    rootEqCandidates := fun hr disp key hdd hrow hrt =>
      hRootEqCand hr disp key (hdd.mono hExtPub1) hrow hrt
    effectiveForward := fun r hr => by
      obtain ⟨h, raw, _, hrow, hd⟩ := hrep1.views.effectiveBackward r (hkfEff ▸ hr)
      exact ⟨h, raw, hrow, hd.mono hExt1Pub⟩
    effectiveBackward := fun h raw hrow => by
      obtain ⟨r, hr, hd⟩ := hrep1.views.effectiveForward h raw hrow
      exact ⟨r, hkfEff.symm ▸ hr, hd.mono hExt1Pub⟩
    maskedExact := by
      change List.Forall₂ _ s1.views.partial_definitions.val kFinal.masked
      rw [hextra.partialEmpty, hkfMask]; exact .nil
    maskOwners := fun v hv => by rw [hkfView] at hv; cases hv
    fixedUnrelocated := by
      intro e he o hown hart r hr fn hfn
      rw [hkfEnt] at he
      by_cases hEq : o = M.index
      · subst hEq; exact hnoCopyM e he hown r hr fn hfn
      · have hart1 : (k1.artifactOf o).isSome := by
          unfold Model.KM.artifactOf at hart ⊢
          rw [hkFinalDef, ← hkArtsEq, List.find?_cons] at hart
          have hbf : (M.index == o) = false := beq_false_of_ne (Ne.symm hEq)
          rw [hbf] at hart; exact hart
        exact hrep1.views.fixedUnrelocated e he o hown hart1 r hr fn hfn
    writerDisplay := fun v hv => by rw [hkfView] at hv; cases hv
    viewsBases := hrep1.views.viewsBases
    localFlatNone := hrep1.views.localFlatNone
    copyMapsUnpacked := hrep1.views.copyMapsUnpacked
    nativeIndicesFlatNone := hrep1.views.nativeIndicesFlatNone
    ordinalsByNameFlatNone := hrep1.views.ordinalsByNameFlatNone
    identitiesFlatOK := hrep1.views.identitiesFlatOK
    closureSupport := fun idx₁ ord₁ ord₂ h1 hinc => by
      obtain ⟨idx₂, h2, hcond⟩ := hrep1.views.closureSupport idx₁ ord₁ ord₂ h1 hinc
      refine ⟨idx₂, h2, ?_⟩
      by_cases hEq : UInt32.ofNat idx₁.val = M.index
      · rw [ite_eq_left hEq] at hcond
        rw [hEq, hcloM]; exact hcond
      · rw [ite_eq_right hEq] at hcond
        exact (hcloAtK1 _ hEq _).mpr hcond
    copyOfInstalled := hrep1.views.copyOfInstalled
    copyOfMintedAgree := fun c d₁ d₂ _ h2 => by rw [hrep1.views.mintedEmpty] at h2; cases Result.ok_injective h2
    mintedStrRelocated := fun _ _ _ _ _ _ _ _ h => by rw [hrep1.views.mintedEmpty] at h; cases Result.ok_injective h
    mintedDirtyDirect := fun _ _ _ _ h => by rw [hrep1.views.mintedEmpty] at h; cases Result.ok_injective h
    recDisplaySuffix := fun x d par suf sufStr oh opar dnH dnPar hmem => by
      change x ∈ s1.views.installed_blocks.val.flatMap (·.val) at hmem
      rw [hextra.blocksEmpty] at hmem; simp at hmem
    activeIdentity := fun v ord hv => by rw [hkfView] at hv; cases hv
    eqMintedLocal := fun c disp h => by rw [hrep1.views.mintedEmpty] at h; cases Result.ok_injective h
    declarationCounts := by
      obtain ⟨nd, no, hnd, hno, hlen, hle⟩ := hextra.declarationCounts
      exact ⟨nd, no, hnd, hno, hkfEff.symm ▸ hlen, hle⟩
    ownerSupport := hextra.ownerSupport
    copyRoutesDistinct := ⟨hextra.copyRoutesDistinct,
      (fun c disp h => by rw [hrep1.views.mintedEmpty] at h; cases Result.ok_injective h)⟩
    rootViewMatch := fun v hv => by rw [hkfView] at hv; cases hv
    maskedNodup := by
      change (s1.views.partial_definitions.val.map (·.«name»)).Nodup
      rw [hextra.partialEmpty]; exact List.nodup_nil
    maskedDeclOK := fun d hd => by
      change d ∈ s1.views.partial_definitions.val at hd
      rw [hextra.partialEmpty] at hd; cases hd
    nativesValid := fun idx raw hraw => hrep1.views.nativesValid idx raw hraw
    fixedSupportLocal := fun disp actual nm hrt hne hdn hmem => by
      exfalso
      rcases hrt with h1 | h2 | ⟨h3, _⟩
      · rw [hextra.localEmpty] at h1; cases Result.ok_injective h1
      · rw [hrep1.views.mintedEmpty] at h2; cases Result.ok_injective h2
      · rcases List.mem_cons.mp hmem with rfl | hfs
        · exact hextra.anonNotCopied disp actual h3 hne (hdn.mono hExtPub1)
        · exact hNoFixedCopy disp actual nm h3 hne (hdn.mono hExtPub1) hfs
    fixedSupportCopyOwner := fun disp actual nm hco hne hdn hfs =>
      False.elim (hNoFixedCopy disp actual nm hco hne (hdn.mono hExtPub1) hfs) }

private theorem spelling_agree_checkpoint_local {a b : parse.Input} (hE : EnvAgrees b.env a.env)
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

private theorem views_commit_open_fields_local {v mv : parse.views.ModuleViews}
    {mark : parse.views.ViewsMark}
    (hvNone : v.current = none)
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
  cases hmc : mark.current with
  | some _ =>
    simp only [hmc, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hcall
    exact (Result.ok_injective hcall).symm
  | none =>
    simp only [hmc, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
      hvNone, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true] at hcall
    simpa only [hvNone] using (Result.ok_injective hcall).symm

private theorem repViews_commit_open_transport
    {sPub sOut : parse.Input} {kFinal : Model.KM} {rows : U32 → Option env.Decl}
    {e5 : env.Environment} {vPub mv : parse.views.ModuleViews}
    {mMod : storage.Map U32 U32}
    {mOrd : storage.Map (alloc.sync.Arc Str) U32}
    {mArt2 : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {om : storage.packed.OwnerMap}
    {mCop : storage.Map U32 (alloc.vec.Vec U32)}
    {mCopOf : storage.Map U32 U32}
    (hsOutRoot : sOut.root = sPub.root)
    (hsOutT : sOut.t = sPub.t)
    (hsOutEnv : sOut.env = e5)
    (hsOutViews : sOut.views = mv)
    (hvPubEq : sPub.views = vPub)
    (hdeclsMapLen : Layered.Session.mapLen e5.decls = Layered.Session.mapLen sPub.env.decls)
    (hownersLen : storage.packed.OwnerMap.impl.len om = storage.packed.OwnerMap.impl.len sPub.views.owners)
    (hnames5 : e5.names = sPub.env.names)
    (hmvEq : mv = { vPub with
      modules := mMod, ordinals_by_name := mOrd, owners := om,
      artifacts := mArt2, copies := mCop, copy_of := mCopOf })
    (huCopOfFlat : mCopOf.flat = sPub.views.copy_of.flat)
    (huOrdFlat : mOrd.flat = sPub.views.ordinals_by_name.flat)
    (hExtPubOut : ArenasExtend sPub sOut) (hExtOutPub : ArenasExtend sOut sPub)
    (hlookMod : ∀ x, lookupModU32 mv.modules x = lookupModU32 sPub.views.modules x)
    (hlookOrd : ∀ q, lookupStrU32 mv.ordinals_by_name q = lookupStrU32 sPub.views.ordinals_by_name q)
    (hlookArt : ∀ x, lookupArtifactMap mv.artifacts x = lookupArtifactMap sPub.views.artifacts x)
    (hlookCop : ∀ x, lookupCopiesMap mv.copies x = lookupCopiesMap sPub.views.copies x)
    (hlookCopOf : ∀ x, lookupModU32 mv.copy_of x = lookupModU32 sPub.views.copy_of x)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner sPub.views.owners n ∧
      storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row sPub.views.owners n ∧
      mv.owners.lookup_entry n = sPub.views.owners.lookup_entry n)
    (hlenArt : Layered.Session.mapLen mv.artifacts = Layered.Session.mapLen sPub.views.artifacts)
    (hlenMod : Layered.Session.mapLen mv.modules = Layered.Session.mapLen sPub.views.modules)
    (hkfView : kFinal.view = none) (hkfMask : kFinal.masked = [])
    (hpartialEmpty : sPub.views.partial_definitions.val = [])
    (hblocksEmpty : sPub.views.installed_blocks.val = [])
    (hmintedEmpty : ∀ x, lookupModU32 sPub.views.minted x = .ok none)
    (hvPub : RepViews sPub kFinal rows) :
    RepViews sOut kFinal rows := by
  have hmvBase : mv.names = sPub.views.names ∧ mv.closures = sPub.views.closures ∧
      mv.parents = sPub.views.parents ∧ mv.identities = sPub.views.identities ∧
      mv.native_modules = sPub.views.native_modules ∧ mv.native_indices = sPub.views.native_indices ∧
      mv.current = sPub.views.current ∧ mv.direct_imports = sPub.views.direct_imports ∧
      mv.installed_blocks = sPub.views.installed_blocks ∧ mv.«local» = sPub.views.«local» ∧
      mv.minted = sPub.views.minted ∧ mv.partial_definitions = sPub.views.partial_definitions := by
    rw [hmvEq, hvPubEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hincEq : ∀ o1 o2, parse.views.ModuleViews.includes mv o1 o2 =
      parse.views.ModuleViews.includes sPub.views o1 o2 := fun o1 o2 => by
    unfold parse.views.ModuleViews.includes; rw [hmvBase.2.1]
  have HvisEq : ∀ h, parse.views.ModuleViews.visible mv h =
      parse.views.ModuleViews.visible sPub.views h := fun h => by
    unfold parse.views.ModuleViews.visible; rw [hmvBase.2.2.2.2.2.2.1, (hlookOm h).1]
    simp only [hincEq]
  have hUnownedEq : parse.views.Input.has_unowned_declarations sOut =
      parse.views.Input.has_unowned_declarations sPub := by
    unfold parse.views.Input.has_unowned_declarations env.Environment.impl.decls
    rw [hsOutEnv, hsOutViews, hmvEq]
    simp only [alloc.sync.Arc.deref, bind_ok]
    unfold Layered.Session.mapLen at hdeclsMapLen
    rw [hdeclsMapLen, hownersLen]
  exact {
    rootEq := hsOutRoot.trans hvPub.rootEq
    nativesByIdx := fun idx => by
      unfold parse.views.Input.native_module_name; rw [hsOutViews, hmvBase.2.2.2.2.1]; exact hvPub.nativesByIdx idx
    nativesByName := fun raw nm hnm => by
      unfold parse.views.Input.native_module_index; rw [hsOutViews, hmvBase.2.2.2.2.2.1]; exact hvPub.nativesByName raw nm hnm
    artifactsMatch := fun idx => by
      rw [hsOutViews, hlookArt idx]
      obtain ⟨o0, ho0, his, hinst⟩ := hvPub.artifactsMatch idx
      refine ⟨o0, ho0, his, fun rawArt0 art0 ho' ha' => ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, ⟨cnt, c1, c2, c3, c4, c5, c6⟩, tbl, ns, ls, ts, br, b1, b2, b3, b4⟩ :=
        hinst rawArt0 art0 ho' ha'
      refine ⟨a1, a2, a3, a4, a5, ⟨cnt, c1, c2,
        fun i nm hi hnm => let ⟨h, hh, hd⟩ := c3 i nm hi hnm; ⟨h, hh, hd.mono hExtPubOut⟩,
        fun i h hh => let ⟨nm, hnm, hd, hlt⟩ := c4 i h hh; ⟨nm, hnm, hd.mono hExtPubOut, by rw [hsOutEnv, hnames5]; exact hlt⟩,
        fun i h hh => by rw [hsOutEnv, hnames5]; exact c5 i h hh,
        by rw [hsOutT]; exact c6⟩,
        tbl, ns, ls, ts, br, b1, by rw [hsOutEnv, hnames5]; exact b2, b3,
        by rw [hsOutViews, hsOutT]; simpa only [hlookCopOf] using b4⟩
    registryMatch := by
      rw [hsOutViews, hmvBase.1, hmvBase.2.1, hmvBase.2.2.1, hmvBase.2.2.2.1, hlenArt, hlenMod]
      simp only [hlookMod, hincEq, hlookOrd]
      exact hvPub.registryMatch
    ownersMatch := by
      rw [hUnownedEq]
      refine ⟨hvPub.ownersMatch.1, fun h raw r hr hd => ?_⟩
      rw [hsOutViews, (hlookOm h).1]; simp only [hlookMod]
      exact hvPub.ownersMatch.2 h raw r hr (hd.mono hExtOutPub)
    viewMatch := by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.1]
      simp only [hlookMod, hincEq, HvisEq]
      refine ⟨hvPub.viewMatch.1, hvPub.viewMatch.2.1,
        (fun v hv' => by rw [hkfView] at hv'; cases hv'),
        (fun h nm his hd => hvPub.viewMatch.2.2.2 h nm his (hd.mono hExtOutPub))⟩
    displayRouting := by
      rw [hsOutEnv, hsOutViews, hnames5, hmvBase.2.2.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.2.2.1]
      simp only [hlookCopOf, hlookCop, HvisEq]
      refine ⟨
        (fun c disp h => let ⟨h1, h2, cn, dn, hc, hd, hp⟩ := hvPub.displayRouting.1 c disp h
          ⟨h1, h2, cn, dn, hc.mono hExtPubOut, hd.mono hExtPubOut, hp⟩),
        hvPub.displayRouting.2.1,
        (fun c disp h => let ⟨h1, h2, cn, dn, hc, hd, hp⟩ := hvPub.displayRouting.2.2.1 c disp h
          ⟨h1, h2, cn, dn, hc.mono hExtPubOut, hd.mono hExtPubOut, hp⟩),
        hvPub.displayRouting.2.2.2⟩
    quotientDisplay := fun h raw r qk fam eqName hr hd hk hne => by
      rw [hsOutViews]; simp only [hlookCop]
      exact (hvPub.quotientDisplay h raw r qk fam eqName hr (hd.mono hExtOutPub) hk hne).elim
        (fun ⟨h1, hnoCop⟩ => .inl ⟨h1.mono hExtPubOut, hnoCop⟩)
        (fun ⟨disp, cs, hd', hcop, hmem⟩ => .inr ⟨disp, cs, hd'.mono hExtPubOut, hcop, hmem⟩)
    quotientCopyOwners := ⟨
      fun key cs hcs => by
        rw [hsOutViews, hlookCop] at hcs
        obtain ⟨hb, dn, hdn, hnr⟩ := hvPub.quotientCopyOwners.1 key cs hcs
        exact ⟨by rw [hsOutEnv, hnames5]; exact hb, dn, hdn.mono hExtPubOut, fun hr => hnr (hsOutRoot ▸ hr)⟩,
      fun hr disp actual qk hrt hne hdn => by
        rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hlookCopOf] at hrt
        exact hvPub.quotientCopyOwners.2 (hsOutRoot ▸ hr) disp actual qk hrt hne (hdn.mono hExtOutPub)⟩
    eqCopyIsEqName := fun c disp cn hrt hdd hdc => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hlookCopOf] at hrt
      exact hvPub.eqCopyIsEqName c disp cn hrt (hdd.mono hExtOutPub) (hdc.mono hExtOutPub)
    anonNotCopied := fun disp actual hrt hne hdn => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hlookCopOf] at hrt
      exact hvPub.anonNotCopied disp actual hrt hne (hdn.mono hExtOutPub)
    rootQuotEqTether := fun hr fam eqN hlog hown => by
      obtain ⟨disp, key, dEq, hdd, hdk, hvc, hrow, hna, hno, hvis, hco⟩ :=
        hvPub.rootQuotEqTether (hsOutRoot ▸ hr) fam eqN hlog hown
      have hvcOut : parse.views.Input.visible_constant sOut disp = .ok key := by
        unfold parse.views.Input.visible_constant at hvc ⊢
        rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.1]; exact hvc
      exact ⟨disp, key, dEq, hdd.mono hExtPubOut, hdk.mono hExtPubOut, hvcOut, hrow, hna, hno,
        by rw [hsOutViews, HvisEq]; exact hvis,
        fun hne => by rw [hsOutViews, hlookCopOf]; exact hco hne⟩
    eqMintedInstalledCopyOf := fun c disp h => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hmintedEmpty] at h; cases Result.ok_injective h
    repeatedFlatOK := by
      have hrepEq : mv.repeated = sPub.views.repeated := by rw [hmvEq, hvPubEq]
      rw [hsOutViews, hrepEq]; exact hvPub.repeatedFlatOK
    copiesRepeated := fun d cs hcs => by
      have hrepEq : mv.repeated = sPub.views.repeated := by rw [hmvEq, hvPubEq]
      rw [hsOutViews, hlookCop] at hcs
      rw [hsOutViews, hrepEq]; exact hvPub.copiesRepeated d cs hcs
    inactiveLocalEmpty := fun hcur d => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.1] at hcur
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.1]
      exact hvPub.inactiveLocalEmpty hcur d
    rootEqCandidates := fun hr disp key hdd hrow hrt => by
      rw [hsOutViews, hlookCopOf] at hrt
      rw [hsOutViews]; simp only [hlookCop]
      exact hvPub.rootEqCandidates (hsOutRoot ▸ hr) disp key (hdd.mono hExtOutPub) hrow hrt
    effectiveForward := fun r hr => let ⟨h, raw, hrow, hd⟩ := hvPub.effectiveForward r hr; ⟨h, raw, hrow, hd.mono hExtPubOut⟩
    effectiveBackward := fun h raw hrow => let ⟨r, hr, hd⟩ := hvPub.effectiveBackward h raw hrow; ⟨r, hr, hd.mono hExtPubOut⟩
    maskedExact := by rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.2, hpartialEmpty, hkfMask]; exact .nil
    maskOwners := fun v hv' => by rw [hkfView] at hv'; cases hv'
    fixedUnrelocated := hvPub.fixedUnrelocated
    writerDisplay := fun v hv' => by rw [hkfView] at hv'; cases hv'
    viewsBases := by rw [hsOutViews, hmvBase.1, hmvBase.2.1]; exact hvPub.viewsBases
    localFlatNone := by rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.1]; exact hvPub.localFlatNone
    copyMapsUnpacked := by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hmvEq]; dsimp only; rw [huCopOfFlat]; exact hvPub.copyMapsUnpacked
    nativeIndicesFlatNone := by rw [hsOutViews, hmvBase.2.2.2.2.2.1]; exact hvPub.nativeIndicesFlatNone
    ordinalsByNameFlatNone := by rw [hsOutViews, hmvEq]; dsimp only; rw [huOrdFlat]; exact hvPub.ordinalsByNameFlatNone
    identitiesFlatOK := by rw [hsOutViews, hmvBase.2.2.2.1]; exact hvPub.identitiesFlatOK
    closureSupport := by rw [hsOutViews]; simp only [hlookMod, hincEq]; exact hvPub.closureSupport
    copyOfInstalled := fun c disp h => by rw [hsOutViews, hlookCopOf] at h; exact hvPub.copyOfInstalled c disp h
    copyOfMintedAgree := fun c d₁ d₂ h1 h2 => by
      rw [hsOutViews, hlookCopOf] at h1; rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h2
      exact hvPub.copyOfMintedAgree c d₁ d₂ h1 h2
    mintedStrRelocated := fun _ _ _ _ _ _ _ _ h => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hmintedEmpty] at h; cases Result.ok_injective h
    mintedDirtyDirect := fun _ _ _ _ h => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hmintedEmpty] at h; cases Result.ok_injective h
    recDisplaySuffix := fun _ _ _ _ _ _ _ _ _ hmem => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.1, hblocksEmpty] at hmem; simp at hmem
    activeIdentity := fun v _ hv' => by rw [hkfView] at hv'; cases hv'
    eqMintedLocal := fun c disp h => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.1, hmintedEmpty] at h; cases Result.ok_injective h
    declarationCounts := by
      rw [hsOutEnv, hsOutViews]
      obtain ⟨nd, no, hnd, hno, hlen, hle⟩ := hvPub.declarationCounts
      exact ⟨nd, no, hdeclsMapLen.trans hnd, by rw [hmvEq]; dsimp only; exact hownersLen.trans hno, hlen, hle⟩
    ownerSupport := fun h hr => by
      rw [hsOutViews, (hlookOm h).2.2]; exact hvPub.ownerSupport h hr
    copyRoutesDistinct := ⟨
      (fun c disp h => by rw [hsOutViews, hlookCopOf] at h; exact hvPub.copyRoutesDistinct.1 c disp h),
      (fun c disp h => by rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.1] at h; exact hvPub.copyRoutesDistinct.2 c disp h)⟩
    rootViewMatch := fun v hv' => by rw [hkfView] at hv'; cases hv'
    maskedNodup := by rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.2]; exact hvPub.maskedNodup
    maskedDeclOK := fun d hd => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.2.2, hpartialEmpty] at hd; cases hd
    nativesValid := fun idx raw hraw => by
      unfold parse.views.Input.native_module_name at hraw; rw [hsOutViews, hmvBase.2.2.2.2.1] at hraw
      exact hvPub.nativesValid idx raw hraw
    fixedSupportLocal := fun disp actual nm hrt hne hdn hmem => by
      rw [hsOutViews, hmvBase.2.2.2.2.2.2.2.2.2.1, hmvBase.2.2.2.2.2.2.2.2.2.2.1,
        hmvBase.2.2.2.2.2.2.1, hlookCopOf, HvisEq] at hrt
      obtain ⟨hcur, hrt1, hnr1⟩ := hvPub.fixedSupportLocal disp actual nm hrt hne (hdn.mono hExtOutPub) hmem
      refine ⟨by rw [hsOutViews, hmvBase.2.2.2.2.2.2.1]; exact hcur,
        fun hr => by rw [hsOutViews, HvisEq]; exact hrt1 (hsOutRoot ▸ hr),
        fun hr => by
          obtain ⟨hneA, hcases⟩ := hnr1 (hsOutRoot ▸ hr)
          refine ⟨hneA, ?_⟩
          rcases hcases with h1 | ⟨par, suf, hPar, heq, hparNe, hdp, h1, h2⟩
          · exact Or.inl ⟨h1.1, by rw [hsOutViews, HvisEq]; exact h1.2⟩
          · exact Or.inr ⟨par, suf, hPar, heq, hparNe, hdp.mono hExtPubOut, h1, by rw [hsOutViews, HvisEq]; exact h2⟩⟩
    fixedSupportCopyOwner := fun disp actual nm hco hne hdn hfs => by
      rw [hsOutViews, hlookCopOf] at hco
      obtain ⟨v, cn, hkv, hcn, hown⟩ := hvPub.fixedSupportCopyOwner disp actual nm hco hne (hdn.mono hExtOutPub) hfs
      exact ⟨v, cn, hkv, hcn.mono hExtPubOut, hown⟩ }

private theorem repPacked_commit_open_transport
    {s1 : parse.Input} {rows : U32 → Option env.Decl}
    {e5 : env.Environment} {im : parse.IndexMap}
    {im1 : parse.IndexMap} {im2 : parse.IndexMap}
    {mv : parse.views.ModuleViews} {tx' : Option U64} {undo : alloc.vec.Vec Usize}
    (he5Eq : e5 = { s1.env with
      decls := { s1.env.decls with undo := e5.decls.undo }
      name_map := { s1.env.name_map with undo := e5.name_map.undo }
      name_intern := { s1.env.name_intern with undo := e5.name_intern.undo } })
    (hrows5 : EnvRows e5 rows)
    (hkeys5OK : NameKeysOK e5)
    (hnames5 : e5.names = s1.env.names)
    (hkeys5 : e5.name_keys = s1.env.name_keys)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner s1.views.owners n ∧
      storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row s1.views.owners n)
    (p : RepPacked s1 rows) :
    RepPacked { s1 with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := tx', dependency_undo := undo, transaction_failed := false } rows := by
  have he5DeclsFlat : e5.decls.flat = s1.env.decls.flat := by rw [he5Eq]
  have he5NameMapFlat : e5.name_map.flat = s1.env.name_map.flat := by rw [he5Eq]
  have he5NameInternFlat : e5.name_intern.flat = s1.env.name_intern.flat := by rw [he5Eq]
  exact {
    envRows := hrows5
    keys := ⟨hkeys5OK, by dsimp only; rw [hnames5]; exact p.keys.displayUtf8⟩
    bounded := ⟨p.bounded.packed, p.bounded.extra, p.bounded.levelArgs, p.bounded.wideMasks,
      p.bounded.nats, p.bounded.strs, p.bounded.freeBounds, p.bounded.levels,
      by dsimp only; rw [hnames5]; exact p.bounded.names,
      by dsimp only; rw [hkeys5]; exact p.bounded.nameKeys⟩
    terms := p.terms
    termNames := by dsimp only; rw [hnames5]; exact p.termNames
    envNames := by dsimp only; rw [hnames5]; exact p.envNames
    envHandles := p.envHandles
    quotValid := p.quotValid
    unleased := by have hu := p.unleased; unfold Unleased at hu ⊢; dsimp only; rw [he5Eq]; exact hu
    compactNone := by dsimp only; rw [he5Eq]; exact p.compactNone
    packedNodesBase := p.packedNodesBase
    extraBase := p.extraBase
    levelArgsBase := p.levelArgsBase
    wideMasksBase := p.wideMasksBase
    natsBase := p.natsBase
    strsBase := p.strsBase
    freeBoundsBase := p.freeBoundsBase
    levelsBase := p.levelsBase
    namesBase := by dsimp only; rw [hnames5]; exact p.namesBase
    nameKeysBase := by dsimp only; rw [hkeys5]; exact p.nameKeysBase
    levelMapFlat := p.levelMapFlat
    nameMapFlat := p.nameMapFlat.of_flat_eq he5NameMapFlat (fun key hkey => by
      have hget : lookupStrU32 e5.name_map key = lookupStrU32 s1.env.name_map key := by
        unfold lookupStrU32; rw [he5Eq]; dsimp only; exact map_get_of_undo_eq key
      simpa only [hget] using p.nameMapFlat.total key hkey)
    nameInternFlat := p.nameInternFlat.of_flat_eq he5NameInternFlat (fun key hkey => by
      have hget : lookupNameKeyMap e5.name_intern key = lookupNameKeyMap s1.env.name_intern key := by
        unfold lookupNameKeyMap; rw [he5Eq]; dsimp only; exact map_get_of_undo_eq key
      simpa only [hget] using p.nameInternFlat.total key hkey)
    declsFlat := p.declsFlat.of_flat_eq he5DeclsFlat (fun key _ => ⟨rows key, hrows5.map key⟩)
    baseCoherence := by
      obtain ⟨img, hsb, hext⟩ := p.baseCoherence
      refine ⟨img, by unfold SingleBaseImage at hsb ⊢; dsimp only; rw [he5Eq]; exact hsb,
        fun img1 himg => ?_⟩
      obtain ⟨w⟩ := hext img1 himg
      exact ⟨{ w with
        namesLe := by dsimp only; rw [he5Eq]; exact w.namesLe
        prefixKeys := by dsimp only; rw [he5Eq]; exact w.prefixKeys
        prefixDisplay := by dsimp only; rw [he5Eq]; exact w.prefixDisplay
        declsFlat := by dsimp only; rw [he5Eq]; exact w.declsFlat }⟩
    ownerMapOK := fun n => by
      dsimp only; rw [(hlookOm n).1, (hlookOm n).2]; exact p.ownerMapOK n
    hintsOK := by dsimp only; rw [hnames5]; exact p.hintsOK
    hintChains := p.hintChains
    hintBasesUnpacked := p.hintBasesUnpacked
    depsTail := p.depsTail }

private theorem repCaches_commit_open_transport
    {s1 : parse.Input} {rows : U32 → Option env.Decl} {marks0 marks : List SavedMark}
    {e5 : env.Environment} {im : parse.IndexMap}
    {im1 : parse.IndexMap} {im2 : parse.IndexMap}
    {mv : parse.views.ModuleViews} {tx' : Option U64} {undo : alloc.vec.Vec Usize}
    (he5Eq : e5 = { s1.env with
      decls := { s1.env.decls with undo := e5.decls.undo }
      name_map := { s1.env.name_map with undo := e5.name_map.undo }
      name_intern := { s1.env.name_intern with undo := e5.name_intern.undo } })
    (hagEnv5 : EnvAgrees e5 s1.env)
    (hnames5 : e5.names = s1.env.names)
    (hkeys5 : e5.name_keys = s1.env.name_keys)
    (hcc5 : e5.checking_cache = s1.env.checking_cache)
    (hrows5 : EnvRows e5 rows)
    (heF5 : ∀ t ctx, EnvOK t s1.env ctx rows → EnvOK t e5 ctx rows)
    (hps5 : PartialShape e5)
    (him : parse.IndexMap.commit s1.names = .ok im)
    (him1 : parse.IndexMap.commit s1.levels = .ok im1)
    (him2 : parse.IndexMap.commit s1.exprs = .ok im2)
    (hmvLoc : mv.«local» = s1.views.«local»)
    (hmvCur : mv.current = s1.views.current)
    (hmvClo : mv.closures = s1.views.closures)
    (hmvBase : mv.base = s1.views.base)
    (hmvIdent : mv.identities = s1.views.identities)
    (hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner s1.views.owners n ∧
      storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row s1.views.owners n)
    (HvisEq : ∀ h, parse.views.ModuleViews.visible mv h = parse.views.ModuleViews.visible s1.views h)
    (hjobsEmpty : s1.jobs.val = [])
    (p : RepPacked s1 rows)
    (hc : RepCaches s1 ⟨rows, marks0⟩) :
    RepCaches { s1 with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := tx', dependency_undo := undo, transaction_failed := false } ⟨rows, marks⟩ := by
  let sOut : parse.Input := { s1 with
    env := e5, names := im, levels := im1, exprs := im2, views := mv,
    transaction := tx', dependency_undo := undo, transaction_failed := false }
  have hxN : TermArenasExtend s1.t.scope s1.t.scope := TermArenasExtend.refl _
  have hxL : ArenaExtends s1.t.u.levels s1.t.u.levels := fun _ _ h => h
  have hwN : ArenaWF e5.names := by rw [hnames5]; exact p.keys.keys.tables.1
  have hwK : ArenaWF e5.name_keys := by rw [hkeys5]; exact p.keys.keys.tables.2.1
  have hxK : ArenaExtends s1.env.name_keys e5.name_keys := fun i x h => by rw [hkeys5]; exact h
  have hspell : ∀ text, parse.views.Input.spelling sOut text = parse.views.Input.spelling s1 text := fun text =>
    spelling_agree_checkpoint_local hagEnv5 hmvLoc hmvCur hmvClo (fun n => (hlookOm n).1) text
  have hspelled : ∀ nm, Spelled s1.env nm → Spelled e5 nm := fun nm ⟨k0, d0, h1, h2, h3⟩ =>
    ⟨k0, d0, by rw [nameGet_agree hagEnv5]; exact h1, by rw [hkeys5]; exact h2,
      by rw [lookupDeclInMap_agree hagEnv5]; exact h3⟩
  have hfpAgree : FingerprintsAgree s1 sOut := by
    refine ⟨fun _ _ h => h, fun _ _ h => h,
      fun n kn hk => by unfold env.Environment.name_key at hk ⊢; dsimp only [sOut]; rw [hkeys5]; exact hk,
      fun n d hd => ?_⟩
    unfold parse.views.Input.declaration_identity at hd ⊢
    dsimp only [sOut]; rw [(hlookOm n).2]
    obtain ⟨o0, ho0, hd⟩ := bind_eq_ok hd; rw [ho0, bind_ok]
    cases o0 with
    | none =>
      dsimp only at hd ⊢
      rw [(hlookOm n).1, hmvBase]
      obtain ⟨o1, ho1, hd⟩ := bind_eq_ok hd; rw [ho1, bind_ok]
      obtain ⟨sw, hsw, hd⟩ := bind_eq_ok hd; rw [hsw, bind_ok]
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
          have := lookupDeclInMap_agree hagEnv5 n
          unfold lookupDeclInMap at this; simpa only [this] using hb
        rw [hb', bind_ok]; exact hd
    | some _ =>
      dsimp only at hd ⊢; rw [hmvIdent]; exact hd
  obtain ⟨hkC, hliveC, hgenC, hspC⟩ := hc.cached
  have hT := hc.entry.1.1
  exact {
    cached := ⟨fun i text o0 h1 h2 => by dsimp only [sOut]; rw [resolve_agree hagEnv5]; exact hkC i text o0 h1 h2,
      hliveC, hgenC,
      fun text ht o0 hs => by rw [hspell] at hs; dsimp only [sOut]; rw [resolve_agree hagEnv5]; exact hspC text ht o0 hs⟩
    packageHolder := Layered.Session.HolderOK.agree hc.packageHolder hxN hxL hagEnv5 p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK
    baseHolder := Layered.Session.HolderOK.agree hc.baseHolder hxN hxL hagEnv5 p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK
    pool := fun st hst => by
      rcases hc.pool st hst with ⟨hg0, hh, hall⟩ | ⟨tag, hg0, hl0, hle, hh, hnb, hread⟩
      · exact .inl ⟨hg0, Layered.Session.HolderOK.agree hh hxN hxL hagEnv5 p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK, hall⟩
      · refine .inr ⟨tag, hg0, hl0, hle,
          Layered.Session.HolderOK.agree hh hxN hxL hagEnv5 p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK,
          fun n hn => by dsimp only [sOut]; rw [hnames5]; exact hnb n hn,
          fun reader ctx hel htag => ?_⟩
        cases hel with
        | queued hj' => dsimp only [sOut] at hj'; rw [hjobsEmpty] at hj'; cases hj'
        | captured =>
          obtain ⟨htag', jobRows, G, hjr, hkn, henv, hsi, hlocs⟩ := hread s1.env s1.context .captured htag
          have hjrEq : jobRows = rows := hjr rfl
          subst hjrEq
          refine ⟨htag', jobRows, G, fun _ => rfl,
            fun slot text hmem => by dsimp only [sOut]; rw [resolve_agree hagEnv5]; exact hkn slot text hmem,
            heF5 _ _ henv,
            storeInv_staticWorld_agree p.terms.phys.store p.terms.phys.store
              (TermArenasEq.refl _) rfl hagEnv5 (.inr hcc5) p.envRows
              p.keys.keys.tables.1 hwN p.keys.keys.tables.2.1 hwK hsi, hlocs⟩
    poolPhys := fun st hst => let ⟨hin, hnm⟩ := hc.poolPhys st hst; ⟨hin, by dsimp only [sOut]; rw [hnames5]; exact hnm⟩
    entry := ⟨⟨⟨(indexMap_commit_ok_local him hT.1).mono fun _ h => NameOK.mono hxK h,
        indexMap_commit_ok_local him1 hT.2.1, indexMap_commit_ok_local him2 hT.2.2⟩,
      hc.entry.1.2.1,
      DepClosed.grow hc.entry.1.2.2 hxN (fun n ⟨d, hn⟩ => by
        refine ⟨d, ?_⟩
        unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility at hn ⊢
        dsimp only [sOut]
        obtain ⟨r0, hr0, hn⟩ := bind_eq_ok hn
        obtain ⟨b, hb, hr0⟩ := bind_eq_ok hr0
        have hb' : parse.views.ModuleViews.visible mv n = .ok b := by
          rw [HvisEq]; exact hb
        rw [hb', bind_ok]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hr0
          obtain ⟨_, -, hr0⟩ := bind_eq_ok hr0; cases Result.ok_injective hr0; cases Result.ok_injective hn
        | true =>
          simp only [↓reduceIte] at hr0 ⊢; cases Result.ok_injective hr0; simp only [bind_ok] at hn ⊢
          exact (Layered.Check.env_get_rows hrows5 n d).mpr ((Layered.Check.env_get_rows p.envRows n d).mp hn)) rfl rfl rfl⟩,
      hc.entry.2⟩
    literals := ⟨fun hpk nm hm' => hspelled nm (hc.literals.cached hpk nm hm'),
      fun root nm hd hl => hspelled nm (hc.literals.memo root nm hd hl)⟩
    stringPackageSafe := ⟨fun hs nm hnm => by
        obtain ⟨text, hn, d, hst, hcell, hsp', hrow, hns, hnp, hdn⟩ := hc.stringPackageSafe.1 hs nm hnm
        exact ⟨text, hn, d, hst, by dsimp only [sOut]; rw [hnames5]; exact hcell,
          by rw [hspell]; exact hsp', (lookupDeclInMap_agree hagEnv5 hn).trans hrow, hns, hnp,
          by unfold DenotesName at hdn ⊢; dsimp only [sOut]; rw [hkeys5]; exact hdn⟩,
      hc.stringPackageSafe.2⟩
    natLitVisible := hc.natLitVisible.of_transport (fun i x hx => by dsimp only [sOut]; rw [hkeys5]; exact hx)
      (fun _ h => h) (fun _ _ _ hc' => hc')
      (fun h d hd => ⟨d, (lookupDeclInMap_agree hagEnv5 h).trans hd⟩)
      (fun h _ _ hv => (HvisEq h).trans hv)
    declsClosed := declsClosed_of_agree hc.declsClosed rfl (lookupDeclInMap_agree hagEnv5) hspelled hps5
    fingerprints := FingerprintsValidFor.mono hc.fingerprints hfpAgree
    constant := ⟨hc.constant.1, by dsimp only [sOut]; rw [he5Eq]; exact hc.constant.2⟩ }

private theorem repMarksM_commit_open_transport
    {s1 : parse.Input} {k1 kFinal : Model.KM} {M : Model.ModuleArg}
    {rows : U32 → Option env.Decl} {ctr artEntryLen : Nat}
    {mOut : Model.Mark} {ms : List Model.Mark}
    {smOut' : SavedMark} {srest' : List SavedMark}
    {rawMod : parse.artifact.Module} {rawArt : parse.artifact.Installed}
    {mArt : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {newArt : Model.Installed}
    {cp : parse.transaction.Checkpoint}
    {e5 : env.Environment} {im im1 im2 : parse.IndexMap}
    {vPub mv : parse.views.ModuleViews}
    {mMod : storage.Map U32 U32}
    {mOrd : storage.Map (alloc.sync.Arc Str) U32}
    {mArt2 : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {om : storage.packed.OwnerMap}
    {mCop : storage.Map U32 (alloc.vec.Vec U32)}
    {mCopOf : storage.Map U32 U32}
    {undo : alloc.vec.Vec Usize}
    (hk1Marks : k1.marks = mOut :: ms)
    (hkFinalDef : kFinal = { k1 with
      marks := ms,
      artifacts := (M.index, artEntryLen, newArt) :: k1.artifacts })
    (hsmOut'Cp : smOut'.cp = cp)
    (hvPubEq : vPub = { s1.views with artifacts := mArt })
    (hmvEq : mv = { vPub with
      modules := mMod, ordinals_by_name := mOrd, owners := om,
      artifacts := mArt2, copies := mCop, copy_of := mCopOf })
    (he5Eq : e5 = { s1.env with
      decls := { s1.env.decls with undo := e5.decls.undo }
      name_map := { s1.env.name_map with undo := e5.name_map.undo }
      name_intern := { s1.env.name_intern with undo := e5.name_intern.undo } })
    (hnames5 : e5.names = s1.env.names)
    (hkeys5 : e5.name_keys = s1.env.name_keys)
    (hjourEnv : EnvJournaled e5 (srest'.reverse.map (·.e0)))
    (him : parse.IndexMap.commit s1.names = .ok im)
    (him1 : parse.IndexMap.commit s1.levels = .ok im1)
    (him2 : parse.IndexMap.commit s1.exprs = .ok im2)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
      s1.views.artifacts rawMod.index (alloc.sync.Arc.new rawArt) = .ok mArt)
    (hmMod : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash vPub.modules = .ok mMod)
    (hmOrd : storage.Map.commit (alloc.sync.Arc.Insts.CoreHashHash alloc.alloc.Global Str.Insts.CoreHashHash)
      (alloc.sync.Arc.Insts.CoreCmpEq alloc.alloc.Global Str.Insts.CoreCmpEq)
      alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash vPub.ordinals_by_name = .ok mOrd)
    (hmArt2 : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash vPub.artifacts = .ok mArt2)
    (hom : storage.packed.OwnerMap.commit vPub.owners = .ok om)
    (hmCop : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash vPub.copies = .ok mCop)
    (hmCopOf : storage.Map.commit U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash vPub.copy_of = .ok mCopOf)
    (hundoNone : cp.parent = none → undo.val = [])
    (hundoSome : cp.parent ≠ none → undo = s1.dependency_undo)
    (hm1 : RepMarksM s1 k1 ⟨rows, smOut' :: srest'⟩ ctr) :
    RepMarksM { s1 with
      env := e5, names := im, levels := im1, exprs := im2, views := mv,
      transaction := cp.parent, dependency_undo := undo, transaction_failed := false }
      kFinal ⟨rows, srest'⟩ ctr := by
  have hArtJourPub : ViewMapJournaled (·.artifacts) vPub (smOut' :: srest') := by
    have hj0 := hm1.artifacts
    obtain ⟨hj', hflat⟩ := Layered.Check.journaled_insert (K := U32)
      (V := alloc.sync.Arc parse.artifact.Installed)
      (H := U32.Insts.CoreHashHash) (E := core.cmp.EqU32)
      (SH := U32.Insts.Leap_kernelStorageStableHash) (C := core.clone.CloneU32)
      (P := PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord)
      Layered.Check.lawfulKey_u32 hj0.1 hins
    rw [hvPubEq]
    exact ⟨hj', fun m hm => hflat.trans (hj0.2 m hm)⟩
  have hpar : cp.parent = srest'.head?.map (·.cp.owner) := by
    have := hm1.parents 0 smOut' rfl
    rw [hsmOut'Cp] at this; rw [this]
    cases srest' <;> rfl
  have hchain := hm1.chain; have hnchain := hm1.nameChain; have hvchain := hm1.viewChain
  simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hchain hnchain hvchain
  have hownJ : ModuleCodec.OwnerJournaled vPub.owners
      (srest'.reverse.map (fun m => ModuleCodec.ownerSnapshot m.inpC.views.owners) ++
        [ModuleCodec.ownerSnapshot smOut'.inpC.views.owners]) := by
    have := hm1.ownerUndo.1
    rw [hvPubEq]
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using this
  obtain ⟨hownJ', -, hownBase⟩ := ModuleCodec.owner_journal_commit hownJ hom
  have hownNil : srest' = [] → om.undo = none := by
    intro hnil
    obtain ⟨_, _, _, closed⟩ := Layered.Session.owner_commit_frame hom
    rcases closed with ⟨_, hnone⟩ | ⟨newMarks, hne, hvEq, hsome⟩
    · exact hnone
    · unfold ModuleCodec.OwnerJournaled at hownJ'
      rw [hnil, hsome] at hownJ'
      simp only [List.reverse_nil, List.map_nil, List.forall₂_nil_right_iff] at hownJ'
      exact absurd (hvEq.symm.trans hownJ'.2) hne
  have hmodelOut : RepMarksModelM kFinal ⟨rows, srest'⟩ := by
    have h0 := hm1.model
    have hlen : srest'.length = ms.length := by
      have := h0.lenEq; rw [hk1Marks] at this; exact Nat.succ.inj this
    have hkFinalEnt : kFinal.entries = k1.entries := by rw [hkFinalDef]
    have hkFinalToK : kFinal.toK.entries = k1.toK.entries := by
      unfold Model.KM.toK; rw [hkFinalEnt]
    refine {
      lenEq := by rw [hkFinalDef]; exact hlen
      markBounds := fun mk hmk => by
        rw [hkFinalDef] at hmk
        rw [hkFinalEnt]; exact h0.markBounds mk (by rw [hk1Marks]; exact List.mem_cons_of_mem _ hmk)
      markDesc := by
        have := h0.markDesc; rw [hk1Marks, List.map_cons, List.pairwise_cons] at this
        rw [hkFinalDef]; exact this.2
      markArtBounds := fun mk hmk => by
        rw [hkFinalDef] at hmk ⊢
        have hle := h0.markArtBounds mk (by rw [hk1Marks]; exact List.mem_cons_of_mem _ hmk)
        exact Nat.le_succ_of_le hle
      markArtDesc := by
        have := h0.markArtDesc; rw [hk1Marks, List.map_cons, List.pairwise_cons] at this
        rw [hkFinalDef]; exact this.2
      markIdentity := fun i hi => by
        have hi' : i + 1 < (smOut' :: srest').length := Nat.succ_lt_succ hi
        have hmi := h0.markIdentity (i + 1) hi'
        have hgGet : (smOut' :: srest')[i + 1]'hi' = srest'[i]'hi := rfl
        have hkGet : k1.marks[i + 1]'(h0.lenEq ▸ hi') = ms[i]'(hlen ▸ hi) := by simp [hk1Marks]
        have hkm : kFinal.marks = ms := by rw [hkFinalDef]
        rw [← hkFinalToK] at hmi
        simpa only [hgGet, hkGet, hkm] using hmi
      markChecked := fun i hi => by
        have hi' : i + 1 < (smOut' :: srest').length := Nat.succ_lt_succ hi
        have hmc := h0.markChecked (i + 1) hi'
        have hkGet : k1.marks[i + 1]'(h0.lenEq ▸ hi') = ms[i]'(hlen ▸ hi) := by simp [hk1Marks]
        have hkm : kFinal.marks = ms := by rw [hkFinalDef]
        rw [← hkFinalEnt] at hmc
        simpa only [hkGet, hkm] using hmc }
  exact {
    mark := fun i m' hi => by
      have h0 := hm1.mark (i + 1) m' hi
      rw [show (smOut' :: srest').length - 1 - (i + 1) = srest'.length - 1 - i by
        simp only [List.length_cons]; omega] at h0
      exact h0
    readers := ⟨indexIdle_commit hm1.readers.1 him, indexIdle_commit hm1.readers.2.1 him1, indexIdle_commit hm1.readers.2.2 him2⟩
    transaction := hpar
    parents := fun i m' hi => hm1.parents (i + 1) m' hi
    owners := ⟨(List.nodup_cons.mp hm1.owners.1).2, fun m' hm' => hm1.owners.2 m' (List.mem_cons_of_mem _ hm')⟩
    journaled := hjourEnv
    modules := viewMapJournaled_commit (v := vPub) (by rw [hvPubEq]; exact hm1.modules) (by dsimp only; rw [hmvEq]; exact hmMod)
    ordinals := viewMapJournaled_commit (v := vPub) (by rw [hvPubEq]; exact hm1.ordinals) (by dsimp only; rw [hmvEq]; exact hmOrd)
    artifacts := viewMapJournaled_commit (v := vPub) hArtJourPub (by dsimp only; rw [hmvEq]; exact hmArt2)
    copies := viewMapJournaled_commit (v := vPub) (by rw [hvPubEq]; exact hm1.copies) (by dsimp only; rw [hmvEq]; exact hmCop)
    copyOf := viewMapJournaled_commit (v := vPub) (by rw [hvPubEq]; exact hm1.copyOf) (by dsimp only; rw [hmvEq]; exact hmCopOf)
    ownerUndo := by
      dsimp only; rw [hmvEq]; dsimp only
      exact ⟨hownJ', fun m' hm' => by
        have h2 := hm1.ownerUndo.2.1 m' (List.mem_cons_of_mem _ hm')
        rw [hvPubEq] at hownBase
        exact hownBase.trans h2, hownNil⟩
    repeatedWF := by dsimp only; rw [hmvEq, hvPubEq]; exact hm1.repeatedWF
    parentsIdentitiesWF := by dsimp only; rw [hmvEq, hvPubEq]; exact hm1.parentsIdentitiesWF
    viewChain := pairwise_drop_mid hvchain fun a ha => by
      dsimp only; rw [hmvEq, hvPubEq]
      exact ⟨ha.lengths, ha.closures, ha.names, ha.parents, ha.identities, ha.repeated, ha.blocks, ha.active⟩
    chain := pairwise_drop_mid hchain (fun _ h => h)
    nameChain := pairwise_drop_mid hnchain (fun a ha =>
      ⟨by change arenaVals a.names <+: arenaVals e5.names; rw [hnames5]; exact ha.1,
       by change arenaVals a.name_keys <+: arenaVals e5.name_keys; rw [hkeys5]; exact ha.2⟩)
    depUndo := fun m' hm' => by
      have hne : cp.parent ≠ none := by rw [hpar]; cases srest' with | nil => cases hm' | cons _ _ => simp
      have huEq := hundoSome hne
      have hbase := hm1.depUndo m' (List.mem_cons_of_mem _ hm')
      unfold DepUndoAt at hbase ⊢; dsimp only; rw [huEq]; exact hbase
    outermost := fun hnil => by dsimp only at hnil; exact hundoNone (by rw [hpar, hnil]; rfl)
    depUndoDesc := (List.pairwise_cons.mp hm1.depUndoDesc).2
    outermostUndo := fun m' hlast => by
      dsimp only at hlast
      cases hs : srest' with
      | nil => rw [hs] at hlast; cases hlast
      | cons a t =>
        rw [hs] at hlast
        exact hm1.outermostUndo m' (by rw [hs, List.getLast?_cons_cons]; exact hlast)
    constant := fun m' hm' => hm1.constant m' (List.mem_cons_of_mem _ hm')
    natives := fun m' hm' => by dsimp only; rw [hmvEq, hvPubEq]; exact hm1.natives m' (List.mem_cons_of_mem _ hm')
    savedBaseLen := fun m' hm' => hm1.savedBaseLen m' (List.mem_cons_of_mem _ hm')
    savedPackedHints := fun m' hm' => hm1.savedPackedHints m' (List.mem_cons_of_mem _ hm')
    savedBaseImage := fun m' hm' img hi => by
      have h0 := hm1.savedBaseImage m' (List.mem_cons_of_mem _ hm') img hi
      unfold SingleBaseImage at h0 ⊢; dsimp only; rw [he5Eq]; exact h0
    model := hmodelOut
    markViews := fun i m' mk' hm' hmk' => by
      rw [hkFinalDef] at hmk'
      obtain ⟨hiso, hrv⟩ := hm1.markViews (i + 1) m' mk' hm' (by rw [hk1Marks]; exact hmk')
      have hleArt : mk'.artLen ≤ k1.artifacts.length :=
        hm1.model.markArtBounds mk' (by rw [hk1Marks]; exact List.mem_cons_of_mem _ (List.mem_of_getElem? hmk'))
      have hfilt : kFinal.artifactsAt mk'.artLen = k1.artifactsAt mk'.artLen := by
        rw [hkFinalDef]
        exact Model.KM.artifactsAt_cons_of_le hleArt
      have hentEq : kFinal.entries.take mk'.len = k1.entries.take mk'.len := by rw [hkFinalDef]
      have hkmEq : ({ kFinal with
          entries := kFinal.entries.take mk'.len
          artifacts := kFinal.artifactsAt mk'.artLen
          view := mk'.view, masked := mk'.masked } : Model.KM) =
        ({ k1 with
          entries := k1.entries.take mk'.len
          artifacts := k1.artifactsAt mk'.artLen
          view := mk'.view, masked := mk'.masked, marks := kFinal.marks, failed := kFinal.failed } : Model.KM) := by
        rw [hentEq, hfilt, hkFinalDef]
      exact ⟨hiso, hkmEq ▸ repViews_same_marks_failed hrv⟩
    rootView := fun i m' mk' hm' hmk' hv => by
      rw [hkFinalDef] at hmk'
      exact hm1.rootView (i + 1) m' mk' hm' (by rw [hk1Marks]; exact hmk') hv }

private theorem commit_outer_publication_peel
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {sPub sFinal : parse.Input} {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (htxPub : sPub.transaction = some cp.owner)
    (hcurPub : sPub.views.current = none)
    (hnotFail : sPub.transaction_failed = false)
    (hjobsEmpty : sPub.jobs.val = [])
    (hclique : sPub.clique = none)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint sPub cp)
      used rest (r, sFinal)) :
    ∃ (e5 : env.Environment) (im im1 im2 : parse.IndexMap)
      (mv : parse.views.ModuleViews) (undo : alloc.vec.Vec Usize),
      r = .Ok () ∧
      env.Environment.commit_transaction sPub.env = .ok e5 ∧
      parse.IndexMap.commit sPub.names = .ok im ∧
      parse.IndexMap.commit sPub.levels = .ok im1 ∧
      parse.IndexMap.commit sPub.exprs = .ok im2 ∧
      parse.views.ModuleViews.commit sPub.views cp.views = .ok mv ∧
      sFinal = { sPub with
        env := e5, names := im, levels := im1, exprs := im2, views := finishViewCommit mv cp.parent,
        transaction := cp.parent, dependency_undo := undo, transaction_failed := false } ∧
      (cp.parent = none → undo.val = []) ∧
      (cp.parent ≠ none → undo = sPub.dependency_undo) := by
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at hrun
  obtain ⟨⟨r1, sMid⟩, u1, u2, rfl, hcpRun, hrun⟩ := BodyRun.bind hrun
  obtain ⟨rs1, hq1, _⟩ := SimpleReplies.split hq
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at hcpRun
  obtain ⟨rOwn, hOwn, hcpRun⟩ := BodyRun.lift_bind hcpRun
  have hrOwnOk : rOwn = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at hOwn
    change (do
      let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 sPub.transaction (some cp.owner)
      if b = true then «ok» (core.result.Result.Ok ()) else _) = «ok» rOwn at hOwn
    rw [htxPub] at hOwn
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, liftFun2, decide_true, bind_ok, ↓reduceIte] at hOwn
    exact (Result.ok_injective hOwn).symm
  subst hrOwnOk
  obtain ⟨closes, hcl, hcpRun⟩ := BodyRun.lift_bind hcpRun
  obtain ⟨⟨_, _⟩, vis, hcpRun⟩ := BodyRun.lift_bind hcpRun
  cases commitVisibility vis
  have hclosesFalse : closes = false := by
    cases hmc : cp.views.current with
    | some _ =>
      simp only [hmc, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hcl
      exact (Result.ok_injective hcl).symm
    | none =>
      simp only [hmc, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
        parse.views.Input.in_module, hcurPub, core.option.Option.is_some, Option.isSome_none] at hcl
      exact (Result.ok_injective hcl).symm
  subst hclosesFalse
  simp only [Bool.false_eq_true, ↓reduceDIte] at hcpRun
  obtain ⟨sel, hsel, hcpRun⟩ := BodyRun.lift_bind hcpRun
  have hselOk : sel = .inl () := (Result.ok_injective hsel).symm
  subst hselOk
  dsimp only at hcpRun
  obtain ⟨⟨rFl, sFl⟩, uFl, uRest, rfl, hflRun, hcpRun2⟩ := BodyRun.bind hcpRun
  obtain ⟨rsFl, _, hqRest⟩ := SimpleReplies.split hq1
  obtain ⟨rfl, hsFlEq⟩ := flush_when_empty_twin hnotFail hjobsEmpty hclique hflRun
  subst sFl
  obtain ⟨s2, hs2, hcpRun3⟩ := BodyRun.lift_bind hcpRun2
  have hs2Eq : s2 = sPub := (Result.ok_injective hs2).symm
  subst s2
  obtain ⟨e5, uCt, uTail, rfl, hctRun, hcpRun4⟩ := BodyRun.bind hcpRun3
  obtain ⟨im, him, hcpRun5⟩ := BodyRun.lift_bind hcpRun4
  obtain ⟨im1, him1, hcpRun6⟩ := BodyRun.lift_bind hcpRun5
  obtain ⟨im2, him2, hcpRun7⟩ := BodyRun.lift_bind hcpRun6
  obtain ⟨mv, hmv, hcpRun8⟩ := BodyRun.lift_bind hcpRun7
  obtain ⟨s3, hs3, hcpRun9⟩ := BodyRun.lift_bind hcpRun8
  have hs3Eq : s3 = { sPub with env := e5, names := im, levels := im1, exprs := im2, views := mv } :=
    (Result.ok_injective hs3).symm
  subst s3
  obtain ⟨hcpFin, -⟩ := BodyRun.lift hcpRun9
  have hundoSpec : ∃ undo : alloc.vec.Vec Usize,
      r1 = .Ok () ∧
      sMid = { sPub with
        env := e5, names := im, levels := im1, exprs := im2, views := finishViewCommit mv cp.parent,
        transaction := cp.parent, dependency_undo := undo, transaction_failed := false } ∧
      (cp.parent = none → undo.val = []) ∧
      (cp.parent ≠ none → undo = sPub.dependency_undo) := by
    cases hpar : cp.parent with
    | none =>
      simp only [hpar, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hcpFin
      obtain ⟨v0, hv0, hcpFin⟩ := bind_eq_ok hcpFin
      simp only [parse.views.ModuleViews.clear_unexposed_undo, alloc.vec.Vec.clear, bind_ok] at hcpFin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcpFin)
      refine ⟨v0, rfl, rfl, fun _ => ?_, fun h => absurd rfl h⟩
      unfold alloc.vec.Vec.clear at hv0
      cases Result.ok_injective hv0; rfl
    | some p =>
      simp only [hpar, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hcpFin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcpFin)
      exact ⟨sPub.dependency_undo, rfl, rfl, (fun h => by cases h), (fun _ => rfl)⟩
  obtain ⟨undo, rfl, hsMidEq, hundoNone, hundoSome⟩ := hundoSpec
  obtain ⟨hOuterFin, -⟩ := BodyRun.lift hrun
  obtain ⟨rfl, hsFinalEq⟩ := Prod.mk.inj (Result.ok_injective hOuterFin)
  have hlegalRest := SimpleReplies.allLegal hqRest
  have hqCt : AllReplies (LegalReply pureSessionProgram.closures o) uCt :=
    fun x hx => hlegalRest x (List.mem_append_left _ hx)
  have hctSrc : env.Environment.commit_transaction sPub.env = .ok e5 :=
    commit_transaction_twin_src_local hqCt (BodyRun.truncate hctRun)
  exact ⟨e5, im, im1, im2, mv, undo, rfl, hctSrc, him, him1, him2, hmv,
    hsFinalEq.symm.trans hsMidEq, hundoNone, hundoSome⟩

/-- Outer publication checkpoint commit for both non-root writers and root/non-root importers:
inserts the installed artifact at `artEntryLen` and commits `mcp.publication`, rebuilding full
`RepM` on `kFinal` from `RepMPrePublish`, `InnerCommitPostExtra`, `Model.ArtifactsClosed`,
all-checked entries, fixed-support exclusion, and the root routing clauses. -/
theorem commit_outer_publication_sim
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s1 sFinal : parse.Input} {k1 kFinal : Model.KM} {M : Model.ModuleArg}
    {g1 : RepGhost} {ctr artEntryLen : Nat}
    {mOut : Model.Mark} {ms : List Model.Mark}
    {smOut : SavedMark} {srest : List SavedMark}
    {rawMod : parse.artifact.Module} {rawArt : parse.artifact.Installed}
    {mArt : storage.Map U32 (alloc.sync.Arc parse.artifact.Installed)}
    {newArt : Model.Installed}
    {cp : parse.transaction.Checkpoint}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep1 : RepMPrePublish s1 k1 M g1 ctr)
    (hextra : InnerCommitPostExtra s s1 k1 g1)
    (hArtClosed : Model.ArtifactsClosed k1.artifacts)
    (hAllChecked : ∀ e ∈ k1.entries, e.checked = true)
    (hmodIdx : UInt32.ofNat rawMod.index.val = M.index)
    (hk1Marks : k1.marks = mOut :: ms)
    (hk1Mask : k1.masked = [])
    (hg1Marks : g1.marks = (smOut :: srest).map EnterViewProof.clearMarkDeps)
    (hcpEq : smOut.cp = cp)
    (hkFinalDef : kFinal = { k1 with
      marks := ms,
      artifacts := (M.index, artEntryLen, newArt) :: k1.artifacts })
    (hnewArtName : newArt.name = M.name)
    (hnewArtDir : newArt.direct = M.imports.map Prod.fst)
    (hins : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
      s1.views.artifacts rawMod.index (alloc.sync.Arc.new rawArt) = .ok mArt)
    (hmatch : InstalledArtifactMatches s1 rawArt newArt)
    (hnoCopyM : ∀ e ∈ k1.entries, e.owner = some M.index →
      ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name)
    (hNoFixedCopy : ∀ disp actual nm,
      lookupModU32 s1.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName s1 disp nm → nm ∈ fixedSupportNames → False)
    (hRootTether : s1.root = true → ∀ fam eqName,
      (∃ r ∈ Model.logical k1.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam eqName) →
      k1.ownerOf fam = none →
      ∃ disp key dEq, DenotesName s1 disp `Eq ∧ DenotesName s1 key eqName ∧
        parse.views.Input.visible_constant s1 disp = .ok key ∧
        g1.rows key = some dEq ∧ NotAxiomOrDefinition dEq.kind ∧ dEq.kind ≠ .Opaque ∧
        s1.views.visible key = .ok true ∧
        (key ≠ disp → lookupModU32 s1.views.copy_of key = .ok (some disp)))
    (hRootEqCand : s1.root = true → ∀ disp key,
      DenotesName s1 disp `Eq →
      (g1.rows key).isSome →
      (key = disp ∨ lookupModU32 s1.views.copy_of key = .ok (some disp)) →
      (key = disp ∧ ∀ cs, lookupCopiesMap s1.views.copies disp ≠ .ok (some cs)) ∨
        ∃ cs, lookupCopiesMap s1.views.copies disp = .ok (some cs) ∧ key ∈ cs.val)
    (hq : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hrun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
      { s1 with views := { s1.views with artifacts := mArt } } cp) used rest (r, sFinal)) :
    r = .Ok () ∧ ArenasExtend s1 sFinal ∧
      RepM sFinal kFinal ⟨g1.rows, srest.map EnterViewProof.clearMarkDeps⟩ ctr := by
  let sPub : parse.Input := { s1 with views := { s1.views with artifacts := mArt } }
  let smOut' := EnterViewProof.clearMarkDeps smOut
  let srest' := srest.map EnterViewProof.clearMarkDeps
  have hg1M' : g1.marks = smOut' :: srest' := by simpa [smOut', srest'] using hg1Marks
  have hsmOut'Cp : smOut'.cp = cp := by simpa [smOut', EnterViewProof.clearMarkDeps] using hcpEq
  have htxPub : sPub.transaction = some cp.owner := by
    change s1.transaction = some cp.owner
    rw [hrep1.marks.transaction, hg1M']; simp [hsmOut'Cp]
  have hcurPub : sPub.views.current = none := hrep1.views.viewClosed.1
  obtain ⟨e5, im, im1, im2, mv, undo, rfl, hctSrc, him, him1, him2, hmv, hsFinalPub, hundoNone, hundoSome⟩ :=
    commit_outer_publication_peel (sPub := sPub) htxPub hcurPub hrep1.notFailed.1
      hextra.jobsEmpty hrep1.caches.entry.2 hq hrun
  have he5Eq := env_commit_exact hctSrc
  have hjEnv0 : EnvJournaled s1.env (srest'.reverse.map (·.e0) ++ [smOut'.e0]) := by
    have h0 := hrep1.marks.journaled
    rw [hg1M'] at h0
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using h0
  obtain ⟨hjourEnv, hagEnv5, hnames5, hkeys5, hcc5⟩ :=
    env_commit_journaled hjEnv0 hctSrc
  obtain ⟨_, -, hkF5, hrF5, hpsF5, heF5⟩ := env_commit_frame (rows := g1.rows) hctSrc
  have hrows5 : EnvRows e5 g1.rows := hrF5 hrep1.packed.envRows
  have hkeys5OK : NameKeysOK e5 := hkF5 hrep1.packed.keys.keys
  have hps5 : PartialShape e5 := hpsF5 hrep1.partialShape
  have hlive5 : EnvOK s1.t e5 synthetic.Context.LIVE g1.rows := heF5 s1.t synthetic.Context.LIVE hrep1.live
  obtain ⟨mMod, mOrd, mArt2, om, mCop, mCopOf, hmMod, hmOrd, hmArt2, hom, hmCop, hmCopOf, hmvEq⟩ :=
    views_commit_open_fields_local hcurPub hmv
  have huMod := map_commit_undo_local hmMod
  have huOrd := map_commit_undo_local hmOrd
  have huArt2 := map_commit_undo_local hmArt2
  have huCop := map_commit_undo_local hmCop
  have huCopOf := map_commit_undo_local hmCopOf
  obtain ⟨huOm, _⟩ := Layered.Session.owner_commit_frame hom
  have hlookMod : ∀ x, lookupModU32 mv.modules x = lookupModU32 sPub.views.modules x := fun x => by
    unfold lookupModU32; rw [hmvEq]; dsimp only; rw [huMod]; exact map_get_of_undo_eq x
  have hlookOrd : ∀ x, lookupStrU32 mv.ordinals_by_name x = lookupStrU32 sPub.views.ordinals_by_name x := fun x => by
    unfold lookupStrU32; rw [hmvEq]; dsimp only; rw [huOrd]; exact map_get_of_undo_eq x
  have hlookArt : ∀ x, lookupArtifactMap mv.artifacts x = lookupArtifactMap sPub.views.artifacts x := fun x => by
    unfold lookupArtifactMap; rw [hmvEq]; dsimp only; rw [huArt2]; exact map_get_of_undo_eq x
  have hlookCop : ∀ x, lookupCopiesMap mv.copies x = lookupCopiesMap sPub.views.copies x := fun x => by
    unfold lookupCopiesMap; rw [hmvEq]; dsimp only; rw [huCop]; exact map_get_of_undo_eq x
  have hlookCopOf : ∀ x, lookupModU32 mv.copy_of x = lookupModU32 sPub.views.copy_of x := fun x => by
    unfold lookupModU32; rw [hmvEq]; dsimp only; rw [huCopOf]; exact map_get_of_undo_eq x
  have hlenMod : Layered.Session.mapLen mv.modules = Layered.Session.mapLen sPub.views.modules := by
    rw [hmvEq]; dsimp only; rw [huMod]; exact mapLen_of_undo_eq
  have hlenArt : Layered.Session.mapLen mv.artifacts = Layered.Session.mapLen sPub.views.artifacts := by
    rw [hmvEq]; dsimp only; rw [huArt2]; exact mapLen_of_undo_eq
  have hlookOm : ∀ n, storage.packed.OwnerMap.owner mv.owners n = storage.packed.OwnerMap.owner sPub.views.owners n ∧
      storage.packed.OwnerMap.declaration_row mv.owners n = storage.packed.OwnerMap.declaration_row sPub.views.owners n ∧
      mv.owners.lookup_entry n = sPub.views.owners.lookup_entry n := fun n => by
    rw [hmvEq]; dsimp only; rw [huOm]; exact owner_of_undo_eq n
  let sOut : parse.Input := { s1 with
    env := e5, names := im, levels := im1, exprs := im2, views := mv,
    transaction := cp.parent, dependency_undo := undo, transaction_failed := false }
  have hExt1Out : ArenasExtend s1 sOut := (arenasExtend_of_eq (s := s1) (s' := sOut) rfl hnames5 hkeys5).1
  have hExtPubOut : ArenasExtend sPub sOut := (arenasExtend_of_eq (s := sPub) (s' := sOut) rfl hnames5 hkeys5).1
  have hExtOutPub : ArenasExtend sOut sPub := (arenasExtend_of_eq (s := sPub) (s' := sOut) rfl hnames5 hkeys5).2
  -- Build `RepPacked sOut g1.rows`
  have hpackedOut : RepPacked sOut g1.rows :=
    repPacked_commit_open_transport he5Eq hrows5 hkeys5OK hnames5 hkeys5
      (fun n => ⟨(hlookOm n).1, (hlookOm n).2.1⟩) hrep1.packed
  -- Build `RepViews sOut kFinal g1.rows` via `repViews_publish_open` + `repViews_commit_open_transport`
  have hvPub : RepViews sPub kFinal g1.rows :=
    repViews_publish_open hrep1 hextra hArtClosed hmodIdx hk1Mask (by rw [hkFinalDef])
      hnewArtName hnewArtDir hins hmatch hnoCopyM hNoFixedCopy hRootTether hRootEqCand
  have hmvBase : mv.names = sPub.views.names ∧ mv.closures = sPub.views.closures ∧
      mv.parents = sPub.views.parents ∧ mv.identities = sPub.views.identities ∧
      mv.native_modules = sPub.views.native_modules ∧ mv.native_indices = sPub.views.native_indices ∧
      mv.current = sPub.views.current ∧ mv.direct_imports = sPub.views.direct_imports ∧
      mv.installed_blocks = sPub.views.installed_blocks ∧ mv.«local» = sPub.views.«local» ∧
      mv.minted = sPub.views.minted ∧ mv.partial_definitions = sPub.views.partial_definitions := by
    rw [hmvEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hincEq : ∀ o1 o2, parse.views.ModuleViews.includes mv o1 o2 =
      parse.views.ModuleViews.includes sPub.views o1 o2 := fun o1 o2 => by
    unfold parse.views.ModuleViews.includes; rw [hmvBase.2.1]
  have HvisEq : ∀ h, parse.views.ModuleViews.visible mv h =
      parse.views.ModuleViews.visible sPub.views h := fun h => by
    unfold parse.views.ModuleViews.visible; rw [hmvBase.2.2.2.2.2.2.1, (hlookOm h).1]
    simp only [hincEq]
  have hviewsOut : RepViews sOut kFinal g1.rows :=
    repViews_commit_open_transport (sPub := sPub) (sOut := sOut) (e5 := e5)
      (vPub := sPub.views) (mv := mv) (om := om) (mCopOf := mCopOf)
      rfl rfl rfl rfl rfl
      (by rw [he5Eq]; rfl) (by rw [huOm]; rfl) hnames5
      hmvEq (by rw [huCopOf]) (by rw [huOrd]) hExtPubOut hExtOutPub hlookMod hlookOrd hlookArt hlookCop hlookCopOf hlookOm
      hlenArt hlenMod (by rw [hkFinalDef]; exact hrep1.views.viewClosed.2) (by rw [hkFinalDef]; exact hk1Mask)
      hextra.partialEmpty hextra.blocksEmpty
      hrep1.views.mintedEmpty hvPub
  -- Build `RepMarksM sOut kFinal ⟨g1.rows, srest'⟩ ctr`
  have hm1' : RepMarksM s1 k1 ⟨g1.rows, smOut' :: srest'⟩ ctr := by
    cases g1; dsimp only at hg1M'; rw [← hg1M']; exact hrep1.marks
  have hmarksOut : RepMarksM sOut kFinal ⟨g1.rows, srest'⟩ ctr :=
    repMarksM_commit_open_transport hk1Marks hkFinalDef hsmOut'Cp rfl hmvEq he5Eq hnames5 hkeys5
      hjourEnv him him1 him2 hins hmMod hmOrd hmArt2 hom hmCop hmCopOf hundoNone hundoSome hm1'
  -- Build `RepCaches sOut ⟨g1.rows, srest'⟩`
  have hcachesOut : RepCaches sOut ⟨g1.rows, srest'⟩ :=
    repCaches_commit_open_transport he5Eq hagEnv5 hnames5 hkeys5 hcc5 hrows5 heF5 hps5
      him him1 him2 hmvBase.2.2.2.2.2.2.2.2.2.1 hmvBase.2.2.2.2.2.2.1 hmvBase.2.1
      (by rw [hmvEq]) hmvBase.2.2.2.1 (fun n => ⟨(hlookOm n).1, (hlookOm n).2.1⟩)
      (fun h => HvisEq h) hextra.jobsEmpty hrep1.packed hrep1.caches
  -- Build `RepJobs sOut kFinal.toK ⟨g1.rows, srest'⟩` and `DeclIdentityOK`
  have hjobsOut : RepJobs sOut kFinal.toK ⟨g1.rows, srest'⟩ := by
    refine RepJobs.of_empty hextra.jobsEmpty ⟨?_, fun j hj => by
      change j < s1.jobs.val.length at hj; rw [hextra.jobsEmpty] at hj; simp at hj⟩
    have htoK : kFinal.toK.entries = k1.toK.entries := by unfold Model.KM.toK; rw [hkFinalDef]
    change s1.jobs.val.length = (deferredIndices kFinal.toK.entries).length
    rw [htoK]; exact hrep1.jobs.model.lenEq
  have hidOut : DeclIdentityOK sOut kFinal.toK.entries g1.rows := by
    have htoK : kFinal.toK.entries = k1.toK.entries := by unfold Model.KM.toK; rw [hkFinalDef]
    rw [htoK]; exact DeclIdentityOK.of_arenasExtend hExt1Out hrep1.identityOK
  have hprefOut : PrefixSafeRowRefs kFinal.toK.entries :=
    PrefixSafeRowRefs.of_all_checked (fun e he => by
      rw [hkFinalDef] at he
      simp only [Model.KM.toK, List.mem_map] at he
      obtain ⟨me, hme, rfl⟩ := he
      exact hAllChecked me hme)
  have hsFinalOut : sFinal = { sOut with views := finishViewCommit sOut.views cp.parent } := hsFinalPub
  rw [hsFinalOut]
  refine ⟨rfl, hExt1Out, NameNativeModuleProof.finishViewCommit_rep (s := sOut) ?_ cp.parent⟩
  exact ⟨⟨rfl, by rw [hkFinalDef]; exact hrep1.notFailed.2⟩,
      hpackedOut, hps5, hlive5, hviewsOut, hmarksOut, hcachesOut, hjobsOut, hidOut, hprefOut⟩

/-! #### 8C. Target 3 (`commit_encodes`) -/

private theorem rollback_empty_blocks_failed_src
    {o : Option InputId} {used rest : Cursor pureSignature}
    {s s2 : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {rRb : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepMFailed s k g ctr)
    (hkMarks : k.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (hmInView : mIn.view = none) (hsmInCp : smIn.cp = mcp.module)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) (used ++ rest))
    (hrbRun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback
      { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } } mcp.module)
      used rest (rRb, s2)) :
    parse.transaction.Input.rollback s mcp.module = .ok (rRb, s2) := by
  let s0 : parse.Input := { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
  have hp0 : RepPacked s0 g.rows := repPacked_congr_other hrep.packed rfl rfl rfl rfl
  have hm0 : RepMarksM s0 k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by
    have hm' : RepMarksM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; cases hgMarks; exact hrep.marks
    exact { hm' with
      viewChain := by
        have hpw := hm'.viewChain
        rw [List.pairwise_append] at hpw ⊢
        refine ⟨hpw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb; subst hb
        have h0 := hpw.2.2 a ha s.views (by simp)
        have haBlksNil : a.installed_blocks.val = [] := by
          obtain ⟨m0, hm0Rev, rfl⟩ := List.mem_map.mp ha
          have hm0Mem : m0 ∈ smIn :: smOut :: srest := List.mem_reverse.mp hm0Rev
          have hsmInNil : smIn.inpC.views.installed_blocks.val = [] :=
            ((hm'.markViews 0 smIn mIn rfl (by rw [hkMarks]; rfl)).2.viewMatch.2.1 hmInView).2
          rcases List.mem_cons.mp hm0Mem with rfl | htail
          · exact hsmInNil
          · have hpw1 := hpw.1
            simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hpw1
            rw [List.pairwise_append] at hpw1
            have hm0In : m0.inpC.views ∈ srest.reverse.map (·.inpC.views) ++ [smOut.inpC.views] := by
              have h1 : m0.inpC.views ∈ (smOut :: srest).reverse.map (·.inpC.views) :=
                List.mem_map.mpr ⟨m0, List.mem_reverse.mpr htail, rfl⟩
              simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] using h1
            have hpre := (hpw1.2.2 m0.inpC.views hm0In smIn.inpC.views (by simp)).blocks
            rw [hsmInNil] at hpre; simpa using hpre.symm
        exact ⟨h0.lengths, h0.closures, h0.names, h0.parents, h0.identities, h0.repeated,
          by rw [haBlksNil]; simp, h0.active⟩ }
  have hIdleIn : smIn.cp.views.current = none := by
    have hm' : RepMarksM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; cases hgMarks; exact hrep.marks
    have hcur := (hm'.markViews 0 smIn mIn rfl (by rw [hkMarks]; rfl)).2.viewMatch.1.mpr hmInView
    exact (hm'.mark 0 smIn rfl).viewsMark.2.2.2.1.trans hcur
  have hmInBlks0 : mcp.module.views.blocks = 0#usize := by
    have hm' : RepMarksM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; cases hgMarks; exact hrep.marks
    have hblksNil : smIn.inpC.views.installed_blocks.val = [] :=
      ((hm'.markViews 0 smIn mIn rfl (by rw [hkMarks]; rfl)).2.viewMatch.2.1 hmInView).2
    have hvm := (hm'.mark 0 smIn rfl).viewsMark.2.2.2.2.2
    rw [hsmInCp, hblksNil, List.length_nil] at hvm
    exact UScalar.eq_of_val_eq hvm
  have hrb0 : parse.transaction.Input.rollback s0 mcp.module = .ok (rRb, s2) :=
    hsmInCp ▸ rollback_body_packed_src hp0 hm0 hkMarks hq (hsmInCp.symm ▸ hrbRun)
  have htx : s.transaction = some mcp.module.owner := by
    rw [hrep.marks.transaction, hgMarks]; simp [hsmInCp]
  exact (rollback_congr_installed_blocks (blks := alloc.vec.Vec.new _) htx hmInBlks0).trans hrb0

private theorem commit_module_refused_of_rollback_step
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rRb : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k)
    (htx : s.transaction = some mcp.module.owner)
    (hkMarks : k.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (hmInK : mIn.kind = .modInner) (hmOutK : mOut.kind = .modOuter)
    (hsmInCp : smIn.cp = mcp.module) (hsmOutCp : smOut.cp = mcp.publication)
    (hcall : parse.artifact.Input.rollback_module_artifact s mcp = .ok (rRb, s')) :
    ∃ g',
      rRb = .Ok () ∧
      g'.marks = srest ∧
      ArenasExtend smOut.inpC s' ∧ ArenasExtend s' smOut.inpC ∧
      RepM s' { k with
        entries := k.entries.take mOut.len
        marks := ms
        artifacts := k.artifactsAt mOut.artLen
        failed := false
        view := mOut.view
        masked := mOut.masked } g' ctr := by
  unfold parse.artifact.Input.rollback_module_artifact at hcall
  obtain ⟨⟨r1, s1⟩, hrb1, hrb2⟩ := bind_eq_ok hcall
  have hr1 : r1 = .Ok () := rollback_returns_ok_of_tx htx hrb1
  subst hr1
  obtain ⟨hrr, hExtF, hExtB, gf, hgfMarks, hrep'⟩ :=
    rollback_module_artifact_exact (blake3 := MultiProcess.blake3) hrep hinv hkMarks hgMarks hmInK hmOutK
      hsmInCp hsmOutCp hrb1 hrb2
  exact ⟨gf, hrr, hgfMarks, hExtF, hExtB, hrep'⟩

private theorem commit_checkpoint_failed_twin {s0 sMid : parse.Input}
    {cp : parse.transaction.Checkpoint} {u rest : Cursor pureSignature}
    {rCp : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfail : s0.transaction_failed = true) (htx : s0.transaction = some cp.owner)
    (hcpRun : BodyRun (Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint s0 cp) u rest (rCp, sMid)) :
    (∃ e, rCp = .Err e) ∧ sMid = s0 := by
  rw [Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint.eq_body] at hcpRun
  obtain ⟨rOwn', hOwn', hcpRun⟩ := BodyRun.lift_bind hcpRun
  have hrOwn' : rOwn' = .Ok () := by
    unfold parse.transaction.Input.owns_checkpoint at hOwn'
    change (do
      let b ← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU64 s0.transaction (some cp.owner)
      if b = true then «ok» (core.result.Result.Ok ()) else _) = «ok» rOwn' at hOwn'
    rw [htx] at hOwn'
    simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
      core.cmp.impls.PartialEqU64.eq, liftFun2, decide_true, bind_ok, ↓reduceIte] at hOwn'
    exact (Result.ok_injective hOwn').symm
  subst hrOwn'
  obtain ⟨closes, _, hcpRun⟩ := BodyRun.lift_bind hcpRun
  obtain ⟨⟨_, _⟩, vis, hcpRun⟩ := BodyRun.lift_bind hcpRun
  cases commitVisibility vis
  cases closes with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceDIte] at hcpRun
    obtain ⟨sel, hsel, hcpRun⟩ := BodyRun.lift_bind hcpRun
    have hselEq : sel = .inl () := (Result.ok_injective hsel).symm
    subst hselEq
    dsimp only at hcpRun
    obtain ⟨⟨rFl, sFl⟩, _, _, _, hflRun, hcpRun2⟩ := BodyRun.bind hcpRun
    obtain ⟨⟨eFl, rfl⟩, rfl⟩ := flush_when_failed_twin hfail hflRun
    obtain ⟨hfin, -⟩ := BodyRun.lift hcpRun2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
    exact ⟨⟨eFl, rfl⟩, rfl⟩
  | true =>
    simp only [↓reduceDIte] at hcpRun
    obtain ⟨sel, _, _, _, hselRun, hcpRun⟩ := BodyRun.bind hcpRun
    obtain ⟨b1, _, _, _, _, hselTail⟩ := BodyRun.bind hselRun
    obtain ⟨hselOk, -⟩ := BodyRun.lift hselTail
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hselOk
      obtain ⟨eRv, _, hselOk⟩ := bind_eq_ok hselOk
      have hselEq : sel = .inr (.Err eRv, s0) := (Result.ok_injective hselOk).symm
      subst hselEq
      dsimp only at hcpRun
      obtain ⟨hfin, -⟩ := BodyRun.lift hcpRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact ⟨⟨eRv, rfl⟩, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hselOk
      have hselEq : sel = .inl () := (Result.ok_injective hselOk).symm
      subst hselEq
      dsimp only at hcpRun
      obtain ⟨⟨rFl, sFl⟩, _, _, _, hflRun, hcpRun2⟩ := BodyRun.bind hcpRun
      obtain ⟨⟨eFl, rfl⟩, rfl⟩ := flush_when_failed_twin hfail hflRun
      obtain ⟨hfin, -⟩ := BodyRun.lift hcpRun2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact ⟨⟨eFl, rfl⟩, rfl⟩

private theorem no_fixed_copy_at_publication
    {s s1 : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {v : Model.View} {M : Model.ModuleArg} {rows : parse.artifact.arena.Rows}
    (hrep : RepM s k g ctr) (hkv : k.view = some v) (hvMod : v.module = M.index)
    (hExt1 : ArenasExtend s s1) (back : ArenasExtend s1 s)
    (copyOfAgree : ∀ x, lookupModU32 s1.views.copy_of x = lookupModU32 s.views.copy_of x)
    (keys : NameKeysOK s1.env)
    (hdeclsDen : List.Forall₂ (fun h r => DenotesName s1 h r.name) rows.declarations.val
      ((k.flushed.entries.filter (·.owner == some M.index)).flatMap (·.wireRows)))
    (noFixedRelocation : ∀ actual disp nm, actual ∈ rows.declarations.val →
      lookupModU32 s1.views.copy_of actual = .ok (some disp) →
      DenotesName s1 disp nm → nm ∈ fixedSupportNames → actual = disp) :
    ∀ disp actual nm, lookupModU32 s1.views.copy_of actual = .ok (some disp) →
      actual ≠ disp → DenotesName s1 disp nm → nm ∈ fixedSupportNames → False := by
  intro disp actual nm hco distinctive named fixed
  have earlier : lookupModU32 s.views.copy_of actual = .ok (some disp) :=
    copyOfAgree actual ▸ hco
  obtain ⟨ownerView, copiedName, active, copied, owns⟩ :=
    hrep.views.fixedSupportCopyOwner disp actual nm earlier distinctive
      (named.mono back) fixed
  have sameView := Option.some.inj (active.symm.trans hkv)
  have owner : k.flushed.ownerOf copiedName = some M.index := by
    rw [Model.KM.ownerOf_flushed]
    simpa only [sameView, hvMod] using owns
  unfold Model.KM.ownerOf at owner
  obtain ⟨entry, found, owned⟩ := Option.bind_eq_some_iff.mp owner
  have member : entry ∈ k.flushed.entries.filter (·.owner == some M.index) :=
    List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, by simp [owned]⟩
  have hasRow : entry.rows.any (fun row => row.name == copiedName) = true := List.find?_some
    (p := fun (e : Model.MEntry) => e.rows.any (fun row => row.name == copiedName)) found
  obtain ⟨row, inEntry, sameName⟩ := List.any_eq_true.mp hasRow
  have inPayload := List.mem_flatMap.mpr ⟨entry, member, (entry.wireRows_mem_iff row).mpr inEntry⟩
  obtain ⟨key, keyMem, denotes⟩ := List.Forall₂.mem_right hdeclsDen _ inPayload
  have rowName : row.name = copiedName := by simpa using sameName
  have sameKey := DenotesName.inj keys (rowName ▸ denotes) (copied.mono hExt1)
  exact distinctive (noFixedRelocation actual disp nm (sameKey ▸ keyMem) hco named fixed)

private theorem failed_inner_commit
    {o : Option InputId} {used rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s1 : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepMFailed s k g ctr) (htx : s.transaction = some mcp.module.owner)
    (hkMarks : k.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (hmInV : mIn.view = none) (hsmInCp : smIn.cp = mcp.module)
    (hqIn : SimpleReplies pureSessionProgram.closures o rs used rs')
    (hinRun : BodyRun (Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint
      { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
      mcp.module) used rest (r, s1)) :
    ∃ e, r = .Err e ∧ parse.transaction.Input.rollback s mcp.module = .ok (.Ok (), s1) := by
  rw [Twin.Body.Kernel.parse.artifact.Input.commit_artifact_checkpoint.eq_body] at hinRun
  obtain ⟨⟨rCp, sMid⟩, uCp, uRb1, rfl, hcpRun, hinRun⟩ := BodyRun.bind hinRun
  obtain ⟨rsCp, hqCp, hqRb1⟩ := SimpleReplies.split hqIn
  -- Prove `rCp = .Err _` and `sMid = s0` (whether `closes = true` or `closes = false`)
  let s0 : parse.Input := { s with views := { s.views with installed_blocks := alloc.vec.Vec.new _ } }
  obtain ⟨⟨eCp, rfl⟩, rfl⟩ := commit_checkpoint_failed_twin (s0 := s0) hrep.failed.1 htx hcpRun
  obtain ⟨⟨rRb1, sMid1⟩, hrb1Run, hinFin⟩ := BodyRun.bind_lift hinRun
  have hrb1Src : parse.transaction.Input.rollback s mcp.module = .ok (rRb1, sMid1) :=
    rollback_empty_blocks_failed_src hrep hkMarks hgMarks hmInV hsmInCp
      (used := uRb1) (rest := []) (by rw [List.append_nil]; exact SimpleReplies.allLegal hqRb1)
      (by
        change (Twin.Body.Kernel.parse.transaction.Input.rollback s0 mcp.module).eval
          (Twin.Body.Kernel.parse.transaction.Input.rollback s0 mcp.module).entry (uRb1 ++ []) = .ok ((rRb1, sMid1), [])
        rw [List.append_nil]; exact BodyRun.truncate hrb1Run)
  have hrRb1Ok : rRb1 = .Ok () := rollback_returns_ok_of_tx htx hrb1Src
  subst hrRb1Ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hinFin)
  exact ⟨_, rfl, hrb1Src⟩

private theorem failed_outer_rollback
    {o : Option InputId} {uAfterIn rest : Cursor pureSignature} {rs rs' : ReplyState}
    {s s1 sFinal : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {mIn mOut : Model.Mark} {ms : List Model.Mark}
    {smIn smOut : SavedMark} {srest : List SavedMark}
    {rRb2 : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepMFailed s k g ctr)
    (hkMarks : k.marks = mIn :: mOut :: ms) (hgMarks : g.marks = smIn :: smOut :: srest)
    (hmInV : mIn.view = none) (hmOutV : mOut.view = none)
    (hsmInCp : smIn.cp = mcp.module) (hsmOutCp : smOut.cp = mcp.publication)
    (hrb1Src : parse.transaction.Input.rollback s mcp.module = .ok (.Ok (), s1))
    (hqAfterIn : SimpleReplies pureSessionProgram.closures o rs uAfterIn rs')
    (hrb2Run : BodyRun (Twin.Body.Kernel.parse.transaction.Input.rollback s1 mcp.publication)
      uAfterIn rest (rRb2, sFinal)) :
    parse.artifact.Input.rollback_module_artifact s mcp = .ok (rRb2, sFinal) := by
  have hm1 : RepMarksM s k ⟨g.rows, smIn :: smOut :: srest⟩ ctr := by cases g; cases hgMarks; exact hrep.marks
  have hIdleIn : smIn.cp.views.current = none := by
    have hcur := (hm1.markViews 0 smIn mIn rfl (by rw [hkMarks]; rfl)).2.viewMatch.1.mpr hmInV
    exact (hm1.mark 0 smIn rfl).viewsMark.2.2.2.1.trans hcur
  have hIdleOut : smOut.cp.views.current = none := by
    have hcur := (hm1.markViews 1 smOut mOut rfl (by rw [hkMarks]; rfl)).2.viewMatch.1.mpr hmOutV
    exact (hm1.mark 1 smOut rfl).viewsMark.2.2.2.1.trans hcur
  have hrb2Src : parse.transaction.Input.rollback s1 mcp.publication = .ok (rRb2, sFinal) :=
    hsmOutCp ▸ rollback_body_packed_src_after_one hrep.packed hm1 hkMarks hIdleIn hIdleOut
      (hsmInCp.symm ▸ hrb1Src) (used := uAfterIn) (rest := [])
      (by rw [List.append_nil]; exact SimpleReplies.allLegal hqAfterIn)
      (by
        rw [hsmOutCp]
        change (Twin.Body.Kernel.parse.transaction.Input.rollback s1 mcp.publication).eval
          (Twin.Body.Kernel.parse.transaction.Input.rollback s1 mcp.publication).entry (uAfterIn ++ []) = .ok ((rRb2, sFinal), [])
        rw [List.append_nil]; exact BodyRun.truncate hrb2Run)
  unfold parse.artifact.Input.rollback_module_artifact
  rw [hrb1Src, bind_ok]; exact hrb2Src

private theorem encode_of_prepublish
    {o : Option Leap.Statement.InputId}
    {s : parse.Input} {k : Model.KM} {M : Model.ModuleArg} {g : RepGhost} {ctr : Nat}
    {rawMod : parse.artifact.Module} {rawProv : parse.artifact.manifest.Provenance}
    {imports : parse.artifact.ResolvedImports}
    {blocks : Slice (alloc.vec.Vec U32)}
    {q : Leap.Host.Cursor Leap.Statement.pureSignature}
    {rEnc : core.result.Result
      (parse.artifact.Section × parse.artifact.arena.Rows ×
        alloc.vec.Vec (Array Std.U8 32#usize × U32))
      (error_ast.Error error.Diagnostic)}
    (hrep : RepMPrePublish s k M g ctr)
    (hq : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (hrun :
      (Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0
        s rawMod rawProv imports blocks ()).eval
      (Twin.Body.Kernel.parse.artifact.encode.i3339980759.LeapRefinement.Host.Twin.Bodies.L047_0
        s rawMod rawProv imports blocks ()).entry q = .ok (rEnc, [])) :
    parse.artifact.encode
      parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
      s rawMod rawProv imports blocks () = .ok rEnc :=
  let terms := hrep.packed.terms.phys.store.terms.store
  Leap.Host.Transfer.parse.artifact.encode_src
    terms.packed.base terms.extra.base terms.level_args.base
    terms.wide_masks.base terms.nats.base terms.strs.base
    hrep.packed.terms.phys.levels.mem.base
    (fun fm found => (hrep.packed.declsFlat.flatOK fm found).1)
    hrep.packed.keys.keys.tables.1.base
    (fun fm found => (hrep.packed.nameMapFlat.flatOK fm found).1)
    hrep.packed.keys.keys.tables.2.1.base
    (fun _ found => by rw [hrep.views.nativeIndicesFlatNone] at found; cases found)
    hq hrun

/-- Writer lemma W (`commit_encodes`): simulates the generated
`commit_module_artifact` body over `BodyRun` and `SimpleReplies` (`ensure_publishes`, owns-check,
inner `commit_artifact_checkpoint`, `artifact_commit_imports`, `artifact_encode_sim`, and outer
`publication` commit/rollback with BLAKE3 `blake3M6`). -/
theorem commit_encodes
    {o : Option Leap.Statement.InputId}
    {used rest : Leap.Host.Cursor Leap.Statement.pureSignature}
    {rs rs' : Leap.Statement.ReplyState}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {mcp : parse.artifact.ModuleCheckpoint}
    {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {rawProv : parse.artifact.manifest.Provenance}
    {r : core.result.Result parse.artifact.Section (error_ast.Error error.Diagnostic)}
    (hrep : if k.failed then RepMFailed s k g ctr else RepM s k g ctr)
    (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hq : Leap.Statement.SimpleReplies Leap.Statement.pureSessionProgram.closures o rs used rs')
    (hmod : k.failed = false → DenotesModuleArg s rawMod M)
    (hkind : s.transaction = some mcp.module.owner →
      ∃ mIn mOut ms smIn smOut srest,
        k.marks = mIn :: mOut :: ms ∧ g.marks = smIn :: smOut :: srest ∧
        mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
        smIn.cp = mcp.module ∧ smOut.cp = mcp.publication)
    (hboot : k.failed = false → rawProv ≠ .StockBootstrap →
      ∀ h ∈ s.views.installed_blocks.val.flatMap (·.val),
        ∀ d, g.rows h = some d → NotBootstrapInductiveDecl d)
    (hrun : BodyRun (Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
      s mcp rawMod rawProv) used rest (r, s')) :
    ∃ k' g',
      (∀ sec, r = .Ok sec →
        let bytes := MultiProcess.bytesOfU8List sec.bytes.val
        let h := MultiProcess.digestOfArray sec.hash
        s.transaction = some mcp.module.owner ∧
        (∃ smIn smOut srest, g.marks = smIn :: smOut :: srest ∧
          g'.marks = srest.map EnterViewProof.clearMarkDeps) ∧
        ∃ σ : Model.ASection,
          Model.SectionOf k.flushed M σ ∧
          Model.Encodes σ bytes ∧
          MultiProcess.blake3 bytes = h ∧
          Model.KM.Step MultiProcess.blake3 k (.commitModule M (MultiProcess.provenanceOfRaw rawProv)) (.section bytes h) k' ∧
          ArenasExtend s s' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        ((s.root = true ∨ s.transaction ≠ some mcp.module.owner) ∧
          k' = k ∧ g' = g ∧ s' = s ∧
          Model.KM.Step MultiProcess.blake3 k (.commitModule M (MultiProcess.provenanceOfRaw rawProv)) .err k' ∧
          (if k'.failed then RepMFailed s' k' g' ctr else RepM s' k' g' ctr)) ∨
        (s.root = false ∧ s.transaction = some mcp.module.owner ∧
          (∃ mIn mOut ms, k.marks = mIn :: mOut :: ms ∧ mIn.kind = .modInner ∧ mOut.kind = .modOuter ∧
            k' = { k with
              entries := k.entries.take mOut.len
              marks := ms
              artifacts := k.artifactsAt mOut.artLen
              failed := false
              view := mOut.view
              masked := mOut.masked }) ∧
          (∃ smIn smOut srest, g.marks = smIn :: smOut :: srest ∧
            (g'.marks = srest ∨ g'.marks = srest.map EnterViewProof.clearMarkDeps) ∧
            ArenasExtend smOut.inpC s' ∧ ArenasExtend s' smOut.inpC) ∧
          Model.KM.Step MultiProcess.blake3 k (.commitModule M (MultiProcess.provenanceOfRaw rawProv)) .err k' ∧
          RepM s' k' g' ctr)) := by
  -- Step 0: Peel `commit_module_artifact.eq_body` (`ensure_publishes`)
  rw [Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact.eq_body] at hrun
  obtain ⟨rPub, hPub, hrun⟩ := BodyRun.lift_bind hrun
  cases rPub with
  | Err errPub =>
    have hsRootTrue : s.root = true := by
      unfold parse.Input.ensure_publishes at hPub
      cases hr : s.root with
      | true => rfl
      | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at hPub; cases Result.ok_injective hPub
    obtain ⟨hfin, -⟩ := BodyRun.lift hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
    exact ⟨k, g, (fun _ h => by cases h),
      (fun _ _ => .inl ⟨.inl hsRootTrue, rfl, rfl, rfl, .commitModuleUnowned, hrep⟩)⟩
  | Ok uPub =>
    cases uPub
    have hsRootFalse : s.root = false := ensure_publishes_root hPub
    -- Step 1: Peel `commit_hashed_artifact.i39615072.L046_0.eq_body`
    rw [Twin.Body.Kernel.parse.artifact.Input.commit_hashed_artifact.i39615072.LeapRefinement.Host.Twin.Bodies.L047_0.eq_body] at hrun
    obtain ⟨rOwn, hOwn, hrun⟩ := BodyRun.lift_bind hrun
    cases rOwn with
    | Err errOwn =>
      have htxNe : s.transaction ≠ some mcp.module.owner :=
        fun htx => by cases (ModuleRollbackProof.ownsCheckpointTransaction hOwn).mpr htx
      obtain ⟨hfin, -⟩ := BodyRun.lift hrun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
      exact ⟨k, g, (fun _ h => by cases h),
        (fun _ _ => .inl ⟨.inr htxNe, rfl, rfl, rfl, .commitModuleUnowned, hrep⟩)⟩
    | Ok uOwn =>
      cases uOwn
      have htx := (ModuleRollbackProof.ownsCheckpointTransaction hOwn).mp rfl
      obtain ⟨mIn, mOut, ms, smIn, smOut, srest, hkMarks, hgMarks, hmInK, hmOutK, hsmInCp, hsmOutCp⟩ :=
        hkind htx
      have hmp := hinv.marksPaired
      rw [hkMarks] at hmp
      have ⟨_, hmInV, hmOutV, hmInMask, hmOutMask⟩ :
          mIn.len = mOut.len ∧ mIn.view = none ∧ mOut.view = none ∧ mIn.masked = [] ∧ mOut.masked = [] := by
        cases hmp with
        | session h => rw [hmInK] at h; cases h
        | modPair _ _ h1 h2 h3 h4 h5 _ _ => exact ⟨h1, h2, h3, h4, h5⟩
      -- Step 2: Toolchain equality check (`PartialEqArray.ne`)
      obtain ⟨bTool, _, hrun⟩ := BodyRun.lift_bind hrun
      cases bTool with
      | true =>
        simp only [↓reduceDIte] at hrun
        obtain ⟨⟨rRb, s1⟩, hrbRun, hfin⟩ := BodyRun.bind_lift hrun
        have hrbSrc := rollback_module_artifact_twin_src hrep hinv hkind
          (used := used) (rest := []) (by rw [List.append_nil]; exact SimpleReplies.allLegal hq)
          (by
            change (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).eval
              (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).entry (used ++ []) = .ok ((rRb, s1), [])
            rw [List.append_nil]; exact BodyRun.truncate hrbRun)
        obtain ⟨g', hrRbOk, hgfMarks, hExtF, hExtB, hrep'⟩ :=
          commit_module_refused_of_rollback_step
            hrep hinv htx hkMarks hgMarks hmInK hmOutK hsmInCp hsmOutCp hrbSrc
        subst hrRbOk
        obtain ⟨e, _, hfin⟩ := bind_eq_ok hfin
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
        exact ⟨_, g', (fun _ h => by cases h), (fun _ _ =>
          .inr ⟨hsRootFalse, htx, ⟨mIn, mOut, ms, hkMarks, hmInK, hmOutK, rfl⟩,
            ⟨smIn, smOut, srest, hgMarks, .inl hgfMarks, hExtF, hExtB⟩,
            Model.KM.Step.commitModuleRefused hkMarks hmInK hmOutK, hrep'⟩)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
        -- Step 3: `artifact_commit_imports`
        obtain ⟨rImp, uImp, uAfterImp, rfl, himpRun, hrun⟩ := BodyRun.bind hrun
        obtain ⟨rsImp, hqImp, hqAfterImp⟩ := SimpleReplies.split hq
        have himpSrc : parse.artifact.Input.artifact_commit_imports s rawMod = .ok rImp :=
          artifact_commit_imports_twin_src (SimpleReplies.allLegal hqImp) (BodyRun.truncate himpRun)
        cases rImp with
        | Err errImp =>
          obtain ⟨⟨rRb, s1⟩, hrbRun, hfin⟩ := BodyRun.bind_lift hrun
          have hrbSrc := rollback_module_artifact_twin_src hrep hinv hkind
            (used := uAfterImp) (rest := []) (by rw [List.append_nil]; exact SimpleReplies.allLegal hqAfterImp)
            (by
              change (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).eval
                (Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact s mcp).entry (uAfterImp ++ []) = .ok ((rRb, s1), [])
              rw [List.append_nil]; exact BodyRun.truncate hrbRun)
          obtain ⟨g', hrRbOk, hgfMarks, hExtF, hExtB, hrep'⟩ :=
            commit_module_refused_of_rollback_step
              hrep hinv htx hkMarks hgMarks hmInK hmOutK hsmInCp hsmOutCp hrbSrc
          subst hrRbOk
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
          exact ⟨_, g', (fun _ h => by cases h), (fun _ _ =>
            .inr ⟨hsRootFalse, htx, ⟨mIn, mOut, ms, hkMarks, hmInK, hmOutK, rfl⟩,
              ⟨smIn, smOut, srest, hgMarks, .inl hgfMarks, hExtF, hExtB⟩,
              Model.KM.Step.commitModuleRefused hkMarks hmInK hmOutK, hrep'⟩)⟩
        | Ok imports =>
          -- Step 4: `mem.take` `installed_blocks`
          obtain ⟨⟨blocks, emptyBlks⟩, htake, hrun⟩ := BodyRun.lift_bind hrun
          have htakeEq : blocks = s.views.installed_blocks ∧ emptyBlks = alloc.vec.Vec.new _ := by
            unfold core.mem.take at htake
            simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at htake
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective htake)
            exact ⟨h1.symm, h2.symm⟩
          obtain ⟨rfl, rfl⟩ := htakeEq
          -- Step 5: Split on `k.failed`!
          cases hfail : k.failed with
          | true =>
            simp only [hfail, ↓reduceIte] at hrep
            -- Inner `commit_artifact_checkpoint` on a failed state ALWAYS fails in `flush` and rolls back `mcp.module`!
            obtain ⟨⟨r2, s1⟩, uIn, uAfterIn, rfl, hinRun, hrun⟩ := BodyRun.bind hrun
            obtain ⟨rsIn, hqIn, hqAfterIn⟩ := SimpleReplies.split hqAfterImp
            obtain ⟨_, rfl, hrb1Src⟩ := failed_inner_commit hrep htx hkMarks hgMarks hmInV hsmInCp hqIn hinRun
            -- Now `commit_hashed_artifact` takes the `.Err` branch and rolls back `mcp.publication`!
            obtain ⟨⟨rRb2, sFinal⟩, hrb2Run, hfin⟩ := BodyRun.bind_lift hrun
            have hrbModSrc := failed_outer_rollback (mcp := mcp) hrep hkMarks hgMarks hmInV hmOutV
              hsmInCp hsmOutCp hrb1Src hqAfterIn hrb2Run
            obtain ⟨g', hrRb2Ok, hgfMarks, hExtF, hExtB, hrep'⟩ :=
              commit_module_refused_of_rollback_step
                (by simp only [hfail, ↓reduceIte]; exact hrep) hinv htx hkMarks hgMarks hmInK hmOutK
                hsmInCp hsmOutCp hrbModSrc
            subst hrRb2Ok
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
            exact ⟨_, g', (fun _ h => by cases h), (fun _ _ =>
              .inr ⟨hsRootFalse, htx, ⟨mIn, mOut, ms, hkMarks, hmInK, hmOutK, rfl⟩,
                ⟨smIn, smOut, srest, hgMarks, .inl hgfMarks, hExtF, hExtB⟩,
                Model.KM.Step.commitModuleRefused hkMarks hmInK hmOutK, hrep'⟩)⟩
          | false =>
            simp only [hfail, Bool.false_eq_true, ↓reduceIte] at hrep
            have hmod := hmod hfail
            have hboot := hboot hfail
            -- `RepM s k g ctr`: use `artifact_commit_imports_sim` + `commit_module_inner_for_encode_sim_strong`!
            obtain ⟨hnative, ⟨v, hkv, hvMod⟩, hdirEq, himpDir, himpForall⟩ :=
              artifact_commit_imports_sim hrep hmod.indexEq hmod.nameEq hmod.toolchainEq hmod.importsEq himpSrc
            have hkRootFalse : k.isRoot = false := by rw [← hrep.views.rootEq, hsRootFalse]
            have hvRootFalse : v.root = false := by
              have hok := hinv.viewOK; rw [hkv] at hok; exact hok.1.trans hkRootFalse
            have hvClo : ∀ o, o ∈ v.closure ↔ o ∈ Model.closureOf k M := by
              have hnatIsSome : (k.nativeNameOf v.module).isSome := by rw [hvMod, hnative]; rfl
              obtain ⟨_, _, _, _, _, _, _, hcloV, _⟩ := hrep.views.viewMatch.2.2.1 v hkv
              intro o
              unfold Model.closureOf
              rw [hcloV hnatIsSome o, hvMod, hdirEq, himpDir]
              simp only [List.mem_cons, Model.closureOf']
            obtain ⟨⟨r2, s1⟩, uIn, uAfterIn, rfl, hinRun, hrun⟩ := BodyRun.bind hrun
            obtain ⟨rsIn, hqIn, hqAfterIn⟩ := SimpleReplies.split hqAfterImp
            obtain ⟨hInOk, hInErr⟩ := commit_module_inner_for_encode_sim_strong hrep hinv hqIn
              hnative ⟨v, hkv, hvMod, hvRootFalse, hvClo⟩
              ⟨hkMarks, hgMarks, hmInK, hmOutK, hmInV, hmInMask, hsmInCp, hsmOutCp⟩
              hinRun
            cases r2 with
            | Err errIn =>
              obtain ⟨_, hrbOutTwin, hrbOut⟩ := hInErr errIn rfl
              obtain ⟨⟨rRb, sFinal⟩, hrbRun, hfin⟩ := BodyRun.bind_lift hrun
              have hrbSrc : parse.transaction.Input.rollback s1 mcp.publication = .ok (rRb, sFinal) :=
                hrbOutTwin o uAfterIn ([] : Cursor pureSignature) sFinal rRb
                  (by rw [List.append_nil]; exact SimpleReplies.allLegal hqAfterIn)
                  (by
                    change (Twin.Body.Kernel.parse.transaction.Input.rollback s1 mcp.publication).eval
                      (Twin.Body.Kernel.parse.transaction.Input.rollback s1 mcp.publication).entry (uAfterIn ++ []) =
                      .ok ((rRb, sFinal), [])
                    rw [List.append_nil]; exact BodyRun.truncate hrbRun)
              obtain ⟨hrRbOk, hExtF, hExtB, gf, hgfMarks, hrepFinal⟩ := hrbOut sFinal rRb hrbSrc
              subst hrRbOk
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
              exact ⟨_, gf, (fun _ h => by cases h), (fun _ _ =>
                .inr ⟨hsRootFalse, htx, ⟨mIn, mOut, ms, hkMarks, hmInK, hmOutK, rfl⟩,
                  ⟨smIn, smOut, srest, hgMarks, .inl hgfMarks, hExtF, hExtB⟩,
                  Model.KM.Step.commitModuleRefused hkMarks hmInK hmOutK, hrepFinal⟩)⟩
            | Ok u2 =>
              cases u2
              obtain ⟨g1, hFlushOK, hExt1, _, _, hblkSameRow, hg1Marks, hlookArt1,
                hpreInv, hrep1, hextra1, hblksForall, hrecSuf, hrbOut1⟩ := hInOk rfl
              let k1 : Model.KM := { k.flushed with view := none, masked := [], marks := mOut :: ms }
              -- The encoder checks relocation after the inner close and before outer publication.
              obtain ⟨rEnc, uEnc, uAfterEnc, rfl, hencRun, hrun⟩ := BodyRun.bind hrun
              obtain ⟨rsEnc, hqEnc, hqAfterEnc⟩ := SimpleReplies.split hqAfterIn
              have hencSrc : parse.artifact.encode
                  parse.artifact.io.Blake3.Insts.Leap_kernelParseArtifactSectionHasher
                  s1 rawMod rawProv imports (alloc.vec.Vec.deref s.views.installed_blocks) () = .ok rEnc :=
                encode_of_prepublish hrep1 (SimpleReplies.allLegal hqEnc) (BodyRun.truncate hencRun)
              cases rEnc with
              | Err errEnc =>
                obtain ⟨⟨rRb, sFinal⟩, hrbRun, hfin⟩ := BodyRun.bind_lift hrun
                have hm1' : RepMarksM s1 k1 ⟨g1.rows, EnterViewProof.clearMarkDeps smOut :: srest.map EnterViewProof.clearMarkDeps⟩ ctr := by
                  cases g1; dsimp only at hg1Marks; rw [← List.map_cons, ← hg1Marks]; exact hrep1.marks
                have hrbSrc : parse.transaction.Input.rollback s1 mcp.publication = .ok (rRb, sFinal) := by
                  have hcpEq : (EnterViewProof.clearMarkDeps smOut).cp = mcp.publication := by
                    simpa [EnterViewProof.clearMarkDeps] using hsmOutCp
                  rw [← hcpEq] at hrbRun ⊢
                  exact rollback_body_packed_src hrep1.packed hm1' rfl
                    (used := uAfterEnc) (rest := []) (by rw [List.append_nil]; exact SimpleReplies.allLegal hqAfterEnc)
                    (by
                      change (Twin.Body.Kernel.parse.transaction.Input.rollback s1 (EnterViewProof.clearMarkDeps smOut).cp).eval
                        (Twin.Body.Kernel.parse.transaction.Input.rollback s1 (EnterViewProof.clearMarkDeps smOut).cp).entry (uAfterEnc ++ []) =
                        .ok ((rRb, sFinal), [])
                      rw [List.append_nil]; exact BodyRun.truncate hrbRun)
                obtain ⟨hrRbOk, hExtF, hExtB, gf, hgfMarks, hrepFinal⟩ := hrbOut1 sFinal rRb hrbSrc
                subst hrRbOk
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
                exact ⟨_, gf, (fun _ h => by cases h), (fun _ _ =>
                  .inr ⟨hsRootFalse, htx, ⟨mIn, mOut, ms, hkMarks, hmInK, hmOutK, rfl⟩,
                    ⟨smIn, smOut, srest, hgMarks, .inr hgfMarks, hExtF, hExtB⟩,
                    Model.KM.Step.commitModuleRefused hkMarks hmInK hmOutK, hrepFinal⟩)⟩
              | Ok encoded =>
                obtain ⟨sec, rows, addrs⟩ := encoded
                have hquot1 : QuotEqNameM6 k1 := by
                  intro e he r0 hr0 qk fam eqN hkind0
                  simp only [k1, Model.KM.flushed, List.mem_map] at he
                  obtain ⟨e0, he0, rfl⟩ := he
                  exact hquot e0 he0 r0 hr0 qk fam eqN hkind0
                have himps1 : imports.direct.val.map (fun x => UInt32.ofNat x.val) = M.imports.map Prod.fst ∧
                    List.Forall₂
                      (fun (art : parse.artifact.Installed) (imp : Model.ModIdx × Model.Digest) =>
                        ∃ (idx32 : U32) (mArt : Model.Installed),
                          UInt32.ofNat idx32.val = imp.1 ∧
                          lookupArtifactMap s1.views.artifacts idx32 = .ok (some art) ∧
                          k1.artifactOf imp.1 = some mArt ∧
                          strToUTF8? art.«name» = some mArt.name ∧
                          MultiProcess.digestOfArray art.hash = mArt.hash ∧ mArt.hash = imp.2 ∧
                          MultiProcess.digestOfArray art.toolchain = mArt.toolchain ∧ mArt.toolchain = M.toolchain)
                      imports.modules.val M.imports :=
                  ⟨himpDir, himpForall.imp fun art imp ⟨idx32, mArt, a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
                    ⟨idx32, mArt, a1, by rw [hlookArt1]; exact a2, a3, a4, a5, a6, a7, a8⟩⟩
                have hboot1 : rawProv ≠ .StockBootstrap →
                    ∀ blk ∈ (alloc.vec.Vec.deref s.views.installed_blocks).val,
                      ∀ h ∈ blk.val, ∀ d, g1.rows h = some d → NotBootstrapInductiveDecl d := by
                  intro hne blk hblk h hh d hd
                  have hblk' : blk ∈ s.views.installed_blocks.val := by
                    simpa only [alloc.vec.Vec.deref, Slice.from_val] using hblk
                  rw [hblkSameRow blk hblk' h hh] at hd
                  exact hboot hne h (List.mem_flatMap.mpr ⟨blk, hblk', hh⟩) d hd
                obtain ⟨σ, hsec1, henc1, hhash1, hnoCopy1, hdeclsDen, haddrsLen,
                    hdeclBnd, hnameBnd, hlvlBnd, hlvlLen, hlvlClosed, noFixedRelocation⟩ :=
                  artifact_encode_sim_strong (blake3 := MultiProcess.blake3) (blocks := alloc.vec.Vec.deref s.views.installed_blocks)
                    hrep1 hpreInv hquot1
                    hmod.indexEq hmod.nameEq
                    ⟨hnative, hrep1.views.pendingUnpublished⟩ rfl
                    himps1 (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hblksForall)
                    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hrecSuf)
                    hboot1 blake3M6_section_hash hencSrc
                -- Step 7: `InstalledRows.from_owned`
                obtain ⟨installedRows, uPack, uAfterPack, rfl, hpackRun, hrun⟩ := BodyRun.bind hrun
                obtain ⟨rsPack, hqPack, hqAfterPack⟩ := SimpleReplies.split hqAfterEnc
                have hpackSrc : parse.artifact.InstalledRows.from_owned s1 rows (alloc.vec.Vec.deref addrs) =
                    .ok installedRows :=
                  Leap.Host.Transfer.parse.artifact.InstalledRows.from_owned_src
                    (SimpleReplies.allLegal hqPack) (BodyRun.truncate hpackRun)
                -- Step 8: Build `parse.artifact.Installed` & `storage.Map.insert` into `s1.views.artifacts`
                obtain ⟨rawName, hrawName, hrun⟩ := BodyRun.lift_bind hrun
                obtain ⟨rawArc, hrawArc, hrun⟩ := BodyRun.lift_bind hrun
                have hrawArcEq : rawArc = alloc.sync.Arc.new
                    ({ «name» := rawName, hash := sec.hash, toolchain := rawMod.toolchain,
                       provenance := rawProv, direct := imports.direct, rows := installedRows } : parse.artifact.Installed) :=
                  (Result.ok_injective hrawArc).symm
                subst hrawArcEq
                obtain ⟨mArt, uIns, uOuter, rfl, hinsRun, hrun⟩ := BodyRun.bind hrun
                obtain ⟨rsIns, hqIns, hqOuter⟩ := SimpleReplies.split hqAfterPack
                have hinsSrc : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
                    PairU32ArcInstalled.Insts.Leap_kernelStoragePageRecord
                    s1.views.artifacts rawMod.index (alloc.sync.Arc.new
                      ({ «name» := rawName, hash := sec.hash, toolchain := rawMod.toolchain,
                         provenance := rawProv, direct := imports.direct, rows := installedRows } : parse.artifact.Installed)) = .ok mArt :=
                  Leap.Host.Accessors.mapInsert_U32_Arc_Installed_EqU32_CloneU32_PairU32ArcInstalled (SimpleReplies.allLegal hqIns) (BodyRun.truncate hinsRun)
                -- Step 9: Outer `commit_artifact_checkpoint` on `mcp.publication`!
                obtain ⟨⟨r4, sFinal⟩, uOut, uTail, rfl, houtRun, hrun⟩ := BodyRun.bind hrun
                obtain ⟨rsOut, hqOut, _⟩ := SimpleReplies.split hqOuter
                let newArt : Model.Installed :=
                  ⟨M.name, MultiProcess.digestOfArray sec.hash, M.toolchain, MultiProcess.provenanceOfRaw rawProv, M.imports.map Prod.fst,
                    Model.rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩
                let kFinal : Model.KM :=
                  { k.flushed with
                    marks := ms
                    view := none
                    masked := []
                    artifacts := (M.index, k.entries.length, newArt) :: k.artifacts }
                have hmatch : InstalledArtifactMatches s1
                    ({ «name» := rawName, hash := sec.hash, toolchain := rawMod.toolchain,
                       provenance := rawProv, direct := imports.direct, rows := installedRows } : parse.artifact.Installed)
                    newArt :=
                  installedRows_from_owned_matches (k := k1) hrep1 hmod.nameEq hmod.toolchainEq hrawName himpDir
                    hpackSrc hdeclsDen hdeclBnd hnameBnd hlvlBnd hlvlClosed
                have hinvFl : Model.KM.Inv k.flushed := Model.KM.inv_flushed hinv hFlushOK
                have hs1RootFalse : s1.root = false := hrep1.views.rootFlag.trans hkRootFalse
                have hNoFixedCopy1 := no_fixed_copy_at_publication (M := M) (rows := rows)
                  hrep hkv hvMod hExt1 hextra1.arenasBack hextra1.copyOfAgree hrep1.packed.keys.keys
                  hdeclsDen noFixedRelocation
                obtain ⟨hr4Ok, hExtOut, hrepFinal⟩ :=
                  commit_outer_publication_sim hrep1 hextra1 hinvFl.artifactsClosed
                    (fun e he => by
                      simp only [Model.KM.flushed, List.mem_map] at he
                      obtain ⟨_, _, rfl⟩ := he; rfl)
                    hmod.indexEq rfl rfl hg1Marks hsmOutCp rfl
                    rfl rfl hinsSrc hmatch hnoCopy1 hNoFixedCopy1
                    (fun hr => absurd (hr.symm.trans hs1RootFalse) (by decide))
                    (fun hr => absurd (hr.symm.trans hs1RootFalse) (by decide))
                    hqOut houtRun
                subst hr4Ok
                obtain ⟨hfin, -⟩ := BodyRun.lift hrun
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
                have hnoCopyK : ∀ e ∈ k.entries, e.owner = some M.index →
                    ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name := by
                  intro e he hown r0 hr0 fn hfn
                  exact hnoCopy1 { e with checked := true }
                    (List.mem_map.mpr ⟨e, he, rfl⟩) hown r0 hr0 fn hfn
                have hsecFl : Model.SectionOf k.flushed M σ := hsec1
                have hStep : Model.KM.Step MultiProcess.blake3 k (.commitModule M (MultiProcess.provenanceOfRaw rawProv))
                    (.section (MultiProcess.bytesOfU8List sec.bytes.val) (MultiProcess.digestOfArray sec.hash)) kFinal := by
                  have hkFinalEq : kFinal =
                      { k.flushed with
                        marks := ms
                        view := mOut.view
                        masked := mOut.masked
                        artifacts := (M.index, k.entries.length,
                          ⟨M.name, MultiProcess.digestOfArray sec.hash, M.toolchain, MultiProcess.provenanceOfRaw rawProv,
                            M.imports.map Prod.fst,
                            Model.rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } := by
                    simp only [kFinal, newArt, hmOutV, hmOutMask]
                  rw [hkFinalEq]
                  exact Model.KM.Step.commitModule hfail hkv hvMod hvClo hFlushOK
                    hkMarks hmInK hmOutK hnoCopyK hsecFl henc1 hhash1
                exact ⟨kFinal, ⟨g1.rows, srest.map EnterViewProof.clearMarkDeps⟩,
                  (fun sec0 hsec0 => by
                    cases core.result.Result.Ok.inj hsec0
                    exact ⟨htx, ⟨smIn, smOut, srest, hgMarks, rfl⟩,
                      σ, hsecFl, henc1, hhash1, hStep, ArenasExtend.trans hExt1 hExtOut, hrepFinal⟩),
                  (fun _ h => by cases h)⟩

end

end Layered.Stateful

module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.NbeStringSchema

/-! Transfers for the `nbe.string_schema` closure rows (the 50 `matches_schema.closure_*` /
`supported.closure*` rows). Most are pure delegations: the twin body is a single application of another
twin, so the proof is the callee's transfer with the premises on the projection the closure is defeq to. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors

namespace Leap.Host.Transfer

/-- Pure delegation: `closure_2.closure.closure'` is defeq to `Syntax` (= `term.Terms`) and its body is
`Syntax.zero`, so this is `Syntax.zero_src` applied to the run. -/
theorem nbe.string_schema.matches_schema.zero_level_src
    {c : nbe.string_schema.matches_schema.closure_2.closure.closure'} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.zero_src hw hq h

/-- `closure_5.closure.closure'`: the captured pair is destructed (after a transparent unfold at `h`) so the
source's pair-`let` sees a constructor; then the normal transfer chain. -/
theorem nbe.string_schema.matches_schema.successor_level_src
    {c : nbe.string_schema.matches_schema.closure_5.closure.closure'} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once at h
  change (do
    let i1 ← lift (UScalar.cast UScalarTy.Usize tupled_args)
    let u ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord c.1.u.levels i1
    match u with
      | level_ast.Univ.Param p => if p = c.2 then Result.ok true else Result.ok false
      | x => Result.ok false) = Result.ok r
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord c.1.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  simp only [hi, hix', bind_ok]
  exact (body_lift_ok h).1


/-- A returning pure run of `Schema::Syntax::succ`, specialised at
`matches_schema::closure_2::closure::closure`, on a cursor of legal replies gives the source equation:
the cast, one `Arena::index` of the level arena, the `Univ` match, and the closure call in the `Succ`
arm. The two `ArenaWF` premises are the receiver's level arena and the captured closure's own. -/
theorem nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure_src
    {self : nbe.string_schema.Syntax} {l : U32}
    {f : nbe.string_schema.matches_schema.closure_2.closure.closure'}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.u.levels) (hf : ArenaWF f.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1878113825.LeapRefinement.Host.Twin.Bodies.L002_2 self l f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1878113825.LeapRefinement.Host.Twin.Bodies.L002_2 self l f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.succ
      nbe.string_schema.matches_schema.closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self l f = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1878113825.LeapRefinement.Host.Twin.Bodies.L002_2.eq_body] at h
  unfold nbe.string_schema.Syntax.succ
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hix
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  rw [hix', bind_ok]
  cases u with
  | Zero => exact (body_lift_ok h).1
  | Param _ => exact (body_lift_ok h).1
  | Succ a =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.matches_schema.closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f a = ok b :=
      nbe.string_schema.matches_schema.zero_level_src hf hq1 hb
    rw [hb', bind_ok]
    exact (body_lift_ok h).1
  | Max _ _ => exact (body_lift_ok h).1
  | IMax _ _ => exact (body_lift_ok h).1


/-- A returning pure run of `Schema::Syntax::succ`, specialised at
`matches_schema::closure_5::closure::closure` (the captured pair `(t, i)`), on a cursor of legal
replies gives the source equation. Same chain as the `closure_2` instance. -/
theorem nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure_src
    {self : nbe.string_schema.Syntax} {l : U32}
    {f : nbe.string_schema.matches_schema.closure_5.closure.closure'}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.u.levels) (hf : ArenaWF f.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1970031614.LeapRefinement.Host.Twin.Bodies.L001_2 self l f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1970031614.LeapRefinement.Host.Twin.Bodies.L001_2 self l f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.succ
      nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self l f = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.succ.i1970031614.LeapRefinement.Host.Twin.Bodies.L001_2.eq_body] at h
  unfold nbe.string_schema.Syntax.succ
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨u, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      level_ast.Univ.Insts.Leap_kernelStoragePageRecord self.u.levels i = ok u :=
    arena_index_transfer .Univ hw.base hq hix
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hix
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  rw [hix', bind_ok]
  cases u with
  | Zero => exact (body_lift_ok h).1
  | Param _ => exact (body_lift_ok h).1
  | Succ a =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f a = ok b :=
      nbe.string_schema.matches_schema.successor_level_src hf hq1 hb
    rw [hb', bind_ok]
    exact (body_lift_ok h).1
  | Max _ _ => exact (body_lift_ok h).1
  | IMax _ _ => exact (body_lift_ok h).1



/-- A returning pure run of `Schema::Syntax::sort`, specialised at `matches_schema::closure_2::closure`,
on a cursor of legal replies gives the source equation: the `Terms` deref (which is `ok self.scope`),
one `Storage::view_node`, then the `NodeView` match. The two `ArenaWF` premises are `view_node`'s, on
the deref'd store's fields. -/
theorem nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure_src
    {self : nbe.string_schema.Syntax} {e : U32}
    {f : nbe.string_schema.matches_schema.closure_2.closure}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hf : ArenaWF f.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure self e f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure self e f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.sort
      nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self e f = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_2_closure at h
  unfold nbe.string_schema.Syntax.sort
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» l =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.Syntax.succ
        nbe.string_schema.matches_schema.closure_2.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        f l f = ok b := by
      rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb
      exact nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure_src hf hf hq1 hb
    unfold nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
    rw [hb', bind_ok]
    exact (body_lift_ok h).1
  | Const _ _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1


/-- A returning pure run of `Schema::Syntax::sort`, specialised at `matches_schema::closure_5::closure`,
on a cursor of legal replies gives the source equation. The captured closure is the triple
`(s, t, i)`, so the `Sort` arm's level closure is the pair `(t, i)`: two `ArenaWF` level-arena premises,
for `s` and for `t`. -/
theorem nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure_src
    {self : nbe.string_schema.Syntax} {e : U32}
    {f : nbe.string_schema.matches_schema.closure_5.closure}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hf1 : ArenaWF f.1.u.levels) (hf2 : ArenaWF f.2.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure self e f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure self e f).entry q = ok (r, rest)) :
    nbe.string_schema.Syntax.sort
      nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self e f = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.sort.matches_schema_closure_5_closure at h
  unfold nbe.string_schema.Syntax.sort
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» l =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb
    have hb' : nbe.string_schema.Syntax.succ
        nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        f.1 l (f.2.1, f.2.2) = ok b :=
      nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure_src hf1 hf2 hq1 hb
    have hcs : nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f l
        = nbe.string_schema.Syntax.succ
            nbe.string_schema.matches_schema.closure_5.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleU32Bool
            f.1 l (f.2.1, f.2.2) := by
      unfold nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once
      obtain ⟨s0, t0, i0⟩ := f
      rfl
    rw [hcs, hb', bind_ok]
    exact (body_lift_ok h).1
  | Const _ _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1


/-- Pure delegation: `closure_2.closure` is defeq to `Syntax` and its body is `Syntax.succ` at the
`closure_2.closure.closure'` instance, so this is that instance's transfer applied to the run. -/
theorem nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_2.closure} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.succ.matches_schema_closure_2_closure_closure_src hw hw hq h

/-- Pure delegation: `closure_5.closure` is defeq to `Syntax × Syntax × U32` and its body is
`Syntax.succ` at the `closure_5.closure.closure'` instance, on the second and third components. -/
theorem nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_5.closure} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.u.levels) (hf : ArenaWF c.2.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_5.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.succ.matches_schema_closure_5_closure_closure_src hw hf hq h

/-- A returning pure run of `matches_schema::closure_3::closure::closure` on a cursor of legal replies
gives the source equation: the slice length test, the element read, the cast, one `Arena::index` of the
level arena, and the `Univ` match. -/
theorem nbe.string_schema.matches_schema.universe_parameter_arg_src
    {c : nbe.string_schema.matches_schema.closure_3.closure.closure'} {tupled_args : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c tupled_args = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once at h
  unfold nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once
  change (if tupled_args.len = 1#usize then
      (do
       let i2 ← tupled_args.index_usize 0#usize
       let i3 ← lift (UScalar.cast UScalarTy.Usize i2)
       let u ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
         level_ast.Univ.Insts.Leap_kernelStoragePageRecord c.1.u.levels i3
       match u with
       | level_ast.Univ.Param p => if p = c.2 then Result.ok true else Result.ok false
       | x => Result.ok false)
    else Result.ok false) = Result.ok r
  by_cases h1 : tupled_args.len = 1#usize
  · replace h := (body_dite_pos h1).symm.trans h
    simp only [h1, ↓reduceIte]
    obtain ⟨i2, hi2, h⟩ := body_bind_lift_ok h
    rw [hi2, bind_ok]
    obtain ⟨i3, hi3, h⟩ := body_bind_lift_ok h
    rw [hi3, bind_ok]
    obtain ⟨u, mid, hidx, h⟩ := body_bind_ok h
    have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        level_ast.Univ.Insts.Leap_kernelStoragePageRecord c.1.u.levels i3 = ok u :=
      arena_index_transfer .Univ hw.base hq hidx
    rw [hidx', bind_ok]
    cases u with
    | Zero => exact (body_lift_ok h).1
    | Param _ => exact (body_lift_ok h).1
    | Succ _ => exact (body_lift_ok h).1
    | Max _ _ => exact (body_lift_ok h).1
    | IMax _ _ => exact (body_lift_ok h).1
  · replace h := (body_dite_neg h1).symm.trans h
    simp only [h1, ↓reduceIte]
    exact (body_lift_ok h).1

/-- A returning pure run of `matches_schema::closure_6::closure::closure` on a cursor of legal replies
gives the source equation: the slice length test, the element read, then `Syntax::zero`. -/
theorem nbe.string_schema.matches_schema.zero_universe_arg_src
    {c : nbe.string_schema.matches_schema.closure_6.closure.closure'} {tupled_args : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once c tupled_args = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once at h
  unfold nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool.call_once
  change (if tupled_args.len = 1#usize then
      (do
       let i2 ← tupled_args.index_usize 0#usize
       nbe.string_schema.Syntax.zero c i2)
    else Result.ok false) = Result.ok r
  by_cases h1 : tupled_args.len = 1#usize
  · replace h := (body_dite_pos h1).symm.trans h
    simp only [h1, ↓reduceIte]
    obtain ⟨a, hi, h⟩ := body_bind_lift_ok h
    rw [hi, bind_ok]
    exact nbe.string_schema.Syntax.zero_src hw hq h
  · replace h := (body_dite_neg h1).symm.trans h
    simp only [h1, ↓reduceIte]
    exact (body_lift_ok h).1

/-- A returning pure run of `Schema::Syntax::constant`, specialised at
`matches_schema::closure_3::closure::closure`, on a cursor of legal replies gives the source equation:
the `Terms` deref, one `Storage::view_node`, and in the `Const` arm the closure call on either the empty
slice or the node's universe arguments. The `ArenaWF` premises are `view_node`'s (packed, extra) and
`const_universe_args`'s (level args). -/
theorem nbe.string_schema.Syntax.constant.matches_schema_closure_3_closure_closure_src
    {self : nbe.string_schema.Syntax} {e n : U32}
    {f : nbe.string_schema.matches_schema.closure_3.closure.closure'}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hwl : ArenaWF self.scope.level_args) (hf : ArenaWF f.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3916464770.LeapRefinement.Host.Twin.Bodies.L005_3 self e n f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3916464770.LeapRefinement.Host.Twin.Bodies.L005_3 self e n f).entry q =
        ok (r, rest)) :
    nbe.string_schema.Syntax.constant
      nbe.string_schema.matches_schema.closure_3.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool
      self e n f = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i3916464770.LeapRefinement.Host.Twin.Bodies.L005_3.eq_body] at h
  unfold nbe.string_schema.Syntax.constant
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | Const m b =>
    dsimp only at h ⊢
    cases b
    · replace h := (body_dite_neg (by simp)).symm.trans h
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
        cases Result.ok_injective hs1
        obtain ⟨sv, mid2, hsv, h⟩ := body_bind_ok h
        have hsv' : scope_backend.Storage.const_universe_args self.scope e = ok sv :=
          Leap.Host.Transfer.scope_backend.Storage.const_universe_args_src hw hwl hq1 hsv
        obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hsv
        have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
        rw [hsv', bind_ok]
        obtain ⟨s2, hs2, h⟩ := body_bind_lift_ok h
        rw [hs2, bind_ok]
        exact nbe.string_schema.matches_schema.universe_parameter_arg_src hf hq2 h
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
    · replace h := (body_dite_pos rfl).symm.trans h
      simp only [↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        rw [hs1, bind_ok]
        exact nbe.string_schema.matches_schema.universe_parameter_arg_src hf hq1 h
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1

/-- Pure delegation: `matches_schema::closure_3::closure` is `(Syntax, (Decl, Syntax × U32))` and its body is
`Syntax::constant` at the `closure_3::closure::closure` instance. -/
theorem nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_3.closure} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.scope.packed) (hwe : ArenaWF c.1.scope.extra)
    (hwl : ArenaWF c.1.scope.level_args) (hf : ArenaWF c.2.2.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.constant.matches_schema_closure_3_closure_closure_src hw hwe hwl hf hq h

/-- Pure delegation: `matches_schema::closure_3::closure_1` is `(Syntax, U32)` and its body is
`Syntax::bound`. -/
theorem nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_3.closure_1} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.scope.packed) (hwe : ArenaWF c.1.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.bound_src hw hwe hq h

/-- A returning pure run of `Schema::Syntax::app`, specialised at the `matches_schema::closure_3` pair, on a
cursor of legal replies gives the source equation: the `Terms` deref, one `view_node`, and in the `App` arm
the head closure on the function and the spine closure on the argument. -/
theorem nbe.string_schema.Syntax.app.matches_schema_closure_3_closure_matches_schema_closure_3_closure_1_src
    {self : nbe.string_schema.Syntax} {e : U32}
    {f : nbe.string_schema.matches_schema.closure_3.closure}
    {g : nbe.string_schema.matches_schema.closure_3.closure_1}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hf : ArenaWF f.1.scope.packed) (hfe : ArenaWF f.1.scope.extra)
    (hfl : ArenaWF f.1.scope.level_args) (hff : ArenaWF f.2.2.1.u.levels)
    (hg : ArenaWF g.1.scope.packed) (hge : ArenaWF g.1.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.matches_schema_closure_3_closure_matches_schema_closure_3_closure_1 self e f g).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.matches_schema_closure_3_closure_matches_schema_closure_3_closure_1 self e f g).entry q =
        ok (r, rest)) :
    nbe.string_schema.Syntax.app
      nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self e f g = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.matches_schema_closure_3_closure_matches_schema_closure_3_closure_1 at h
  unfold nbe.string_schema.Syntax.app
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | App x y =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f x = ok b := by
      rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb
      exact nbe.string_schema.matches_schema.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src hf hfe hfl hff hq1 hb
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hb
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    rw [hb', bind_ok]
    by_cases hb1 : b = true
    · replace h := (body_dite_pos hb1).symm.trans h
      simp only [hb1, ↓reduceIte]
      obtain ⟨b2, mid3, hb2, h⟩ := body_bind_ok h
      have hb2' : nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once g y = ok b2 := by
        rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb2
        exact nbe.string_schema.matches_schema.closure_3.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src hg hge hq2 hb2
      rw [hb2', bind_ok]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb1).symm.trans h
      simp only [hb1]
      exact (body_lift_ok h).1
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» _ => exact (body_lift_ok h).1
  | Const _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1

/-- A returning pure run of `Schema::Syntax::constant`, specialised at
`matches_schema::closure_6::closure::closure`, on a cursor of legal replies gives the source equation:
the `Terms` deref, one `Storage::view_node`, and in the `Const` arm the closure call on either the empty
slice or the node's universe arguments. The `ArenaWF` premises are `view_node`'s (packed, extra) and
`const_universe_args`'s (level args). -/
theorem nbe.string_schema.Syntax.constant.matches_schema_closure_6_closure_closure_src
    {self : nbe.string_schema.Syntax} {e n : U32}
    {f : nbe.string_schema.matches_schema.closure_6.closure.closure'}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hwl : ArenaWF self.scope.level_args) (hf : ArenaWF f.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i832608173.LeapRefinement.Host.Twin.Bodies.L005_4 self e n f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i832608173.LeapRefinement.Host.Twin.Bodies.L005_4 self e n f).entry q =
        ok (r, rest)) :
    nbe.string_schema.Syntax.constant
      nbe.string_schema.matches_schema.closure_6.closure.closure'.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU32Bool
      self e n f = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.i832608173.LeapRefinement.Host.Twin.Bodies.L005_4.eq_body] at h
  unfold nbe.string_schema.Syntax.constant
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | Const m b =>
    dsimp only at h ⊢
    cases b
    · replace h := (body_dite_neg (by simp)).symm.trans h
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
        cases Result.ok_injective hs1
        obtain ⟨sv, mid2, hsv, h⟩ := body_bind_ok h
        have hsv' : scope_backend.Storage.const_universe_args self.scope e = ok sv :=
          Leap.Host.Transfer.scope_backend.Storage.const_universe_args_src hw hwl hq1 hsv
        obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hsv
        have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
        rw [hsv', bind_ok]
        obtain ⟨s2, hs2, h⟩ := body_bind_lift_ok h
        rw [hs2, bind_ok]
        exact nbe.string_schema.matches_schema.zero_universe_arg_src hf hq2 h
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
    · replace h := (body_dite_pos rfl).symm.trans h
      simp only [↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        rw [hs1, bind_ok]
        exact nbe.string_schema.matches_schema.zero_universe_arg_src hf hq1 h
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1

/-- A returning pure run of `Schema::Syntax::constant`, specialised at
`matches_schema::closure_6::closure_1::closure`, on a cursor of legal replies gives the source equation.
This instantiation's closure is site-free, so both of its calls are inside the twin's lifts. -/
theorem nbe.string_schema.Syntax.constant.matches_schema_closure_6_closure_1_closure_src
    {self : nbe.string_schema.Syntax} {e n : U32}
    {f : nbe.string_schema.matches_schema.closure_6.closure_1.closure}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hwl : ArenaWF self.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.matches_schema_closure_6_closure_1_closure self e n f).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.matches_schema_closure_6_closure_1_closure self e n f).entry q =
        ok (r, rest)) :
    nbe.string_schema.Syntax.constant
      nbe.string_schema.matches_schema.closure_6.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU32Bool
      self e n f = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.constant.matches_schema_closure_6_closure_1_closure at h
  unfold nbe.string_schema.Syntax.constant
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | Const m b =>
    dsimp only at h ⊢
    cases b
    · replace h := (body_dite_neg (by simp)).symm.trans h
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hmn : m = n
      · replace h := (body_dite_pos hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        obtain ⟨s1, hs1, h⟩ := body_bind_lift_ok h
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
        cases Result.ok_injective hs1
        obtain ⟨sv, mid2, hsv, h⟩ := body_bind_ok h
        have hsv' : scope_backend.Storage.const_universe_args self.scope e = ok sv :=
          Leap.Host.Transfer.scope_backend.Storage.const_universe_args_src hw hwl hq1 hsv
        obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hsv
        have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
        rw [hsv', bind_ok]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg hmn).symm.trans h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
    · replace h := (body_dite_pos rfl).symm.trans h
      simp only [↓reduceIte]
      by_cases hmn : m = n
      · rw [ite_eq_left hmn] at h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
      · rw [ite_eq_right hmn] at h
        simp only [hmn, ↓reduceIte]
        exact (body_lift_ok h).1
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» _ => exact (body_lift_ok h).1
  | App _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1

theorem nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_6.closure} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.scope.packed) (hwe : ArenaWF c.1.scope.extra)
    (hwl : ArenaWF c.1.scope.level_args) (hf : ArenaWF c.1.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.constant.matches_schema_closure_6_closure_closure_src hw hwe hwl hf hq h

/-- Pure delegation: `matches_schema::closure_6::closure_1` captures one `Syntax` and its body is
`Syntax::constant` at `closure_6::closure_1::closure` on the unit closure. -/
theorem nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
    {c : nbe.string_schema.matches_schema.closure_6.closure_1} {tupled_args : U32}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF c.1.scope.packed) (hwe : ArenaWF c.1.scope.extra)
    (hwl : ArenaWF c.1.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args).entry q = ok (r, rest)) :
    nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once c tupled_args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at h
  exact nbe.string_schema.Syntax.constant.matches_schema_closure_6_closure_1_closure_src hw hwe hwl hq h

/-- A returning pure run of `Schema::Syntax::app`, specialised at the `matches_schema::closure_6` pair, on a
cursor of legal replies gives the source equation: the `Terms` deref, one `view_node`, and in the `App` arm
the head closure on the function and the spine closure on the argument. -/
theorem nbe.string_schema.Syntax.app.matches_schema_closure_6_closure_matches_schema_closure_6_closure_1_src
    {self : nbe.string_schema.Syntax} {e : U32}
    {f : nbe.string_schema.matches_schema.closure_6.closure}
    {g : nbe.string_schema.matches_schema.closure_6.closure_1}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool}
    (hw : ArenaWF self.scope.packed) (hwe : ArenaWF self.scope.extra)
    (hf : ArenaWF f.1.scope.packed) (hfe : ArenaWF f.1.scope.extra)
    (hfl : ArenaWF f.1.scope.level_args) (hff : ArenaWF f.1.u.levels)
    (hg : ArenaWF g.1.scope.packed) (hge : ArenaWF g.1.scope.extra)
    (hgl : ArenaWF g.1.scope.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.matches_schema_closure_6_closure_matches_schema_closure_6_closure_1 self e f g).eval
      (Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.matches_schema_closure_6_closure_matches_schema_closure_6_closure_1 self e f g).entry q =
        ok (r, rest)) :
    nbe.string_schema.Syntax.app
      nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool
      self e f g = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.nbe.string_schema.Syntax.app.matches_schema_closure_6_closure_matches_schema_closure_6_closure_1 at h
  unfold nbe.string_schema.Syntax.app
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref
  obtain ⟨s, hsd, h⟩ := body_bind_lift_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsd
  cases Result.ok_injective hsd
  obtain ⟨nv, mid, hv, h⟩ := body_bind_ok h
  have hv' : scope_backend.Storage.view_node self.scope e = ok nv :=
    Leap.Host.Transfer.scope_backend.Storage.view_node_src hw hwe hq hv
  obtain ⟨pre1, hpre1⟩ := body_prefix _ _ hv
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hpre1 ▸ hq)
  simp only [hv', bind_ok]
  cases nv with
  | App x y =>
    dsimp only at h ⊢
    obtain ⟨b, mid2, hb, h⟩ := body_bind_ok h
    have hb' : nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once f x = ok b := by
      rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb
      exact nbe.string_schema.matches_schema.closure_6.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src hf hfe hfl hff hq1 hb
    obtain ⟨pre2, hpre2⟩ := body_prefix _ _ hb
    have hq2 : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hpre2 ▸ hq1)
    rw [hb', bind_ok]
    by_cases hb1 : b = true
    · replace h := (body_dite_pos hb1).symm.trans h
      simp only [hb1, ↓reduceIte]
      obtain ⟨b2, mid3, hb2, h⟩ := body_bind_ok h
      have hb2' : nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once g y = ok b2 := by
        rw [Leap.Host.Twin.Body.Kernel.nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once.eq_body] at hb2
        exact nbe.string_schema.matches_schema.closure_6.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src hg hge hgl hq2 hb2
      rw [hb2', bind_ok]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb1).symm.trans h
      simp only [hb1]
      exact (body_lift_ok h).1
  | Bound _ => exact (body_lift_ok h).1
  | Free _ => exact (body_lift_ok h).1
  | «Sort» _ => exact (body_lift_ok h).1
  | Const _ _ => exact (body_lift_ok h).1
  | Lam _ _ => exact (body_lift_ok h).1
  | Pi _ _ => exact (body_lift_ok h).1
  | Let _ _ _ => exact (body_lift_ok h).1
  | Proj _ _ _ => exact (body_lift_ok h).1
  | Nat => exact (body_lift_ok h).1
  | Str => exact (body_lift_ok h).1

end Leap.Host.Transfer

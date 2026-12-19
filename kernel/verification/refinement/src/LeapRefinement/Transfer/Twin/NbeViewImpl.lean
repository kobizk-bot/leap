module

public import LeapRefinement.Transfer.Twin.ScopeBackend
public import LeapRefinement.Transfer.Twin.NbeEngine

/-! Transfers for `nbe.View.impl.*`: each looks the handle up in the view's own slice and falls back to a
`scope_backend::Storage` read of the scopes arena when the handle is past it. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer arena_try_get_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `View::impl::packed` on a cursor of legal replies gives the source equation: the
slice lookup, then `Storage::packed_ref` on the `none` branch. -/
theorem nbe.View.impl.packed_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : scope_backend.PackedNode}
    (hw : ArenaWF self.t.scope.packed)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed self e).entry q = ok (r, rest)) :
    nbe.View.impl.packed self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.impl.packed.eq_body] at h
  unfold nbe.View.impl.packed
  obtain ⟨i, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨o, h2, h⟩ := body_bind_lift_ok h
  rw [h2, bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    exact scope_backend.Storage.packed_ref_src hw hq h
  | some p =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- The same for `View::impl::extra`, whose fallback is `Storage::extra_pair`. -/
theorem nbe.View.impl.extra_src {self : nbe.View} {idx : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF self.t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra self idx).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra self idx).entry q = ok (r, rest)) :
    nbe.View.impl.extra self idx = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.impl.extra.eq_body] at h
  unfold nbe.View.impl.extra
  obtain ⟨i, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨o, h2, h⟩ := body_bind_lift_ok h
  rw [h2, bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    exact scope_backend.Storage.extra_pair_src hw hq h
  | some p =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- A returning pure run of `View::universe_args` on a cursor of legal replies gives the source equation: the terms
storage is derefed inside the run, so the two arena premises are stated on whatever that deref returns. -/
theorem nbe.View.universe_args_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : smallvec.SmallVec (Array U32 4#usize) U32}
    (hp : ArenaWF self.t.scope.packed)
    (hl : ∀ a : scope_backend.Storage,
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t = ok a → ArenaWF a.level_args)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.universe_args self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.universe_args self e).entry q = ok (r, rest)) :
    nbe.View.universe_args self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.universe_args.eq_body] at h
  unfold nbe.View.universe_args
  obtain ⟨a, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨a1, mid1, hik, h⟩ := body_bind_ok h
  have hik' : nbe.View.impl.packed self e = ok a1 :=
    nbe.View.impl.packed_src hp hq hik
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hik
  have hqm : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu0 ▸ hq)
  rw [hik', bind_ok]
  exact scope_backend.Storage.const_universe_args_from_packed_src (hl a h1) hqm h

/-- A returning pure run of `View::str_literal` on a cursor of legal replies gives the source equation: the terms
storage is derefed inside the run, then `impl::packed` on the view and `str_literal_at` on that storage. -/
theorem nbe.View.str_literal_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Str}
    (hp : ArenaWF self.t.scope.packed)
    (hs : ∀ a : scope_backend.Storage,
      term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t = ok a → ArenaWF a.strs)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.str_literal self e).entry q = ok (r, rest)) :
    nbe.View.str_literal self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.str_literal.eq_body] at h
  unfold nbe.View.str_literal
  obtain ⟨a, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨a1, mid1, hik, h⟩ := body_bind_ok h
  have hik' : nbe.View.impl.packed self e = ok a1 := nbe.View.impl.packed_src hp hq hik
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hik
  have hqm : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu0 ▸ hq)
  rw [hik', bind_ok]
  obtain ⟨a2, h2, h⟩ := body_bind_lift_ok h
  rw [h2, bind_ok]
  exact scope_backend.Storage.str_literal_at_src (hs a h1) hqm h

/-- A returning pure run of `View::mask` on a cursor of legal replies gives the source equation: the packed node's
inline mask when it has one, otherwise the all-short test and `nbe::mask_slow` on the terms storage. -/
theorem nbe.View.mask_src {self : nbe.View} {e : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U64}
    (hp : ArenaWF self.t.scope.packed)
    (hwm : ArenaWF self.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.mask self e).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.mask self e).entry q = ok (r, rest)) :
    nbe.View.mask self e = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.mask.eq_body] at h
  unfold nbe.View.mask
  obtain ⟨a, mid1, hik, h⟩ := body_bind_ok h
  have hik' : nbe.View.impl.packed self e = ok a := nbe.View.impl.packed_src hp hq hik
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hik
  have hqm : AllReplies (LegalReply pureClosures own) mid1 := allReplies_suffix (hu0 ▸ hq)
  rw [hik', bind_ok]
  obtain ⟨a1, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  cases a1 with
  | none =>
    dsimp only at h ⊢
    obtain ⟨a2, h2, h⟩ := body_bind_lift_ok h
    rw [h2, bind_ok]
    by_cases hb : a2 = true
    · replace h := (body_dite_pos hb).symm.trans h
      simp only [hb, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg hb).symm.trans h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact nbe.mask_slow_src hp hwm hqm h
  | some val =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- A returning pure run of `view_node`'s `Array U32 2` closure on a cursor of legal replies gives the source
equation: the twin is the plain delegation `View::impl::extra`, so it is that transfer. -/
theorem
    nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once_src
    {c : nbe.View.view_node.closure} {args : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Array U32 2#usize}
    (hw : ArenaWF c.t.scope.extra)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c args).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c args).entry q = ok (r, rest)) :
    nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once c args = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once.eq_body] at h
  unfold nbe.View.view_node.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once
  exact nbe.View.impl.extra_src hw hq h

/-- A returning pure run of `Engine::binds_unused` on a cursor of legal replies gives the source equation: the value's
shape decides, and the two `Pi`/`LamType` arms read `View::mask` on the terms storage. -/
theorem nbe.Engine.binds_unused_src {self : nbe.Engine} {p : nbe.V} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hp : ∀ v : nbe.View, nbe.Engine.view self = ok v → ArenaWF v.t.scope.packed)
    (hwm : ∀ v : nbe.View, nbe.Engine.view self = ok v → ArenaWF v.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused self p).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused self p).entry q = ok (r, rest)) :
    nbe.Engine.binds_unused self p = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.binds_unused.eq_body] at h
  unfold nbe.Engine.binds_unused
  obtain ⟨a0, h0, h⟩ := body_bind_lift_ok h
  nth_rewrite 1 [h0]
  simp only [bind_ok]
  obtain ⟨a1, h1, h⟩ := body_bind_lift_ok h
  nth_rewrite 1 [h1]
  simp only [bind_ok]
  cases a1 with
  | Neutral x y => exact (body_lift_ok h).1
  | Lam x y z => exact (body_lift_ok h).1
  | Pi x y z =>
    dsimp only at h ⊢
    obtain ⟨a2, h2, h⟩ := body_bind_lift_ok h
    rw [h2, bind_ok]
    obtain ⟨a3, mid3, hm, h⟩ := body_bind_ok h
    have hm' : nbe.View.mask a2 z = ok a3 := nbe.View.mask_src (hp a2 h2) (hwm a2 h2) hq hm
    rw [hm', bind_ok]
    exact (body_lift_ok h).1
  | LamType x y z =>
    dsimp only at h ⊢
    obtain ⟨a2, h2, h⟩ := body_bind_lift_ok h
    rw [h2, bind_ok]
    obtain ⟨a3, mid3, hm, h⟩ := body_bind_ok h
    have hm' : nbe.View.mask a2 z = ok a3 := nbe.View.mask_src (hp a2 h2) (hwm a2 h2) hq hm
    rw [hm', bind_ok]
    exact (body_lift_ok h).1
  | «Sort» x => exact (body_lift_ok h).1
  | Nat x => exact (body_lift_ok h).1
  | Str x => exact (body_lift_ok h).1
  | Unused => exact (body_lift_ok h).1

/-- A returning pure run of `Engine::pi_uses_binder` on a cursor of legal replies gives the source equation: the two
three-field `Pi` shapes read `View::mask`, the `Value` shape delegates to `Engine::binds_unused`. -/
theorem nbe.Engine.pi_uses_binder_src {self : nbe.Engine} {pi : nbe.Pi} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hp : ∀ v : nbe.View, nbe.Engine.view self = ok v → ArenaWF v.t.scope.packed)
    (hwm : ∀ v : nbe.View, nbe.Engine.view self = ok v → ArenaWF v.t.scope.wide_masks)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_uses_binder self pi).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_uses_binder self pi).entry q = ok (r, rest)) :
    nbe.Engine.pi_uses_binder self pi = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.pi_uses_binder.eq_body] at h
  unfold nbe.Engine.pi_uses_binder
  cases pi with
  | Term x1 x2 x3 =>
    dsimp only at h ⊢
    obtain ⟨a1, h1, h⟩ := body_bind_lift_ok h
    rw [h1, bind_ok]
    obtain ⟨a2, mid2, hm, h⟩ := body_bind_ok h
    have hm' : nbe.View.mask a1 x3 = ok a2 := nbe.View.mask_src (hp a1 h1) (hwm a1 h1) hq hm
    rw [hm', bind_ok]
    exact (body_lift_ok h).1
  | Closure x1 x2 x3 =>
    dsimp only at h ⊢
    obtain ⟨a1, h1, h⟩ := body_bind_lift_ok h
    rw [h1, bind_ok]
    obtain ⟨a2, mid2, hm, h⟩ := body_bind_ok h
    have hm' : nbe.View.mask a1 x3 = ok a2 := nbe.View.mask_src (hp a1 h1) (hwm a1 h1) hq hm
    rw [hm', bind_ok]
    exact (body_lift_ok h).1
  | Value x1 =>
    dsimp only at h ⊢
    obtain ⟨a1, mid1, hb, h⟩ := body_bind_ok h
    have hb' : nbe.Engine.binds_unused self x1 = ok a1 := nbe.Engine.binds_unused_src hp hwm hq hb
    rw [hb', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Engine::constant` on a cursor of legal replies gives the source equation: the table
lookup on the packed key, and on a miss `Environment::contains_decl` and `View::class` before the site-free push. -/
theorem nbe.Engine.constant_src {self : nbe.Engine} {n : U32} {levels : nbe.List} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : nbe.V × nbe.Engine}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant self n levels).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.constant self n levels).entry q = ok (r, rest)) :
    nbe.Engine.constant self n levels = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.constant.eq_body] at h
  unfold nbe.Engine.constant
  obtain ⟨a, h1, h⟩ := body_bind_lift_ok h
  rw [h1]
  rw [bind_ok]
  obtain ⟨a1, h2, h⟩ := body_bind_lift_ok h
  rw [h2]
  rw [bind_ok]
  cases a1 with
  | none =>
    dsimp only at h ⊢
    obtain ⟨a2, mid2, hcd, h⟩ := body_bind_ok h
    have hcd' : env.Environment.contains_decl self.env n = ok a2 :=
      env.Environment.contains_decl_src hfm hq hcd
    obtain ⟨u0, hu0⟩ := body_prefix _ _ hcd
    have hqm : AllReplies (LegalReply pureClosures own) mid2 := allReplies_suffix (hu0 ▸ hq)
    rw [hcd']
    rw [bind_ok]
    obtain ⟨a3, h3, h⟩ := body_bind_lift_ok h
    rw [h3]
    rw [bind_ok]
    obtain ⟨a4, mid4, hcl, h⟩ := body_bind_ok h
    have henv : a3.env = self.env := by
      unfold nbe.Engine.view at h3
      cases Result.ok_injective h3
      rfl
    have hfm' : ∀ m, env.Environment.impl.decls self.env = ok m → ∀ fm, m.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro m hm fm hfl
      unfold env.Environment.impl.decls at hm
      cases Result.ok_injective hm
      exact hfm fm hfl
    have hfm'' : ∀ m, env.Environment.impl.decls a3.env = ok m → ∀ fm, m.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      rw [henv]
      exact hfm'
    have hcl' : nbe.View.class a3 n = ok a4 := nbe.View.class_src hfm'' hqm hcl
    rw [hcl']
    rw [bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- Replay the application spine once its arguments spill out of the inline buffer. -/
theorem nbe.View.peel_apps_from_loop0_loop0_src {self : nbe.View} {t : term.Terms}
    {s : nbe.Store} {e : env.Environment} {k : nbe.Known} {head : U32} {spill : alloc.vec.Vec U32}
    (wf : ArenaWF t.scope.packed)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : U32 × alloc.vec.Vec U32 × scope_backend.PackedNode}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from_loop0_loop0 self t s e k head spill).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from_loop0_loop0 self t s e k head spill).entry q =
        ok (r, rest)) :
    nbe.View.peel_apps_from_loop0_loop0 self t s e k head spill = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from_loop0_loop0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.View × term.Terms × nbe.Store × env.Environment × nbe.Known ×
        U32 × alloc.vec.Vec U32) (start : Cursor pureSignature)
        (out : U32 × alloc.vec.Vec U32 × scope_backend.PackedNode) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.scope.packed → AllReplies (LegalReply pureClosures own) start →
        nbe.View.peel_apps_from_loop0_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2 = ok out)
    _ ?_ () (self, t, s, e, k, head, spill) q r rest h wf hq
  intro _ ⟨view, terms, store, ev, known, id, buf⟩ callCore ih start out finish run wf legal
  dsimp only at run wf ⊢
  rw [Kernel.nbe.View.peel_apps_from_loop0_loop0.eq_def]
  obtain ⟨node, afterRead, readRun, tailRun⟩ := bind_body_ok run
  have nodeEq : nbe.View.impl.packed { view with t := terms, s := store, env := ev, known } id = ok node :=
    nbe.View.impl.packed_src wf legal readRun
  obtain ⟨kind, kindEq, tailRun⟩ := bind_lift_ok tailRun
  obtain ⟨done, doneEq, tailRun⟩ := bind_lift_ok tailRun
  rw [nodeEq, bind_ok, kindEq, bind_ok, doneEq, bind_ok]
  by_cases notApp : done = true
  · rw [ite_eq_left notApp]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos notApp).symm.trans tailRun)).1
  · rw [ite_eq_right notApp]
    replace tailRun := (evalWith_dite_neg notApp).symm.trans tailRun
    obtain ⟨⟨fn, arg⟩, binaryEq, tailRun⟩ := bind_lift_ok tailRun
    obtain ⟨spillNext, spillEq, tailRun⟩ := bind_lift_ok tailRun
    rw [binaryEq, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    rw [spillEq, bind_ok]
    obtain ⟨_, readPrefix⟩ := body_prefix _ _ readRun
    exact ih () (view, terms, store, ev, known, fn, spillNext) afterRead out finish
      (MBody.evalWith_call_ok tailRun) wf (allReplies_suffix (readPrefix ▸ legal))

private abbrev PeelOutput :=
  U32 × scope_backend.PackedNode × Slice U32 × Array U32 16#usize × alloc.vec.Vec U32

/-- Replay the inline application spine and the transfer to the spill buffer. -/
theorem nbe.View.peel_apps_from_loop0_src {self : nbe.View} {t : term.Terms}
    {s : nbe.Store} {e : env.Environment} {k : nbe.Known} {head : U32}
    {n : Usize} {buf : Array U32 16#usize} {spill : alloc.vec.Vec U32}
    (wf : ArenaWF t.scope.packed)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : U32 × scope_backend.PackedNode × Slice U32 × Array U32 16#usize × alloc.vec.Vec U32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from_loop0 self t s e k head n buf spill).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from_loop0 self t s e k head n buf spill).entry q =
        ok (r, rest)) :
    nbe.View.peel_apps_from_loop0 self t s e k head n buf spill = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from_loop0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.View × term.Terms × nbe.Store × env.Environment × nbe.Known ×
        U32 × Usize × Array U32 16#usize × alloc.vec.Vec U32) (start : Cursor pureSignature)
        (out : PeelOutput) (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.scope.packed → AllReplies (LegalReply pureClosures own) start →
        nbe.View.peel_apps_from_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2 = ok out)
    _ ?_ () (self, t, s, e, k, head, n, buf, spill) q r rest h wf hq
  intro _ ⟨view, terms, store, ev, known, id, offset, inlineBuf, spillBuf⟩ callCore ih start out finish run wf legal
  dsimp only at run wf ⊢
  rw [Kernel.nbe.View.peel_apps_from_loop0.eq_def]
  obtain ⟨node, afterRead, readRun, tailRun⟩ := bind_body_ok run
  have nodeEq : nbe.View.impl.packed { view with t := terms, s := store, env := ev, known } id = ok node :=
    nbe.View.impl.packed_src wf legal readRun
  obtain ⟨kind, kindEq, tailRun⟩ := bind_lift_ok tailRun
  obtain ⟨done, doneEq, tailRun⟩ := bind_lift_ok tailRun
  rw [nodeEq, bind_ok, kindEq, bind_ok, doneEq, bind_ok]
  by_cases notApp : done = true
  · rw [ite_eq_left notApp]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_pos notApp).symm.trans tailRun)).1
  · rw [ite_eq_right notApp]
    replace tailRun := (evalWith_dite_neg notApp).symm.trans tailRun
    obtain ⟨⟨fn, arg⟩, binaryEq, tailRun⟩ := bind_lift_ok tailRun
    rw [binaryEq, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    obtain ⟨_, readPrefix⟩ := body_prefix _ _ readRun
    have legalRead := allReplies_suffix (readPrefix ▸ legal)
    by_cases full : offset = nbe.SPINE
    · rw [ite_eq_left full]
      replace tailRun := (evalWith_dite_pos full).symm.trans tailRun
      obtain ⟨slice, sliceEq, tailRun⟩ := bind_lift_ok tailRun
      obtain ⟨spilled, spilledEq, tailRun⟩ := bind_lift_ok tailRun
      obtain ⟨out, _, spillRun, doneRun⟩ := bind_body_ok tailRun
      have spillEq : nbe.View.peel_apps_from_loop0_loop0 view terms store ev known id spilled = ok out :=
        nbe.View.peel_apps_from_loop0_loop0_src wf legalRead spillRun
      rw [sliceEq, bind_ok, spilledEq, bind_ok, spillEq, bind_ok]
      exact (MBody.evalWith_lift_ok doneRun).1
    · rw [ite_eq_right full]
      replace tailRun := (evalWith_dite_neg full).symm.trans tailRun
      obtain ⟨inlineNext, inlineEq, tailRun⟩ := bind_lift_ok tailRun
      obtain ⟨offsetNext, offsetEq, tailRun⟩ := bind_lift_ok tailRun
      rw [inlineEq, bind_ok, offsetEq, bind_ok]
      exact ih () (view, terms, store, ev, known, fn, offsetNext, inlineNext, spillBuf) afterRead out finish
        (MBody.evalWith_call_ok tailRun) wf legalRead

/-- Replay the application spine traversal, preserving both the inline and spill writebacks. -/
theorem nbe.View.peel_apps_from_src {self : nbe.View} {e : U32}
    {n : Usize} {buf : Array U32 16#usize} {spill : alloc.vec.Vec U32}
    (wf : ArenaWF self.t.scope.packed)
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : (U32 × scope_backend.PackedNode × Slice U32) × (Array U32 16#usize × alloc.vec.Vec U32)}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from self e n buf spill).eval
      (Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from self e n buf spill).entry q = ok (r, rest)) :
    nbe.View.peel_apps_from self e n buf spill = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.View.peel_apps_from.eq_body] at h
  unfold nbe.View.peel_apps_from
  obtain ⟨out, _, loopRun, tailRun⟩ := body_bind_ok h
  have loopEq : nbe.View.peel_apps_from_loop0 self self.t self.s self.env self.known e n buf spill = ok out :=
    nbe.View.peel_apps_from_loop0_src wf hq loopRun
  rw [loopEq, bind_ok]
  exact (body_lift_ok tailRun).1

private abbrev AbsentArgumentsLoopState :=
  nbe.Engine × term.Terms × env.Environment × synthetic.Context × nbe.Store × alloc.vec.Vec U32 ×
  alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) × table.Table nbe.V × table.Table nbe.V ×
  alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known × limits.Config × Option Bool × Bool × nbe.Native × Option U32 ×
  U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission × Bool × U32 ×
  alloc.vec.Vec nbe.reduction.Evaluation ×
  Usize ×
  Option nbe.region.RegionFrame ×
  std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
  std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
  std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
  Option U32 × Bool × Option nbe.Failure × U32 × I32

private noncomputable def absentArgumentsLoop : AbsentArgumentsLoopState → Result (U32 × I32)
  | (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2,
      b4, o3, body, arity) =>
    nbe.Engine.absent_arguments_loop0 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4
      threshold region fps keys closures o2 b4 o3 body arity


/-- A returning pure run of `Engine::absent_arguments`'s first loop on a cursor of legal replies gives the source
equation: it walks the packed-node spine from `body` while each node is an application, one `impl::packed` read per
step, and returns the last head with its arity. -/
theorem nbe.Engine.absent_arguments_loop0_src {self : nbe.Engine} {t : term.Terms} {e : env.Environment}
    {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec (U32 × Option U32)}
    {v2 : alloc.vec.Vec (U32 × U32)} {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)}
    {i : U32} {b : Bool} {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {n : nbe.Native}
    {o1 : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool}
    {i4 : U32} {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o2 : Option U32} {b4 : Bool}
    {o3 : Option nbe.Failure} {body : U32} {arity : I32}
    (wf : ArenaWF t.scope.packed)
    {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × I32}
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments_loop0 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1
        n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 body arity).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments_loop0 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1
        n o1 i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 body arity).entry q = ok (r, rest)) :
    nbe.Engine.absent_arguments_loop0 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4
      threshold region fps keys closures o2 b4 o3 body arity = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_arguments_loop0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : AbsentArgumentsLoopState) (start : Cursor pureSignature) (out : U32 × I32)
        (_ : Cursor pureSignature) =>
      ArenaWF p.2.1.scope.packed → AllReplies (LegalReply pureClosures own) start →
        absentArgumentsLoop p = ok out)
    _ ?_ () (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4, v4,
      threshold, region, fps, keys, closures, o2, b4, o3, body, arity) q r rest h wf hq
  intro _ ⟨self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2,
    b4, o3, body, arity⟩ callCore ih start out finish run wf legal
  dsimp only at run wf ⊢
  rw [absentArgumentsLoop]
  rw [Kernel.nbe.Engine.absent_arguments_loop0.eq_def]
  by_cases small : arity < 64#i32
  · simp only [small, ↓reduceIte]
    replace run := (evalWith_dite_pos small).symm.trans run
    obtain ⟨view, hview, run⟩ := bind_lift_ok run
    have viewTerms : view.t = t := by
      have ht := hview
      unfold nbe.Engine.view at ht
      cases Result.ok_injective ht
      rfl
    rw [hview, bind_ok]
    obtain ⟨node, afterRead, readRun, run⟩ := bind_body_ok run
    have nodeEq : nbe.View.impl.packed view body = ok node :=
      nbe.View.impl.packed_src (viewTerms ▸ wf) legal readRun
    obtain ⟨kind, hkind, run⟩ := bind_lift_ok run
    obtain ⟨ne, hne, run⟩ := bind_lift_ok run
    rw [nodeEq, bind_ok, hkind, bind_ok, hne, bind_ok]
    by_cases notLam : ne = true
    · rw [ite_eq_left notLam]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos notLam).symm.trans run)).1
    · rw [ite_eq_right notLam]
      replace run := (evalWith_dite_neg notLam).symm.trans run
      obtain ⟨⟨_, body1⟩, hbinary, run⟩ := bind_lift_ok run
      obtain ⟨arity1, harity, run⟩ := bind_lift_ok run
      rw [hbinary, bind_ok, harity]
      change Std.bind (Result.ok arity1) (fun i5 =>
          nbe.Engine.absent_arguments_loop0 self t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4
            v4 threshold region fps keys closures o2 b4 o3 body1 i5) = Result.ok out
      rw [bind_ok]
      obtain ⟨_, readPrefix⟩ := body_prefix _ _ readRun
      exact ih () (self, t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4,
        v4, threshold, region, fps, keys, closures, o2, b4, o3, body1, arity1) afterRead out finish (MBody.evalWith_call_ok run) wf
        (allReplies_suffix (readPrefix ▸ legal))
  · simp only [small, ↓reduceIte]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg small).symm.trans run)).1

end Leap.Host.Transfer

end

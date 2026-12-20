module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.Env

/-! Transfers for the `synthetic` sources. `is_protected` reads the names arena through
`Arena::try_get` and tests the reply with a site-free closure. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer arena_get_uncached_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `synthetic::is_protected` on a cursor of legal replies gives the source equation. -/
theorem synthetic.is_protected_src {env1 : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord env1.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.synthetic.is_protected env1 n).eval
      (Leap.Host.Twin.Body.Kernel.synthetic.is_protected env1 n).entry q = ok (r, rest)) :
    synthetic.is_protected env1 n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.synthetic.is_protected.eq_body] at h
  unfold synthetic.is_protected
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨a, ha, h⟩ := body_bind_lift_ok h
  rw [ha, bind_ok]
  obtain ⟨i1, hi1, h⟩ := body_bind_lift_ok h
  rw [hi1, bind_ok]
  by_cases hge : i ≥ i1
  · replace h := (body_dite_pos hge).symm.trans h
    simp only [hge, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hge).symm.trans h
    simp only [hge, ↓reduceIte, bind_ok]
    obtain ⟨a1, ha1, h⟩ := body_bind_lift_ok h
    have haEq : a = env1.names := by
      unfold env.Environment.impl.names at ha
      exact (Result.ok_injective ha).symm
    have ha1Eq : a1 = env1.names := by
      unfold env.Environment.impl.names at ha1
      exact (Result.ok_injective ha1).symm
    subst haEq; subst ha1Eq
    obtain ⟨er, mid, ht, h⟩ := body_bind_ok h
    have ht' : storage.producer.Arena.get_uncached alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
        env1.names i = ok er := arena_get_uncached_transfer .ArcStr hw hq ht
    rw [ht', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `synthetic::resolve` gives the source equation: `position`, a dite on
`context.live`, then either the name map lookup or one `and_then` lift. -/
theorem synthetic.resolve_src {env1 : env.Environment} {context : synthetic.Context} {text : Str}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Option U32}
    (hfm : ∀ m, env.Environment.impl.name_map env1 = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.synthetic.resolve env1 context text).eval
      (Leap.Host.Twin.Body.Kernel.synthetic.resolve env1 context text).entry q = ok (r, rest)) :
    synthetic.resolve env1 context text = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.synthetic.resolve.eq_body] at h
  unfold synthetic.resolve
  obtain ⟨pz, hpz, h⟩ := body_bind_lift_ok h
  rw [hpz, bind_ok]
  by_cases hl : context.live = true
  · replace h := (body_dite_pos hl).symm.trans h
    simp only [hl, ↓reduceIte]
    obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
    rw [hm, bind_ok]
    obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
    have hg' := Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
      (hfm m hm) hq hg
    rw [hg', bind_ok]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hl).symm.trans h
    simp only [hl, ↓reduceIte, Bool.false_eq_true]
    exact (body_lift_ok h).1

/-- A returning pure run of the `require` closure's `call_once` gives the source equation. The source
destructures the closure pair, so the goal is restated as the explicit `Std.bind` chain first. -/
theorem synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once_src
    {c : synthetic.require.closure} {x : Unit} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hfm : ∀ m, env.Environment.impl.name_map c.1 = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF c.1.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once c x).eval
      (Leap.Host.Twin.Body.Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once c x).entry q =
        ok (r, rest)) :
    synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once c x = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.eq_body] at h
  obtain ⟨m, hm, h⟩ := body_bind_lift_ok h
  obtain ⟨o, mid, hg, h⟩ := body_bind_ok h
  have hg' := Leap.Host.Accessors.mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
    (hfm m hm) hq hg
  change Std.bind (env.Environment.impl.name_map c.1) (fun m =>
        Std.bind (Kernel.storage.Map.get (Kernel.alloc.sync.Arc.Insts.CoreHashHash Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreHashHash) (Kernel.alloc.sync.Arc.Insts.CoreCmpEq Aeneas.Std.alloc.alloc.Global Kernel.Str.Insts.CoreCmpEq) Kernel.alloc.sync.ArcStr.Insts.Leap_kernelStorageStableHash Kernel.Str.Insts.CoreHashHash Kernel.Str.Insts.CoreCmpEq Kernel.Str.Insts.Leap_kernelStorageStableHash (Aeneas.Std.core.borrow.BorrowArc Aeneas.Std.Str) PairArcStrU32.Insts.Leap_kernelStoragePageRecord m c.2) (fun o =>
          match o with
          | none => _
          | some val => env.Environment.unknown_constant c.1 val)) = ok r
  rw [hm, bind_ok, hg', bind_ok]
  split
  · dsimp only at h ⊢
    obtain ⟨hv, -⟩ := body_lift_ok h
    exact hv
  · dsimp only at h ⊢
    obtain ⟨u, hu⟩ := body_prefix _ _ hg
    have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
    exact Leap.Host.Transfer.env.Environment.unknown_constant_src hw hq1 h

/-- A returning twin run of `synthetic::require` is the source's requirement: a resolved name is returned, and a
missing one becomes the diagnostic the closure builds. -/
theorem synthetic.require_src {env1 : env.Environment} {context : synthetic.Context} {text : Str}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hfm : ∀ m, env.Environment.impl.name_map env1 = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : ArenaWF env1.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.synthetic.require env1 context text).eval
      (Leap.Host.Twin.Body.Kernel.synthetic.require env1 context text).entry q = ok (r, rest)) :
    synthetic.require env1 context text = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.synthetic.require.eq_body] at h
  unfold synthetic.require
  obtain ⟨o, mid, ho, h⟩ := body_bind_ok h
  have ho' : synthetic.resolve env1 context text = ok o :=
    synthetic.resolve_src hfm hq ho
  obtain ⟨p0, hp0⟩ := body_prefix _ _ ho
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hp0 ▸ hq)
  rw [ho', bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    simp only [core.option.Option.ok_or_else]
    obtain ⟨e, mid2, he, h⟩ := body_bind_ok h
    have he' : synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once
        (env1, text) () = ok e :=
      synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once_src
        hfm hw hq1 he
    rw [he', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    simp only [core.option.Option.ok_or_else]
    exact (body_lift_ok h).1

end Leap.Host.Transfer

end

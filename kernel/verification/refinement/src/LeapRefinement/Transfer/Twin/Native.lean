module

public import LeapRefinement.Transfer.Twin.ScopeBackend
public import LeapRefinement.Host.Twin.Bodies.L004_2

/-! Source equations for the `native` helpers. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Host.Accessors
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `native::bitwise_function` on a cursor of legal replies gives the source equation.
The function looks up the constant's declaration and inspects the node view of its body. -/
theorem native.bitwise_function_src {t : term.Terms} {env1 : env.Environment}
    {op bitwise : U32} {own : Option InputId} {q rest : Cursor pureSignature} {out : Option U32}
    (hpacked : ArenaWF t.scope.packed) (hextra : ArenaWF t.scope.extra)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref env1.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Leap.Host.Twin.Body.Kernel.native.bitwise_function t env1 op bitwise).eval
      (Leap.Host.Twin.Body.Kernel.native.bitwise_function t env1 op bitwise).entry q = ok (out, rest)) :
    native.bitwise_function t env1 op bitwise = ok out := by
  rw [Leap.Host.Twin.Body.Kernel.native.bitwise_function.eq_body] at hrun
  unfold native.bitwise_function
  obtain ⟨m, hm, hrun⟩ := body_bind_lift_ok hrun
  rw [hm, bind_ok]
  simp only [env.Environment.impl.decls] at hm
  cases Result.ok_injective hm
  obtain ⟨opt, mid, hget, hrun⟩ := body_bind_ok hrun
  have hgetEq := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hdecls hq hget
  rw [hgetEq, bind_ok]
  obtain ⟨_, cut⟩ := body_prefix _ _ hget
  replace hq := allReplies_suffix (cut ▸ hq)
  cases opt with
  | none => exact (body_lift_ok hrun).1
  | some val =>
    dsimp only
    obtain ⟨d, hd, hrun⟩ := body_bind_lift_ok hrun
    rw [hd, bind_ok]
    generalize d.kind = dk at hrun ⊢
    cases dk with
    | Definition value hints =>
      dsimp only
      obtain ⟨s, hs, hrun⟩ := body_bind_lift_ok hrun
      change Result.ok t.scope = Result.ok s at hs
      cases Result.ok_injective hs
      rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
      obtain ⟨nv, mid1, hnv, hrun⟩ := body_bind_ok hrun
      have hnvEq := Leap.Host.Transfer.scope_backend.Storage.view_node_src hpacked hextra hq hnv
      rw [hnvEq, bind_ok]
      obtain ⟨_, cut1⟩ := body_prefix _ _ hnv
      replace hq := allReplies_suffix (cut1 ▸ hq)
      cases nv with
      | App head f =>
        dsimp only
        obtain ⟨s1, hs1, hrun⟩ := body_bind_lift_ok hrun
        change Result.ok t.scope = Result.ok s1 at hs1
        cases Result.ok_injective hs1
        rw [bind_ok]
        obtain ⟨nv1, mid2, hnv1, hrun⟩ := body_bind_ok hrun
        have hnv1Eq := Leap.Host.Transfer.scope_backend.Storage.view_node_src hpacked hextra hq hnv1
        rw [hnv1Eq, bind_ok]
        cases nv1 with
        | Const c _ =>
          dsimp only
          exact (body_lift_ok hrun).1
        | Bound _ | Free _ | «Sort» _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat | Str =>
          exact (body_lift_ok hrun).1
      | Bound _ | Free _ | «Sort» _ | Const _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat | Str =>
        exact (body_lift_ok hrun).1
    | Axiom | Opaque | Quot _ | Inductive _ _ _ _ _ _ _ _ _ | Constructor _ _ _ | Recursor _ _ _ _ _ _ _ =>
      exact (body_lift_ok hrun).1

end Leap.Host.Transfer

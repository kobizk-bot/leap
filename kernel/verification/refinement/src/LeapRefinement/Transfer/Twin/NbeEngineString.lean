module

public import LeapRefinement.Transfer.Twin.NbeEngineExtra
public import LeapRefinement.Transfer.Twin.NbeStringSchema
public import LeapRefinement.Transfer.Twin.NbeStringSchemaClosures
public import LeapRefinement.Host.Twin.Bodies.L001_2
public import LeapRefinement.Host.Twin.Bodies.L001_3
public import LeapRefinement.Host.Twin.Bodies.L002_2
public import LeapRefinement.Host.Twin.Bodies.L004_3
public import LeapRefinement.Host.Twin.Bodies.L004_4
public import LeapRefinement.Host.Twin.Bodies.L005_3
public import LeapRefinement.Host.Twin.Bodies.L005_4
public import LeapRefinement.Host.Twin.Bodies.L007_3
public import LeapRefinement.Host.Twin.Bodies.L008_1
public import LeapRefinement.Host.Twin.Bodies.L008_2
public import LeapRefinement.Host.Twin.Bodies.L009_0
public import LeapRefinement.Host.Twin.Bodies.L009_1
public import LeapRefinement.Host.Twin.Bodies.L010_0
public import LeapRefinement.Host.Twin.Bodies.L010_1
public import LeapRefinement.Host.Twin.Bodies.L011_0
public import LeapRefinement.Host.Twin.Bodies.L013_0
public import LeapRefinement.Host.Twin.Bodies.L014_0
import LeapRefinement.Transfer.Twin.StringSchemaM4

/-! Pure-run transfers for `nbe.Engine.impl.string_expansion_supported` and `nbe.Engine.string_type`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)

namespace Leap.Host.Transfer

private theorem ite_true_eq {α : Type} (a b : α) : (if true = true then a else b) = a := rfl
private theorem ite_false_eq {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

/-- 14a. `nbe.Engine.impl.string_expansion_supported_src` -/
theorem nbe.Engine.impl.string_expansion_supported_src {self : nbe.Engine}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hp : ArenaWF self.t.scope.packed) (he : ArenaWF self.t.scope.extra)
    (ha : ArenaWF self.t.scope.level_args) (hl : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported self).entry q = ok (r, rest)) :
    nbe.Engine.impl.string_expansion_supported self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.string_expansion_supported.eq_body] at h
  unfold nbe.Engine.impl.string_expansion_supported
  cases hses : self.string_expansion_supported with
  | some val =>
    rw [hses] at h
    exact (body_lift_ok h).1
  | none =>
    rw [hses] at h
    dsimp only at h ⊢
    obtain ⟨sup, mid, hsup, h⟩ := body_bind_ok h
    have hsup' := nbe.string_schema.supported_src hp he ha hl hfmD hq hsup
    rw [hsup', bind_ok]
    exact (body_lift_ok h).1

private theorem string_expansion_supported_env {self self1 : nbe.Engine} {b : Bool}
    (h : nbe.Engine.impl.string_expansion_supported self = ok (b, self1)) :
    self1.env = self.env := by
  unfold nbe.Engine.impl.string_expansion_supported at h
  cases hses : self.string_expansion_supported with
  | some val =>
    rw [hses] at h
    cases Result.ok_injective h
    rfl
  | none =>
    rw [hses] at h
    obtain ⟨sup, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl

/-- 14b. `nbe.Engine.string_type_src` -/
theorem nbe.Engine.string_type_src {self : nbe.Engine}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result nbe.V nbe.Fail × nbe.Engine}
    (hfmD : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hfmN : ∀ m, env.Environment.impl.name_map self.env = ok m → ∀ fm, m.flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF self.env.names)
    (hp : ArenaWF self.t.scope.packed) (he : ArenaWF self.t.scope.extra)
    (ha : ArenaWF self.t.scope.level_args) (hl : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type self).eval
      (Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type self).entry q = ok (r, rest)) :
    nbe.Engine.string_type self = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.nbe.Engine.string_type.eq_body] at h
  unfold nbe.Engine.string_type
  obtain ⟨⟨b, self1⟩, mid0, hses, h⟩ := body_bind_ok h
  have hses' := nbe.Engine.impl.string_expansion_supported_src hfmD hp he ha hl hq hses
  have haenv : self1.env = self.env := string_expansion_supported_env hses'
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hses
  have hq0 := allReplies_suffix (hu0 ▸ hq)
  refine (congrArg (fun x => Aeneas.Std.bind x _) hses').trans ?_; rw [bind_ok]
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
  cases b with
  | true =>
    replace h := (body_dite_pos (rfl : true = true)).symm.trans h
    refine (ite_true_eq _ _).trans ?_
    obtain ⟨⟨kr, self2⟩, mid1, hk, h⟩ := body_bind_ok h
    have hk' := nbe.Engine.impl.known_src (haenv ▸ hfmD) (haenv ▸ hfmN) (haenv ▸ hnames) hq0 hk
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hk
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    rw [hk', bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
    cases kr with
    | Err e => exact (body_lift_ok h).1
    | Ok val =>
      dsimp only at h ⊢
      have hkenv : self2.env = self1.env := engine_impl_known_env hk'
      obtain ⟨s, hs, h⟩ := body_bind_lift_ok h; rw [hs, bind_ok]
      obtain ⟨⟨v, self3⟩, mid2, hnm, h⟩ := body_bind_ok h
      have hnm' := nbe.Engine.named_src (hkenv ▸ haenv ▸ hfmD) (hkenv ▸ haenv ▸ hnames) hq1 hnm
      rw [hnm', bind_ok]
      dsimp! (config := {zeta := true, iota := true, proj := true}) only at h ⊢
      exact (body_lift_ok h).1
  | false =>
    replace h := (body_dite_neg (by decide : ¬ (false = true))).symm.trans h
    refine (ite_false_eq _ _).trans ?_
    exact (body_lift_ok h).1

end Leap.Host.Transfer

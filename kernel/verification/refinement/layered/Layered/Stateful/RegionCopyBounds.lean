import Layered.Stateful.RegionBounds
import Layered.Nbe.Physical.RegionPins

/-! # Preserving handle bounds at a region reset

Both physical frames observe the same parts of the engine. A plan may
change arena indices, but every term or name written to a new slot comes
from a slot in the input of the evacuation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Layered.Nbe.Physical.Region

namespace Layered.Stateful.RegionBounds

def fields (e : nbe.Engine) :=
  (e.t, e.env, e.packed, e.extra, e.s.u.levels, e.s.vals, e.s.locals, e.locals, e.failure)

def headOK (N : U32 → Prop) : nbe.Head → Prop
  | .Const n _ _ | .Proj n _ _ => N n
  | _ => True

def valOK (T N : U32 → Prop) : nbe.Val → Prop
  | .Neutral h _ => headOK N h
  | .Str e => T e
  | .Lam d _ b | .Pi d _ b => T d ∧ T b
  | .LamType _ _ b => T b
  | _ => True

structure Frame (P : nbe.Engine → Prop) (T N : U32 → Prop) : Prop where
  keep : ∀ {e out}, P e → fields out = fields e → P out
  slot : ∀ {e : nbe.Engine} {i : Nat} {slot : nbe.Slot}, P e → e.s.vals.val[i]? = some slot → valOK T N slot.val
  push : ∀ {e v w out}, nbe.Engine.push e v = ok (w, out) → P e → valOK T N v → P out
  neutral : ∀ {e h args w out}, nbe.Engine.neutral_apply_head e h args = ok (w, out) →
    P e → headOK N h → P out
  intern : ∀ {e sb m args w out}, nbe.Engine.intern_frame e sb m args = ok (w, out) → P e → P out
  sparse : ∀ {e p l sb m a v w out}, nbe.Engine.sparse_frame e p l sb m a v = ok (w, out) → P e → P out
  red : ∀ {e v w out}, nbe.region.Engine.set_red e v w = ok out → P e → P out
  sort : ∀ {e k v out}, nbe.region.Engine.insert_sort e k v = ok out → P e → P out
  literal : ∀ {e id v out}, nbe.region.Engine.insert_literal e id v = ok out → P e → P out
  nat : ∀ {e n v out}, nbe.region.Engine.insert_nat_id e n v = ok out → P e → P out
  closure : ∀ {e pi d env b v out},
    nbe.region.Engine.insert_closure e pi d env b v = ok out → P e → P out
  subst : ∀ {e key id out}, nbe.region.Engine.insert_subst_id e key id = ok out → P e → P out
  cut : ∀ {e frame out}, nbe.region.Engine.truncate_to_frame e frame = ok out → P e → P out
  stamp : ∀ {iter e vs out}, nbe.region.Engine.reinstall_plan_loop1 iter e vs = ok out → P e → P out
  whnf : ∀ {iter e vs pos out n},
    nbe.region.Engine.transfer_region_loop3 iter e vs pos = ok (out, n) → P e → P out
  unfolded : ∀ {iter e vs pos out},
    nbe.region.Engine.transfer_region_loop4 iter e vs pos = ok out → P e → P out

variable {P : nbe.Engine → Prop} {T N : U32 → Prop}
  {e out : nbe.Engine} {vs es ss : alloc.vec.Vec U32} {iter rest : Cursor}
  {src : Input} {xs : List Source} {ns : alloc.vec.Vec Payload}

theorem Frame.value (F : Frame P T N) {v item w}
    (plan : Value src xs ns.val v item) (valid : valOK T N v) (kept : P e)
    (call : installValue e ns vs es iter item = ok (out, rest, w)) :
    rest = iter ∧ P out := by
  cases plan with
  | neutral head _ _ _ _ =>
    unfold installValue at call
    obtain ⟨⟨tail, h⟩, decode, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, alloc, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    cases head with
    | const | localHead =>
      cases Result.ok_injective decode
      exact ⟨rfl, F.neutral alloc kept valid⟩
    | var _ | proj _ | stuck _ =>
      obtain ⟨_, _, decode⟩ := bind_eq_ok decode
      cases Result.ok_injective decode
      exact ⟨rfl, F.neutral alloc kept valid⟩
    | letVal _ _ =>
      obtain ⟨_, _, decode⟩ := bind_eq_ok decode
      obtain ⟨_, _, decode⟩ := bind_eq_ok decode
      cases Result.ok_injective decode
      exact ⟨rfl, F.neutral alloc kept valid⟩
  | lam _ | pi _ =>
    unfold installValue at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨o, _, call⟩ := bind_eq_ok call
    cases o with
    | some _ => cases Result.ok_injective call; exact ⟨rfl, kept⟩
    | none =>
      obtain ⟨⟨_, _⟩, alloc, call⟩ := bind_eq_ok call
      obtain ⟨_, put, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, F.closure put (F.push alloc kept valid)⟩
  | lamType _ _ =>
    unfold installValue at call
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, alloc, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, F.push alloc kept valid⟩
  | sort =>
    unfold installValue at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨o, _, call⟩ := bind_eq_ok call
    cases o with
    | some _ => cases Result.ok_injective call; exact ⟨rfl, kept⟩
    | none =>
      obtain ⟨⟨_, _⟩, alloc, call⟩ := bind_eq_ok call
      obtain ⟨_, put, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, F.sort put (F.push alloc kept valid)⟩
  | str =>
    unfold installValue at call
    obtain ⟨o, _, call⟩ := bind_eq_ok call
    cases o with
    | some _ => cases Result.ok_injective call; exact ⟨rfl, kept⟩
    | none =>
      obtain ⟨⟨_, _⟩, alloc, call⟩ := bind_eq_ok call
      obtain ⟨_, put, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, F.literal put (F.push alloc kept valid)⟩
  | nat _ _ =>
    unfold installValue at call
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨o, _, call⟩ := bind_eq_ok call
    cases o with
    | some _ => cases Result.ok_injective call; exact ⟨rfl, kept⟩
    | none =>
      iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, alloc, call⟩ := bind_eq_ok call
      obtain ⟨_, put, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, F.nat put (F.push alloc (F.keep kept rfl) valid)⟩

theorem Frame.item (F : Frame P T N) {v0 e0 k0 env ctx stamps refs count}
    {idx : Usize} {ws fs ts : alloc.vec.Vec U32} {x item}
    (slots : ∀ (i : Nat) (slot : nbe.Slot), src.store.vals.val[i]? = some slot → valOK T N slot.val)
    (plan : Item src ns.val xs x item) (kept : P e)
    (call : installOne e ns stamps refs count vs es ss v0 e0 k0 env ctx iter idx item =
      ok (out, ws, fs, ts, rest)) : rest = iter ∧ P out := by
  cases plan with
  | @val v slot ev stuck _ stored value _ =>
    unfold installOne at call
    obtain ⟨⟨dst, tail, w⟩, alloc, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, mark, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    have eq := Result.ok_injective call
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
    obtain ⟨pos, valid⟩ := F.value value (slots _ _ stored) kept alloc
    refine ⟨pos, ?_⟩
    split at mark
    · iterate 2 obtain ⟨_, _, mark⟩ := bind_eq_ok mark
      obtain ⟨_, update, mark⟩ := bind_eq_ok mark
      cases Result.ok_injective mark
      split at update
      · obtain ⟨_, _, update⟩ := bind_eq_ok update
        exact F.red update valid
      · cases Result.ok_injective update; exact valid
    · cases Result.ok_injective mark; exact valid
  | env _ _ _ plan =>
    cases plan with
    | cons =>
      unfold installOne at call
      iterate 7 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, F.keep kept rfl⟩
    | dense =>
      unfold installOne at call
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, loop, call⟩ := bind_eq_ok call
      obtain ⟨_, _, rfl, _⟩ := dense_values _ _ _ loop
      iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨rfl, F.keep kept rfl⟩
    | pruned =>
      unfold installOne at call
      iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, choice, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      refine ⟨rfl, ?_⟩
      split at choice
      · obtain ⟨⟨_, _⟩, intern, choice⟩ := bind_eq_ok choice
        cases Result.ok_injective choice
        exact F.intern intern kept
      · obtain ⟨pow, _, choice⟩ := bind_eq_ok choice
        obtain ⟨⟨_, _, _⟩, pack, choice⟩ := bind_eq_ok choice
        obtain ⟨⟨_, _⟩, sparse, choice⟩ := bind_eq_ok choice
        cases Result.ok_injective choice
        apply F.sparse sparse
        cases pow
        · iterate 2 obtain ⟨_, _, pack⟩ := bind_eq_ok pack
          cases Result.ok_injective pack
          exact F.keep kept rfl
        · obtain ⟨_, _, pack⟩ := bind_eq_ok pack
          cases Result.ok_injective pack
          exact kept
  | subst =>
    unfold installOne at call
    obtain ⟨opt, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, alloc, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨_, _⟩, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨rfl, ?_⟩
    cases opt
    · iterate 4 obtain ⟨_, _, alloc⟩ := bind_eq_ok alloc
      obtain ⟨_, put, alloc⟩ := bind_eq_ok alloc
      cases Result.ok_injective alloc
      exact F.subst put (F.keep kept rfl)
    · cases Result.ok_injective alloc; exact kept

theorem Frame.reinstall (F : Frame P T N) {plan : nbe.region.EvacPlan} {moved}
    (slots : ∀ (i : Nat) (slot : nbe.Slot), src.store.vals.val[i]? = some slot → valOK T N slot.val)
    (trace : Trace src plan.nats.val [] plan.items.val xs) (kept : P e)
    (call : nbe.region.Engine.reinstall_plan e plan = ok (moved, out)) : P out := by
  unfold nbe.region.Engine.reinstall_plan at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, init, call⟩ := bind_eq_ok call
  cases Result.ok_injective init
  obtain ⟨_, enumerate, call⟩ := bind_eq_ok call
  cases Result.ok_injective enumerate
  obtain ⟨⟨_, _⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, valid⟩ := install_induction (fun _ en _ _ _ => P en)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h witness _ step => F.item slots witness h step)
    _ _ _ _ _ _ loop [] xs trace rfl kept
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, marked, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact F.stamp marked valid

theorem Frame.transfer (F : Frame P T N) {frame live resume moved}
    (call : nbe.region.Engine.transfer_region e frame live resume = ok (moved, out))
    (kept : P e) : P out := by
  unfold nbe.region.Engine.transfer_region at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _, _⟩, _, call⟩ := bind_eq_ok call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨plan, build, call⟩ := bind_eq_ok call
  obtain ⟨_, cut, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, plan'⟩, openFrame, call⟩ := bind_eq_ok call
  have same : plan' = plan := by
    cases resume
    · exact (Prod.mk.inj (Result.ok_injective openFrame)).2.symm
    · iterate 4 obtain ⟨_, _, openFrame⟩ := bind_eq_ok openFrame
      exact (Prod.mk.inj (Result.ok_injective openFrame)).2.symm
  subst plan'
  obtain ⟨⟨_, copied⟩, install, call⟩ := bind_eq_ok call
  obtain ⟨_, trace, _, _⟩ := evacuate_trace build
  have valid : P copied := by
    refine F.reinstall ?_ trace ?_ install
    · exact fun i slot read => F.slot kept read
    · exact F.keep (F.cut cut (F.keep kept rfl)) rfl
  obtain ⟨⟨store, _⟩, pins, call⟩ := bind_eq_ok call
  have eq : store = copied.s := by
    split at pins
    · exact (Prod.mk.inj (Result.ok_injective pins)).1.symm
    · iterate 3 obtain ⟨_, _, pins⟩ := bind_eq_ok pins
      obtain ⟨⟨_, _⟩, loop, pins⟩ := bind_eq_ok pins
      cases Result.ok_injective pins
      exact (pins_loop _ _ _ _ _ loop).1
  subst store
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, whnf, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, unfolded, call⟩ := bind_eq_ok call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact F.unfolded unfolded (F.whnf whnf (F.keep valid rfl))

theorem truncate_slots {frame} {V : nbe.Val → Prop}
    (call : nbe.region.Engine.truncate_to_frame e frame = ok out)
    (slots : ∀ (i : Nat) (s : nbe.Slot), e.s.vals.val[i]? = some s → V s.val) :
    fields out = fields { e with s := { e.s with vals := out.s.vals } } ∧
    ∀ (i : Nat) (s : nbe.Slot), out.s.vals.val[i]? = some s → V s.val := by
  unfold nbe.region.Engine.truncate_to_frame at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, cut, call⟩ := bind_eq_ok call
  iterate 6 obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold alloc.vec.Vec.truncate at cut
  cases Result.ok_injective cut
  refine ⟨rfl, ?_⟩
  intro i s read
  simp only [alloc.vec.Vec.from_val, List.getElem?_take] at read
  split at read
  · exact slots i s read
  · cases read

end Layered.Stateful.RegionBounds

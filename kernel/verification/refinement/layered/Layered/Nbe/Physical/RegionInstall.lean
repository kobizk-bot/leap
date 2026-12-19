import Layered.Nbe.Physical.RegionWork

/-! # Installing the copy plan

At the start of each iteration the cursor is the length of the source
prefix. Only this prefix may be used for a dependency lookup. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

abbrev Cursor := core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter nbe.region.EvacItem)

theorem cursor_step {iter next : Cursor} {item}
    (call : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorVecIntoIter nbe.region.EvacItem) iter = ok (item, next)) :
    (iter.iter.val = [] ∧ item = none) ∨
    (∃ head, iter.iter.val = head :: next.iter.val ∧ item = some (iter.count, head) ∧
      next.count.val = iter.count.val + 1) := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at call
  dsimp only [core.iter.traits.iterator.IteratorVecIntoIter] at call
  obtain ⟨⟨_, _⟩, read, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at read
  split at read
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
    cases Result.ok_injective call
    exact .inl ⟨by assumption, rfl⟩
  · rename_i head tail cons
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective read)
    obtain ⟨cnt, inc, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine .inr ⟨head, by simpa only [alloc.vec.Vec.from_val] using cons, rfl, ?_⟩
    have add : UScalar.add iter.count 1#usize = ok cnt := inc
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at add
    split at add
    · cases Result.ok_injective add; rfl
    · simp at add

theorem Trace.advance {src ns xs ys} {iter next : Cursor} {idx item}
    (tr : Trace src ns xs iter.iter.val ys) (position : iter.count.val = xs.length)
    (call : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorVecIntoIter nbe.region.EvacItem) iter =
        ok (some (idx, item), next)) :
    idx.val = xs.length ∧ ∃ x, Item src ns xs x item ∧
      Trace src ns (xs ++ [x]) next.iter.val ys ∧ next.count.val = (xs ++ [x]).length := by
  rcases cursor_step call with ⟨_, impossible⟩ | ⟨head, cons, eq, inc⟩
  · cases impossible
  cases eq
  rw [cons] at tr
  cases tr with
  | step h rest => exact ⟨position, _, h, rest, by simp [inc, position]⟩

theorem Trace.finish {src ns xs ys} {iter next : Cursor}
    (tr : Trace src ns xs iter.iter.val ys)
    (call : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorVecIntoIter nbe.region.EvacItem) iter = ok (none, next)) :
    xs = ys := by
  rcases cursor_step call with ⟨empty, _⟩ | ⟨_, _, impossible, _⟩
  · rw [empty] at tr
    cases tr
    rfl
  · cases impossible

def ReadVal (out : alloc.vec.Vec nbe.V) (ref : nbe.region.ValRef) (w : nbe.V) : Prop :=
  (match ref with
    | .Pre x => ok x
    | .Plan i => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.V) out i) = ok w

theorem ReadVal.resolve {out ref w} (read : ReadVal out ref w) :
    Resolved (alloc.vec.Vec.deref out) ref w := by
  cases ref with
  | Pre => exact Result.ok_injective read
  | Plan =>
    unfold ReadVal at read
    simpa [Resolved, alloc.vec.Vec.deref] using vec_index read

theorem Installed.resolve_val {xs copy out} {v w mark ref}
    (installed : Installed xs ValueAt copy out)
    (pre : ∀ x, UScalar.cast .Usize x < mark → copy x x)
    (plan : Planned mark (ValueAt xs) v ref) (read : ReadVal out ref w) :
    copy v w :=
  by
    refine planned_resolved (installed := alloc.vec.Vec.deref out) pre ?_ plan read.resolve
    intro _ _ _ a b
    exact installed.read a (by simpa [alloc.vec.Vec.deref] using b)

/-- Installing dense cells appends the resolved handles in order. -/
theorem dense_values {v v1 v2 i new_vals new_envs new_substs idx e1 idx1 len subst len1 subst1
    sb start v3 ei i1 e2 c} :
    ∀ iter e out,
      nbe.region.Engine.reinstall_plan_loop0_loop0 iter e v v1 v2 i new_vals new_envs new_substs idx
        e1 idx1 len subst len1 subst1 sb start v3 ei i1 e2 c = ok out →
      ∃ vs cells, out = { e with s := { e.s with frame_values := cells } } ∧
        cells.val = e.s.frame_values.val ++ vs ∧
        List.Forall₂ (Resolved (alloc.vec.Vec.deref new_vals)) iter.val vs := by
  partial_induct nbe.region.Engine.reinstall_plan_loop0_loop0
  intro loop ih iter e out call
  dsimp only at call
  obtain ⟨⟨_, _⟩, step, call⟩ := bind_eq_ok call
  unfold alloc.vec.into_iter.IteratorIntoIter.next at step
  split at step
  · rename_i empty
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective call
    rw [empty]
    exact ⟨[], e.s.frame_values, rfl, (List.append_nil _).symm, .nil⟩
  · rename_i ref tail cons
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨val, read, call⟩ := bind_eq_ok call
    obtain ⟨_, push, call⟩ := bind_eq_ok call
    obtain ⟨vs, cells, eq, appended, refs⟩ := ih _ _ _ call
    rw [cons]
    refine ⟨val :: vs, cells, eq, ?_, .cons (ReadVal.resolve (ref := ref) read) ?_⟩
    · dsimp only at appended
      rw [appended, vec_push push, List.append_assoc]
      rfl
    · simpa only [alloc.vec.Vec.from_val] using refs

/- Select one insertion from the successful iterator arm of the generated
loop. The cursor argument is the tail returned by next. -/
open Lean Meta Elab Term in
local elab "install_item_body" : term => do
  let c ← getConstInfo ``nbe.region.Engine.reinstall_plan_loop0.eq_def
  forallTelescope c.type fun xs t => do
    let body := t.appArg!.consumeMData.appArg!.consumeMData.appArg!
    lambdaTelescope body fun ys first => do
      lambdaTelescope first.consumeMData.appArg! fun _ pair => do
        lambdaTelescope pair.consumeMData.appFn!.appArg! fun zs branch => do
          unless branch.consumeMData.isAppOf ``Aeneas.Std.bind do throwError "expected insertion"
          let call := branch.consumeMData.appFn!.appArg!
          let args := xs.extract 1 xs.size ++ ys.extract 1 ys.size ++ zs
          mkLambdaFVars (args.filter fun x => call.containsFVar x.fvarId!) call

noncomputable def installOne := install_item_body

/-- Induct over successful installations in source order. The step has
access to exactly the witnesses accumulated before its own index. -/
theorem install_induction {src : Input} {ns : alloc.vec.Vec Payload} {stamps refs count v0 e0 k0 env ctx}
    (inv : List Source → nbe.Engine → alloc.vec.Vec nbe.V → alloc.vec.Vec nbe.EnvId →
      alloc.vec.Vec U32 → Prop)
    (step : ∀ xs x e vs es ss iter idx item f ws fs ts rest,
      inv xs e vs es ss → Item src ns.val xs x item → idx.val = xs.length →
      installOne e ns stamps refs count vs es ss v0 e0 k0 env ctx iter idx item = ok (f, ws, fs, ts, rest) →
      rest = iter ∧ inv (xs ++ [x]) f ws fs ts) :
    ∀ iter e vs es ss out,
      nbe.region.Engine.reinstall_plan_loop0 iter e ns stamps refs count vs es ss v0 e0 k0 env ctx = ok out →
      ∀ xs ys, Trace src ns.val xs iter.iter.val ys → iter.count.val = xs.length →
      inv xs e vs es ss → ∃ fs ts, inv ys out.1 out.2 fs ts := by
  partial_induct nbe.region.Engine.reinstall_plan_loop0
  intro loop ih iter e vs es ss out call xs ys tr position valid
  dsimp only at call
  obtain ⟨⟨opt, tail⟩, read, call⟩ := bind_eq_ok call
  cases opt with
  | none =>
    cases Result.ok_injective call
    cases tr.finish read
    exact ⟨es, ss, valid⟩
  | some p =>
    obtain ⟨idx, item⟩ := p
    obtain ⟨pos, x, source, remaining, next⟩ := tr.advance position read
    obtain ⟨⟨f, ws, fs, ts, rest⟩, inserted, resume⟩ := bind_eq_ok call
    obtain ⟨rfl, updated⟩ := step xs x e vs es ss tail idx item f ws fs ts rest valid source pos inserted
    exact ih _ _ _ _ _ _ resume _ _ remaining next updated

end Layered.Nbe.Physical.Region

import Layered.Nbe.Physical.RegionCopy
import Layered.Nbe.Physical.RegionBinders
import Layered.Nbe.Physical.SlotShapes

/-! # Reinstalling a value from the copy plan -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

/- Isolate the allocation inside the value arm. Its result is followed by
an optional STUCK mark and the write to the output vector. -/
open Lean Meta Elab Term in
local elab "install_value_body" : term => do
  let c ← getConstInfo ``installOne
  lambdaTelescope c.value! fun xs body => do
    let arms := body.consumeMData.getAppArgs
    unless arms.size == 7 do throwError "expected five copy plan arms, found {arms.size} arguments"
    lambdaTelescope arms[6]! fun ys branch => do
      let code := branch.consumeMData.appFn!.appArg!
      mkLambdaFVars ((xs ++ ys).filter fun x => code.containsFVar x.fvarId!) code

noncomputable def installValue := install_value_body

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H J : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}
  {ns : alloc.vec.Vec Payload} {iter rest : Cursor} {v w : U32}

def ValResult (W : World) (Δ : Ctx) (old en : nbe.Engine) (G H : Ghost)
    (v : U32) (iter : Cursor) (out : nbe.Engine) (rest : Cursor) (w : U32) : Prop :=
  rest = iter ∧ out.first_trial_env = en.first_trial_env ∧
    ∃ J, EnginePost W H Δ en out J ∧ CopiedVal (EngineRd old) (EngineRd out) G J v w

theorem mark_stuck {r : U32} (valid : Inv W H Δ en)
    (code : nbe.STUCK = ok r) (call : nbe.region.Engine.set_red en v r = ok out) :
    EnginePost W H Δ en out H ∧ out.first_trial_env = en.first_trial_env := by
  cases Result.ok_injective (code.symm.trans nbe_stuck_eq)
  refine ⟨valid.recordStep call (fun _ h => False.elim (h rfl)), ?_⟩
  rcases set_red call with rfl | ⟨_, _, _, rfl⟩ <;> rfl

theorem install_sort {l : U32}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (ge : ¬ UScalar.cast .Usize v < frame.vals_mark)
    (slot : (EngineRd old).slotVal v = some (.Sort l))
    (call : installValue en ns vs es iter (.Sort l) = ok (out, rest, w)) :
    ValResult W Δ old en G H v iter out rest w := by
  have sort : rest = iter ∧ nbe.Engine.sort en l = ok (w, out) := by
    unfold installValue at call
    simp only [nbe.Engine.sort, lift, bind_ok] at call ⊢
    obtain ⟨hit, get, call⟩ := bind_eq_ok call
    rw [get, bind_ok]
    cases hit with
    | some x =>
      cases Result.ok_injective call
      exact ⟨rfl, rfl⟩
    | none =>
      obtain ⟨⟨_, tmp⟩, push, call⟩ := bind_eq_ok call
      obtain ⟨_, insert, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      refine ⟨rfl, ?_⟩
      rw [push, bind_ok]
      change Aeneas.Std.bind (nbe.region.Engine.insert_sort tmp (core.convert.num.FromU64U32.from l) w)
        (fun e => ok (w, e)) = _
      rw [insert, bind_ok]
  have raw := slot
  unfold Rd.slotVal at raw
  obtain ⟨_, stored, _⟩ := Option.map_eq_some_iff.mp raw
  obtain ⟨a, read⟩ := snap.valid.valsRead _ _ stored
  obtain ⟨u, rfl, level⟩ := read.sort_shape slot
  obtain ⟨J, post, result, origin⟩ :=
    state.post.inv.of_sort (state.post.ext.lvl (snap.level _ _ level)) sort.2
  exact ⟨sort.1, by rw [(sort_engine_eq sort.2).1], J, post,
    origin.trans (snap.scalars v _ ge slot trivial).symm, .sort u, read, result⟩

theorem install_str {id : U32}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (ge : ¬ UScalar.cast .Usize v < frame.vals_mark)
    (slot : (EngineRd old).slotVal v = some (.Str id))
    (call : installValue en ns vs es iter (.Str id) = ok (out, rest, w)) :
    ValResult W Δ old en G H v iter out rest w := by
  have origin := snap.scalars v _ ge slot trivial
  obtain ⟨s, node⟩ := snap.valid.extra.valsStr v id slot
  have valid := state.post.inv
  unfold installValue at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    have lookup : LiteralEntry W (EngineRd en) id w ∧ H.handles.val w = .independent := by
      rcases lookup_literal_mem get with mem | ⟨f, active, mem⟩
      · exact ⟨valid.cache.literals id w mem, valid.cache.literalsOrigin id w mem⟩
      · exact (valid.intern f active).literals id w mem
    obtain ⟨entry, eq⟩ := lookup
    rcases entry with ⟨_, other, _⟩ | ⟨_, _, read⟩
    · cases Option.some.inj (node.symm.trans other)
    exact ⟨rfl, rfl, H, .refl valid, eq.trans origin.symm, .str id, .str slot, read⟩
  | none =>
    obtain ⟨⟨_, _⟩, push, call⟩ := bind_eq_ok call
    obtain ⟨_, insert, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨J, _, post, read, kind, eq⟩ := valid.literalStr node push insert
    rcases kind with ⟨_, other, _⟩ | ⟨_, _, rfl⟩
    · cases Option.some.inj (node.symm.trans other)
    exact ⟨rfl, by rw [(literal_engine_eq insert).1, (push_spec push).2.2.2.1], J,
      post, eq.trans origin.symm, .str id, .str slot, read⟩

theorem finish_value {stuck : Bool} {dst : nbe.Engine} {w' : U32}
    (result : ValResult W Δ old en G H v iter out rest w)
    (call : (if stuck then do
      let i ← lift (UScalar.cast .Usize w)
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Slot) out.s.vals i
      let e ← if s.red = nbe.NONE then do
        let r ← nbe.STUCK
        nbe.region.Engine.set_red out w r
      else ok out
      ok (e, w)
      else ok (out, w)) = ok (dst, w')) :
    ValResult W Δ old en G H v iter dst rest w' := by
  cases stuck with
  | false => cases Result.ok_injective call; exact result
  | true =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, red, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    split at red
    · obtain ⟨_, code, red⟩ := bind_eq_ok red
      obtain ⟨cursor, trial, J, post, copy⟩ := result
      obtain ⟨next, same⟩ := mark_stuck post.inv code red
      exact ⟨cursor, same.trans trial, J, post.trans next, copy.mono next.ext next.ghost⟩
    · cases Result.ok_injective red; exact result

theorem value_step {v0 e0 k0 env ctx stamps refs count item slot stuck} {idx : Usize}
    {ws fs ts : alloc.vec.Vec U32}
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (position : idx.val = xs.length)
    (call : installOne en ns stamps refs count vs es ss v0 e0 k0 env ctx iter idx
      (.Val item stuck) = ok (out, ws, fs, ts, rest))
    (allocate : ∀ t tail y, installValue en ns vs es iter item = ok (t, tail, y) →
      ValResult W Δ old en G H slot iter t tail y) :
    rest = iter ∧ ∃ J, CursorOK W Δ old start G (xs ++ [.value slot]) out J ws fs ts := by
  unfold installOne at call
  obtain ⟨⟨t, tail, y⟩, alloc, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, red, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, write, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨eq, trial, J, post, copy⟩ := finish_value (stuck := stuck) (allocate t rest y alloc) red
  exact ⟨eq, J, (state.advance post trial).value position write copy⟩

end Layered.Nbe.Physical.Region

import Layered.Nbe.Physical.RegionWhnfExit
import Layered.Nbe.Physical.RegionConvExit

/-! # Entry and return of the two walks -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {G : Ghost} {en out : nbe.Engine}

theorem whnf_inner {loop} (spec : WhnfWalkLoop0Spec W loop) :
    WhnfWalkInnerSpec W (nbe.Engine.whnf_walk_inner_open loop) := by
  intro G Δ en v scan trail slot hd sp a result inv hit neutral read below allows steps call
  exact spec (initial := G) (start := en) (owned := false) (.refl inv : EnginePost W G Δ en en G)
    hit neutral read below allows (ReadsVal.isSome read) steps
    (v0 := v) (scanning := scan) (entry := alloc.vec.Vec.len en.s.vals)
    (power := 1#usize) (steps := 0#usize) (e1 := en.env) (c1 := en.context) call

theorem conv_inner {loop} (spec : ConvLoop0Spec W loop) :
    ConvInnerSpec W (nbe.Engine.conv_inner_open loop) := by
  intro G Δ en x y eager visited a b result inv left right lo hi useX useY seen call
  exact spec (initial := G) (start := en) (owned := false) (unfolded := false) (.refl inv : EnginePost W G Δ en en G)
    left right lo hi useX useY seen (entry := alloc.vec.Vec.len en.s.vals) (e := en.env)
    (c := en.context) (eager := eager) call

theorem hints {trail : WhnfTrail} {s : Slice nbe.V} {v : nbe.V} {a : CVal} {it}
    (inv : Inv W G Δ en) (steps : TrailOK W G en v a trail.data.val)
    (part : smallvec.SmallVec.Insts.CoreOpsIndexIndex.index (ArrayT8.Insts.SmallvecArray nbe.V)
      (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V) trail { «end» := 16#usize } = ok s)
    (iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok it)
    (call : nbe.Engine.whnf_walk_loop1 it en = ok out) :
    EnginePost W G Δ en out G := by
  cases Result.ok_injective iter
  have slice := root_slice (moved := trail.data) (n := 16#usize) part
  apply whnf_walk_loop1_spec _ _ _ call inv
  intro u mem
  change u ∈ s.val at mem
  rw [slice] at mem
  obtain ⟨_, _, _, _, _, _, read, _⟩ := steps u (List.mem_of_mem_take mem)
  exact ReadsVal.isSome read

theorem whnf_walk {inner} (spec : WhnfWalkInnerSpec W inner) :
    WhnfWalkSpec W (nbe.Engine.whnf_walk_open inner) := by
  intro G Δ en out v scan slot hd sp a answer inv hit neutral read below allows call
  unfold nbe.Engine.whnf_walk_open at call
  obtain ⟨track, _, call⟩ := bind_eq_ok call
  obtain ⟨trail, empty, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, old, owned, nodes⟩, run, call⟩ := bind_eq_ok call
  have walk := spec inv hit neutral read below allows (trail := trail)
    (by cases Result.ok_injective empty; exact fun _ mem => nomatch mem) run
  cases owned with
  | true =>
    obtain ⟨_, slice, call⟩ := bind_eq_ok call
    cases Result.ok_injective slice
    exact exit_whnf walk rfl call
  | false =>
    obtain ⟨H, state, _, resultOK⟩ := walk
    have post : EnginePost W G Δ en old H := state
    cases result with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨H, post, resultOK⟩
    | Ok val =>
      obtain ⟨b, target, scope, use, ev, steps⟩ := resultOK
      suffices answer = .Ok val ∧ EnginePost W H Δ old out H by
        obtain ⟨rfl, done⟩ := this
        exact ⟨H, post.trans done, b, target.mono done.ext, scope, use, ev⟩
      cases scan with
      | true =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
        exact ⟨rfl, .refl post.inv⟩
      | false =>
        obtain ⟨_, iter, call⟩ := bind_eq_ok call
        cases Result.ok_injective iter
        obtain ⟨mid, stamp, call⟩ := bind_eq_ok call
        have stamped := whnf_walk_loop0_spec _ _ _ stamp post.inv target steps
        cases track with
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          exact ⟨rfl, stamped⟩
        | true =>
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          split at call
          · obtain ⟨_, part, call⟩ := bind_eq_ok call
            obtain ⟨_, iter, call⟩ := bind_eq_ok call
            obtain ⟨_, remember, call⟩ := bind_eq_ok call
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
            have root : CopiedVal (EngineRd old) (EngineRd mid) H H val val :=
              ⟨rfl, b, target, target.mono stamped.ext⟩
            have next : TrailOK W H mid val b nodes.data.val :=
              steps.checkpoint root (fun u mem => by
                obtain ⟨_, _, _, c, _, _, raw, _⟩ := steps u mem
                exact ⟨mem, rfl, c, raw, raw.mono stamped.ext⟩) stamped.ghost.locals
            exact ⟨rfl, stamped.trans (hints stamped.inv next part iter remember)⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
            exact ⟨rfl, stamped⟩

theorem conv {inner} (spec : ConvInnerSpec W inner) : ConvTypesSpec W (nbe.Engine.conv_open inner) := by
  intro G Δ en out x y a b answer inv left right lo hi useX useY call
  unfold nbe.Engine.conv_open at call
  obtain ⟨visited, empty, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨result, old, owned, pairs⟩, run, call⟩ := bind_eq_ok call
  have walk := spec inv left right lo hi useX useY (visited := visited)
    (by cases Result.ok_injective empty; exact fun _ mem => nomatch mem) run
  cases owned with
  | true =>
    obtain ⟨_, slice, call⟩ := bind_eq_ok call
    cases Result.ok_injective slice
    cases answer <;> exact exit_conv walk rfl call
  | false =>
    obtain ⟨H, state, _, resultOK⟩ := walk
    have post : EnginePost W G Δ en old H := state
    cases result with
    | Err err =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact ⟨H, post, resultOK⟩
    | Ok verdict =>
      obtain ⟨live, positive⟩ := resultOK
      obtain ⟨_, iter, call⟩ := bind_eq_ok call
      cases Result.ok_injective iter
      obtain ⟨_, publish, call⟩ := bind_eq_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      have done := conv_loop_spec post.inv live (fun yes => (positive yes).2) publish
      exact ⟨H, post.trans done, fun yes => (positive yes).1⟩

end Layered.Nbe.Physical.Region

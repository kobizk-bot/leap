import Layered.Nbe.Physical.RegionSparse
import Layered.Nbe.Physical.RegionNeutral

/-! # Environment arms of the installation loop -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss ws fs ts : alloc.vec.Vec U32}
  {ns : alloc.vec.Vec Payload} {iter rest : Cursor} {idx : Usize}
  {e f : nbe.EnvId} {node : nbe.EnvNode} {sr : nbe.region.SubstRef}
  {refs : alloc.vec.Vec nbe.region.ValRef}

def readSubst (ss : alloc.vec.Vec U32) (sr : nbe.region.SubstRef) : Result U32 :=
  match sr with
  | .None => ok nbe.NONE
  | .Pre x => ok x
  | .Plan i => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ss i

theorem CursorOK.resolveSubst {k l : U32}
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (snap : Snapshot W Δ old start G frame)
    (plan : PlannedSubst frame.substs_mark xs k sr) (read : readSubst ss sr = ok l) :
    CopiedSubst (EngineRd old) (EngineRd en) k l :=
  state.substs.resolve_subst .none (fun _ lt => (snap.substs _ lt).mono state.post.ext) plan
    (by cases sr <;> exact read)

theorem CursorOK.resolveDense {original resolved : List nbe.V}
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (snap : Snapshot W Δ old start G frame)
    (plan : List.Forall₂ (Planned frame.vals_mark (ValueAt xs)) original refs.val)
    (read : List.Forall₂ (Resolved (alloc.vec.Vec.deref vs)) refs.val resolved) :
    List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) original resolved :=
  resolve_ordered (fun _ lt => (snap.vals _ lt).mono state.post.ext state.post.ghost)
    (fun _ _ _ src hit => state.vals.read src (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using hit)) plan read

theorem CursorOK.finishEnv {prev back}
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (position : idx.val = xs.length)
    (write : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) es idx =
      ok (prev, back)) (allocated : NodeResult W Δ old en out G H e f) :
    ∃ J, CursorOK W Δ old start G (xs ++ [.environment e]) out J vs (back f) ss := by
  obtain ⟨J, post, trial, copy⟩ := allocated
  exact ⟨J, (state.advance post trial).environment position write copy⟩

theorem dense_step {v0 e0 k0 env ctx stamps roots count}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (stored : old.s.envs.val[e.val]? = some node)
    (plan : PlannedSubst frame.substs_mark xs node.subst sr)
    (notCons : nbe.EnvNode.is_cons node = ok false)
    (dense : nbe.EnvNode.is_dense node = ok true)
    (cells : Cells (input old frame) xs node node.len refs)
    (position : idx.val = xs.length)
    (call : installOne en ns stamps roots count vs es ss v0 e0 k0 env ctx iter idx
      (.EnvDense node.len sr refs) = ok (out, ws, fs, ts, rest)) :
    rest = iter ∧ ∃ J, CursorOK W Δ old start G (xs ++ [.environment e]) out J ws fs ts := by
  have kind := (env_node_is_dense_spec dense).symm
  have frameWordNe := of_decide_eq_false (env_node_is_cons_spec notCons).symm
  obtain ⟨values, planned, length, packed⟩ := cells.dense kind
  unfold installOne at call
  obtain ⟨sb, read, call⟩ := bind_eq_ok call
  obtain ⟨pos, loc, call⟩ := bind_eq_ok call
  obtain ⟨_, init, call⟩ := bind_eq_ok call
  cases Result.ok_injective init
  obtain ⟨_, loop, call⟩ := bind_eq_ok call
  obtain ⟨ys, buf, rfl, append, resolved⟩ := dense_values _ _ _ loop
  obtain ⟨_, fresh, call⟩ := bind_eq_ok call
  rw [env_dense_val, bind_ok] at call
  obtain ⟨_, link, call⟩ := bind_eq_ok call
  cases Result.ok_injective link
  obtain ⟨_, push, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, write, call⟩ := bind_eq_ok call
  have eq := Result.ok_injective call
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  have copies := state.resolveDense (refs := refs) snap planned resolved
  refine ⟨rfl, state.finishEnv position write ?_⟩
  exact dense_alloc (node := ⟨nbe.ROOT, 0#u32, node.len, sb, pos ||| DENSE_FRAME_MASK, nbe.ROOT,
      scope_backend.ALL_VARIABLES⟩) (a := Rd.EnvCore.ofNode node) snap.valid state.post.inv
    (by simp [Rd.envAt, stored]) frameWordNe kind rfl rfl
    (state.resolveSubst snap plan read) length packed copies loc append rfl fresh push

theorem cons_step {v0 e0 k0 env ctx stamps roots count er vr}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (stored : old.s.envs.val[e.val]? = some node)
    (plan : PlannedSubst frame.substs_mark xs node.subst sr)
    (kind : nbe.EnvNode.is_cons node = ok true)
    (parent : PlannedEnv frame.envs_mark xs node.parent er)
    (value : Planned frame.vals_mark (ValueAt xs) node.value vr)
    (position : idx.val = xs.length)
    (call : installOne en ns stamps roots count vs es ss v0 e0 k0 env ctx iter idx
      (.EnvCons er vr node.len sr) = ok (out, ws, fs, ts, rest)) :
    rest = iter ∧ ∃ J, CursorOK W Δ old start G (xs ++ [.environment e]) out J ws fs ts := by
  unfold installOne at call
  obtain ⟨p, readP, call⟩ := bind_eq_ok call
  obtain ⟨v, readV, call⟩ := bind_eq_ok call
  obtain ⟨sb, readS, call⟩ := bind_eq_ok call
  obtain ⟨_, fresh, call⟩ := bind_eq_ok call
  obtain ⟨_, cast, call⟩ := bind_eq_ok call
  cases Result.ok_injective cast
  obtain ⟨n, get, call⟩ := bind_eq_ok call
  obtain ⟨_, test, call⟩ := bind_eq_ok call
  obtain ⟨⟨m, base⟩, choose, call⟩ := bind_eq_ok call
  obtain ⟨_, shift, call⟩ := bind_eq_ok call
  obtain ⟨presence, _, call⟩ := bind_eq_ok call
  obtain ⟨_, push, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, write, call⟩ := bind_eq_ok call
  have eq := Result.ok_injective call
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  have hit := vec_index get
  rw [cast_u32_usize_val] at hit
  obtain ⟨_, link⟩ := base_of_cons (p := p) (m := m) (base := base) test choose
  refine ⟨rfl, state.finishEnv position write ?_⟩
  exact cons_alloc (node := ⟨p, v, node.len, sb, base, nbe.ROOT, presence⟩)
    (a := Rd.EnvCore.ofNode node) (b := Rd.EnvCore.ofNode n) snap.valid state.post.inv
    (by simp [Rd.envAt, stored]) (of_decide_eq_true (env_node_is_cons_spec kind).symm)
    rfl rfl (state.resolveFrame snap parent readP) (by simp [Rd.envAt, hit]) link
    (state.resolveVal snap value readV) (state.resolveSubst snap plan readS) fresh push

theorem pruned_step {v0 e0 k0 env ctx stamps roots count er} {indexed : Bool}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (stored : old.s.envs.val[e.val]? = some node)
    (plan : PlannedSubst frame.substs_mark xs node.subst sr)
    (notCons : nbe.EnvNode.is_cons node = ok false)
    (sparse : nbe.EnvNode.is_dense node = ok false)
    (parent : PlannedEnv frame.envs_mark xs node.parent er)
    (cells : SparseCells (input old frame) xs node refs)
    (keyed : indexed = true → EnvIndexHas frame.scratch.frame_ids e)
    (position : idx.val = xs.length)
    (call : installOne en ns stamps roots count vs es ss v0 e0 k0 env ctx iter idx
      (.EnvPruned indexed er node.len sr node.presence refs) = ok (out, ws, fs, ts, rest)) :
    rest = iter ∧ ∃ J, CursorOK W Δ old start G (xs ++ [.environment e]) out J ws fs ts := by
  have kind := (env_node_is_dense_spec sparse).symm
  have frameWordNe := of_decide_eq_false (env_node_is_cons_spec notCons).symm
  obtain ⟨values, planned, captured⟩ := cells.unpack (R := EngineRd old) rfl frameWordNe kind
  unfold installOne at call
  obtain ⟨p, readP, call⟩ := bind_eq_ok call
  obtain ⟨sb, readS, call⟩ := bind_eq_ok call
  obtain ⟨resolved, readV, call⟩ := bind_eq_ok call
  obtain ⟨⟨dst, f⟩, branch, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, write, call⟩ := bind_eq_ok call
  have eq := Result.ok_injective call
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := eq
  have par := state.resolveFrame snap parent readP
  have subst := state.resolveSubst snap plan readS
  have copies := state.resolveArgs (refs := refs) snap planned readV
  have src : (EngineRd old).envAt e = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, stored]
  refine ⟨rfl, state.finishEnv position write ?_⟩
  cases indexed with
  | true =>
    obtain ⟨⟨_, _⟩, intern, branch⟩ := bind_eq_ok branch
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective branch)
    have entry := (snap.valid.intern frame snap.active).frameIds e (keyed rfl)
    have canonical := Canonical.of_entry entry src captured
    have nonempty : 0 < en.s.envs.val.length := by
      obtain ⟨_, _, _, read⟩ := par.env
      obtain ⟨_, get, _⟩ := read.node
      obtain ⟨_, atP, _⟩ := Option.map_eq_some_iff.mp get
      exact Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp atP).1
    exact canonical.install (values := alloc.vec.Vec.deref resolved) snap.valid state.post.inv
      nonempty subst (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using copies) intern
  | false =>
    have copy : SparseCopy W Δ old en G H e (Rd.EnvCore.ofNode node) p sb values resolved.val :=
      ⟨snap.valid, state.post.inv, src, frameWordNe, kind, par, subst, captured, copies⟩
    obtain ⟨pow, test, branch⟩ := bind_eq_ok branch
    obtain ⟨⟨_, _, _⟩, choice, branch⟩ := bind_eq_ok branch
    obtain ⟨⟨_, _⟩, sparseCall, branch⟩ := bind_eq_ok branch
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective branch)
    cases pow with
    | true =>
      obtain ⟨_, read, choice⟩ := bind_eq_ok choice
      cases Result.ok_injective choice
      exact copy.inline (values := resolved) test read sparseCall
    | false =>
      obtain ⟨_, loc, choice⟩ := bind_eq_ok choice
      obtain ⟨_, append, choice⟩ := bind_eq_ok choice
      cases Result.ok_injective choice
      have pushed := vec_extend_from_slice_v append
      simp only [alloc.vec.Vec.deref, Slice.from_val] at pushed
      exact copy.packed test loc pushed sparseCall

end Layered.Nbe.Physical.Region

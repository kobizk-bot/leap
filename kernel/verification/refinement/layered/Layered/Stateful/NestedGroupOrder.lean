import Layered.Stateful.InductiveZeroRank
import Layered.Stateful.PackedPhys
import LeapRefinement.Levels.Universe

/-! The group-order queue emits distinct, in-range group indices. Its counters account
for the user entries that remain to be visited, including repeated dependencies. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Models Layered.Terms Layered.Check
open Layered.Nbe (vec_index vec_index_mut_val vec_push)

namespace Layered.Stateful

local macro "run_norm " h:ident : tactic =>
  `(tactic| repeat' first
    | rw [Aeneas.Std.bind_assoc] at $h:ident
    | rw [bind_assoc_eq] at $h:ident
    | rw [bind_ok] at $h:ident
    | rw [bind_tc_ok] at $h:ident
    | dsimp only at $h:ident)

local macro "assoc_run " h:ident : tactic =>
  `(tactic| repeat' first
    | rw [Aeneas.Std.bind_assoc] at $h:ident
    | rw [bind_assoc_eq] at $h:ident)

private abbrev GroupOrderVec := alloc.vec.Vec Usize
private abbrev GroupUsers := alloc.vec.Vec GroupOrderVec
private abbrev GroupIndexMap := std.collections.hash.map.HashMap U32 Usize
  rustc_hash.FxBuildHasher alloc.alloc.Global

private theorem groupCount_set {xs : List (List Usize)} {i : Nat} {old new : List Usize}
    (read : xs[i]? = some old) (g : Usize) :
    (xs.set i new).flatten.count g + old.count g = xs.flatten.count g + new.count g := by
  induction xs generalizing i with
  | nil => simp at read
  | cons first tail ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at read
      subst first
      simp only [List.set_cons_zero, List.flatten_cons, List.count_append]
      omega
    | succ i =>
      have step := ih (by simpa using read)
      simp only [List.set_cons_succ, List.flatten_cons, List.count_append]
      omega

/-- Before the queue is seeded, each counter equals the number of incoming user entries. -/
private def groupCounters (ngroups : Usize) (waiting : GroupOrderVec) (users : GroupUsers) : Prop :=
  waiting.val.length = ngroups.val ∧
    ∀ g count, waiting.val[g.val]? = some count →
      count.val = (users.val.map (·.val)).flatten.count g

private theorem groupCounters_add {ngroups source dest before after previous : Usize}
    {waiting : GroupOrderVec} {users : GroupUsers} {row row' : GroupOrderVec}
    {waitBack : Usize → GroupOrderVec} {usersBack : GroupOrderVec → GroupUsers}
    (counts : groupCounters ngroups waiting users)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) waiting source = .ok before)
    (added : Usize.checked_add before 1#usize = some after)
    (wrote : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) waiting source =
      .ok (previous, waitBack))
    (userWrite : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GroupOrderVec) users dest =
      .ok (row, usersBack))
    (push : alloc.vec.Vec.push row source = .ok row') :
    groupCounters ngroups (waitBack after) (usersBack row') := by
  obtain ⟨_, waitSet⟩ := vec_index_mut_val wrote
  obtain ⟨userRead, userSet⟩ := vec_index_mut_val userWrite
  have waitRead := vec_index read
  have waitBound := (List.getElem?_eq_some_iff.mp waitRead).1
  have userRead' : (users.val.map (·.val))[dest.val]? = some row.val := by
    simp [List.getElem?_map, userRead]
  have addedVal := usize_checked_add_some added
  refine ⟨by simpa only [waitSet, List.length_set] using counts.1, ?_⟩
  intro g count atCount
  have sumChange := groupCount_set (new := row'.val) userRead' g
  have rowChange : row'.val.count g = row.val.count g + if source = g then 1 else 0 := by
    rw [vec_push push, List.count_append]
    by_cases same : source = g <;> simp [same]
  rw [waitSet] at atCount
  rw [userSet, List.map_set]
  by_cases same : g = source
  · subst g
    rw [List.getElem?_set_self waitBound] at atCount
    cases Option.some.inj atCount
    have old := counts.2 source before waitRead
    simp at rowChange
    change after.val = _
    have one : (1#usize : Usize).val = 1 := rfl
    omega
  · rw [List.getElem?_set_ne (by
      intro vals
      exact (Ne.symm same) (UScalar.eq_of_val_eq vals))] at atCount
    have old := counts.2 g count atCount
    simp [Ne.symm same] at rowChange
    omega

private def groupQueue (waiting order : GroupOrderVec) : Prop :=
  order.val.Nodup ∧ ∀ g ∈ order.val, waiting.val[g.val]? = some 0#usize

private theorem groupQueue_push {waiting order order' : GroupOrderVec} {g : Usize}
    (queue : groupQueue waiting order) (fresh : g ∉ order.val)
    (ready : waiting.val[g.val]? = some 0#usize) (push : alloc.vec.Vec.push order g = .ok order') :
    groupQueue waiting order' := by
  rw [groupQueue, vec_push push]
  refine ⟨List.nodup_append.mpr ⟨queue.1, by simp, ?_⟩, ?_⟩
  · intro a ha b hb
    obtain rfl : b = g := by simpa using hb
    intro eq
    exact fresh (eq ▸ ha)
  · intro x mem
    rcases List.mem_append.mp mem with old | new
    · exact queue.2 x old
    · obtain rfl : x = g := by simpa using new
      exact ready

/-- The packed cell of a decoded term node and its `view_node` reading. -/
theorem denotes_packed_view_of_cell {sc : scope_backend.Storage} {e : U32} {nd : expr_ast.Node}
    (hpWF : ArenaWF sc.packed) (heWF : ArenaWF sc.extra)
    (hc : termCell sc e.val = some nd) :
    ∃ p, arenaCell sc.packed e.val = some p ∧
      match nd with
      | .Bound i => p.kind = .Bound ∧ p.a = i ∧ scope_backend.Storage.view_node sc e = .ok (.Bound i)
      | .Free v => p.kind = .Free ∧ p.a = v ∧ scope_backend.Storage.view_node sc e = .ok (.Free v)
      | .«Sort» l => p.kind = .Sort ∧ p.a = l ∧ scope_backend.Storage.view_node sc e = .ok (.Sort l)
      | .Const n us => p.kind = .Const ∧ p.a = n ∧
          constLevels sc p = some (UniverseArgs.toList us) ∧
          scope_backend.Storage.view_node sc e = .ok (.Const n (decide (p.b = 0#u32)))
      | .App f a => p.kind = .App ∧ p.a = f ∧ p.b = a ∧ scope_backend.Storage.view_node sc e = .ok (.App f a)
      | .Lam t b => p.kind = .Lam ∧ p.a = t ∧ p.b = b ∧ scope_backend.Storage.view_node sc e = .ok (.Lam t b)
      | .Pi t b => p.kind = .Pi ∧ p.a = t ∧ p.b = b ∧ scope_backend.Storage.view_node sc e = .ok (.Pi t b)
      | .Let t v b => p.kind = .Let ∧ scope_backend.Storage.view_node sc e = .ok (.Let t v b)
      | .Proj n i a => p.kind = .Proj ∧ scope_backend.Storage.view_node sc e = .ok (.Proj n i a)
      | .Nat n => p.kind = .Nat ∧ arenaCell sc.nats p.a.val = some n ∧
          scope_backend.Storage.view_node sc e = .ok scope_backend.NodeView.Nat
      | .Str s => p.kind = .Str ∧ arenaCell sc.strs p.a.val = some s ∧
          scope_backend.Storage.view_node sc e = .ok scope_backend.NodeView.Str := by
  rw [termCell_eq] at hc
  cases hp : arenaCell sc.packed e.val with
  | none => rw [hp] at hc; cases hc
  | some p =>
    rw [hp, Option.bind_some] at hc
    refine ⟨p, rfl, ?_⟩
    have hidx : scope_backend.Storage.packed_uncached sc (UScalar.cast .Usize e) = .ok p :=
      hpWF.packed_uncached_of_arenaCell (by simpa only [cast_usize_val] using hp)
    have hvbase : scope_backend.Storage.view_node sc e = scope_backend.Storage.view_packed sc p := by
      unfold scope_backend.Storage.view_node
      simp only [lift, bind_ok, hidx]
    unfold packedTerm at hc
    cases hk : p.kind <;> simp only [hk] at hc
    case Bound | Free | «Sort» =>
      cases hc
      refine ⟨rfl, rfl, ?_⟩
      rw [hvbase]; unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
      simp only [hk]
    case App | Lam | Pi =>
      cases hc
      refine ⟨rfl, rfl, rfl, ?_⟩
      rw [hvbase]; unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
      simp only [hk]
    case Const =>
      cases hcl : constLevels sc p with
      | none =>
        simp only [hcl, Option.bind_eq_bind] at hc
        cases hc
      | some ls =>
        simp only [hcl, Option.bind_eq_bind, Option.bind_some] at hc
        cases hua : universeArgsOfList ls with
        | none =>
          simp only [hua] at hc
          cases hc
        | some us =>
          simp only [hua, Option.bind_some] at hc
          cases hc
          refine ⟨rfl, rfl, ?_, ?_⟩
          · simp only [universeArgsOfList_toList hua]
          · rw [hvbase]; unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
            simp only [hk]
    case Let =>
      cases hex : arenaCell sc.extra p.b.val with
      | none =>
        simp only [hex, Option.bind_eq_bind] at hc
        cases hc
      | some arr =>
        simp only [hex, Option.bind_eq_bind, Option.bind_some] at hc
        cases h0 : arr.val[0]? with
        | none =>
          simp only [h0] at hc
          cases hc
        | some v =>
          simp only [h0, Option.bind_some] at hc
          cases h1 : arr.val[1]? with
          | none =>
            simp only [h1] at hc
            cases hc
          | some b =>
            simp only [h1, Option.bind_some] at hc
            cases hc
            refine ⟨rfl, ?_⟩
            rw [hvbase]
            unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
            have hidxExtra : scope_backend.Storage.extra_uncached sc (UScalar.cast .Usize p.b) = .ok arr :=
              heWF.extra_uncached_of_arenaCell (by simpa only [cast_usize_val] using hex)
            have hi0 : Array.index_usize arr 0#usize = .ok v := by
              unfold Array.index_usize
              have hq : arr[0#usize]? = some v := by simpa using h0
              rw [hq]
            have hi1 : Array.index_usize arr 1#usize = .ok b := by
              unfold Array.index_usize
              have hq : arr[1#usize]? = some b := by simpa using h1
              rw [hq]
            simp only [hk, scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once,
              lift, bind_ok, hidxExtra, hi0, hi1]
    case Proj =>
      cases hex : arenaCell sc.extra p.b.val with
      | none =>
        simp only [hex, Option.bind_eq_bind] at hc
        cases hc
      | some arr =>
        simp only [hex, Option.bind_eq_bind, Option.bind_some] at hc
        cases h0 : arr.val[0]? with
        | none =>
          simp only [h0] at hc
          cases hc
        | some n =>
          simp only [h0, Option.bind_some] at hc
          cases h1 : arr.val[1]? with
          | none =>
            simp only [h1] at hc
            cases hc
          | some k =>
            simp only [h1, Option.bind_some] at hc
            cases hc
            refine ⟨rfl, ?_⟩
            rw [hvbase]
            unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
            have hidxExtra : scope_backend.Storage.extra_uncached sc (UScalar.cast .Usize p.b) = .ok arr :=
              heWF.extra_uncached_of_arenaCell (by simpa only [cast_usize_val] using hex)
            have hi0 : Array.index_usize arr 0#usize = .ok n := by
              unfold Array.index_usize
              have hq : arr[0#usize]? = some n := by simpa using h0
              rw [hq]
            have hi1 : Array.index_usize arr 1#usize = .ok k := by
              unfold Array.index_usize
              have hq : arr[1#usize]? = some k := by simpa using h1
              rw [hq]
            simp only [hk, scope_backend.Storage.view_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once,
              lift, bind_ok, hidxExtra, hi0, hi1]
    case Nat =>
      cases hnat : arenaCell sc.nats p.a.val with
      | none =>
        simp only [hnat, Option.bind_eq_bind] at hc
        cases hc
      | some nv =>
        simp only [hnat, Option.bind_eq_bind, Option.bind_some] at hc
        cases hc
        refine ⟨rfl, rfl, ?_⟩
        rw [hvbase]; unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
        simp only [hk]
    case Str =>
      cases hstr : arenaCell sc.strs p.a.val with
      | none =>
        simp only [hstr, Option.bind_eq_bind] at hc
        cases hc
      | some sv =>
        simp only [hstr, Option.bind_eq_bind, Option.bind_some] at hc
        cases hc
        refine ⟨rfl, rfl, ?_⟩
        rw [hvbase]; unfold scope_backend.Storage.view_packed scope_backend.PackedNode.decode_view
        simp only [hk]

private theorem view_node_matches_cell {sc : scope_backend.Storage} {e : U32}
    {nv : scope_backend.NodeView}
    (hpWF : ArenaWF sc.packed) (heWF : ArenaWF sc.extra)
    (h : scope_backend.Storage.view_node sc e = .ok nv) :
    ∀ (nd : expr_ast.Node), termCell sc e.val = some nd →
    (∀ n us, nd = .Const n us → ∃ b, nv = .Const n b) ∧
    (∀ a b, nd = .App a b → nv = .App a b) ∧
    (∀ a b, nd = .Lam a b → nv = .Lam a b) ∧
    (∀ a b, nd = .Pi a b → nv = .Pi a b) ∧
    (∀ a b c, nd = .Let a b c → nv = .Let a b c) ∧
    (∀ n i a, nd = .Proj n i a → nv = .Proj n i a) := by
  intro nd hc
  have key : ∀ v, scope_backend.Storage.view_node sc e = .ok v → nv = v :=
    fun v hv => Result.ok_injective (h.symm.trans hv)
  cases nd with
  | Const n us =>
    obtain ⟨_, _, _, _, _, hv⟩ := denotes_packed_view_of_cell hpWF heWF hc
    refine ⟨fun _ _ heq => ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    cases heq
    exact ⟨_, key _ hv⟩
  | App a b =>
    obtain ⟨_, _, _, _, _, hv⟩ := denotes_packed_view_of_cell hpWF heWF hc
    refine ⟨(fun _ _ h => nomatch h), fun _ _ heq => ?_, (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    cases heq
    exact key _ hv
  | Lam a b =>
    obtain ⟨_, _, _, _, _, hv⟩ := denotes_packed_view_of_cell hpWF heWF hc
    refine ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), fun _ _ heq => ?_,
      (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    cases heq
    exact key _ hv
  | Pi a b =>
    obtain ⟨_, _, _, _, _, hv⟩ := denotes_packed_view_of_cell hpWF heWF hc
    refine ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      fun _ _ heq => ?_, (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    cases heq
    exact key _ hv
  | Let t v b =>
    obtain ⟨_, _, _, hv⟩ := denotes_packed_view_of_cell hpWF heWF hc
    refine ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), fun _ _ _ heq => ?_, (fun _ _ _ h => nomatch h)⟩
    cases heq
    exact key _ hv
  | Proj n i a =>
    obtain ⟨_, _, _, hv⟩ := denotes_packed_view_of_cell hpWF heWF hc
    refine ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h), fun _ _ _ heq => ?_⟩
    cases heq
    exact key _ hv
  | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ =>
    exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

/-- Every group emitted at index `i` of `order` already has all of its recorded dependencies
(groups `toG` whose `users[toG]` list contains it) placed at strictly earlier indices. -/
private def groupTopo (users : GroupUsers) (order : GroupOrderVec) : Prop :=
  ∀ (i : Nat) (fromG : Usize), order.val[i]? = some fromG →
    ∀ (toG : Usize) (row : GroupOrderVec), users.val[toG.val]? = some row → fromG ∈ row.val →
      ∃ j < i, order.val[j]? = some toG

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l₂, hnd, hsub => by
    obtain ⟨haNot, hxsNd⟩ := List.nodup_cons.mp hnd
    have haMem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs, x ∈ l₂.erase a := fun x hx => by
      have hne : x ≠ a := fun eq => haNot (eq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := nodup_length_le_of_subset hxsNd hsub'
    rw [List.length_erase_of_mem haMem] at hle
    have hpos : 0 < l₂.length := List.length_pos_of_mem haMem
    simp only [List.length_cons]
    omega

private theorem range_filter_getElem_length :
    ∀ (bs : List Bool),
      ((List.range bs.length).filter (fun g => bs[g]? == some true)).length = (bs.filter id).length
  | [] => rfl
  | b :: bs => by
    have hstep : List.range (b :: bs).length = 0 :: (List.range bs.length).map Nat.succ := by
      rw [List.length_cons, List.range_succ_eq_map]
    rw [hstep, List.filter_cons, List.filter_map]
    have hcomp : (fun g => (b :: bs)[g]? == some true) ∘ Nat.succ = (fun g => bs[g]? == some true) := by
      funext g; simp
    rw [hcomp]
    cases b <;> simp [range_filter_getElem_length bs]

private theorem nodup_ordinary_complete {ordinary : List Bool} {order : List Usize}
    (hnd : order.Nodup)
    (hord : ∀ x ∈ order, ordinary[x.val]? = some true)
    (hlen : (ordinary.filter id).length ≤ order.length) :
    ∀ g : Nat, ordinary[g]? = some true →
      ∃ (pos : Nat) (slot : Usize), order[pos]? = some slot ∧ slot.val = g := by
  intro g hg
  let ordIdxs := (List.range ordinary.length).filter (fun idx => ordinary[idx]? == some true)
  have hordLen : ordIdxs.length = (ordinary.filter id).length := range_filter_getElem_length ordinary
  let vals := order.map (·.val)
  have hvalsNd : vals.Nodup := hnd.map (fun _ _ h => UScalar.eq_of_val_eq h)
  have hvalsSub : ∀ x ∈ vals, x ∈ ordIdxs := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    have huOrd := hord u hu
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp huOrd).1, by simp [huOrd]⟩
  have hgMem : g ∈ ordIdxs :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp hg).1, by simp [hg]⟩
  have hgInVals : g ∈ vals := by
    by_contra hnot
    have hbig := nodup_length_le_of_subset (l₁ := g :: vals) (l₂ := ordIdxs)
      (List.nodup_cons.mpr ⟨hnot, hvalsNd⟩)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hgMem
        · exact hvalsSub x hx')
    simp only [List.length_cons, vals, List.length_map] at hbig
    omega
  obtain ⟨slot, hslotMem, hslotVal⟩ := List.mem_map.mp hgInVals
  obtain ⟨pos, hpos⟩ := List.mem_iff_getElem?.mp hslotMem
  exact ⟨pos, slot, hpos, hslotVal⟩

private theorem count_ordinary_true {ordinary : alloc.vec.Vec Bool} {out : Usize}
    {it : core.slice.iter.Iter Bool}
    {f : core.iter.adapters.filter.Filter (core.slice.iter.Iter Bool) inductive.Nested.group_order.closure}
    (hiter : core.slice.Slice.iter (alloc.vec.Vec.deref ordinary) = .ok it)
    (hfilt : core.iter.traits.iterator.Iterator.filter.default
      (core.iter.traits.iterator.IteratorSliceIter Bool)
      inductive.Nested.group_order.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0BoolBool
      it () = .ok f)
    (hcnt : core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (core.iter.traits.iterator.IteratorSliceIter Bool)
      inductive.Nested.group_order.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0BoolBool
      f = .ok out) :
    out.val = (ordinary.val.filter id).length := by
  unfold core.slice.Slice.iter at hiter
  cases Result.ok_injective hiter
  unfold core.iter.traits.iterator.Iterator.filter.default at hfilt
  cases Result.ok_injective hfilt
  have hkeep : ∀ (c : inductive.Nested.group_order.closure) (x b : Bool)
      (c' : inductive.Nested.group_order.closure),
      inductive.Nested.group_order.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0BoolBool.call_mut c x =
        .ok (b, c') → b = id x ∧ c' = c := by
    intro c x b c' h
    cases Result.ok_injective h
    exact ⟨rfl, rfl⟩
  have pops := filter_pops (it := core.iter.traits.iterator.IteratorSliceIter Bool)
    (rest := sliceRest)
    (p := inductive.Nested.group_order.closure.Insts.CoreOpsFunctionFnMutTupleShared1Shared0BoolBool)
    (q := fun _ => id) slice_pops hkeep
  have hres := countLoop_remaining pops _ 0#usize _ hcnt (by
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, sliceRest, alloc.vec.Vec.deref,
      alloc.vec.Vec.val, List.drop_zero, Slice.from_val]
    exact (List.length_filter_le _ _).trans ordinary.slice.property)
  simpa only [show (0#usize).val = 0 from rfl, Nat.zero_add, sliceRest, alloc.vec.Vec.deref,
    alloc.vec.Vec.val, List.drop_zero, Slice.from_val] using hres

private theorem has_own_prefix_inner_false (params : Slice U32) (t : term.Terms) (param : U32)
    (iter : core.slice.iter.Iter U32) (param1 head : U32) (pfx : small_args.Arguments)
    (nm : U32) (b : Bool) (s : scope_backend.Storage) (name1 : U32)
    (pfxSlice : Slice U32)
    (hderef : small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref pfx = .ok pfxSlice)
    (hlt : pfxSlice.val.length < params.val.length) :
    ∀ i out,
      inductive.Nested.has_own_prefix_loop0_loop0 params t param iter param1 head pfx nm b s name1 i = .ok out →
      i.val ≤ pfxSlice.val.length → out ≠ Slice.len pfxSlice →
      ∃ (k : Nat) (h1 : k < pfxSlice.val.length) (h2 : k < params.val.length),
        term.Terms.same_nested_key t (pfxSlice.val[k]'h1) (params.val[k]'h2) = .ok false := by
  partial_induct inductive.Nested.has_own_prefix_loop0_loop0
  intro loop ih i out run hi hne
  dsimp only at run
  rw [hderef, bind_ok] at run
  split at run
  · rename_i hltI
    have hltI' : i.val < pfxSlice.val.length := hltI
    have hltP : i.val < params.val.length := hltI'.trans hlt
    rw [bind_ok] at run
    obtain ⟨v2, hv2, run⟩ := bind_eq_ok run
    obtain ⟨v3, hv3, run⟩ := bind_eq_ok run
    have hv2Eq : v2 = pfxSlice.val[i.val]'hltI' := by
      have hg := Layered.Terms.slice_index_usize_val hv2
      rw [List.getElem?_eq_getElem hltI'] at hg
      exact (Option.some.inj hg).symm
    have hv3Eq : v3 = params.val[i.val]'hltP := by
      have hg := Layered.Terms.slice_index_usize_val hv3
      rw [List.getElem?_eq_getElem hltP] at hg
      exact (Option.some.inj hg).symm
    subst v2 v3
    obtain ⟨b1, hb1, run⟩ := bind_eq_ok run
    cases b1 with
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨i4, hadd, run⟩ := bind_eq_ok run
      have hi4 : i4.val = i.val + 1 := by
        rw [← Result.ok_injective hadd]
        exact Leap.Refinement.Models.usize_wrapping_succ_val i hltI' pfxSlice.property
      exact ih i4 out run (by omega) hne
    | false =>
      exact ⟨i.val, hltI', hltP, hb1⟩
  · rename_i hgeI
    cases Result.ok_injective run
    have hgeI' : ¬ i.val < pfxSlice.val.length := hgeI
    exact absurd (UScalar.eq_of_val_eq (by change i.val = pfxSlice.val.length; omega)) hne

private theorem has_own_prefix_false_loop (members params : Slice U32) (t : term.Terms) :
    ∀ iter,
      inductive.Nested.has_own_prefix_loop0 members params iter t = .ok false →
      ∀ param ∈ sliceRest iter,
        ∃ head pfx, term.Terms.spine t param = .ok (head, pfx) ∧
          ∀ pfxSlice nm b,
            scope_backend.Storage.view_node t.scope head = .ok (.Const nm b) →
            nm ∈ members.val →
            small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref pfx = .ok pfxSlice →
            pfxSlice.val.length < params.val.length →
            ∃ (k : Nat) (h1 : k < pfxSlice.val.length) (h2 : k < params.val.length),
              term.Terms.same_nested_key t (pfxSlice.val[k]'h1) (params.val[k]'h2) = .ok false := by
  partial_induct inductive.Nested.has_own_prefix_loop0
  intro loop ih iter run
  obtain ⟨⟨o, iter1⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨headEq, tailEq⟩ := slice_next_rest step
  cases hrest : sliceRest iter with
  | nil =>
    intro param hmem
    simp at hmem
  | cons p ps =>
    simp only [hrest, List.head?_cons, List.tail_cons] at headEq tailEq
    subst o
    obtain ⟨⟨hd, pfx0⟩, hsp, run⟩ := bind_eq_ok run
    obtain ⟨sc, hsc, run⟩ := bind_eq_ok run
    have hscEq : sc = t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsc
      exact (Result.ok_injective hsc).symm
    subst sc
    obtain ⟨nv, hnv, run⟩ := bind_eq_ok run
    have hrec : loop iter1 = .ok false := by
      obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
      cases s1 with
      | inl iter2 =>
        have heq : iter2 = iter1 := by
          cases nv with
          | Const nm bb =>
            obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
            dsimp only at hs1
            split at hs1
            · obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
              split at hs1
              · obtain ⟨i2, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨s3, _, hs1⟩ := bind_eq_ok hs1
                split at hs1
                · cases Result.ok_injective hs1
                · cases Result.ok_injective hs1; rfl
              · cases Result.ok_injective hs1; rfl
            · cases Result.ok_injective hs1; rfl
          | _ => cases Result.ok_injective hs1; rfl
        subst iter2
        dsimp only at run
        exact run
      | inr res =>
        have hfalse := Result.ok_injective run
        subst res
        exfalso
        cases nv with
        | Const nm bb =>
          obtain ⟨b1, _, hs1⟩ := bind_eq_ok hs1
          dsimp only at hs1
          split at hs1
          · obtain ⟨s2, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · obtain ⟨i2, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨s3, _, hs1⟩ := bind_eq_ok hs1
              split at hs1 <;> cases Result.ok_injective hs1
            · cases Result.ok_injective hs1
          · cases Result.ok_injective hs1
        | _ => cases Result.ok_injective hs1
    intro param hmem
    rcases List.mem_cons.mp hmem with rfl | hps
    · refine ⟨hd, pfx0, hsp, fun pfxSlice nm b hnv' hmemM hderef hlt => ?_⟩
      have hnvEq := Result.ok_injective (hnv.symm.trans hnv')
      subst nv
      obtain ⟨s1, hs1, run⟩ := bind_eq_ok run
      obtain ⟨b1, hb1, hs1⟩ := bind_eq_ok hs1
      rw [Leap.Refinement.Levels.slice_contains_u32_spec] at hb1
      cases Result.ok_injective hb1
      rw [decide_eq_true hmemM] at hs1
      simp only [↓reduceIte] at hs1
      rw [hderef, bind_ok] at hs1
      have hltU : Slice.len pfxSlice < Slice.len params := hlt
      rw [ite_eq_left hltU] at hs1
      obtain ⟨i2, hi2, hs1⟩ := bind_eq_ok hs1
      rw [bind_ok] at hs1
      by_cases hi2Eq : i2 = Slice.len pfxSlice
      · rw [ite_eq_left hi2Eq] at hs1
        cases Result.ok_injective hs1
        cases Result.ok_injective run
      · exact has_own_prefix_inner_false params t param iter1 param hd pfx0 nm b t.scope nm
          pfxSlice hderef hlt 0#usize i2 hi2 (Nat.zero_le _) hi2Eq
    · exact ih iter1 hrec param (by rw [tailEq]; exact hps)

private theorem has_own_prefix_false {t : term.Terms} {members params : Slice U32}
    (h : inductive.Nested.has_own_prefix t members params = .ok false) :
    ∀ param ∈ params.val,
      ∃ head pfx, term.Terms.spine t param = .ok (head, pfx) ∧
        ∀ pfxSlice nm b,
          scope_backend.Storage.view_node t.scope head = .ok (.Const nm b) →
          nm ∈ members.val →
          small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref pfx = .ok pfxSlice →
          pfxSlice.val.length < params.val.length →
          ∃ (k : Nat) (h1 : k < pfxSlice.val.length) (h2 : k < params.val.length),
            term.Terms.same_nested_key t (pfxSlice.val[k]'h1) (params.val[k]'h2) = .ok false := by
  unfold inductive.Nested.has_own_prefix at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have hres := has_own_prefix_false_loop members params t _ h
  simpa [sliceRest] using hres

private theorem group_seed (n : inductive.Nested) (input : parse.Input)
    (ngroups : Usize) (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool)
    (ownPrefix : Bool) (g : Usize) (waiting : GroupOrderVec) (users : GroupUsers) :
    ∀ order cursor out,
      inductive.Nested.group_order_loop0_loop1_loop0 n input ngroups groupOf ordinary
        ownPrefix g waiting users order cursor = .ok out →
      groupQueue waiting order → (∀ queued ∈ order.val, queued.val < cursor.val) →
      (∀ queued ∈ order.val, ordinary.val[queued.val]? = some true) →
      groupQueue waiting out.2.1 ∧ ∀ queued ∈ out.2.1.val, ordinary.val[queued.val]? = some true := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop0
  intro loop ih order cursor out run queued before ordOK
  dsimp only at run
  split at run
  · rename_i below
    obtain ⟨ordinary', hordRead, run⟩ := bind_eq_ok run
    have nextVal {next : Usize} (step : lift (Usize.wrapping_add cursor 1#usize) = .ok next) :
        next.val = cursor.val + 1 := by
      rw [← Result.ok_injective step]
      exact Leap.Refinement.Models.usize_wrapping_succ_val cursor (show cursor.val < ngroups.val from below) (by scalar_tac)
    have advance {next : Usize} (step : lift (Usize.wrapping_add cursor 1#usize) = .ok next) :
        ∀ x ∈ order.val, x.val < next.val := by
      intro x mem
      rw [nextVal step]
      exact (before x mem).trans (Nat.lt_succ_self _)
    split at run
    · rename_i hordTrue
      simp only [Aeneas.Std.bind_assoc] at run
      obtain ⟨count, read, run⟩ := bind_eq_ok run
      split at run
      · rename_i zero
        obtain ⟨order', append, run⟩ := bind_eq_ok run
        obtain ⟨next, step, run⟩ := bind_eq_ok run
        have notMem : cursor ∉ order.val := fun mem => (Nat.lt_irrefl _) (before _ mem)
        have eq := vec_push append
        apply ih _ _ _ run
        · exact groupQueue_push queued notMem (by simpa [zero] using vec_index read) append
        · intro x mem
          rw [eq] at mem
          rcases List.mem_append.mp mem with old | new
          · exact advance step x old
          · obtain rfl : x = cursor := by simpa using new
            rw [nextVal step]
            exact Nat.lt_succ_self _
        · intro x mem
          rw [eq] at mem
          rcases List.mem_append.mp mem with old | new
          · exact ordOK x old
          · obtain rfl : x = cursor := by simpa using new
            have hidx := vec_index hordRead
            simpa [hordTrue] using hidx
      · simp only [bind_ok] at run
        obtain ⟨next, step, run⟩ := bind_eq_ok run
        exact ih _ _ _ run queued (advance step) ordOK
    · simp only [bind_ok] at run
      obtain ⟨next, step, run⟩ := bind_eq_ok run
      exact ih _ _ _ run queued (advance step) ordOK
  · cases Result.ok_injective run
    exact ⟨queued, ordOK⟩

/-- The outstanding counter equals the multiplicity in the current iterator and the unvisited rows. -/
private def groupRemaining (waiting : GroupOrderVec) (tail : List Usize)
    (pending : List (List Usize)) : Prop :=
  ∀ g count, waiting.val[g.val]? = some count → count.val = (tail ++ pending.flatten).count g

private theorem group_decrement {waiting : GroupOrderVec} {g count : Usize}
    {rest : List Usize} {pending : List (List Usize)} {back : Usize → GroupOrderVec}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) waiting g =
      .ok (count, back))
    (current : groupRemaining waiting (g :: rest) pending) :
    0 < count.val ∧ groupRemaining (back (count.wrapping_sub 1#usize)) rest pending := by
  obtain ⟨cell, set⟩ := vec_index_mut_val read
  have bound := (List.getElem?_eq_some_iff.mp cell).1
  have positive : 0 < count.val := by
    have old := current g count cell
    simp only [List.cons_append, List.count_cons_self] at old
    omega
  refine ⟨positive, ?_⟩
  intro x value atValue
  rw [set] at atValue
  by_cases same : x = g
  · subst x
    rw [List.getElem?_set_self bound] at atValue
    rw [← Option.some.inj atValue]
    have old := current g count cell
    have sub := Leap.Refinement.Models.uscalar_wrapping_sub_val count 1#usize (by
      change 1 ≤ count.val
      omega)
    simp only [List.cons_append, List.count_cons_self] at old
    have one : (1#usize : Usize).val = 1 := rfl
    exact sub.trans (by rw [one, old]; omega)
  · rw [List.getElem?_set_ne (by
      intro vals
      exact (Ne.symm same) (UScalar.eq_of_val_eq vals))] at atValue
    have old := current x value atValue
    simpa [List.count_cons, Ne.symm same, same] using old

private theorem group_visit_users (n : inductive.Nested) (input : parse.Input) (ngroups : Usize)
    (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool)
    (g : Usize) (users : GroupUsers) (cursor pointer head : Usize) (row : GroupOrderVec)
    (pending : List (List Usize)) (baseOrder : GroupOrderVec)
    (hatHead : baseOrder.val[pointer.val]? = some head)
    (hunvis : ∀ x ∉ baseOrder.val.take pointer.val, x ≠ head →
      pending[x.val]? = (users.val[x.val]?).map (·.val)) :
    ∀ it waiting order out,
      inductive.Nested.group_order_loop0_loop1_loop1_loop0 it n input ngroups groupOf ordinary
        ownPrefix g waiting users order cursor pointer head row = .ok out →
      waiting.val.length = ngroups.val → groupQueue waiting order →
      groupRemaining waiting (sliceRest it) pending →
      (∀ x ∈ order.val, ordinary.val[x.val]? = some true) →
      (∀ x ∈ sliceRest it, ordinary.val[x.val]? = some true) →
      baseOrder.val <+: order.val →
      groupTopo users order →
      out.2.1.val.length = ngroups.val ∧ groupQueue out.2.1 out.2.2 ∧
        order.val <+: out.2.2.val ∧ groupRemaining out.2.1 List.nil pending ∧
        (∀ x ∈ out.2.2.val, ordinary.val[x.val]? = some true) ∧
        groupTopo users out.2.2 := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop1_loop0
  intro loop ih it waiting order out run size queued current ordOK restOrd hbase htopo
  obtain ⟨⟨next, nextIt⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨headEq, tailEq⟩ := slice_next_rest step
  cases rest : sliceRest it with
  | nil =>
    simp only [rest, List.head?_nil] at headEq
    subst next
    cases Result.ok_injective run
    exact ⟨size, queued, List.prefix_rfl, rest ▸ current, ordOK, htopo⟩
  | cons hit tail =>
    simp only [rest, List.head?_cons] at headEq
    subst next
    obtain ⟨⟨count, back⟩, read, run⟩ := bind_eq_ok run
    obtain ⟨nextCount, sub, run⟩ := bind_eq_ok run
    obtain ⟨check, checkRead, run⟩ := bind_eq_ok run
    have subEq : nextCount = count.wrapping_sub 1#usize := (Result.ok_injective sub).symm
    subst nextCount
    obtain ⟨positive, nextRemaining⟩ := group_decrement read (rest ▸ current)
    have notQueued : hit ∉ order.val := by
      intro mem
      have zero := queued.2 hit mem
      rw [(vec_index_mut_val read).1] at zero
      have eq := Option.some.inj zero
      rw [eq] at positive
      exact (Nat.lt_irrefl 0) positive
    have nextSize : (back (count.wrapping_sub 1#usize)).val.length = ngroups.val := by
      rw [(vec_index_mut_val read).2, List.length_set, size]
    have oldZero : ∀ x ∈ order.val,
        (back (count.wrapping_sub 1#usize)).val[x.val]? = some 0#usize := by
      intro x mem
      rw [(vec_index_mut_val read).2, List.getElem?_set_ne (by
        intro vals
        exact notQueued (UScalar.eq_of_val_eq vals ▸ mem))]
      exact queued.2 x mem
    have remaining : groupRemaining (back (count.wrapping_sub 1#usize)) (sliceRest nextIt) pending := by
      rw [tailEq, rest]
      exact nextRemaining
    have nextRestOrd : ∀ x ∈ sliceRest nextIt, ordinary.val[x.val]? = some true := by
      intro x hx
      rw [tailEq, rest] at hx
      exact restOrd x (by rw [rest]; exact List.mem_cons_of_mem _ hx)
    split at run
    · rename_i zero
      obtain ⟨order', append, run⟩ := bind_eq_ok run
      have eq := vec_push append
      have hitZero : (back (count.wrapping_sub 1#usize)).val[hit.val]? = some 0#usize := by
        simpa [zero] using vec_index checkRead
      have nextQueue := groupQueue_push ⟨queued.1, oldZero⟩ notQueued hitZero append
      have nextOrdOK : ∀ x ∈ order'.val, ordinary.val[x.val]? = some true := by
        intro x hx
        rw [eq] at hx
        rcases List.mem_append.mp hx with old | new
        · exact ordOK x old
        · obtain hxhit : x = hit := by simpa using new
          subst x
          exact restOrd hit (by rw [rest]; exact List.mem_cons_self ..)
      have prefStep : order.val <+: order'.val := ⟨[hit], eq.symm⟩
      have nextTopo : groupTopo users order' := by
        intro i fromG hi toG urow hurow hmem
        rw [eq, List.getElem?_append] at hi
        split at hi
        · rename_i hlt
          obtain ⟨j, hj, hjEq⟩ := htopo i fromG hi toG urow hurow hmem
          have hjLt : j < order.val.length := hj.trans hlt
          exact ⟨j, hj, by rw [eq, List.getElem?_append_left hjLt]; exact hjEq⟩
        · rename_i hge
          have hiEq : i = order.val.length := by
            have hle : i - order.val.length < 1 := by
              have := (List.getElem?_eq_some_iff.mp hi).1
              simp only [List.length_singleton] at this
              omega
            omega
          subst i
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst fromG
          have hptrLt : pointer.val < baseOrder.val.length := (List.getElem?_eq_some_iff.mp hatHead).1
          have hbaseLe : baseOrder.val.length ≤ order.val.length := hbase.length_le
          by_cases hto : toG = head
          · subst toG
            refine ⟨pointer.val, Nat.lt_of_lt_of_le hptrLt hbaseLe, ?_⟩
            obtain ⟨ext, hext⟩ := hbase.trans prefStep
            rw [← hext, List.getElem?_append_left hptrLt]
            exact hatHead
          · have hcntZero := nextRemaining hit 0#usize hitZero
            simp only [show (0#usize : Usize).val = 0 from rfl, List.count_append] at hcntZero
            have hpenZero : pending.flatten.count hit = 0 := by omega
            have htoIn : toG ∈ baseOrder.val.take pointer.val := by
              by_contra hnotIn
              have hpRow := hunvis toG hnotIn hto
              rw [hurow, Option.map_some] at hpRow
              have hhitFlat : hit ∈ pending.flatten :=
                List.mem_flatten.mpr ⟨urow.val, List.mem_of_getElem? hpRow, hmem⟩
              have hpos : 0 < pending.flatten.count hit := List.count_pos_iff.mpr hhitFlat
              omega
            obtain ⟨j, hjTake⟩ := List.mem_iff_getElem?.mp htoIn
            rw [List.getElem?_take] at hjTake
            split at hjTake
            · rename_i hjLtPtr
              refine ⟨j, Nat.lt_trans hjLtPtr (Nat.lt_of_lt_of_le hptrLt hbaseLe), ?_⟩
              have hjLtBase : j < baseOrder.val.length := hjLtPtr.trans hptrLt
              obtain ⟨ext, hext⟩ := hbase.trans prefStep
              rw [← hext, List.getElem?_append_left hjLtBase]
              exact hjTake
            · simp at hjTake
      obtain ⟨len, finalQueue, pref, finalCounts, finalOrd, finalTopo⟩ :=
        ih _ _ _ _ run nextSize nextQueue remaining nextOrdOK nextRestOrd (hbase.trans prefStep) nextTopo
      exact ⟨len, finalQueue, prefStep.trans pref, finalCounts, finalOrd, finalTopo⟩
    · exact ih _ _ _ _ run nextSize ⟨queued.1, oldZero⟩ remaining ordOK nextRestOrd hbase htopo

private theorem group_not_yet_visited {order : List Usize} {i : Nat} {h : Usize}
    (nodup : order.Nodup) (read : order[i]? = some h) : h ∉ order.take i := by
  intro mem
  obtain ⟨j, readTake⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at readTake
  split at readTake
  · rename_i earlier
    obtain ⟨_, jRead⟩ := List.getElem?_eq_some_iff.mp readTake
    obtain ⟨_, iRead⟩ := List.getElem?_eq_some_iff.mp read
    exact (Nat.ne_of_lt earlier) ((List.Nodup.getElem_inj_iff nodup).mp (jRead.trans iRead.symm))
  · simp at readTake

private theorem group_take_next {order next : List Usize} {i : Nat} {h : Usize}
    (read : order[i]? = some h) (grown : order <+: next) :
    next.take (i + 1) = order.take i ++ [h] := by
  obtain ⟨extra, rfl⟩ := grown
  rw [List.take_append_of_le_length (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.mp read).1),
    List.take_add_one, read]
  rfl

-- Visited rows are replaced by empty rows in the pending list; unvisited rows are unchanged.
private theorem group_visit_queue (input : parse.Input) (ngroups : Usize) (groupOf : GroupIndexMap)
    (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool) (g : Usize)
    (users : GroupUsers) (cursor : Usize)
    (usersOrd : ∀ row ∈ users.val, ∀ x ∈ row.val, ordinary.val[x.val]? = some true) :
    ∀ n waiting order pointer pending out,
      inductive.Nested.group_order_loop0_loop1_loop1 n input ngroups groupOf ordinary
        ownPrefix g waiting users order cursor pointer = .ok out →
      waiting.val.length = ngroups.val → groupQueue waiting order →
      groupRemaining waiting List.nil pending →
      (∀ h ∉ order.val.take pointer.val, pending[h.val]? = (users.val[h.val]?).map (·.val)) →
      (∀ x ∈ order.val, ordinary.val[x.val]? = some true) →
      groupTopo users order →
      out.2.val.Nodup ∧ (∀ x ∈ out.2.val, x.val < ngroups.val) ∧
        (∀ x ∈ out.2.val, ordinary.val[x.val]? = some true) ∧
        groupTopo users out.2 := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop1
  intro loop ih n waiting order pointer pending out run size queue counts unvisited ordOK htopo
  dsimp only at run
  split at run
  · rename_i within
    obtain ⟨h, read, run⟩ := bind_eq_ok run
    obtain ⟨row, rowRead, run⟩ := bind_eq_ok run
    obtain ⟨it, makeIt, run⟩ := bind_eq_ok run
    obtain ⟨⟨n', waiting', order'⟩, visit, run⟩ := bind_eq_ok run
    obtain ⟨pointer', increase, run⟩ := bind_eq_ok run
    have readOrder := vec_index read
    have unvisitedHead := group_not_yet_visited queue.1 readOrder
    have pendingRow : pending[h.val]? = some row.val := by
      simpa only [vec_index rowRead, Option.map_some] using unvisited h unvisitedHead
    let pending' := pending.set h.val List.nil
    have iterRest : sliceRest it = row.val := by
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at makeIt
      unfold core.slice.Slice.iter at makeIt
      cases Result.ok_injective makeIt
      simp [sliceRest, alloc.vec.Vec.val]
    have splitCounts : groupRemaining waiting (sliceRest it) pending' := by
      intro x count read
      have total := counts x count read
      have sliced := groupCount_set (new := []) pendingRow x
      simp only [List.count_nil, Nat.add_zero] at sliced
      rw [iterRest, List.count_append]
      simpa only [List.nil_append] using total.trans (by
        change pending.flatten.count x = row.val.count x + (pending.set h.val List.nil).flatten.count x
        omega)
    have unvisNext : ∀ x ∉ order.val.take pointer.val, x ≠ h →
        pending'[x.val]? = (users.val[x.val]?).map (·.val) := by
      intro x hfresh hne
      rw [show pending' = pending.set h.val List.nil from rfl, List.getElem?_set_ne (by
        intro eq; exact hne (UScalar.eq_of_val_eq eq).symm)]
      exact unvisited x hfresh
    have rowOrd : ∀ x ∈ sliceRest it, ordinary.val[x.val]? = some true := by
      rw [iterRest]
      exact usersOrd row (List.mem_of_getElem? (vec_index rowRead))
    obtain ⟨size', queue', grown, counts', ordOK', htopo'⟩ :=
      group_visit_users n input ngroups groupOf ordinary ownPrefix g users cursor pointer h row
        pending' order readOrder unvisNext _ _ _ _ visit size queue splitCounts ordOK rowOrd
        List.prefix_rfl htopo
    have pointerVal : pointer'.val = pointer.val + 1 := by
      rw [← Result.ok_injective increase]
      exact Leap.Refinement.Models.usize_wrapping_succ_val pointer
        (List.getElem?_eq_some_iff.mp readOrder).1 order.slice.property
    apply ih _ _ _ _ _ _ run size' queue' counts' _ ordOK' htopo'
    intro x fresh
    rw [pointerVal, group_take_next readOrder grown] at fresh
    simp only [List.mem_append, not_or] at fresh
    exact unvisNext x fresh.1 (by intro eq; exact fresh.2 (by simp [eq]))
  · cases Result.ok_injective run
    exact ⟨queue.1, fun x mem => size ▸ (List.getElem?_eq_some_iff.mp (queue.2 x mem)).1, ordOK, htopo⟩

private def UsersMono (u₁ u₂ : GroupUsers) : Prop :=
  u₁.val.length = u₂.val.length ∧
  ∀ (toG : Usize) (row₁ : GroupOrderVec), u₁.val[toG.val]? = some row₁ →
    ∃ row₂, u₂.val[toG.val]? = some row₂ ∧ ∀ x ∈ row₁.val, x ∈ row₂.val

private theorem UsersMono.refl (u : GroupUsers) : UsersMono u u :=
  ⟨rfl, fun _ row h => ⟨row, h, fun _ hx => hx⟩⟩

private theorem UsersMono.trans {u₁ u₂ u₃ : GroupUsers} (h₁ : UsersMono u₁ u₂) (h₂ : UsersMono u₂ u₃) :
    UsersMono u₁ u₃ :=
  ⟨h₁.1.trans h₂.1, fun toG r₁ hr₁ => by
    obtain ⟨r₂, hr₂, sub₁⟩ := h₁.2 toG r₁ hr₁
    obtain ⟨r₃, hr₃, sub₂⟩ := h₂.2 toG r₂ hr₂
    exact ⟨r₃, hr₃, fun x hx => sub₂ x (sub₁ x hx)⟩⟩

private theorem group_users_push_mono {users : GroupUsers} {dest source : Usize}
    {row row' : GroupOrderVec} {usersBack : GroupOrderVec → GroupUsers}
    (userWrite : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GroupOrderVec) users dest =
      .ok (row, usersBack))
    (push : alloc.vec.Vec.push row source = .ok row') :
    UsersMono users (usersBack row') ∧
      ∃ r', (usersBack row').val[dest.val]? = some r' ∧ source ∈ r'.val := by
  obtain ⟨read, set⟩ := vec_index_mut_val userWrite
  have hlt : dest.val < users.val.length := (List.getElem?_eq_some_iff.mp read).1
  have hpush := vec_push push
  refine ⟨⟨by rw [set, List.length_set], ?_⟩, row', ?_, by rw [hpush]; exact List.mem_append.mpr (.inr (by simp))⟩
  · intro toG r₁ hr₁
    rw [set]
    by_cases heq : toG.val = dest.val
    · rw [heq, List.getElem?_set_self hlt]
      rw [heq] at hr₁
      cases Option.some.inj (read.symm.trans hr₁)
      exact ⟨row', rfl, fun x hx => by rw [hpush]; exact List.mem_append.mpr (.inl hx)⟩
    · rw [List.getElem?_set_ne (Ne.symm heq)]
      exact ⟨r₁, hr₁, fun _ hx => hx⟩
  · rw [set, List.getElem?_set_self hlt]

private theorem group_scan_ctor (n : inductive.Nested) (input : parse.Input)
    (hpWF : ArenaWF input.t.scope.packed) (heWF : ArenaWF input.t.scope.extra)
    (ngroups : Usize) (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool)
    (ownPrefix : Bool) (g : Usize) (ctor : inductive.Ctor) (iter : core.slice.iter.Iter inductive.Ctor)
    (source : Usize) (root : U32)
    (hfromOrd : ordinary.val[source.val]? = some true) :
    ∀ todo waiting users seen n' input' waiting' users',
      inductive.Nested.group_order_loop0_loop1_loop2 todo n input ngroups groupOf ordinary
        ownPrefix g waiting users ctor iter source seen = .ok (.inl (n', input', waiting', users')) →
      groupCounters ngroups waiting users →
      (∀ row ∈ users.val, ∀ x ∈ row.val, ordinary.val[x.val]? = some true) →
      (SetMem seen root ∨ root ∈ todo.val) →
      (∀ x, SetMem seen x → ∀ nd, termCell input.t.scope x.val = some nd →
        ∀ ch ∈ nodeChildren nd, SetMem seen ch ∨ ch ∈ todo.val) →
      (∀ x nm us toG, SetMem seen x → termCell input.t.scope x.val = some (.Const nm us) →
        groupOf.contents.lookup nm = some toG → toG ≠ source →
        ordinary.val[toG.val]? = some true →
        ∃ row, users.val[toG.val]? = some row ∧ source ∈ row.val) →
      n' = n ∧ input' = input ∧
      groupCounters ngroups waiting' users' ∧ UsersMono users users' ∧
      (∀ row ∈ users'.val, ∀ x ∈ row.val, ordinary.val[x.val]? = some true) ∧
      (∀ e nm us toG, NodeBelow (termCell input.t.scope) root e →
        termCell input.t.scope e.val = some (.Const nm us) →
        groupOf.contents.lookup nm = some toG → toG ≠ source →
        ordinary.val[toG.val]? = some true →
        ∃ row, users'.val[toG.val]? = some row ∧ source ∈ row.val) := by
  partial_induct inductive.Nested.group_order_loop0_loop1_loop2
  intro loop ih todo waiting users seen n' input' waiting' users' run counters usersOrd hroot hclosed hseenC
  obtain ⟨⟨o, ret1⟩, hpop, run⟩ := bind_eq_ok run
  have hpopSpec := vec_pop_last hpop
  cases o with
  | none =>
    cases Result.ok_injective run
    have hnil : todo.val = [] := by
      rcases hpopSpec with ⟨_, hlast⟩
      exact List.getLast?_eq_none_iff.mp hlast.symm
    have hrootSeen : SetMem seen root := by
      rcases hroot with h | h
      · exact h
      · rw [hnil] at h; cases h
    have hbelowSeen : ∀ {e}, NodeBelow (termCell input.t.scope) root e → SetMem seen e := by
      intro e hnb
      induction hnb with
      | root => exact hrootSeen
      | child _ hcell hch ihb =>
        rcases hclosed _ ihb _ hcell _ hch with h | h
        · exact h
        · rw [hnil] at h; cases h
    refine ⟨rfl, rfl, counters, UsersMono.refl _, usersOrd, ?_⟩
    intro e nm us toG hnb hcell hget hne htoOrd
    exact hseenC e nm us toG (hbelowSeen hnb) hcell hget hne htoOrd
  | some e =>
    have htodoEq : todo.val = ret1.val ++ [e] := by
      rcases hpopSpec with ⟨hdrop, hlast⟩
      rw [hdrop]
      exact (List.dropLast_append_getLast? _ (by simpa using hlast.symm)).symm
    obtain ⟨⟨b, seen1⟩, hins, run⟩ := bind_eq_ok run
    obtain ⟨hinsT, hinsF, hinsMem⟩ := hashset_insert_mem core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher lawfulEq_u32 hins
    have hseenStep : ∀ q, SetMem seen q → SetMem seen1 q := fun q hq => (hinsMem q).mpr (.inr hq)
    have hmemStep : ∀ {q} {todo' : alloc.vec.Vec U32}, (∀ y ∈ ret1.val, y ∈ todo'.val) →
        (SetMem seen q ∨ q ∈ todo.val) → SetMem seen1 q ∨ q ∈ todo'.val := by
      intro q todo' hsub hq
      rcases hq with hs | ht
      · exact .inl (hseenStep q hs)
      · rw [htodoEq, List.mem_append, List.mem_singleton] at ht
        rcases ht with h1 | rfl
        · exact .inr (hsub q h1)
        · exact .inl ((hinsMem q).mpr (.inl rfl))
    cases b with
    | false =>
      have heSeen : SetMem seen e := hinsF rfl
      have hseenEq : ∀ q, SetMem seen1 q ↔ SetMem seen q := fun q =>
        ⟨fun h => (hinsMem q).mp h |>.elim (fun eq => eq ▸ heSeen) id, hseenStep q⟩
      exact ih ret1 waiting users seen1 n' input' waiting' users' run counters usersOrd
        (hmemStep (fun _ h => h) hroot)
        (fun x hx nd hnd ch hch => hmemStep (fun _ h => h) (hclosed x ((hseenEq x).mp hx) nd hnd ch hch))
        (fun x nm us toG hx => hseenC x nm us toG ((hseenEq x).mp hx))
    | true =>
      obtain ⟨sc, hsc, run⟩ := bind_eq_ok run
      have hscEq : sc = input.t.scope := by
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsc
        exact (Result.ok_injective hsc).symm
      subst sc
      obtain ⟨nv, hnv, run⟩ := bind_eq_ok run
      have hmatch := view_node_matches_cell hpWF heWF hnv
      have hclosedExt : ∀ {todo' : alloc.vec.Vec U32},
          (∀ y ∈ ret1.val, y ∈ todo'.val) →
          (∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ todo'.val) →
          ∀ x, SetMem seen1 x → ∀ nd, termCell input.t.scope x.val = some nd →
            ∀ ch ∈ nodeChildren nd, SetMem seen1 ch ∨ ch ∈ todo'.val := by
        intro todo' hsub heCh x hx nd hnd ch hch
        rcases (hinsMem x).mp hx with rfl | hxOld
        · exact .inr (heCh nd hnd ch hch)
        · exact hmemStep hsub (hclosed x hxOld nd hnd ch hch)
      cases nv with
      | Const n1 bb =>
        run_norm run
        peel run as ⟨o1, ho1⟩
        have ho1Eq : o1 = groupOf.contents.lookup n1 := by
          have hget := hashmap_get rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
            core.cmp.EqU32 U32.Insts.CoreHashHash
            (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl)
            U32.Insts.CoreHashHash lawfulEq_u32 groupOf n1
          refine (Result.ok_injective (ho1.symm.trans hget)).trans ?_
          unfold KernelModel.FiniteMap.lookup
          congr 1; congr 1
          funext p
          simp
        subst o1
        have hconstNoChild : ∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ ret1.val := by
          intro nd hnd ch hch
          cases nd with
          | Const _ _ | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ => simp [nodeChildren] at hch
          | App a b => cases (hmatch _ hnd).2.1 a b rfl
          | Lam a b => cases (hmatch _ hnd).2.2.1 a b rfl
          | Pi a b => cases (hmatch _ hnd).2.2.2.1 a b rfl
          | Let a b c => cases (hmatch _ hnd).2.2.2.2.1 a b c rfl
          | Proj a b c => cases (hmatch _ hnd).2.2.2.2.2 a b c rfl
        have hconstName : ∀ nm us, termCell input.t.scope e.val = some (.Const nm us) → nm = n1 := by
          intro nm us hnd
          obtain ⟨_, heq⟩ := (hmatch _ hnd).1 nm us rfl
          cases heq
          rfl
        cases hlook : groupOf.contents.lookup n1 with
        | none =>
          simp only [hlook] at run
          run_norm run
          exact ih ret1 waiting users seen1 n' input' waiting' users' run counters usersOrd
            (hmemStep (fun _ h => h) hroot) (hclosedExt (fun _ h => h) hconstNoChild)
            (fun x nm us toG hx hnd hget hne htoOrd => by
              rcases (hinsMem x).mp hx with rfl | hxOld
              · rw [hconstName nm us hnd, hlook] at hget; cases hget
              · exact hseenC x nm us toG hxOld hnd hget hne htoOrd)
        | some toG =>
          simp only [hlook] at run
          by_cases hne : toG = source
          · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
            run_norm run
            exact ih ret1 waiting users seen1 n' input' waiting' users' run counters usersOrd
              (hmemStep (fun _ h => h) hroot) (hclosedExt (fun _ h => h) hconstNoChild)
              (fun x nm us toG' hx hnd hget hne' htoOrd => by
                rcases (hinsMem x).mp hx with rfl | hxOld
                · rw [hconstName nm us hnd, hlook] at hget
                  cases Option.some.inj hget
                  exact absurd hne hne'
                · exact hseenC x nm us toG' hxOld hnd hget hne' htoOrd)
          · have hbne : (toG != source) = true := bne_iff_ne.mpr hne
            simp only [hbne, ↓reduceIte] at run
            run_norm run
            peel run as ⟨b1, hb1⟩
            have hb1Idx := vec_index hb1
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at run
              run_norm run
              exact ih ret1 waiting users seen1 n' input' waiting' users' run counters usersOrd
                (hmemStep (fun _ h => h) hroot) (hclosedExt (fun _ h => h) hconstNoChild)
                (fun x nm us toG' hx hnd hget hne' htoOrd => by
                  rcases (hinsMem x).mp hx with rfl | hxOld
                  · rw [hconstName nm us hnd, hlook] at hget
                    cases Option.some.inj hget
                    rw [hb1Idx] at htoOrd; cases htoOrd
                  · exact hseenC x nm us toG' hxOld hnd hget hne' htoOrd)
            | true =>
              rw [ite_eq_left (show (true = true) from rfl)] at run
              assoc_run run
              obtain ⟨cnt, hcnt, run⟩ := bind_eq_ok run
              cases hcheck : cnt.checked_add 1#usize with
              | none =>
                simp only [hcheck] at run
                run_norm run
                unwind run
                cases Result.ok_injective run
              | some count =>
                simp only [hcheck] at run
                peel run as ⟨p1, hwm⟩
                obtain ⟨prev, waitBack⟩ := p1
                peel run as ⟨p2, hum⟩
                obtain ⟨urow, uBack⟩ := p2
                peel run as ⟨urow', hpush⟩
                have hadd : Usize.checked_add cnt 1#usize = some count := hcheck
                have hcounters' := groupCounters_add counters hcnt hadd hwm hum hpush
                obtain ⟨hmonoStep, rNew, hrNew, hsrcIn⟩ := group_users_push_mono hum hpush
                have husersOrd' : ∀ row ∈ (uBack urow').val, ∀ x ∈ row.val, ordinary.val[x.val]? = some true := by
                  intro row hrow x hx
                  rcases Layered.Nbe.vec_index_mut_mem hum urow' row hrow with rfl | hold
                  · rw [vec_push hpush, List.mem_append, List.mem_singleton] at hx
                    rcases hx with hxOld | rfl
                    · exact usersOrd urow (List.mem_of_getElem? (vec_index_mut_val hum).1) x hxOld
                    · exact hfromOrd
                  · exact usersOrd row hold x hx
                obtain ⟨hnEq, hiEq, hc', hmonoRest, hord', hbelow'⟩ :=
                  ih ret1 (waitBack count) (uBack urow') seen1 n' input' waiting' users' run
                    hcounters' husersOrd'
                    (hmemStep (fun _ h => h) hroot) (hclosedExt (fun _ h => h) hconstNoChild)
                    (fun x nm us toG' hx hnd hget hne' htoOrd => by
                      rcases (hinsMem x).mp hx with rfl | hxOld
                      · rw [hconstName nm us hnd, hlook] at hget
                        cases Option.some.inj hget
                        exact ⟨rNew, hrNew, hsrcIn⟩
                      · obtain ⟨r0, hr0, hs0⟩ := hseenC x nm us toG' hxOld hnd hget hne' htoOrd
                        obtain ⟨r1, hr1, hsub⟩ := hmonoStep.2 toG' r0 hr0
                        exact ⟨r1, hr1, hsub source hs0⟩)
                exact ⟨hnEq, hiEq, hc', hmonoStep.trans hmonoRest, hord', hbelow'⟩
      | App a b1 =>
        peel run as ⟨todo1, hp1⟩
        peel run as ⟨todo2, hp2⟩
        have hsub : ∀ y ∈ ret1.val, y ∈ todo2.val := fun y hy => by
          rw [vec_push hp2, vec_push hp1]; exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hy)))
        have heCh : ∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ todo2.val := by
          intro nd hnd ch hch
          cases nd with
          | App a' b' =>
            cases (hmatch _ hnd).2.1 a' b' rfl
            simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
            rw [vec_push hp2, vec_push hp1]
            rcases hch with rfl | rfl <;> simp
          | Const _ _ | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ => simp [nodeChildren] at hch
          | Lam x y => cases (hmatch _ hnd).2.2.1 x y rfl
          | Pi x y => cases (hmatch _ hnd).2.2.2.1 x y rfl
          | Let x y z => cases (hmatch _ hnd).2.2.2.2.1 x y z rfl
          | Proj x y z => cases (hmatch _ hnd).2.2.2.2.2 x y z rfl
        exact ih todo2 waiting users seen1 n' input' waiting' users' run counters usersOrd
          (hmemStep hsub hroot) (hclosedExt hsub heCh)
          (fun x nm us toG hx hnd => by
            rcases (hinsMem x).mp hx with rfl | hxOld
            · obtain ⟨_, eq⟩ := (hmatch _ hnd).1 nm us rfl; cases eq
            · exact hseenC x nm us toG hxOld hnd)
      | Lam a b1 =>
        peel run as ⟨todo1, hp1⟩
        peel run as ⟨todo2, hp2⟩
        have hsub : ∀ y ∈ ret1.val, y ∈ todo2.val := fun y hy => by
          rw [vec_push hp2, vec_push hp1]; exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hy)))
        have heCh : ∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ todo2.val := by
          intro nd hnd ch hch
          cases nd with
          | Lam a' b' =>
            cases (hmatch _ hnd).2.2.1 a' b' rfl
            simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
            rw [vec_push hp2, vec_push hp1]
            rcases hch with rfl | rfl <;> simp
          | Const _ _ | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ => simp [nodeChildren] at hch
          | App x y => cases (hmatch _ hnd).2.1 x y rfl
          | Pi x y => cases (hmatch _ hnd).2.2.2.1 x y rfl
          | Let x y z => cases (hmatch _ hnd).2.2.2.2.1 x y z rfl
          | Proj x y z => cases (hmatch _ hnd).2.2.2.2.2 x y z rfl
        exact ih todo2 waiting users seen1 n' input' waiting' users' run counters usersOrd
          (hmemStep hsub hroot) (hclosedExt hsub heCh)
          (fun x nm us toG hx hnd => by
            rcases (hinsMem x).mp hx with rfl | hxOld
            · obtain ⟨_, eq⟩ := (hmatch _ hnd).1 nm us rfl; cases eq
            · exact hseenC x nm us toG hxOld hnd)
      | Pi a b1 =>
        peel run as ⟨todo1, hp1⟩
        peel run as ⟨todo2, hp2⟩
        have hsub : ∀ y ∈ ret1.val, y ∈ todo2.val := fun y hy => by
          rw [vec_push hp2, vec_push hp1]; exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hy)))
        have heCh : ∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ todo2.val := by
          intro nd hnd ch hch
          cases nd with
          | Pi a' b' =>
            cases (hmatch _ hnd).2.2.2.1 a' b' rfl
            simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
            rw [vec_push hp2, vec_push hp1]
            rcases hch with rfl | rfl <;> simp
          | Const _ _ | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ => simp [nodeChildren] at hch
          | App x y => cases (hmatch _ hnd).2.1 x y rfl
          | Lam x y => cases (hmatch _ hnd).2.2.1 x y rfl
          | Let x y z => cases (hmatch _ hnd).2.2.2.2.1 x y z rfl
          | Proj x y z => cases (hmatch _ hnd).2.2.2.2.2 x y z rfl
        exact ih todo2 waiting users seen1 n' input' waiting' users' run counters usersOrd
          (hmemStep hsub hroot) (hclosedExt hsub heCh)
          (fun x nm us toG hx hnd => by
            rcases (hinsMem x).mp hx with rfl | hxOld
            · obtain ⟨_, eq⟩ := (hmatch _ hnd).1 nm us rfl; cases eq
            · exact hseenC x nm us toG hxOld hnd)
      | Let a b1 c1 =>
        peel run as ⟨todo1, hp1⟩
        peel run as ⟨todo2, hp2⟩
        peel run as ⟨todo3, hp3⟩
        have hsub : ∀ y ∈ ret1.val, y ∈ todo3.val := fun y hy => by
          rw [vec_push hp3, vec_push hp2, vec_push hp1]
          exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hy)))))
        have heCh : ∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ todo3.val := by
          intro nd hnd ch hch
          cases nd with
          | Let a' b' c' =>
            cases (hmatch _ hnd).2.2.2.2.1 a' b' c' rfl
            simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
            rw [vec_push hp3, vec_push hp2, vec_push hp1]
            rcases hch with rfl | rfl | rfl <;> simp
          | Const _ _ | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ => simp [nodeChildren] at hch
          | App x y => cases (hmatch _ hnd).2.1 x y rfl
          | Lam x y => cases (hmatch _ hnd).2.2.1 x y rfl
          | Pi x y => cases (hmatch _ hnd).2.2.2.1 x y rfl
          | Proj x y z => cases (hmatch _ hnd).2.2.2.2.2 x y z rfl
        exact ih todo3 waiting users seen1 n' input' waiting' users' run counters usersOrd
          (hmemStep hsub hroot) (hclosedExt hsub heCh)
          (fun x nm us toG hx hnd => by
            rcases (hinsMem x).mp hx with rfl | hxOld
            · obtain ⟨_, eq⟩ := (hmatch _ hnd).1 nm us rfl; cases eq
            · exact hseenC x nm us toG hxOld hnd)
      | Proj _ _ a =>
        peel run as ⟨todo1, hp1⟩
        have hsub : ∀ y ∈ ret1.val, y ∈ todo1.val := fun y hy => by
          rw [vec_push hp1]; exact List.mem_append.mpr (.inl hy)
        have heCh : ∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ todo1.val := by
          intro nd hnd ch hch
          cases nd with
          | Proj n' i' a' =>
            cases (hmatch _ hnd).2.2.2.2.2 n' i' a' rfl
            simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
            subst ch
            rw [vec_push hp1]; simp
          | Const _ _ | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ => simp [nodeChildren] at hch
          | App x y => cases (hmatch _ hnd).2.1 x y rfl
          | Lam x y => cases (hmatch _ hnd).2.2.1 x y rfl
          | Pi x y => cases (hmatch _ hnd).2.2.2.1 x y rfl
          | Let x y z => cases (hmatch _ hnd).2.2.2.2.1 x y z rfl
        exact ih todo1 waiting users seen1 n' input' waiting' users' run counters usersOrd
          (hmemStep hsub hroot) (hclosedExt hsub heCh)
          (fun x nm us toG hx hnd => by
            rcases (hinsMem x).mp hx with rfl | hxOld
            · obtain ⟨_, eq⟩ := (hmatch _ hnd).1 nm us rfl; cases eq
            · exact hseenC x nm us toG hxOld hnd)
      | Bound _ | Free _ | «Sort» _ | Nat | Str =>
        run_norm run
        have heCh : ∀ nd, termCell input.t.scope e.val = some nd → ∀ ch ∈ nodeChildren nd, ch ∈ ret1.val := by
          intro nd hnd ch hch
          cases nd with
          | Const _ _ | Bound _ | Free _ | «Sort» _ | Nat _ | Str _ => simp [nodeChildren] at hch
          | App x y => cases (hmatch _ hnd).2.1 x y rfl
          | Lam x y => cases (hmatch _ hnd).2.2.1 x y rfl
          | Pi x y => cases (hmatch _ hnd).2.2.2.1 x y rfl
          | Let x y z => cases (hmatch _ hnd).2.2.2.2.1 x y z rfl
          | Proj x y z => cases (hmatch _ hnd).2.2.2.2.2 x y z rfl
        exact ih ret1 waiting users seen1 n' input' waiting' users' run counters usersOrd
          (hmemStep (fun _ h => h) hroot) (hclosedExt (fun _ h => h) heCh)
          (fun x nm us toG hx hnd => by
            rcases (hinsMem x).mp hx with rfl | hxOld
            · obtain ⟨_, eq⟩ := (hmatch _ hnd).1 nm us rfl; cases eq
            · exact hseenC x nm us toG hxOld hnd)

private theorem group_order_emit (n : inductive.Nested) (input : parse.Input) (ngroups : Usize)
    (groupOf : GroupIndexMap) (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool) (g : Usize)
    (waiting : GroupOrderVec) (users : GroupUsers)
    (counters : groupCounters ngroups waiting users)
    (usersOrd : ∀ row ∈ users.val, ∀ x ∈ row.val, ordinary.val[x.val]? = some true)
    {n' n'' : inductive.Nested} {seeded complete : GroupOrderVec} {cursor : Usize}
    (seed : inductive.Nested.group_order_loop0_loop1_loop0 n input ngroups groupOf ordinary
      ownPrefix g waiting users (alloc.vec.Vec.new Usize) 0#usize = .ok (n', seeded, cursor))
    (visit : inductive.Nested.group_order_loop0_loop1_loop1 n' input ngroups groupOf ordinary
      ownPrefix g waiting users seeded cursor 0#usize = .ok (n'', complete)) :
    complete.val.Nodup ∧ (∀ x ∈ complete.val, x.val < ngroups.val) ∧
      (∀ x ∈ complete.val, ordinary.val[x.val]? = some true) ∧
      groupTopo users complete := by
  obtain ⟨seededQueue, seededOrd⟩ := group_seed n input ngroups groupOf ordinary ownPrefix g waiting users
    _ _ _ seed (by simp [groupQueue, alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new])
  have seededTopo : groupTopo users seeded := by
    intro i fromG hi toG urow hurow hmem
    exfalso
    have hzero := seededQueue.2 fromG (List.mem_of_getElem? hi)
    have hcnt := counters.2 fromG 0#usize hzero
    have hflat : fromG ∈ (users.val.map (·.val)).flatten :=
      List.mem_flatten.mpr ⟨urow.val, List.mem_map.mpr ⟨urow, List.mem_of_getElem? hurow, rfl⟩, hmem⟩
    have hpos : 0 < (users.val.map (·.val)).flatten.count fromG := List.count_pos_iff.mpr hflat
    change 0 = _ at hcnt
    omega
  exact group_visit_queue input ngroups groupOf ordinary ownPrefix g users cursor usersOrd
    n' waiting seeded 0#usize (users.val.map (·.val)) (n'', complete) visit
    counters.1 seededQueue (fun n v h => by simpa only [List.nil_append] using counters.2 n v h)
    (by intro h _; simp [List.getElem?_map]) seededOrd seededTopo

private theorem group_order_ctors (ngroups : Usize) (groupOf : GroupIndexMap)
    (ordinary : alloc.vec.Vec Bool) (ownPrefix : Bool) (g : Usize) :
    ∀ n input waiting users iter order,
      inductive.Nested.group_order_loop0_loop1 n input ngroups groupOf ordinary ownPrefix g
        waiting users iter = .ok (.inr order) →
      ArenaWF input.t.scope.packed → ArenaWF input.t.scope.extra →
      groupCounters ngroups waiting users →
      (∀ row ∈ users.val, ∀ x ∈ row.val, ordinary.val[x.val]? = some true) →
      ownPrefix = false ∧
      order.val.Nodup ∧ (∀ x ∈ order.val, x.val < ngroups.val) ∧
      (∀ x ∈ order.val, ordinary.val[x.val]? = some true) ∧
      (ordinary.val.filter id).length ≤ order.val.length ∧
      ∃ finalUsers, UsersMono users finalUsers ∧ groupTopo finalUsers order ∧
        (∀ c ∈ sliceRest iter, ∀ fromG toG e nm us,
          groupOf.contents.lookup c.induct = some fromG →
          ordinary.val[fromG.val]? = some true →
          NodeBelow (termCell input.t.scope) c.d.ty e →
          termCell input.t.scope e.val = some (.Const nm us) →
          groupOf.contents.lookup nm = some toG →
          toG ≠ fromG →
          ordinary.val[toG.val]? = some true →
          ∃ row, finalUsers.val[toG.val]? = some row ∧ fromG ∈ row.val) := by
  partial_induct inductive.Nested.group_order_loop0_loop1
  intro loop ih n input waiting users iter order run hpWF heWF counters usersOrd
  obtain ⟨⟨next, nextIt⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨headEq, tailEq⟩ := slice_next_rest step
  cases hrest : sliceRest iter with
  | nil =>
    simp only [hrest, List.head?_nil] at headEq
    subst next
    dsimp only at run
    peel run as ⟨res0, hseed⟩
    obtain ⟨n1, order0, g1⟩ := res0
    peel run as ⟨res1, hvis⟩
    obtain ⟨n2, order1⟩ := res1
    peel run as ⟨i1, hiter⟩
    peel run as ⟨f, hfilt⟩
    peel run as ⟨i2, hcnt⟩
    have hi2 := count_ordinary_true hiter hfilt hcnt
    peel run as ⟨dummy0, hdummy0⟩
    · rename_i hlt
      unwind run
      cases Result.ok_injective run
    · rename_i hge
      cases ownPrefix with
      | true =>
        rw [ite_eq_left (show (true = true) from rfl)] at run
        unwind run
        cases Result.ok_injective run
      | false =>
        rw [ite_eq_right (by decide : ¬ (false = true))] at run
        rw [bind_ok] at run
        dsimp only at run
        cases Result.ok_injective run
        obtain ⟨hnd, hlt, hord, htopo⟩ :=
          group_order_emit n input ngroups groupOf ordinary false g waiting users counters
            usersOrd hseed hvis
        have hgeLen : (ordinary.val.filter id).length ≤ order.val.length := by
          have hnot : ¬ (alloc.vec.Vec.len order).val < i2.val := hge
          rw [hi2] at hnot
          change ¬ order.val.length < _ at hnot
          exact Nat.le_of_not_lt hnot
        exact ⟨rfl, hnd, hlt, hord, hgeLen, users, UsersMono.refl _, htopo,
          fun c hc => by cases hc⟩
  | cons ctor tail =>
    simp only [hrest, List.head?_cons, List.tail_cons] at headEq tailEq
    subst next
    dsimp only at run
    peel run as ⟨o1, ho1⟩
    have ho1Eq : o1 = groupOf.contents.lookup ctor.induct := by
      have hget := hashmap_get rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        core.cmp.EqU32 U32.Insts.CoreHashHash
        (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl)
        U32.Insts.CoreHashHash lawfulEq_u32 groupOf ctor.induct
      refine (Result.ok_injective (ho1.symm.trans hget)).trans ?_
      unfold KernelModel.FiniteMap.lookup
      congr 1; congr 1
      funext p
      simp
    subst o1
    cases hlook : groupOf.contents.lookup ctor.induct with
    | none =>
      simp only [hlook, bind_ok] at run
      obtain ⟨hown, hnd, hlt, hord, hlen, fu, hmono, htopo, hrestC⟩ :=
        ih n input waiting users nextIt order run hpWF heWF counters usersOrd
      refine ⟨hown, hnd, hlt, hord, hlen, fu, hmono, htopo, ?_⟩
      intro c hc fromG toG e nm us hfrom
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [hlook] at hfrom; cases hfrom
      · exact hrestC c (by rw [tailEq]; exact hc') fromG toG e nm us hfrom
    | some fromG =>
      simp only [hlook] at run
      peel run as ⟨b, hb⟩
      have hbIdx := vec_index hb
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
        obtain ⟨hown, hnd, hlt, hord, hlen, fu, hmono, htopo, hrestC⟩ :=
          ih n input waiting users nextIt order run hpWF heWF counters usersOrd
        refine ⟨hown, hnd, hlt, hord, hlen, fu, hmono, htopo, ?_⟩
        intro c hc fromG' toG e nm us hfrom hfromOrd
        rcases List.mem_cons.mp hc with rfl | hc'
        · rw [hlook] at hfrom; cases Option.some.inj hfrom
          rw [hbIdx] at hfromOrd; cases hfromOrd
        · exact hrestC c (by rw [tailEq]; exact hc') fromG' toG e nm us hfrom hfromOrd
      | true =>
        rw [ite_eq_left (show (true = true) from rfl)] at run
        rw [Aeneas.Std.bind_assoc] at run
        obtain ⟨seen0, hseen0, run⟩ := bind_eq_ok run
        run_norm run
        obtain ⟨s1, hscan, run⟩ := bind_eq_ok run
        cases s1 with
        | inr e1 =>
          run_norm run
          cases Result.ok_injective run
        | inl t =>
          obtain ⟨n1, input1, waiting1, users1⟩ := t
          run_norm run
          have hseen0Empty : ∀ q, ¬ SetMem seen0 q := by
            simp only [std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
              std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hseen0
            unwind hseen0
            (cases Result.ok_injective hseen0; simp [SetMem, KernelModel.FiniteMap.empty])
          obtain ⟨rfl, rfl, hc1, hmono1, hord1, hctorScan⟩ :=
            group_scan_ctor n input hpWF heWF ngroups groupOf ordinary ownPrefix g ctor nextIt fromG ctor.d.ty
              hbIdx _ waiting users seen0 n1 input1 waiting1 users1 hscan counters usersOrd
              (.inr (by simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]))
              (fun x hx => absurd hx (hseen0Empty x))
              (fun x _ _ _ hx => absurd hx (hseen0Empty x))
          have hrun : loop n1 input1 ngroups groupOf ordinary ownPrefix g waiting1 users1 nextIt =
              .ok (.inr order) := by
            rw [hscan] at run
            simp at run
            exact run
          obtain ⟨hown, hnd, hlt, hord, hlen, fu, hmono2, htopo, hrestC⟩ :=
            ih n1 input1 waiting1 users1 nextIt order hrun hpWF heWF hc1 hord1
          refine ⟨hown, hnd, hlt, hord, hlen, fu, hmono1.trans hmono2, htopo, ?_⟩
          intro c hc fromG' toG e nm us hfrom hfromOrd hnb hcell hget hne htoOrd
          rcases List.mem_cons.mp hc with rfl | hc'
          · rw [hlook] at hfrom; cases Option.some.inj hfrom
            obtain ⟨r1, hr1, hin1⟩ := hctorScan e nm us toG hnb hcell hget hne htoOrd
            obtain ⟨r2, hr2, hsub⟩ := hmono2.2 toG r1 hr1
            exact ⟨r2, hr2, hsub fromG hin1⟩
          · exact hrestC c (by rw [tailEq]; exact hc') fromG' toG e nm us hfrom hfromOrd hnb hcell hget hne htoOrd

private theorem group_order_insert_range (n : inductive.Nested) (g endIdx : Usize) :
    ∀ groupOf k groupOf',
      inductive.Nested.group_order_loop0_loop0 n groupOf g endIdx k = .ok groupOf' →
      ∀ x : U32,
        ((∃ j p, k.val ≤ j ∧ j < endIdx.val ∧ n.mapping.val[j]? = some p ∧ p.1 = x) →
          groupOf'.contents.lookup x = some g) ∧
        ((∀ j p, k.val ≤ j → j < endIdx.val → n.mapping.val[j]? = some p → p.1 ≠ x) →
          groupOf'.contents.lookup x = groupOf.contents.lookup x) := by
  partial_induct inductive.Nested.group_order_loop0_loop0
  intro loop ih groupOf k groupOf' run
  dsimp only at run
  split at run
  · rename_i hlt
    obtain ⟨⟨nm, occ⟩, hidx, run⟩ := bind_eq_ok run
    obtain ⟨⟨old, groupOf1⟩, hins, run⟩ := bind_eq_ok run
    obtain ⟨k1, hk1, run⟩ := bind_eq_ok run
    have hmapAt := vec_index hidx
    have hk1Val : k1.val = k.val + 1 := by
      rw [← Result.ok_injective hk1]
      exact Leap.Refinement.Models.usize_wrapping_succ_val k hlt (by scalar_tac)
    have hinsPut := hashmap_insert rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 hins
    have hrec := ih groupOf1 k1 groupOf' run
    intro x
    obtain ⟨hrecIn, hrecOut⟩ := hrec x
    constructor
    · rintro ⟨j, p, hkj, hjEnd, hpAt, rfl⟩
      by_cases htail : ∃ j' p', k1.val ≤ j' ∧ j' < endIdx.val ∧ n.mapping.val[j']? = some p' ∧ p'.1 = p.1
      · exact hrecIn htail
      · rw [hrecOut (fun j' p' hj1 hj2 hp' eq => htail ⟨j', p', hj1, hj2, hp', eq⟩)]
        have hjEq : j = k.val := by
          by_contra hne
          exact htail ⟨j, p, by omega, hjEnd, hpAt, rfl⟩
        subst hjEq
        have hpEq : p = (nm, occ) := Option.some.inj (hpAt.symm.trans hmapAt)
        subst hpEq
        rw [hinsPut, KernelModel.FiniteMap.lookup_put_same]
    · intro hnot
      rw [hrecOut (fun j' p' hj1 hj2 hp' => hnot j' p' (by omega) hj2 hp')]
      have hne : nm ≠ x := hnot k.val (nm, occ) (Nat.le_refl _) hlt hmapAt
      rw [hinsPut, KernelModel.FiniteMap.lookup_put_other groupOf.contents nm x g (Ne.symm hne)]
  · rename_i hge
    cases Result.ok_injective run
    intro x
    have hnot : ¬ k.val < endIdx.val := hge
    exact ⟨fun ⟨j, _, h1, h2, _, _⟩ => absurd (Nat.lt_of_le_of_lt h1 h2) hnot, fun _ => rfl⟩

/-- Per-group record collected by Loop 1 of `Nested::group_order`. -/
private def GroupLoop1Entry (n : inductive.Nested) (input : parse.Input) (ordinary : List Bool)
    (g : Nat) (start : Usize) : Prop :=
  ∃ p head params container b d paramsN indices ctors rec refl nested all res idx,
    n.mapping.val[start.val]? = some p ∧
    term.Terms.spine input.t p.2 = .ok (head, params) ∧
    scope_backend.Storage.view_node input.t.scope head = .ok (.Const container b) ∧
    env.Environment.get input.env container = .ok (.Ok d) ∧
    d.kind = .Inductive paramsN indices ctors rec refl nested all res idx ∧
    ordinary[g]? = some (decide (nested = 0#usize)) ∧
    (nested = 0#usize →
      ∀ paramSlice, small_args.Arguments.as_slice params = .ok paramSlice →
        inductive.Nested.has_own_prefix input.t (alloc.vec.Vec.deref all) paramSlice = .ok false)

private theorem group_order_init (n : inductive.Nested) (input : parse.Input) (ngroups : Usize)
    (hpWF : ArenaWF input.t.scope.packed) (heWF : ArenaWF input.t.scope.extra)
    (hng : ngroups.val = n.groups.val.length) :
    ∀ groupOf ordinary ownPrefix cursor order,
      inductive.Nested.group_order_loop0 n input ngroups groupOf ordinary ownPrefix cursor =
        .ok (.Ok order) →
      cursor.val ≤ ngroups.val →
      ordinary.val.length = cursor.val →
      (∀ (j : Nat) (start : Usize), j < cursor.val → n.groups.val[j]? = some start →
        let endIdx := ((n.groups.val[j + 1]?).map (·.val)).getD n.mapping.val.length
        (∀ (k : Nat) (p : U32 × U32), start.val ≤ k → k < endIdx →
          n.mapping.val[k]? = some p →
          (∀ (j' : Nat) (s' : Usize) (k' : Nat) (p' : U32 × U32),
            j < j' → j' < cursor.val → n.groups.val[j']? = some s' →
            s'.val ≤ k' → k' < ((n.groups.val[j' + 1]?).map (·.val)).getD n.mapping.val.length →
            n.mapping.val[k']? = some p' → p'.1 ≠ p.1) →
          ∃ slot, groupOf.contents.lookup p.1 = some slot ∧ slot.val = j) ∧
        (ownPrefix = false → GroupLoop1Entry n input ordinary.val j start)) →
      order.val.Nodup ∧ (∀ x ∈ order.val, x.val < ngroups.val) ∧
      ∃ (finalOrd : List Bool) (finalMap : U32 → Option Usize),
        finalOrd.length = n.groups.val.length ∧
        (∀ x ∈ order.val, finalOrd[x.val]? = some true) ∧
        (∀ (j : Nat), finalOrd[j]? = some true →
          ∃ (pos : Nat) (slot : Usize), order.val[pos]? = some slot ∧ slot.val = j) ∧
        (∀ (j : Nat) (start : Usize), n.groups.val[j]? = some start →
          let endIdx := ((n.groups.val[j + 1]?).map (·.val)).getD n.mapping.val.length
          (∀ (k : Nat) (p : U32 × U32), start.val ≤ k → k < endIdx →
            n.mapping.val[k]? = some p →
            (∀ (j' : Nat) (s' : Usize) (k' : Nat) (p' : U32 × U32),
              j < j' → n.groups.val[j']? = some s' →
              s'.val ≤ k' → k' < ((n.groups.val[j' + 1]?).map (·.val)).getD n.mapping.val.length →
              n.mapping.val[k']? = some p' → p'.1 ≠ p.1) →
            ∃ slot, finalMap p.1 = some slot ∧ slot.val = j) ∧
          GroupLoop1Entry n input finalOrd j start) ∧
        (∀ c ∈ n.ctors.val, ∀ fromG toG e nm us,
          finalMap c.induct = some fromG →
          finalOrd[fromG.val]? = some true →
          NodeBelow (termCell input.t.scope) c.d.ty e →
          termCell input.t.scope e.val = some (.Const nm us) →
          finalMap nm = some toG →
          toG ≠ fromG →
          finalOrd[toG.val]? = some true →
          ∃ (i j : Nat), j < i ∧ order.val[i]? = some fromG ∧ order.val[j]? = some toG) := by
  partial_induct inductive.Nested.group_order_loop0
  intro loop ih groupOf ordinary ownPrefix cursor order run hcurLe hordLen hprev
  dsimp only at run
  split at run
  · rename_i hlt
    obtain ⟨iNext, hiNext, run⟩ := bind_eq_ok run
    have hiNextVal : iNext.val = cursor.val + 1 := by
      rw [← Result.ok_injective hiNext]
      exact Leap.Refinement.Models.usize_wrapping_succ_val cursor hlt (by rw [hng]; exact n.groups.property)
    obtain ⟨endIdx, hend, run⟩ := bind_eq_ok run
    have hendVal : endIdx.val = ((n.groups.val[cursor.val + 1]?).map (·.val)).getD n.mapping.val.length := by
      split at hend
      · rename_i hnextLt
        obtain ⟨i1, hi1, hend⟩ := bind_eq_ok hend
        have hi1Val : i1.val = cursor.val + 1 := by
          rw [← Result.ok_injective hi1]
          exact Leap.Refinement.Models.usize_wrapping_succ_val cursor hlt (by rw [hng]; exact n.groups.property)
        have hidx := vec_index hend
        rw [hi1Val] at hidx
        rw [hidx]
        rfl
      · rename_i hnextGe
        cases Result.ok_injective hend
        have hge : n.groups.val.length ≤ cursor.val + 1 := by
          have : ¬ iNext.val < ngroups.val := hnextGe
          omega
        rw [List.getElem?_eq_none hge]
        rfl
    obtain ⟨startK, hstartK, run⟩ := bind_eq_ok run
    obtain ⟨groupOf1, hloop0, run⟩ := bind_eq_ok run
    obtain ⟨startI, hstartI, run⟩ := bind_eq_ok run
    obtain ⟨⟨mapNm, mapOcc⟩, hmapRead, run⟩ := bind_eq_ok run
    obtain ⟨⟨head, params⟩, hspine, run⟩ := bind_eq_ok run
    obtain ⟨sc, hsc, run⟩ := bind_eq_ok run
    have hscEq : sc = input.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hsc
      exact (Result.ok_injective hsc).symm
    subst sc
    obtain ⟨nv, hnv, run⟩ := bind_eq_ok run
    have hstartAt := vec_index hstartK
    have hstartSame : startI = startK := Option.some.inj ((vec_index hstartI).symm.trans hstartAt)
    subst startI
    have hmapAt := vec_index hmapRead
    have hrange := group_order_insert_range n cursor endIdx groupOf startK groupOf1 hloop0
    cases nv with
    | Const container bConst =>
      obtain ⟨rEnv, hrEnv, run⟩ := bind_eq_ok run
      cases rEnv with
      | Err _ => cases Result.ok_injective run
      | Ok d =>
        cases hkind : d.kind with
        | Inductive paramsN indices ctors rec refl nested all res idx =>
          simp only [hkind] at run
          obtain ⟨ownPrefix1, hown1, run⟩ := bind_eq_ok run
          obtain ⟨ordinary1, hordPush, run⟩ := bind_eq_ok run
          obtain ⟨g1, hg1, run⟩ := bind_eq_ok run
          have hg1Val : g1.val = cursor.val + 1 := by
            rw [← Result.ok_injective hg1]
            exact Leap.Refinement.Models.usize_wrapping_succ_val cursor hlt (by rw [hng]; exact n.groups.property)
          have hordPushVal := vec_push hordPush
          have hownProps :
              (ownPrefix1 = false → ownPrefix = false) ∧
              (ownPrefix1 = false → nested = 0#usize →
                ∀ paramSlice, small_args.Arguments.as_slice params = .ok paramSlice →
                  inductive.Nested.has_own_prefix input.t (alloc.vec.Vec.deref all) paramSlice = .ok false) := by
            by_cases hnst0 : nested = 0#usize
            · rw [ite_eq_left hnst0] at hown1
              obtain ⟨s2, hs2, hown1⟩ := bind_eq_ok hown1
              obtain ⟨bHas, hbHas, hown1⟩ := bind_eq_ok hown1
              cases bHas with
              | true =>
                simp only [↓reduceIte] at hown1
                cases Result.ok_injective hown1
                exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hown1
                have heq := Result.ok_injective hown1
                subst ownPrefix1
                refine ⟨fun h => h, fun _ _ paramSlice hps => ?_⟩
                have hs2Eq := Result.ok_injective (hs2.symm.trans hps)
                subst s2
                exact hbHas
            · rw [ite_eq_right hnst0] at hown1
              have heq := Result.ok_injective hown1
              subst ownPrefix1
              exact ⟨fun h => h, fun _ h0 => absurd h0 hnst0⟩
          apply ih groupOf1 ordinary1 ownPrefix1 g1 order run (by rw [hg1Val]; exact Nat.succ_le_of_lt hlt)
            (by rw [hordPushVal, List.length_append, List.length_singleton, hordLen, hg1Val])
          intro j start hjLt hstartJ
          have hjLe : j ≤ cursor.val := by omega
          rcases Nat.lt_or_eq_of_le hjLe with hjStrict | rfl
          · obtain ⟨hprevMap, hprevEntry⟩ := hprev j start hjStrict hstartJ
            refine ⟨?_, ?_⟩
            · intro k p hk1 hk2 hpAt hnoLater
              have hnotAtCur : ∀ k' p', startK.val ≤ k' → k' < endIdx.val →
                  n.mapping.val[k']? = some p' → p'.1 ≠ p.1 := by
                intro k' p' hk1' hk2' hp'
                rw [hendVal] at hk2'
                exact hnoLater cursor.val startK k' p' hjStrict (by omega) hstartAt hk1' hk2' hp'
              rw [(hrange p.1).2 hnotAtCur]
              exact hprevMap k p hk1 hk2 hpAt (fun j' s' k' p' h1 h2 => hnoLater j' s' k' p' h1 (by omega))
            · intro hown1False
              obtain ⟨p0, hd0, pr0, c0, b0, d0, pn0, in0, ct0, r0, rf0, ns0, al0, rs0, ix0,
                hm0, hsp0, hnv0, hget0, hk0, hord0, hpfx0⟩ := hprevEntry (hownProps.1 hown1False)
              have hjOrdLt : j < ordinary.val.length := hordLen ▸ hjStrict
              exact ⟨p0, hd0, pr0, c0, b0, d0, pn0, in0, ct0, r0, rf0, ns0, al0, rs0, ix0,
                hm0, hsp0, hnv0, hget0, hk0,
                by rw [hordPushVal, List.getElem?_append_left hjOrdLt]; exact hord0, hpfx0⟩
          · have hstEq : start = startK := Option.some.inj (hstartJ.symm.trans hstartAt)
            subst start
            refine ⟨?_, ?_⟩
            · intro k p hk1 hk2 hpAt _
              rw [← hendVal] at hk2
              exact ⟨cursor, (hrange p.1).1 ⟨k, p, hk1, hk2, hpAt, rfl⟩, rfl⟩
            · intro hown1False
              exact ⟨(mapNm, mapOcc), head, params, container, bConst, d, paramsN, indices, ctors,
                rec, refl, nested, all, res, idx, hmapAt, hspine, hnv, hrEnv, hkind,
                by rw [hordPushVal, List.getElem?_append_right (by omega), hordLen, Nat.sub_self]; rfl,
                hownProps.2 hown1False⟩
        | _ =>
          simp only [hkind] at run
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
    | _ =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
  · rename_i hge
    have hcurEq : cursor.val = ngroups.val := by
      have : ¬ cursor.val < ngroups.val := hge
      omega
    obtain ⟨waiting, fillWaiting, run⟩ := bind_eq_ok run
    obtain ⟨users, fillUsers, run⟩ := bind_eq_ok run
    obtain ⟨iter, makeIter, run⟩ := bind_eq_ok run
    obtain ⟨answer, called, run⟩ := bind_eq_ok run
    cases answer with
    | inl message => cases Result.ok_injective run
    | inr emitted =>
      cases Result.ok_injective run
      have waitSpec := alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize ngroups rfl
      rw [fillWaiting, WP.spec_ok] at waitSpec
      have emptyClone : (core.clone.CloneallocvecVec core.clone.CloneUsize).clone
          (alloc.vec.Vec.new Usize) = .ok (alloc.vec.Vec.new Usize) :=
        vec_clone_ok (inst := core.clone.CloneUsize) (fun _ => rfl) _
      have usersSpec := alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize)
        (alloc.vec.Vec.new Usize) ngroups emptyClone
      rw [fillUsers, WP.spec_ok] at usersSpec
      have hinitCounters : groupCounters ngroups waiting users := by
        refine ⟨by rw [waitSpec.1, List.length_replicate], ?_⟩
        intro q count read
        have zero := (List.mem_replicate.mp (waitSpec.1 ▸ List.mem_of_getElem? read)).2
        subst count
        simp [usersSpec.1, alloc.vec.Vec.new]
      have hinitUsersOrd : ∀ row ∈ users.val, ∀ x ∈ row.val, ordinary.val[x.val]? = some true := by
        intro row hrow x hx
        have hnil := (List.mem_replicate.mp (usersSpec.1 ▸ hrow)).2
        subst row
        simp [alloc.vec.Vec.new] at hx
      have hiterRest : sliceRest iter = n.ctors.val := by
        unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
          core.slice.Slice.iter at makeIter
        cases Result.ok_injective makeIter
        simp [sliceRest, alloc.vec.Vec.val]
      obtain ⟨hownFalse, hnd, hlt, hord, hlen, fu, _, htopo, hctors⟩ :=
        group_order_ctors ngroups groupOf ordinary ownPrefix cursor _ _ _ _ _ _ called
          hpWF heWF hinitCounters hinitUsersOrd
      refine ⟨hnd, hlt, ordinary.val, groupOf.contents.lookup, by rw [hordLen, hcurEq, hng],
        hord, nodup_ordinary_complete hnd hord hlen, ?_, ?_⟩
      · intro j start hjAt
        have hjLt : j < cursor.val := by
          have := (List.getElem?_eq_some_iff.mp hjAt).1
          omega
        obtain ⟨hmapJ, hentryJ⟩ := hprev j start hjLt hjAt
        refine ⟨fun k p hk1 hk2 hpAt hnoLater =>
          hmapJ k p hk1 hk2 hpAt (fun j' s' k' p' h1 _ => hnoLater j' s' k' p' h1),
          hentryJ hownFalse⟩
      · intro c hc fromG toG e nm us hfrom hfromOrd hnb hcell hget hne htoOrd
        obtain ⟨urow, hurow, hfromIn⟩ :=
          hctors c (by rw [hiterRest]; exact hc) fromG toG e nm us hfrom hfromOrd hnb hcell hget hne htoOrd
        obtain ⟨i, slot, hiAt, hslotVal⟩ := nodup_ordinary_complete hnd hord hlen fromG.val hfromOrd
        have hslotEq : slot = fromG := UScalar.eq_of_val_eq hslotVal
        subst slot
        obtain ⟨j, hjLt, hjAt⟩ := htopo i fromG hiAt toG urow hurow hfromIn
        exact ⟨i, j, hjLt, hiAt, hjAt⟩

/-- Full specification of an accepted `Nested::group_order` run: `order` is a duplicate-free list
of all and only ordinary group indices, every ordinary group passes `has_own_prefix = false`, and
every cross-group constant dependency from an ordinary group's constructor into another ordinary
group places the target group strictly before the source group in `order`. -/
theorem nested_group_order_spec {nst : inductive.Nested} {input : parse.Input}
    {order : alloc.vec.Vec Usize}
    (hpWF : ArenaWF input.t.scope.packed) (heWF : ArenaWF input.t.scope.extra)
    (hcall : inductive.Nested.group_order nst input = .ok (.Ok order)) :
    order.val.Nodup ∧ (∀ g ∈ order.val, g.val < nst.groups.val.length) ∧
    ∃ (ordinary : List Bool) (groupMap : U32 → Option Usize),
      ordinary.length = nst.groups.val.length ∧
      (∀ x ∈ order.val, ordinary[x.val]? = some true) ∧
      (∀ (g : Nat), ordinary[g]? = some true →
        ∃ (pos : Nat) (slot : Usize), order.val[pos]? = some slot ∧ slot.val = g) ∧
      (∀ (g : Nat) (start : Usize), nst.groups.val[g]? = some start →
        let endIdx := ((nst.groups.val[g + 1]?).map (·.val)).getD nst.mapping.val.length
        (∀ (k : Nat) (p : U32 × U32), start.val ≤ k → k < endIdx →
          nst.mapping.val[k]? = some p →
          (∀ (g' : Nat) (s' : Usize) (k' : Nat) (p' : U32 × U32),
            g < g' → nst.groups.val[g']? = some s' →
            s'.val ≤ k' → k' < ((nst.groups.val[g' + 1]?).map (·.val)).getD nst.mapping.val.length →
            nst.mapping.val[k']? = some p' → p'.1 ≠ p.1) →
          ∃ slot, groupMap p.1 = some slot ∧ slot.val = g) ∧
        ∃ p head params container b d paramsN indices ctors rec refl nested all res idx,
          nst.mapping.val[start.val]? = some p ∧
          term.Terms.spine input.t p.2 = .ok (head, params) ∧
          scope_backend.Storage.view_node input.t.scope head = .ok (.Const container b) ∧
          env.Environment.get input.env container = .ok (.Ok d) ∧
          d.kind = .Inductive paramsN indices ctors rec refl nested all res idx ∧
          ordinary[g]? = some (decide (nested = 0#usize)) ∧
          (nested = 0#usize →
            ∀ paramSlice, small_args.Arguments.as_slice params = .ok paramSlice →
              ∀ param ∈ paramSlice.val,
                ∃ pHead pArgs, term.Terms.spine input.t param = .ok (pHead, pArgs) ∧
                  ∀ pArgsSlice sib sibB,
                    scope_backend.Storage.view_node input.t.scope pHead = .ok (.Const sib sibB) →
                    sib ∈ all.val →
                    small_args.Arguments.Insts.CoreOpsDerefDerefSliceU32.deref pArgs = .ok pArgsSlice →
                    pArgsSlice.val.length < paramSlice.val.length →
                    ∃ (k : Nat) (h1 : k < pArgsSlice.val.length) (h2 : k < paramSlice.val.length),
                      term.Terms.same_nested_key input.t (pArgsSlice.val[k]'h1) (paramSlice.val[k]'h2) = .ok false)) ∧
      (∀ c ∈ nst.ctors.val, ∀ fromG toG e nm us,
        groupMap c.induct = some fromG →
        ordinary[fromG.val]? = some true →
        NodeBelow (termCell input.t.scope) c.d.ty e →
        termCell input.t.scope e.val = some (.Const nm us) →
        groupMap nm = some toG →
        toG ≠ fromG →
        ordinary[toG.val]? = some true →
        ∃ (i j : Nat), j < i ∧ order.val[i]? = some fromG ∧ order.val[j]? = some toG) := by
  unfold inductive.Nested.group_order at hcall
  obtain ⟨groupOf, _, hcall⟩ := bind_eq_ok hcall
  have hng : (alloc.vec.Vec.len nst.groups).val = nst.groups.val.length := rfl
  obtain ⟨hnd, hlt, ord, gmap, hordLen, hordMem, hordComp, hgroups, hctors⟩ :=
    group_order_init nst input _ hpWF heWF hng groupOf _ false 0#usize order hcall
      (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new])
      (fun _ _ h => by cases h)
  refine ⟨hnd, hlt, ord, gmap, hordLen, hordMem, hordComp, ?_, hctors⟩
  intro g start hstart
  obtain ⟨hmapG, p, head, params, container, b, d, pn, ind, ct, rec, refl, nested, all, res, idx,
    hmp, hsp, hnv, hget, hkd, hordAt, hpfx⟩ := hgroups g start hstart
  refine ⟨hmapG, p, head, params, container, b, d, pn, ind, ct, rec, refl, nested, all, res, idx,
    hmp, hsp, hnv, hget, hkd, hordAt, fun h0 paramSlice hps => ?_⟩
  have hfalse := hpfx h0 paramSlice hps
  simpa only [vec_deref_val] using has_own_prefix_false hfalse

/-- An accepted nested group order contains distinct, in-range group indices. -/
theorem nested_group_order_sim {nst : inductive.Nested} {s : parse.Input}
    {order : alloc.vec.Vec Usize}
    (hpWF : ArenaWF s.t.scope.packed) (heWF : ArenaWF s.t.scope.extra)
    (hcall : inductive.Nested.group_order nst s = .ok (.Ok order)) :
    order.val.Nodup ∧ ∀ g ∈ order.val, g.val < nst.groups.val.length :=
  let h := nested_group_order_spec hpWF heWF hcall
  ⟨h.1, h.2.1⟩

end Layered.Stateful

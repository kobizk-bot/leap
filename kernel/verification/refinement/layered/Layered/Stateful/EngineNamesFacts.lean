import Layered.Stateful.EnginePhysFrame
import Layered.Check.EnvOK

/-! Name sources and write invariants for the evaluator's name frame. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_get_usize_spec)
open Layered.Terms Layered.Check

namespace Layered.Stateful

/-- The parts of an engine an evaluator run keeps fixed. -/
structure NamesKey where
  env : env.Environment
  known : nbe.Known
  context : synthetic.Context
  params : alloc.vec.Vec U32

/-- The fixed parts of an engine. -/
def NamesKey.of (en : nbe.Engine) : NamesKey := ⟨en.env, en.known, en.context, en.params⟩

/-- Every source of the names an evaluator run can store, in a value, a level or the pending failure,
is bounded by the environment's name count: the term cells of `t`, the declaration rows, the known
names, the context and the parameters. -/
structure NamesKeyOK (rows : U32 → Option env.Decl) (t : term.Terms) (k : NamesKey) : Prop where
  terms : TermNamesIn t k.env.names
  envRows : EnvRows k.env rows
  envNames : EnvNamesIn rows (arenaLen k.env.names)
  known : KnownNamesIn k.known k.env.names
  context : ContextNamesIn k.context k.env.names
  params : ∀ p ∈ k.params.val, p.val < arenaLen k.env.names

/-- The name half of an engine at key `k`: its fixed parts are `k`'s, and every name handle in its
store and pending failure is below `k`'s name count. -/
def EngineNamesCore (k : NamesKey) (en : nbe.Engine) : Prop :=
  en.env = k.env ∧ en.known = k.known ∧ en.context = k.context ∧ en.params = k.params ∧
    StoreNamesOK en.s k.env.names ∧ ∀ f, en.failure = some f → FailureNamesOK f k.env.names

end Layered.Stateful
namespace Layered.Stateful

/-- Fixed data shared by the evaluator's name-preservation predicates. -/
structure NamesFrameContext where
  t : term.Terms
  key : NamesKey
  rows : U32 → Option env.Decl

abbrev NamesFrameContext.names (c : NamesFrameContext) := c.key.env.names
abbrev NamesFrameContext.count (c : NamesFrameContext) := arenaLen c.names

def HeadNamesIn (N : Nat) : nbe.Head → Prop
  | .Const n _ _ | .Proj n _ _ => n.val < N
  | _ => True

def ValNamesIn (N : Nat) : nbe.Val → Prop
  | .Neutral h _ => HeadNamesIn N h
  | _ => True

@[reducible] def SlotNamesIn (N : Nat) (v : alloc.vec.Vec nbe.Slot) : Prop :=
  ∀ (i : Nat) (slot : nbe.Slot), v.val[i]? = some slot → ValNamesIn N slot.val

def StoreNamesIn (N : Nat) (s : nbe.Store) : Prop :=
  LevelNamesIn N s.u.levels ∧ SlotNamesIn N s.vals

private theorem valNamesIn_match (N : Nat) (v : nbe.Val) :
    ValNamesIn N v ↔ (match v with
      | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < N
      | _ => True) := by
  cases v <;> try rfl
  rename_i h _
  cases h <;> rfl

theorem StoreNamesOK.toIn {s : nbe.Store} {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (h : StoreNamesOK s names) : StoreNamesIn (arenaLen names) s :=
  ⟨h.lvlNames, fun i slot hi => (valNamesIn_match _ _).mpr (h.valNames i slot hi)⟩

theorem StoreNamesIn.toOK {s : nbe.Store} {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (h : StoreNamesIn (arenaLen names) s) : StoreNamesOK s names :=
  ⟨h.1, fun i slot hi => (valNamesIn_match _ _).mp (h.2 i slot hi)⟩

def EngineNamesIn (c : NamesFrameContext) (en : nbe.Engine) : Prop :=
  en.t = c.t ∧ en.env = c.key.env ∧
  en.packed.val <+: arenaVals c.t.scope.packed ∧ en.extra.val <+: arenaVals c.t.scope.extra ∧
  StoreNamesIn c.count en.s ∧ ∀ f, en.failure = some f → FailureNamesOK f c.names

def ViewNamesIn (c : NamesFrameContext) (v : nbe.View) : Prop :=
  v.t = c.t ∧ v.env = c.key.env ∧
  v.packed.val <+: arenaVals c.t.scope.packed ∧ v.extra.val <+: arenaVals c.t.scope.extra ∧
  StoreNamesIn c.count v.s

theorem EngineNamesIn.core {c : NamesFrameContext} {en : nbe.Engine}
    (h : EngineNamesIn c en) (hk : NamesKey.of en = c.key) : EngineNamesCore c.key en := by
  obtain ⟨_, he, _, _, hs, hf⟩ := h
  exact ⟨he, congrArg NamesKey.known hk, congrArg NamesKey.context hk,
    congrArg NamesKey.params hk, hs.toOK, hf⟩

theorem const_name_of_packed {c : NamesFrameContext}
    (hp : TermsPhysOK c.t) (hk : NamesKeyOK c.rows c.t c.key)
    {p : scope_backend.PackedNode} (h : ∃ i, arenaCell c.t.scope.packed i = some p)
    (hkind : p.kind = .Const) : p.a.val < c.count := by
  obtain ⟨i, hi⟩ := h
  have hlt : i < termLen c.t.scope := ArenaWF.some_lt hp.store.terms.store.packed hi
  have hb := hp.store.terms.store.packedBound
  have hlen : termLen c.t.scope = arenaLen c.t.scope.packed := rfl
  have h32 : i < 2 ^ UScalarTy.U32.numBits := by
    have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    omega
  let e : U32 := UScalar.ofNatCore i h32
  have he : e.val = i := UScalar.ofNatCore_val_eq h32
  obtain ⟨r, hr⟩ := hp.store.terms.decodes e (by rwa [he])
  obtain ⟨node, hn⟩ := rawTermDenotes_cell hr
  rw [he] at hn
  have nameOK := hk.terms.nodes i node hn
  rw [termCell_eq, hi] at hn
  change packedTerm c.t.scope p = some node at hn
  rw [packedTerm, hkind] at hn
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hn
  obtain ⟨_, _, _, _, rfl⟩ := hn
  exact nameOK

theorem projection_name_of_extra {c : NamesFrameContext}
    (hk : NamesKeyOK c.rows c.t c.key)
    {p : scope_backend.PackedNode} (h : ∃ i, arenaCell c.t.scope.packed i = some p)
    (hkind : p.kind = .Proj) {a : Array U32 2#usize} {n i : U32}
    (ha : arenaCell c.t.scope.extra p.b.val = some a)
    (hn : a.val[0]? = some n) (hi : a.val[1]? = some i) : n.val < c.count := by
  obtain ⟨j, hj⟩ := h
  apply hk.terms.nodes j (.Proj n i p.a)
  rw [termCell_eq, hj]
  change packedTerm c.t.scope p = _
  rw [packedTerm, hkind]
  simp only [Option.bind_eq_bind, ha, Option.bind_some, hn, hi]

theorem view_names_packed_cell {c : NamesFrameContext} {v : nbe.View} {e : U32}
    {p : scope_backend.PackedNode}
    (h : nbe.View.impl.packed v e = .ok p) (hv : ViewNamesIn c v) (ht : TermsPhysOK c.t) :
    ∃ i, arenaCell c.t.scope.packed i = some p := by
  obtain ⟨hvt, _, hpre, _, _⟩ := hv
  unfold nbe.View.impl.packed at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at ho
  dsimp only at ho
  unfold core.slice.index.Usize.get at ho
  have ho' := (Result.ok_injective ho).symm
  refine ⟨e.val, ?_⟩
  cases o with
  | none =>
    rw [hvt] at h
    unfold scope_backend.Storage.packed_ref at h
    simp only [lift, bind_ok] at h
    have := ht.store.terms.store.packed.arenaCell_of_packed_uncached h
    rwa [cast_usize_val] at this
  | some q =>
    cases Result.ok_injective h
    rw [Slice.getElem?_Usize_eq, cast_usize_val] at ho'
    rw [arenaCell_eq_vals ht.store.terms.store.packed]
    obtain ⟨rest, hrest⟩ := hpre
    rw [← hrest, List.getElem?_append_left]
    · exact ho'.symm
    · exact (List.getElem?_eq_some_iff.mp ho'.symm).1

theorem view_names_extra_cell {c : NamesFrameContext} {v : nbe.View} {e : U32}
    {a : Array U32 2#usize}
    (h : nbe.View.impl.extra v e = .ok a) (hv : ViewNamesIn c v) (ht : TermsPhysOK c.t) :
    arenaCell c.t.scope.extra e.val = some a := by
  obtain ⟨hvt, _, _, hpre, _⟩ := hv
  unfold nbe.View.impl.extra at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at ho
  dsimp only at ho
  unfold core.slice.index.Usize.get at ho
  have ho' := (Result.ok_injective ho).symm
  cases o with
  | none =>
    rw [hvt] at h
    unfold scope_backend.Storage.extra_pair at h
    simp only [lift, bind_ok] at h
    have := ht.store.terms.store.extra.arenaCell_of_extra_uncached h
    rwa [cast_usize_val] at this
  | some q =>
    cases Result.ok_injective h
    rw [Slice.getElem?_Usize_eq, cast_usize_val] at ho'
    rw [arenaCell_eq_vals ht.store.terms.store.extra]
    obtain ⟨rest, hrest⟩ := hpre
    rw [← hrest, List.getElem?_append_left]
    · exact ho'.symm
    · exact (List.getElem?_eq_some_iff.mp ho'.symm).1

/-- Slot metadata may change independently of the stored value. -/
theorem SlotNamesIn.update {v : alloc.vec.Vec nbe.Slot} {N : Nat} {i : Usize}
    {x y : nbe.Slot} {back : nbe.Slot → alloc.vec.Vec nbe.Slot} (hv : SlotNamesIn N v)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot) v i = .ok (x, back))
    (hy : y.val = x.val) : SlotNamesIn N (back y) := by
  obtain ⟨hr, hs⟩ := Layered.Nbe.vec_index_mut_val h
  intro j slot hj
  rw [hs] at hj
  by_cases hji : i.val = j
  · subst hji
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    simp only [List.getElem?_set, hlt, ite_true, Option.some.injEq] at hj
    subst hj
    rw [hy]
    exact hv _ x hr
  · simp only [List.getElem?_set, hji, ite_false] at hj
    exact hv j slot hj

theorem SlotNamesIn.push {v v' : alloc.vec.Vec nbe.Slot} {N : Nat} {x : nbe.Slot}
    (hv : SlotNamesIn N v) (hx : ValNamesIn N x.val) (h : alloc.vec.Vec.push v x = .ok v') :
    SlotNamesIn N v' := by
  intro i slot hi
  have hm := List.mem_of_getElem? hi
  rw [vec_push_val_phys h, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hm
    exact hv j slot (List.getElem?_eq_some_iff.mpr ⟨hj, hjv⟩)
  · exact hx

theorem view_names_val {c : NamesFrameContext} {v : nbe.View} {x : nbe.V} {out : nbe.Val}
    (h : nbe.View.val v x = .ok out) (hv : ViewNamesIn c v) : ValNamesIn c.count out := by
  unfold nbe.View.val at h
  simp only [lift, bind_ok] at h
  obtain ⟨sl, hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hi, hcell⟩ := Leap.Refinement.Models.vec_index_val hs
  exact hv.2.2.2.2.2 _ sl (by rw [List.getElem?_eq_getElem hi, hcell])

end Layered.Stateful

namespace Layered.Stateful

/-- Extending a universe arena can only expose a new cell with the appended constructor. -/
theorem LevelNamesIn.push {N : Nat} {a a' : verified_arena.Arena level_ast.Univ} {u : level_ast.Univ}
    (ha : LevelNamesIn N a) (hu : UnivNamesIn N u) (h : verified_arena.Arena.push a u = .ok a') :
    LevelNamesIn N a' := by
  unfold verified_arena.Arena.push at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have happ := vec_push_val_phys hv
  cases Result.ok_injective h
  intro i node hcell
  by_cases hi : i ≤ Usize.max
  · have hi' : i < 2 ^ UScalarTy.Usize.numBits := by
      have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega
    let j := Usize.ofNatCore i hi'
    have hj : j.val = i := UScalar.ofNatCore_val_eq hi'
    let off := (core.num.Usize.wrapping_sub j a.base.len).val
    by_cases hnew : a.base.values.val[j.val]? = none ∧ off = a.tail.val.length
    · have hget : verified_arena.Arena.try_get ArenaRecord.record { a with tail := v } j =
          .ok (some u) := by
        unfold verified_arena.Arena.try_get storage.Base.get_with_tail
        simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec, alloc.vec.Vec.deref,
          Slice.from_val, happ, hnew.1]
        have hoff : (core.num.Usize.wrapping_sub j a.base.len).val = a.tail.val.length := hnew.2
        rw [hoff, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hnewcell := arenaCell_of_try_get hget
      rw [hj, hcell] at hnewcell
      cases hnewcell
      exact hu
    · apply ha i node
      rw [← hcell]
      apply arenaCell_congr
      intro k hk
      have he : k = j := UScalar.eq_of_val_eq (hk.trans hj.symm)
      subst k
      unfold verified_arena.Arena.try_get storage.Base.get_with_tail
      simp only [alloc.sync.Arc.deref, lift, bind_ok, slice_get_usize_spec,
        alloc.vec.Vec.deref, Slice.from_val, happ]
      split
      · rename_i hn
        have hne : off ≠ a.tail.val.length := fun heq => hnew ⟨hn, heq⟩
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · rw [List.getElem?_append_left (show off < a.tail.val.length from hlt)]
        · have hv' : (a.tail.val ++ [u])[off]? = none := List.getElem?_eq_none (by simp; omega)
          have ha' : a.tail.val[off]? = none := List.getElem?_eq_none (by omega)
          rw [hv', ha']
      · rfl
  · rw [arenaCell_of_gt_max _ hi] at hcell
    cases hcell

theorem intern_keeps_level_names {N : Nat} {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {node : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern source hints node = .ok (o, source', hints'))
    (ha : LevelNamesIn N source) (hu : UnivNamesIn N node) : LevelNamesIn N source' := by
  unfold verified_level_store.intern at h
  obtain ⟨len, _, h⟩ := bind_eq_ok h
  obtain ⟨bf, hbf, h⟩ := bind_eq_ok h
  cases bf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact ha
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨o0, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr t =>
      cases Result.ok_injective h
      cases o0 with
      | none => simp at hs
      | some hit =>
        simp only [lift, bind_ok] at hs
        obtain ⟨o1, _, hs⟩ := bind_eq_ok hs
        cases o1 with
        | none => simp at hs
        | some old =>
          simp only [Aeneas.Std.bind_assoc] at hs
          obtain ⟨bs, _, hs⟩ := bind_eq_ok hs
          cases bs with
          | false => simp at hs
          | true =>
            simp only [↓reduceIte, bind_ok] at hs
            cases Result.ok_injective hs
            exact ha
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h
        exact ha
      · simp only [lift, bind_ok] at h
        split at h
        · cases Result.ok_injective h
          exact ha
        · rename_i hneMax _
          obtain ⟨source1, hpush, h⟩ := bind_eq_ok h
          obtain ⟨hints1, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact LevelNamesIn.push ha hu hpush

theorem level_max_names {N : Nat} {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {x y : U32} {r : Option U32}
    (h : verified_level_store.make_max a m x y = .ok (r, a', m')) (ha : LevelNamesIn N a) :
    LevelNamesIn N a' := by
  unfold verified_level_store.make_max at h
  split at h
  · cases Result.ok_injective h; exact ha
  split at h
  · cases Result.ok_injective h; exact ha
  split at h
  · cases Result.ok_injective h; exact ha
  · exact intern_keeps_level_names h ha trivial

theorem level_imax_names {N : Nat} {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {x y : U32} {r : Option U32}
    (h : verified_level_store.make_imax a m x y = .ok (r, a', m')) (ha : LevelNamesIn N a) :
    LevelNamesIn N a' := by
  unfold verified_level_store.make_imax at h
  split at h
  · cases Result.ok_injective h; exact ha
  split at h
  · cases Result.ok_injective h; exact ha
  split at h
  · cases Result.ok_injective h; exact ha
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · exact level_max_names h ha
  · exact intern_keeps_level_names h ha trivial

theorem substitute_keeps_level_names (N : Nat) (ps us : Slice U32) :
    ∀ (a : verified_arena.Arena level_ast.Univ) (h : verified_interner.Interner level_ast.Univ U32)
      (i : U32) (out : Option U32 × verified_arena.Arena level_ast.Univ ×
        verified_interner.Interner level_ast.Univ U32),
      verified_level_subst.substitute a h i ps us = .ok out →
      LevelNamesIn N a → LevelNamesIn N out.2.1 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call hn
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact hn
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact hn
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left hn
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      have hna := ih _ _ _ _ left hn
      exact intern_keeps_level_names intern hna trivial
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have hna1 := ih _ _ _ _ left hn
    cases v with
    | none => cases Result.ok_injective call; exact hna1
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have hna2 := ih _ _ _ _ right hna1
      cases w with
      | none => cases Result.ok_injective call; exact hna2
      | some v =>
        first
          | exact level_max_names call hna2
          | exact level_imax_names call hna2

end Layered.Stateful

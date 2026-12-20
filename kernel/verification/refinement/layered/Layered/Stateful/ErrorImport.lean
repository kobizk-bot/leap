import Layered.Check.InputBuilders
import Layered.Stateful.Phys

/-!
# The error importer's term frame

`error::Importer` copies the terms an error refers to from its `source` store into its `target`
store: `Error::attach` imports from the checker's terms into a fresh `Terms`, and `Error::import`
from an attached error's private terms back into the caller's. Every node and level it writes is a
source cell with its children replaced by handles it wrote before, so the target stays a sound,
name-bounded extension of where it started whenever the source's names are bounded too.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check

namespace Layered.Stateful

open Leap.Refinement.Fixpoint

/-- The importer reads `src` and its target is a sound, name-bounded extension of `t₀`. -/
structure ImporterOK (names : verified_arena.Arena (alloc.sync.Arc Str)) (src t₀ : term.Terms)
    (imp : error.Importer) : Prop where
  source : imp.source = src
  target : TermsPhysOK imp.target
  targetNames : TermNamesIn imp.target names
  grows : TermsPrefix t₀ imp.target

private theorem array_index_usize_eq {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : a.index_usize i = Result.ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    simpa using hy

/-- A node `Storage::unpack` returns keeps the names of the store's cells. Route: `unpack` reads the
packed cell at `e` (`arenaCell_of_index`), so `e` is in range and `termCell sc e` is some `m`
(`hok.terms.decodes`); `m` and `n` decode the same packed cell, so they have the same constructor
and name field: follow the case split of `Leap.Refinement.Terms.termCell_of_unpack`, comparing only
the name of `Const` and `Proj` (no `constLevels`, so no 64-bit premise). -/
theorem unpack_cellNames {N : Nat} {L : verified_arena.Arena level_ast.Univ}
    {sc : scope_backend.Storage} {e : U32} {n : expr_ast.Node}
    (hok : StoreOK L sc) (hn : AllCellNames N sc)
    (h : scope_backend.Storage.unpack sc e = .ok n) : CellNamesIn N n := by
  unfold scope_backend.Storage.unpack at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell : arenaCell sc.packed e.val = some p := by
    have := hok.terms.store.packed.arenaCell_of_packed_uncached hp
    rwa [cast_usize_val] at this
  have hlt : e.val < termLen sc := hok.terms.store.packed.some_lt hcell
  obtain ⟨raw, hraw⟩ := hok.terms.decodes e hlt
  obtain ⟨m, hm⟩ : ∃ m, termCell sc e.val = some m := by
    cases hraw <;> exact ⟨_, ‹termCell sc e.val = some _›⟩
  have hnm : CellNamesIn N m := hn e.val m hm
  unfold termCell at hm
  simp only [hcell, Option.bind_eq_bind, Option.bind_some] at hm
  unfold scope_backend.Storage.unpack_packed scope_backend.PackedNode.decode_view at h
  cases hk : p.kind <;> simp only [hk, bind_ok] at h hm ⊢
  case Bound | Free | «Sort» | App | Lam | Pi =>
    cases Result.ok_injective h
    trivial
  case Const =>
    obtain ⟨us, _, h⟩ := bind_eq_ok h
    simp only [smallvec.SmallVec.into_vec, bind_ok] at h
    obtain ⟨ua, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨ls, -, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨us', -, hm⟩ := Option.bind_eq_some_iff.mp hm
    cases Option.some.inj hm
    exact hnm
  case Let =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨a, _, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, _, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b, _, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    cases Result.ok_injective h
    trivial
  case Proj =>
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨a, ha, hnv⟩ := bind_eq_ok hnv
    obtain ⟨v, hv, hnv⟩ := bind_eq_ok hnv
    obtain ⟨b, hb, hnv⟩ := bind_eq_ok hnv
    cases Result.ok_injective hnv
    cases Result.ok_injective h
    unfold scope_backend.Storage.unpack_packed.closure.Insts.CoreOpsFunctionFnOnceTupleU32ArrayU322.call_once at ha
    simp only [lift, bind_ok] at ha
    have hx := hok.terms.store.extra.arenaCell_of_extra_uncached ha
    rw [cast_usize_val] at hx
    have h0 := array_index_usize_eq hv
    have h1 := array_index_usize_eq hb
    have hz0 : (0#usize).val = 0 := rfl
    have hz1 : (1#usize).val = 1 := rfl
    rw [hz0] at h0
    rw [hz1] at h1
    rw [hx] at hm
    dsimp only [Option.bind] at hm
    rw [h0] at hm
    dsimp only [Option.bind] at hm
    rw [h1] at hm
    simp only at hm
    cases Option.some.inj hm
    exact hnm
  case Nat | Str =>
    obtain ⟨a, _, h⟩ := bind_eq_ok h
    obtain ⟨a1, _, h⟩ := bind_eq_ok h
    obtain ⟨a2, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    trivial

/-- Writing a level whose names are bounded into the importer's target keeps `ImporterOK`, whatever
the level memo becomes. Route: `term.Terms.level self.target nd` unfolds to this write
(`hlev : term.Terms.level self.target nd = .ok (out, { self.target with u })` by unfolding and the
equation `h`), then `terms_level_phys_frame` and `TermsPrefix.trans`. -/
theorem importer_write_level_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {self : error.Importer} {nd : level_ast.Univ} {out : U32} {u : term.Universes}
    (hi : ImporterOK names src t₀ self) (hnd : UnivNamesIn (arenaLen names) nd)
    (h : term.Universes.level self.target.u nd = .ok (out, u))
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ImporterOK names src t₀ { self with target := { self.target with u }, levels := hm } := by
  have hlev : term.Terms.level self.target nd = .ok (out, { self.target with u }) := by
    unfold term.Terms.level
    rw [h]
    simp only [bind_ok]
    rfl
  obtain ⟨ht, hn, hpre, -⟩ := terms_level_phys_frame hi.target hi.targetNames hnd hlev
  exact ⟨hi.source, ht, hn, hi.grows.trans hpre⟩

/-- The level import loop keeps `ImporterOK`. Route: `partial_induct error.Importer.level_loop`; a
`ready` entry writes `node1` by `importer_write_level_ok`: `node1` is `Zero`, the source's `Param`
read at `l` (`arenaCell_of_index`, then `hsn.levels`), or `Succ`/`Max`/`IMax` of handles (no
names); the other steps only push to the work list or read the map. -/
theorem importer_level_loop_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i i' : error.Importer),
      error.Importer.level_loop ret i = .ok i' → ImporterOK names src t₀ i → ImporterOK names src t₀ i' := by
  partial_induct error.Importer.level_loop
  intro loop ih ret i i' h hi
  obtain ⟨⟨o, ret1⟩, hpop, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hi
  | some p =>
    obtain ⟨l, ready⟩ := p
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    split at h
    · exact ih ret1 i i' h hi
    · simp only [lift, bind_ok] at h
      obtain ⟨node, hnode, h⟩ := bind_eq_ok h
      have hcell : arenaCell i.source.u.levels l.val = some node := by
        have := arenaCell_of_index (α := level_ast.Univ) hnode
        rwa [U32.cast_Usize_val_eq] at this
      split at h
      · obtain ⟨node1, hn1, h⟩ := bind_eq_ok h
        have hunc : UnivNamesIn (arenaLen names) node1 := by
          cases node with
          | Zero => cases Result.ok_injective hn1; trivial
          | Param p2 =>
            cases Result.ok_injective hn1
            have hc' : arenaCell src.u.levels l.val = some (.Param p2) := by
              rw [← hi.source]; exact hcell
            exact hsn.levels l.val _ hc'
          | Succ a => obtain ⟨i2, _, hn1⟩ := bind_eq_ok hn1; cases Result.ok_injective hn1; trivial
          | Max a b1 =>
            obtain ⟨i2, _, hn1⟩ := bind_eq_ok hn1
            obtain ⟨i3, _, hn1⟩ := bind_eq_ok hn1
            cases Result.ok_injective hn1; trivial
          | IMax a b1 =>
            obtain ⟨i2, _, hn1⟩ := bind_eq_ok hn1
            obtain ⟨i3, _, hn1⟩ := bind_eq_ok hn1
            cases Result.ok_injective hn1; trivial
        obtain ⟨⟨out, u⟩, hlev', h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        have hlev : term.Terms.level i.target node1 = .ok (out, { i.target with u }) := by
          unfold term.Terms.level
          rw [hlev']
          simp only [bind_ok]
          rfl
        obtain ⟨ht, hn, hpre, -⟩ := terms_level_phys_frame hi.target hi.targetNames hunc hlev
        exact ih ret1 _ i' h ⟨hi.source, ht, hn, hi.grows.trans hpre⟩
      · obtain ⟨ret2, _, h⟩ := bind_eq_ok h
        obtain ⟨s', _, h⟩ := bind_eq_ok h
        obtain ⟨todo, _, h⟩ := bind_eq_ok h
        exact ih todo i i' h hi

/-- `Importer::level` keeps `ImporterOK`. Route: unfold; `importer_level_loop_ok`. -/
theorem importer_level_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) {i i' : error.Importer} {root r : U32}
    (h : error.Importer.level i root = .ok (r, i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  unfold error.Importer.level at h
  simp only [lift, bind_ok] at h
  obtain ⟨i0, hloop, h⟩ := bind_eq_ok h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact importer_level_loop_ok hsn _ i i' hloop hi

/-- The constant-levels loop keeps `ImporterOK`, in the shape `partial_induct` needs. -/
private theorem importer_expr_loop0_loop0_aux {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hsn : TermNamesIn src names) (root : U32)
    (todo : alloc.vec.Vec (U32 × Bool)) (e : U32) (ready : Bool) (e1 : U32) (ready1 : Bool)
    (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs) (s : Slice U32) (t t1 : term.Terms) :
    ∀ (iter : core.slice.iter.Iter U32) (self : error.Importer) (imported : alloc.vec.Vec U32)
      (out : error.Importer × alloc.vec.Vec U32),
      error.Importer.expr_loop0_loop0 iter self root todo e ready e1 ready1 n n1 us imported s t t1 =
        .ok out →
      ImporterOK names src t₀ self → ImporterOK names src t₀ out.1 := by
  partial_induct error.Importer.expr_loop0_loop0
  intro loop ih iter self imported out h hi
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hi
  | some level =>
    obtain ⟨⟨i0, self1⟩, hlev, h⟩ := bind_eq_ok h
    obtain ⟨imported1, _, h⟩ := bind_eq_ok h
    exact ih iter1 self1 imported1 out h (importer_level_ok hsn hlev hi)

/-- The loop importing a constant's levels keeps `ImporterOK`. Route: `partial_induct
error.Importer.expr_loop0_loop0` with `importer_level_ok`. -/
theorem importer_expr_loop0_loop0_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hsn : TermNamesIn src names) :
    ∀ (iter : core.slice.iter.Iter U32) (self : error.Importer) (root : U32)
      (todo : alloc.vec.Vec (U32 × Bool)) (e : U32) (ready : Bool) (e1 : U32) (ready1 : Bool)
      (n n1 : U32) (us : expr_ast.universe_args.UniverseArgs) (imported : alloc.vec.Vec U32)
      (s : Slice U32) (t t1 : term.Terms) (out : error.Importer × alloc.vec.Vec U32),
      error.Importer.expr_loop0_loop0 iter self root todo e ready e1 ready1 n n1 us imported s t t1 =
        .ok out →
      ImporterOK names src t₀ self → ImporterOK names src t₀ out.1 := by
  intro iter self root todo e ready e1 ready1 n n1 us imported s t t1 out h hi
  exact importer_expr_loop0_loop0_aux hsn root todo e ready e1 ready1 n n1 us s t t1 iter self imported out h hi

/-- Writing a node whose names are bounded into the importer's target keeps `ImporterOK`, whatever
the memo map becomes. Route: `terms_node_phys_frame` on `self.target`, then `TermsPrefix.trans`;
`source` is untouched. -/
theorem importer_write_node_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {self : error.Importer} {nd : expr_ast.Node} {out : U32} {t2 : term.Terms}
    (hi : ImporterOK names src t₀ self) (hnd : NodeNamesIn (arenaLen names) nd)
    (h : term.Terms.node self.target nd = .ok (out, t2))
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ImporterOK names src t₀ { self with target := t2, exprs := hm } := by
  obtain ⟨ht, hn, hpre, -⟩ := terms_node_phys_frame hi.target hi.targetNames hnd h
  exact ⟨hi.source, ht, hn, hi.grows.trans hpre⟩

/-- Writing a constant whose name is bounded into the importer's target keeps `ImporterOK`. Route:
`terms_constant_phys_frame`, then as `importer_write_node_ok`. -/
theorem importer_write_constant_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} {self : error.Importer} {n out : U32} {us : Slice U32} {t1 : term.Terms}
    (hi : ImporterOK names src t₀ self) (hn : n.val < arenaLen names)
    (h : term.Terms.constant self.target n us = .ok (out, t1))
    (hm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global) :
    ImporterOK names src t₀ { self with target := t1, exprs := hm } := by
  obtain ⟨ht, hn, hpre, -⟩ := terms_constant_phys_frame hi.target hi.targetNames hn h
  exact ⟨hi.source, ht, hn, hi.grows.trans hpre⟩

/-- The importer's memo map. -/
abbrev ImportMemo := std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- The memo read `m[k]` of the importer's arms. -/
noncomputable abbrev importerIndex (m : ImportMemo) (k : U32) : Result U32 :=
  std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k

/-- The memo write `m.insert k v` of the importer's arms. -/
noncomputable abbrev importerInsert (m : ImportMemo) (k v : U32) : Result (Option U32 × ImportMemo) :=
  std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v

/-- What a `ready` arm of the expression import loop hands on: a node to write with the importer it
was read under, or (for a constant) an importer that already wrote it. -/
def ImporterReadyOK (names : verified_arena.Arena (alloc.sync.Arc Str)) (src t₀ : term.Terms) :
    (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool)) → Prop
  | .inl (self, _, nd) => ImporterOK names src t₀ self ∧ NodeNamesIn (arenaLen names) nd
  | .inr (self, _) => ImporterOK names src t₀ self

/-- The `Sort` arm. Route: `importer_level_ok`; `NodeNamesIn` of a `Sort` is `True`. -/
theorem importer_ready_sort_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {l : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let (i1, self) ← error.Importer.level i l
      Result.ok (Sum.inl (self, ret1, expr_ast.Node.Sort i1))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  obtain ⟨⟨i1, self1⟩, hlev, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨importer_level_ok hsn hlev hi, trivial⟩

/-- The `Const` arm: its levels are imported, then the constant is written. Route: the two `deref`s
and `Slice.iter` are pure; `importer_expr_loop0_loop0_ok`, then `importer_write_constant_ok` (the
name `n` is the unpacked cell's, `hn`). -/
theorem importer_ready_const_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hsn : TermNamesIn src names) {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)}
    {root e n : U32} {ready : Bool} {us : expr_ast.universe_args.UniverseArgs} {t : term.Terms}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i) (hn : n.val < arenaLen names)
    (h : (do
      let s4 ← expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us
      let i1 := Slice.len s4
      let imported := alloc.vec.Vec.with_capacity U32 i1
      let s5 ← expr_ast.universe_args.UniverseArgs.Insts.CoreOpsDerefDerefSliceU32.deref us
      let iter ← core.slice.Slice.iter s5
      let (i2, us1) ← error.Importer.expr_loop0_loop0 iter i root ret1 e ready e ready n n us imported s5 t i.source
      let s6 := alloc.vec.Vec.deref us1
      let (out, t1) ← term.Terms.constant i2.target n s6
      let (_, hm) ← importerInsert i2.exprs e out
      Result.ok (Sum.inr ({ i2 with target := t1, exprs := hm }, ret1))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  obtain ⟨s4, -, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨s5, -, h⟩ := bind_eq_ok h
  obtain ⟨iter0, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨i2', us1'⟩, hloop, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨⟨wout, wt⟩, hconst, h⟩ := bind_eq_ok h
  unfold importerInsert at h
  obtain ⟨⟨_, whm⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact importer_write_constant_ok (importer_expr_loop0_loop0_ok hsn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop hi) hn hconst whm


/-- The `App` arm: two memo reads, the importer unchanged. Route: peel the reads (`bind_eq_ok`),
`hi`, `trivial`. -/
theorem importer_ready_app_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.App i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  unfold importerIndex at h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨hi, trivial⟩

/-- The `Lam` arm. Route: as `importer_ready_app_ok`. -/
theorem importer_ready_lam_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Lam i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  unfold importerIndex at h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨hi, trivial⟩

/-- The `Pi` arm. Route: as `importer_ready_app_ok`. -/
theorem importer_ready_pi_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Pi i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  unfold importerIndex at h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨hi, trivial⟩

/-- The `Let` arm: three memo reads. Route: as `importer_ready_app_ok`. -/
theorem importer_ready_let_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {a b1 c : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i)
    (h : (do
      let i1 ← importerIndex i.exprs a
      let i2 ← importerIndex i.exprs b1
      let i3 ← importerIndex i.exprs c
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Let i1 i2 i3))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  unfold importerIndex at h
  obtain ⟨i1, _, h⟩ := bind_eq_ok h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  obtain ⟨i3, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨hi, trivial⟩

/-- The `Proj` arm: one memo read; the projection keeps the cell's name. Route: as
`importer_ready_app_ok`, with `hn` for `NodeNamesIn`. -/
theorem importer_ready_proj_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {i : error.Importer} {ret1 : alloc.vec.Vec (U32 × Bool)} {n i1 a : U32}
    {r : (error.Importer × alloc.vec.Vec (U32 × Bool) × expr_ast.Node) ⊕
      (error.Importer × alloc.vec.Vec (U32 × Bool))}
    (hi : ImporterOK names src t₀ i) (hn : n.val < arenaLen names)
    (h : (do
      let i2 ← importerIndex i.exprs a
      Result.ok (Sum.inl (i, ret1, expr_ast.Node.Proj n i1 i2))) = .ok r) :
    ImporterReadyOK names src t₀ r := by
  unfold importerIndex at h
  obtain ⟨i2, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨hi, hn⟩

/-- The write after an `inl` arm: the node is written and the importer hands on its target. Route:
`importer_write_node_ok` (the memo insert is pure for `ImporterOK`). -/
theorem importer_ready_write_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    {self : error.Importer} {todo : alloc.vec.Vec (U32 × Bool)} {node1 : expr_ast.Node}
    {root e : U32} {t : term.Terms}
    {s : (error.Importer × alloc.vec.Vec (U32 × Bool)) ⊕
      (error.Importer × U32 × alloc.vec.Vec (U32 × Bool) × term.Terms)}
    (hr : ImporterReadyOK names src t₀ (.inl (self, todo, node1)))
    (h : (do
      let (out, t2) ← term.Terms.node self.target node1
      let (_, hm) ← importerInsert self.exprs e out
      Result.ok (Sum.inr ({ self with target := t2, exprs := hm }, root, todo, t))) = .ok s) :
    ∃ i' root' todo' t', s = .inr (i', root', todo', t') ∧ ImporterOK names src t₀ i' := by
  obtain ⟨⟨out, t2⟩, hnode, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, hm⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨_, _, _, _, rfl, importer_write_node_ok hr.1 hr.2 hnode hm⟩

/-- The expression import loop keeps `ImporterOK`. Route: `partial_induct error.Importer.expr_loop0`. A
`ready` entry unpacks the source cell (`unpack_cellNames` with `hst.store` and
`allCellNames_of_termNamesIn hsn`). Then split on the `Sum` the node match returns before splitting
on the node kind, and do the kind analysis in its equation (`cases node` there): each kind is one
`importer_ready_*_ok` (the default arm hands on the unpacked node itself, with the importer
unchanged and the cell's names). An `inl` result is then written by `importer_ready_write_ok`; an
`inr` (`Const`) needs no write. The other steps only push to the work list or read the map. -/
theorem importer_expr_loop0_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (ret : alloc.vec.Vec (U32 × Bool)) (i : error.Importer) (root : U32) (t : term.Terms)
      (i' : error.Importer),
      error.Importer.expr_loop0 ret i root t = .ok i' →
      ImporterOK names src t₀ i → ImporterOK names src t₀ i' := by
  partial_induct error.Importer.expr_loop0
  intro loop ih ret i root t i' h hi
  obtain ⟨⟨o, todo⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact hi
  | some entry =>
    obtain ⟨e, ready⟩ := entry
    obtain ⟨cached, _, h⟩ := bind_eq_ok h
    obtain ⟨next, hnext, h⟩ := bind_eq_ok h
    have hnextOK : match next with
        | .inl (imp, _) => ImporterOK names src t₀ imp
        | .inr (imp, _, _, _) => ImporterOK names src t₀ imp := by
      by_cases hc : cached = true
      · rw [ite_eq_left hc] at hnext
        cases Result.ok_injective hnext
        exact hi
      · rw [ite_eq_right hc] at hnext
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hnext
        simp only [bind_ok] at hnext
        obtain ⟨node, read, hnext⟩ := bind_eq_ok hnext
        have hcell := unpack_cellNames hst.store (allCellNames_of_termNamesIn hsn)
          (show scope_backend.Storage.unpack src.scope e = .ok node by simpa only [hi.source] using read)
        obtain ⟨step, hstep, hnext⟩ := bind_eq_ok hnext
        have hstepOK : match step with
            | .inl (imp, _) => ImporterOK names src t₀ imp
            | .inr (imp, _, _, _) => ImporterOK names src t₀ imp := by
          by_cases hr : ready = true
          · rw [ite_eq_left hr] at hstep
            obtain ⟨selected, hselected, hstep⟩ := bind_eq_ok hstep
            have hselectedOK : ImporterReadyOK names src t₀ selected := by
              cases node <;>
                first
                | exact importer_ready_sort_ok hsn hi hselected
                | exact importer_ready_const_ok hsn hi hcell hselected
                | exact importer_ready_app_ok hi hselected
                | exact importer_ready_lam_ok hi hselected
                | exact importer_ready_pi_ok hi hselected
                | exact importer_ready_let_ok hi hselected
                | exact importer_ready_proj_ok hi hcell hselected
                | (cases Result.ok_injective hselected; exact ⟨hi, hcell⟩)
            cases selected with
            | inl pair =>
              obtain ⟨imp, rest, nd⟩ := pair
              obtain ⟨imp', root', rest', t', rfl, hok⟩ := importer_ready_write_ok hselectedOK hstep
              exact hok
            | inr pair =>
              obtain ⟨imp, rest⟩ := pair
              cases Result.ok_injective hstep
              exact hselectedOK
          · rw [ite_eq_right hr] at hstep
            obtain ⟨_, _, hstep⟩ := bind_eq_ok hstep
            obtain ⟨_, _, hstep⟩ := bind_eq_ok hstep
            obtain ⟨_, _, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact hi
        cases step <;> (cases Result.ok_injective hnext; exact hstepOK)
    cases next with
    | inl pair =>
      obtain ⟨imp, rest⟩ := pair
      exact ih rest imp root t i' h hnextOK
    | inr pair =>
      obtain ⟨imp, root', rest, t'⟩ := pair
      exact ih rest imp root' t' i' h hnextOK

/-- `Importer::expr` keeps `ImporterOK`. Route: unfold; `importer_expr_loop0_ok`. -/
theorem importer_expr_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {src t₀ : term.Terms}
    (hst : TermsPhysOK src) (hsn : TermNamesIn src names) {i i' : error.Importer} {root r : U32}
    (h : error.Importer.expr i root = .ok (r, i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  unfold error.Importer.expr at h
  peel h as ⟨i0, hloop⟩
  peel h as ⟨i1, hix⟩
  cases Result.ok_injective h
  exact importer_expr_loop0_ok hst hsn _ _ _ _ _ hloop hi

/-- `LocalDeclaration::import_exprs` keeps `ImporterOK`. Route: unfold; `importer_expr_ok` on each
imported expression. -/
theorem localDeclaration_import_exprs_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names)
    {ld ld' : error.LocalDeclaration} {i i' : error.Importer}
    (h : error.LocalDeclaration.import_exprs ld i = .ok (ld', i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  unfold error.LocalDeclaration.import_exprs at h
  peel h as ⟨tyOut, hty⟩
  obtain ⟨ty, imp1⟩ := tyOut
  have hi1 : ImporterOK names src t₀ imp1 := importer_expr_ok hst hsn hty hi
  peel h as ⟨z1, hz1⟩
  · peel h as ⟨z2, hz2⟩
    · cases Result.ok_injective h
      exact hi1
    · peel h as ⟨bOut, hb⟩
      obtain ⟨bi, imp3⟩ := bOut
      cases Result.ok_injective h
      exact importer_expr_ok hst hsn hb hi1
  · peel h as ⟨vOut, hv⟩
    obtain ⟨vi, imp2⟩ := vOut
    have hi2 : ImporterOK names src t₀ imp2 := importer_expr_ok hst hsn hv hi1
    peel h as ⟨z3, hz3⟩
    · cases Result.ok_injective h
      exact hi2
    · peel h as ⟨bOut, hb⟩
      obtain ⟨bi, imp3⟩ := bOut
      cases Result.ok_injective h
      exact importer_expr_ok hst hsn hb hi2

private theorem import_exprs_loop0_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (importer : error.Importer)
      (locals : alloc.vec.Vec error.LocalDeclaration)
      (out : error.Importer × alloc.vec.Vec error.LocalDeclaration),
      error.LocalContext.import_exprs_loop0 iter importer locals = .ok out →
      ImporterOK names src t₀ importer → ImporterOK names src t₀ out.1 := by
  partial_induct error.LocalContext.import_exprs_loop0
  intro loop ih iter importer locals out h hi
  peel h as ⟨nxt, hnxt⟩
  obtain ⟨o, iter1⟩ := nxt
  cases o with
  | none => cases Result.ok_injective h; exact hi
  | some ld0 =>
    peel h as ⟨ldOut, hld⟩
    obtain ⟨ld, imp1⟩ := ldOut
    have hi1 : ImporterOK names src t₀ imp1 := localDeclaration_import_exprs_ok hst hsn hld hi
    peel h as ⟨locals1, hpush⟩
    exact ih _ _ _ _ h hi1

private theorem import_exprs_loop1_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration) (importer : error.Importer)
      (bound : alloc.vec.Vec error.LocalDeclaration)
      (out : error.Importer × alloc.vec.Vec error.LocalDeclaration),
      error.LocalContext.import_exprs_loop1 iter importer bound = .ok out →
      ImporterOK names src t₀ importer → ImporterOK names src t₀ out.1 := by
  partial_induct error.LocalContext.import_exprs_loop1
  intro loop ih iter importer bound out h hi
  peel h as ⟨nxt, hnxt⟩
  obtain ⟨o, iter1⟩ := nxt
  cases o with
  | none => cases Result.ok_injective h; exact hi
  | some ld0 =>
    peel h as ⟨ldOut, hld⟩
    obtain ⟨ld, imp1⟩ := ldOut
    have hi1 : ImporterOK names src t₀ imp1 := localDeclaration_import_exprs_ok hst hsn hld hi
    peel h as ⟨bound1, hpush⟩
    exact ih _ _ _ _ h hi1

/-- `LocalContext::import_exprs` keeps `ImporterOK`. Route: unfold; `partial_induct` on
`import_exprs_loop0` and `import_exprs_loop1` with `localDeclaration_import_exprs_ok`. -/
theorem localContext_import_exprs_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names)
    {lc lc' : error.LocalContext} {i i' : error.Importer}
    (h : error.LocalContext.import_exprs lc i = .ok (lc', i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  unfold error.LocalContext.import_exprs at h
  peel h as ⟨iter0, hiter0⟩
  peel h as ⟨l0Out, hl0⟩
  obtain ⟨i1, locals1⟩ := l0Out
  have hi1 : ImporterOK names src t₀ i1 := import_exprs_loop0_ok hst hsn _ _ _ _ hl0 hi
  peel h as ⟨iter1, hiter1⟩
  peel h as ⟨l1Out, hl1⟩
  obtain ⟨i3, bound1⟩ := l1Out
  cases Result.ok_injective h
  exact import_exprs_loop1_ok hst hsn _ _ _ _ hl1 hi1

/-- `KernelException::import_exprs` keeps `ImporterOK`. Route: unfold and split on the exception;
each arm chains `importer_expr_ok` and `localContext_import_exprs_ok`. -/
theorem kernelException_import_exprs_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names)
    {ke ke' : error.KernelException} {i i' : error.Importer}
    (h : error.KernelException.import_exprs ke i = .ok (ke', i')) (hi : ImporterOK names src t₀ i) :
    ImporterOK names src t₀ i' := by
  have exprSt : ∀ {i i' : error.Importer} {root r : U32},
      error.Importer.expr i root = .ok (r, i') →
      ImporterOK names src t₀ i → ImporterOK names src t₀ i' :=
    fun h => importer_expr_ok hst hsn h
  have lctxSt : ∀ {lc lc' : error.LocalContext} {i i' : error.Importer},
      error.LocalContext.import_exprs lc i = .ok (lc', i') →
      ImporterOK names src t₀ i → ImporterOK names src t₀ i' :=
    fun h => localContext_import_exprs_ok hst hsn h
  unfold error.KernelException.import_exprs at h
  cases ke
  case DeclTypeMismatch decl gt =>
    peel h as ⟨_x, _hx⟩
    case h_1 | h_2 | h_3 =>
      peel h as ⟨a, ha⟩
      obtain ⟨_, i1⟩ := a
      peel h as ⟨b, hb⟩
      obtain ⟨_, i2⟩ := b
      peel h as ⟨c, hc⟩
      obtain ⟨_, i3⟩ := c
      cases Result.ok_injective h
      exact exprSt hc (exprSt hb (exprSt ha hi))
    case h_4 => simp at h
  case DeclHasMVars nm ex =>
    peel h as ⟨a, ha⟩
    cases Result.ok_injective h
    exact exprSt ha hi
  case DeclHasFVars nm ex =>
    peel h as ⟨a, ha⟩
    cases Result.ok_injective h
    exact exprSt ha hi
  case FunExpected lctx ex =>
    peel h as ⟨a, ha⟩
    obtain ⟨_, imp1⟩ := a
    have hi1 : ImporterOK names src t₀ imp1 := lctxSt ha hi
    peel h as ⟨b, hb⟩
    cases Result.ok_injective h
    exact exprSt hb hi1
  case TypeExpected lctx ex =>
    peel h as ⟨a, ha⟩
    obtain ⟨_, imp1⟩ := a
    have hi1 : ImporterOK names src t₀ imp1 := lctxSt ha hi
    peel h as ⟨b, hb⟩
    cases Result.ok_injective h
    exact exprSt hb hi1
  case LetTypeMismatch lctx b gt et =>
    peel h as ⟨a0, ha0⟩
    obtain ⟨_, i0⟩ := a0
    have h0 : ImporterOK names src t₀ i0 := lctxSt ha0 hi
    peel h as ⟨a1, ha1⟩
    obtain ⟨_, i1⟩ := a1
    have h1 : ImporterOK names src t₀ i1 := exprSt ha1 h0
    peel h as ⟨a2, ha2⟩
    obtain ⟨_, i2⟩ := a2
    have h2 : ImporterOK names src t₀ i2 := exprSt ha2 h1
    peel h as ⟨a3, ha3⟩
    obtain ⟨_, i3⟩ := a3
    have h3 : ImporterOK names src t₀ i3 := exprSt ha3 h2
    cases Result.ok_injective h
    exact h3
  case ExprTypeMismatch lctx ex et =>
    peel h as ⟨a0, ha0⟩
    obtain ⟨_, i0⟩ := a0
    have h0 : ImporterOK names src t₀ i0 := lctxSt ha0 hi
    peel h as ⟨a1, ha1⟩
    obtain ⟨_, i1⟩ := a1
    have h1 : ImporterOK names src t₀ i1 := exprSt ha1 h0
    peel h as ⟨a2, ha2⟩
    obtain ⟨_, i2⟩ := a2
    have h2 : ImporterOK names src t₀ i2 := exprSt ha2 h1
    cases Result.ok_injective h
    exact h2
  case AppTypeMismatch lctx app ft at2 =>
    peel h as ⟨a0, ha0⟩
    obtain ⟨_, i0⟩ := a0
    have h0 : ImporterOK names src t₀ i0 := lctxSt ha0 hi
    peel h as ⟨a1, ha1⟩
    obtain ⟨_, i1⟩ := a1
    have h1 : ImporterOK names src t₀ i1 := exprSt ha1 h0
    peel h as ⟨a2, ha2⟩
    obtain ⟨_, i2⟩ := a2
    have h2 : ImporterOK names src t₀ i2 := exprSt ha2 h1
    peel h as ⟨a3, ha3⟩
    obtain ⟨_, i3⟩ := a3
    have h3 : ImporterOK names src t₀ i3 := exprSt ha3 h2
    cases Result.ok_injective h
    exact h3
  case InvalidProj lctx proj =>
    peel h as ⟨a0, ha0⟩
    obtain ⟨_, i0⟩ := a0
    have h0 : ImporterOK names src t₀ i0 := lctxSt ha0 hi
    peel h as ⟨a1, ha1⟩
    obtain ⟨_, i1⟩ := a1
    have h1 : ImporterOK names src t₀ i1 := exprSt ha1 h0
    cases Result.ok_injective h
    exact h1
  case ThmTypeIsNotProp nm ty =>
    peel h as ⟨a, ha⟩
    cases Result.ok_injective h
    exact exprSt ha hi
  all_goals
    unwind h using [exprSt, lctxSt]
    cases Result.ok_injective h
    assumption

/-- `Error::import`'s loop over the provisional constants keeps `ImporterOK`. Route:
`partial_induct error.ErrorDiagnostic.import_loop` with `importer_expr_ok`. -/
theorem errorDiagnostic_import_loop_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (v : alloc.vec.Vec declaration.Signature) (i : error.Importer) (index : Usize)
      (out : alloc.vec.Vec declaration.Signature × error.Importer),
      error.ErrorDiagnostic.import_loop v i index = .ok out →
      ImporterOK names src t₀ i → ImporterOK names src t₀ out.2 := by
  partial_induct error.ErrorDiagnostic.import_loop
  intro loop ih v importer index out h hi
  by_cases hidx : index < alloc.vec.Vec.len v
  · simp only [hidx, ↓reduceIte] at h
    peel h as ⟨sx, hsx⟩
    obtain ⟨s, _⟩ := sx
    peel h as ⟨tyOut, hty⟩
    obtain ⟨i1, imp1⟩ := tyOut
    have hi1 : ImporterOK names src t₀ imp1 := importer_expr_ok hst hsn hty hi
    peel h as ⟨s1x, hs1x⟩
    obtain ⟨s1, _⟩ := s1x
    exact ih _ _ _ _ h hi1
  · simp only [hidx, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hi

/-- `Diagnostic::attach`'s loop over the provisional constants keeps `ImporterOK`. Route:
`partial_induct error.Diagnostic.attach_loop0` with `importer_expr_ok`. -/
theorem diagnostic_attach_loop0_ok {names : verified_arena.Arena (alloc.sync.Arc Str)}
    {src t₀ : term.Terms} (hst : TermsPhysOK src) (hsn : TermNamesIn src names) :
    ∀ (i : error.Importer) (pcs : alloc.vec.Vec declaration.Signature) (index : Usize)
      (out : error.Importer × alloc.vec.Vec declaration.Signature × Usize),
      error.Diagnostic.attach_loop0 i pcs index = .ok out →
      ImporterOK names src t₀ i → ImporterOK names src t₀ out.1 := by
  partial_induct error.Diagnostic.attach_loop0
  intro loop ih importer pcs index out h hi
  by_cases hidx : index < alloc.vec.Vec.len pcs
  · simp only [hidx, ↓reduceIte] at h
    peel h as ⟨sx, hsx⟩
    obtain ⟨s, _⟩ := sx
    peel h as ⟨tyOut, hty⟩
    obtain ⟨i1, imp1⟩ := tyOut
    have hi1 : ImporterOK names src t₀ imp1 := importer_expr_ok hst hsn hty hi
    peel h as ⟨s1x, hs1x⟩
    exact ih _ _ _ _ h hi1
  · simp only [hidx, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hi

/-- A fresh `Terms` is sound and holds no name. Route: `Check.terms_new_invariants` (no cells, so
`TermNamesIn` is vacuous; its level cells are `inputNewSrcLevels`, whose only cell is `Zero`). -/
theorem terms_new_phys_ok {names : verified_arena.Arena (alloc.sync.Arc Str)} {t : term.Terms}
    (h : term.Terms.new = .ok t) : TermsPhysOK t ∧ TermNamesIn t names := by
  obtain ⟨hst, hw, hinst, hnodes, hlevels⟩ := Layered.Check.terms_new_invariants h
  refine ⟨⟨hst, hw, hinst⟩, ⟨?_, ?_⟩⟩
  · intro i u hi
    rw [hlevels] at hi
    simp only [inputNewSrcLevels] at hi
    split at hi
    · cases hi; trivial
    · simp at hi
  · intro i nd hi
    rw [hnodes i] at hi
    simp at hi

end Layered.Stateful

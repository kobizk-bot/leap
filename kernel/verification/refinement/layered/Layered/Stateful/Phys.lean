import Layered.Check.TermArenasEq
import Layered.Sim.RepModel
import Layered.Terms.Store
import Layered.Check.InstantiationInvariant
import Layered.Check.NameTables
import Layered.Check.Instantiate
import Layered.Check.TermsPrivExt
import Layered.Terms.Substitute
import Layered.Terms.Flush
import Layered.Terms.Rewind
import Layered.Check.ArcLaw
import Layered.Check.NodeMemo

/-!
# Physical Part 1 invariants, handle denotation helpers, and term-store frame lemmas

Imports `Layered.Sim.RepModel` for the single canonical `Denotes*` and `ArenasExtend` definitions.
Defines `TermsPhysOK`, `UnivNamesIn`, `NodeNamesIn`, `TermNamesIn`, `DeclNamesIn`, `EnvNamesIn`,
`DeclHandlesIn`, `EnvHandlesIn`, `Unleased`, `RepPhysFailed`, and `RepPhys`, together with:
- `InMemoryArenaWF` extractions and `ArenaExtends` bridge from `TermsPrefix`/`NamesPrefix`;
- denotation totality and rollback/rewind restriction lemmas (`Denotes*.total_of_wf`, `Denotes*.restrict`);
- name/handle-bound monotonicity across arena growth;
- the physical frame lemmas for every term-store mutator.

Re-pin note (`kernel/src` at `c34cd01426`): when the frozen extraction lands, `Storage` switches from
`nodes`/`meta` to packed arenas (`packed`, `extra`, `level_args`, `wide_masks`, `nats`, `strs`,
`free_bounds`, `free_tail`, `free_tail_base`), `Environment` gains `compact_name_intern` (asserted
`none` in `RepPhysFailed`) and `saved_decls_undo` (asserted `0` in `Unleased`), and `Terms.rewind`
takes `TermsCheckpoint` (6 storage arena lengths + `levels`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Sim

namespace Layered.Stateful

/-! ### Physical Part 1 invariants -/

/-- Full physical invariant of `term::Terms`, all caches included. -/
structure TermsPhysOK (t : term.Terms) : Prop where
  store : StoreOK t.u.levels t.scope
  levels : LevelArenaWF t.u.levels
  inst : InstOK t

/-- Every `Name` handle occurring in a universe level node is below `nLen`. -/
def UnivNamesIn (nLen : Nat) : level_ast.Univ → Prop
  | .Param p => p.val < nLen
  | _ => True

/-- Every `Name` handle occurring in an expression node is below `nLen`. -/
def NodeNamesIn (nLen : Nat) : expr_ast.Node → Prop
  | .Const n _ => n.val < nLen
  | .Proj n _ _ => n.val < nLen
  | _ => True

/-- Every `Name` handle stored anywhere inside `t.u.levels` or the nodes of `t.scope` is interned in `names`. -/
structure TermNamesIn (t : term.Terms) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  levels : ∀ i u, arenaCell t.u.levels i = some u → UnivNamesIn (arenaLen names) u
  nodes : ∀ i n, termCell t.scope i = some n → NodeNamesIn (arenaLen names) n

/-- Every `Name` handle stored directly in a declaration row is below `nLen`. -/
def DeclNamesIn (nLen : Nat) (d : env.Decl) : Prop :=
  d.«name».val < nLen ∧
  (∀ p ∈ d.params.val, p.val < nLen) ∧
  match d.kind with
  | .Inductive _ _ ctors _ _ _ all _ _ =>
      (∀ c ∈ ctors.val, c.val < nLen) ∧ (∀ a ∈ all.val, a.val < nLen)
  | .Constructor parent _ _ => parent.val < nLen
  | .Recursor _ _ _ _ rules _ ind =>
      ind.val < nLen ∧ ∀ r ∈ rules.val, r.ctor.val < nLen
  | _ => True

/-- Every `Name` handle in every installed row of `rows` is below `nLen`. -/
def EnvNamesIn (rows : U32 → Option env.Decl) (nLen : Nat) : Prop :=
  ∀ n d, rows n = some d → DeclNamesIn nLen d

/-- Every expression and level handle stored directly in a declaration row is in range of `t`. -/
def DeclHandlesIn (t : term.Terms) (d : env.Decl) : Prop :=
  d.ty.val < termLen t.scope ∧
  match d.kind with
  | .Definition vh _ => vh.val < termLen t.scope
  | .Inductive _ _ _ _ _ _ _ res idx =>
      res.val < arenaLen t.u.levels ∧ idx.val < arenaLen t.u.levels
  | .Recursor _ _ _ _ rules _ _ =>
      ∀ r ∈ rules.val, r.rhs.val < termLen t.scope
  | _ => True

/-- Every installed row in `rows` (in both unpoisoned and failed states) has in-range expression
and level handles in `t`. -/
def EnvHandlesIn (t : term.Terms) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → DeclHandlesIn t d

/-- Every installed `.Quot str` row in `rows` carries a valid quotient tag (`"type"`, `"ctor"`,
`"lift"`, or `"ind"`), so `Meaning.readRow` / `DenotesRow` decodes every installed row on both
unpoisoned and failed inputs (Flag 2a-4). -/
def QuotKindValid (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d str, rows n = some d → d.kind = .Quot str → (quotKindOfStr? str).isSome

/-- No snapshot lease, save holder, or term-fork lease is active on `s`.
Holds at every quiescent session boundary. -/
def Unleased (s : parse.Input) : Prop :=
  s.env.decls_ledger.holders.val = [] ∧
  s.env.names_ledger.holders.val = [] ∧
  s.env.names.leases = 0#usize ∧
  s.env.name_keys.leases = 0#usize ∧
  s.t.scope.packed.leases = 0#usize ∧
  s.t.scope.extra.leases = 0#usize ∧
  s.t.scope.level_args.leases = 0#usize ∧
  s.t.scope.wide_masks.leases = 0#usize ∧
  s.t.scope.nats.leases = 0#usize ∧
  s.t.scope.strs.leases = 0#usize ∧
  s.t.scope.free_bounds.leases = 0#usize ∧
  s.t.scope.hints.heads.leases = 0#usize ∧
  s.t.scope.hints.previous.leases = 0#usize ∧
  s.t.u.levels.leases = 0#usize ∧
  s.t.u.map.leases = 0#usize ∧
  s.env.saved_decls_undo = 0#usize

/-- Physical arena facts needed to denote terms and levels in either storage representation. -/
structure DenotationArenasOK (s : parse.Input) : Prop where
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names

/-- Part 1 (physical half) for a failed input (`RepFailed`).
No `EnvOK` and no semantic invariant on rows or caches; suffices for `rollback`, builders,
inspections (`get_decl`), and `Engine`/`Error::import` physical frames. -/
structure RepPhysFailed (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unpacked : InputUnpacked s
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  compactNone : s.env.compact_name_intern = none
  unleased : Unleased s
  depsTail : MemoTailClear s.dependencies
  /-- Mutable hint maps have ordinary in-memory bases. -/
  hintBasesUnpacked :
    (alloc.sync.Arc.deref s.t.scope.hints.heads.base).flat = none ∧
    (alloc.sync.Arc.deref s.t.scope.hints.previous.base).flat = none

theorem RepPhysFailed.denotationArenas {s : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) : DenotationArenasOK s :=
  ⟨h.keys, h.terms, h.termNames⟩

/-- Part 1 (physical half) for an unpoisoned input (`Rep`). -/
structure RepPhys (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  core : RepPhysFailed s rows
  partialShape : PartialShape s.env
  live : EnvOK s.t s.env synthetic.Context.LIVE rows

/-! ### In-memory arena WF, prefix-to-cell bridge, and bound monotonicity -/

private theorem arenaCell_some_of_lt_ph {α : Type} [Leap.EndStatement.ArenaRecord α] {a : verified_arena.Arena α}
    (hw : ArenaWF a) {i : Nat} (hi : i < arenaLen a) : ∃ x, arenaCell a i = some x :=
  hw.cells i hi

private theorem arenaExtends_of_prefix_ph {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (hwa : ArenaWF a) (hwb : ArenaWF b) (hp : arenaVals a <+: arenaVals b) :
    ArenaExtends a b := by
  intro k v hv
  rw [arenaCell_eq_vals hwa] at hv
  rw [arenaCell_eq_vals hwb]
  have hlt : k < (arenaVals a).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
  obtain ⟨t, ht⟩ := hp
  rw [← ht, List.getElem?_append_left hlt]; exact hv

private theorem arenaLen_le_of_prefix_ph {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (hwa : ArenaWF a) (hwb : ArenaWF b) (hp : arenaVals a <+: arenaVals b) :
    arenaLen a ≤ arenaLen b := by
  have := hp.length_le
  rwa [arenaVals_length hwa, arenaVals_length hwb] at this

private theorem forall₂_of_forall_ph {α β : Type} {R : α → β → Prop} :
    ∀ (l : List α), (∀ x ∈ l, ∃ y, R x y) → ∃ ys, List.Forall₂ R l ys
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := forall₂_of_forall_ph xs (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: ys, .cons hy hys⟩

/-- `RepPhysFailed` yields `ArenaWF` on the seven term arenas, `u.levels`, `names` and
`name_keys`, needed to bridge `arenaVals` prefix (`TermsPrefix`/`NamesPrefix`) to cell preservation
via `arenaCell_eq_vals`. -/
theorem repPhysFailed_arenas_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) :
    ArenaWF s.t.scope.packed ∧ ArenaWF s.t.scope.extra ∧
    ArenaWF s.t.scope.level_args ∧ ArenaWF s.t.scope.wide_masks ∧
    ArenaWF s.t.scope.nats ∧ ArenaWF s.t.scope.strs ∧
    ArenaWF s.t.scope.free_bounds ∧
    ArenaWF s.t.u.levels ∧
    ArenaWF s.env.names ∧
    ArenaWF s.env.name_keys := by
  have hs := hp.terms.store.terms.store
  exact ⟨hs.packed, hs.extra, hs.level_args, hs.wide_masks, hs.nats, hs.strs, hs.free_bounds,
    hp.terms.levels.mem, hp.keys.tables.1, hp.keys.tables.2.1⟩

/-- A prefix between well-formed term stores preserves the term and level cells. -/
theorem termsCellsExtend_of_prefix {t t' : term.Terms}
    (ht : TermsPhysOK t) (ht' : TermsPhysOK t') (pre : TermsPrefix t t') :
    TermCellsExtend t t' ∧ ArenaExtends t.u.levels t'.u.levels := by
  have a := ht.store.terms.store
  have b := ht'.store.terms.store
  exact ⟨⟨arenaExtends_of_prefix_ph a.packed b.packed pre.packed,
    arenaExtends_of_prefix_ph a.extra b.extra pre.extra,
    arenaExtends_of_prefix_ph a.level_args b.level_args pre.level_args,
    arenaExtends_of_prefix_ph a.wide_masks b.wide_masks pre.wide_masks,
    arenaExtends_of_prefix_ph a.nats b.nats pre.nats,
    arenaExtends_of_prefix_ph a.strs b.strs pre.strs⟩,
    arenaExtends_of_prefix_ph ht.levels.mem ht'.levels.mem pre.levels⟩

/-- Extending only the terms preserves all arenas, including the unchanged name arenas. -/
theorem arenasExtend_terms_of_prefix {s : parse.Input} {t : term.Terms}
    (hs : TermsPhysOK s.t) (ht : TermsPhysOK t) (pre : TermsPrefix s.t t) :
    ArenasExtend s { s with t } :=
  let cells := termsCellsExtend_of_prefix hs ht pre
  ⟨pre, ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩, cells.1, cells.2, ArenaExtends.refl _, ArenaExtends.refl _⟩

/-- Prefix on `arenaVals` plus `RepPhysFailed` (`ArenaWF`) on both sides yields the full
`ArenasExtend s₀ s` (`TermsPrefix`, `NamesPrefix`, and cell extension on every arena).
Proof idea: `arenaCell_eq_vals` (`EnvTransaction.lean:49`) on each arena. -/
theorem arenasExtend_of_prefix_wf {s₀ s : parse.Input} {rows₀ rows : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hp : RepPhysFailed s rows)
    (ht : TermsPrefix s₀.t s.t) (hn : NamesPrefix s₀.env s.env) :
    ArenasExtend s₀ s := by
  obtain ⟨terms, levels⟩ := termsCellsExtend_of_prefix hp₀.terms hp.terms ht
  exact ⟨ht, hn, terms, levels,
    arenaExtends_of_prefix_ph hp₀.keys.tables.1 hp.keys.tables.1 hn.1,
    arenaExtends_of_prefix_ph hp₀.keys.tables.2.1 hp.keys.tables.2.1 hn.2⟩

/-- `TermNamesIn` is preserved when `names` grows (`NamesPrefix`). -/
theorem termNamesIn_mono_names {t : term.Terms} {e₀ e : env.Environment}
    (hw₀ : ArenaWF e₀.names) (hw : ArenaWF e.names)
    (hn : TermNamesIn t e₀.names) (hpre : NamesPrefix e₀ e) :
    TermNamesIn t e.names := by
  have hle := arenaLen_le_of_prefix_ph hw₀ hw hpre.1
  refine ⟨fun i u hu => ?_, fun i n hc => ?_⟩
  · have h := hn.levels i u hu
    cases u <;> simp only [UnivNamesIn] at h ⊢
    omega
  · have h := hn.nodes i n hc
    cases n <;> simp only [NodeNamesIn] at h ⊢ <;> omega

/-- `EnvNamesIn` is preserved when `names` grows (`NamesPrefix`). -/
theorem envNamesIn_mono_names {rows : U32 → Option env.Decl} {e₀ e : env.Environment}
    (hw₀ : ArenaWF e₀.names) (hw : ArenaWF e.names)
    (hn : EnvNamesIn rows (arenaLen e₀.names)) (hpre : NamesPrefix e₀ e) :
    EnvNamesIn rows (arenaLen e.names) := by
  have hle := arenaLen_le_of_prefix_ph hw₀ hw hpre.1
  intro n d hd
  obtain ⟨h1, h2, h3⟩ := hn n d hd
  refine ⟨by omega, fun p hp => by have := h2 p hp; omega, ?_⟩
  revert h3
  cases d.kind with
  | Inductive _ _ ctors _ _ _ all _ _ =>
    exact fun h => ⟨fun c hc => by have := h.1 c hc; omega, fun a ha => by have := h.2 a ha; omega⟩
  | Constructor parent _ _ => exact fun h => by simp only at h ⊢; omega
  | Recursor _ _ _ _ rules _ ind =>
    exact fun h => ⟨by have := h.1; omega, fun r hr => by have := h.2 r hr; omega⟩
  | _ => exact fun _ => trivial

/-- `EnvHandlesIn` is preserved when `t` grows (`TermsPrefix`). -/
theorem envHandlesIn_mono_terms {t₀ t : term.Terms} {rows : U32 → Option env.Decl}
    (hs₀ : TermStoreWF t₀.scope) (hs : TermStoreWF t.scope)
    (hl₀ : ArenaWF t₀.u.levels) (hl : ArenaWF t.u.levels)
    (hh : EnvHandlesIn t₀ rows) (hpre : TermsPrefix t₀ t) :
    EnvHandlesIn t rows := by
  have hle : termLen t₀.scope ≤ termLen t.scope := arenaLen_le_of_prefix_ph hs₀.packed hs.packed hpre.packed
  have hlel := arenaLen_le_of_prefix_ph hl₀ hl hpre.levels
  intro n d hd
  obtain ⟨h1, h2⟩ := hh n d hd
  refine ⟨by omega, ?_⟩
  revert h2
  cases d.kind with
  | Definition vh _ => exact fun h => by simp only at h ⊢; omega
  | Inductive _ _ _ _ _ _ _ res idx => exact fun h => ⟨by have := h.1; omega, by have := h.2; omega⟩
  | Recursor _ _ _ _ rules _ _ => exact fun h r hr => by have := h r hr; omega
  | _ => exact fun _ => trivial

/-! ### Denotation totality and rollback/rewind restriction -/

/-- Every in-range name handle denotes a `Model.Name`.
Proof idea: strong induction on `n.val < arenaLen s.env.name_keys` via `NameKeysOK`. -/
theorem denotesName_total_of_wf {s : parse.Input} (hk : NameKeysOK s.env)
    {n : U32} (hn : n.val < arenaLen s.env.name_keys) :
    ∃ nm, DenotesName s n nm := by
  have hw := hk.tables.2.1
  suffices h : ∀ m (n : U32), n.val = m → m < arenaLen s.env.name_keys → ∃ nm, DenotesName s n nm from
    h _ n rfl hn
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n hm hlt
    subst hm
    obtain ⟨k, hkc⟩ := arenaCell_some_of_lt_ph hw hlt
    cases k with
    | Root => exact ⟨_, NameKeyDenotes.root hkc⟩
    | Str p str =>
      have hp := hk.strParent _ _ _ hkc
      obtain ⟨txt, htxt⟩ := hk.utf8 _ _ _ hkc
      obtain ⟨nm, hnm⟩ := ih p.val hp p rfl (by omega)
      exact ⟨_, NameKeyDenotes.str hkc htxt hnm⟩
    | Num p k =>
      have hp := hk.numParent _ _ _ hkc
      obtain ⟨nm, hnm⟩ := ih p.val hp p rfl (by omega)
      exact ⟨_, NameKeyDenotes.num hkc hnm⟩

/-- Every in-range level handle denotes a `Model.ULevel`.
Proof idea: strong induction on `l.val < arenaLen s.t.u.levels` via `LevelArenaWF.earlier`,
`TermNamesIn.levels`, and `denotesName_total_of_wf`. -/
theorem denotesLevel_total_of_arenas {s : parse.Input}
    (hp : DenotationArenasOK s) {l : U32} (hl : l.val < arenaLen s.t.u.levels) :
    ∃ u, DenotesLevel s l u := by
  have hw := hp.terms.levels
  suffices h : ∀ m (l : U32), l.val = m → m < arenaLen s.t.u.levels → ∃ u, DenotesLevel s l u from
    h _ l rfl hl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro l hm hlt
    subst hm
    obtain ⟨u, huc⟩ := arenaCell_some_of_lt_ph hw.mem hlt
    have hearly := hw.earlier _ _ huc
    cases u with
    | Zero => exact ⟨_, .zero huc⟩
    | Param p =>
      have hpn : p.val < arenaLen s.env.names := hp.termNames.levels _ _ huc
      obtain ⟨nm, hnm⟩ := denotesName_total_of_wf hp.keys (n := p) (by rw [← hp.keys.tables.2.2.1]; exact hpn)
      exact ⟨_, .param huc hnm⟩
    | Succ a =>
      have ha : a.val < l.val := hearly
      obtain ⟨ua, hua⟩ := ih a.val ha a rfl (by omega)
      exact ⟨_, .succ huc hua⟩
    | Max a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hearly
      obtain ⟨ua, hua⟩ := ih a.val ha a rfl (by omega)
      obtain ⟨ub, hub⟩ := ih b.val hb b rfl (by omega)
      exact ⟨_, .max huc hua hub⟩
    | IMax a b =>
      obtain ⟨ha, hb⟩ : a.val < l.val ∧ b.val < l.val := hearly
      obtain ⟨ua, hua⟩ := ih a.val ha a rfl (by omega)
      obtain ⟨ub, hub⟩ := ih b.val hb b rfl (by omega)
      exact ⟨_, .imax huc hua hub⟩

theorem denotesLevel_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {l : U32} (hl : l.val < arenaLen s.t.u.levels) :
    ∃ u, DenotesLevel s l u :=
  denotesLevel_total_of_arenas hp.denotationArenas hl

/-- Every in-range expression handle denotes a `Model.Term`.
Proof idea: obtain `RawTermDenotes` from `StoreOK.terms.decodes`; induct on `RawTermDenotes` using
`ArenasOK.levelsIn`, `TermNamesIn.nodes`, `denotesName_total_of_wf`, and `denotesLevel_total_of_wf`. -/
theorem denotesTerm_total_of_arenas {s : parse.Input}
    (hp : DenotationArenasOK s) {e : U32} (he : e.val < termLen s.t.scope) :
    ∃ t, DenotesTerm s e t := by
  have hst := hp.terms.store.terms
  have hnameK : ∀ n : U32, n.val < arenaLen s.env.names → ∃ nm, DenotesName s n nm := fun n hn =>
    denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hn)
  obtain ⟨raw, hraw⟩ := hst.decodes e he
  clear he
  induction hraw with
  | bound hc => exact ⟨_, .bound hc⟩
  | free hc => exact ⟨_, .free hc⟩
  | sort hc =>
    have hl := hst.levelsIn _ _ hc
    obtain ⟨u, hu⟩ := denotesLevel_total_of_arenas hp hl
    exact ⟨_, .sort hc hu⟩
  | const hc =>
    have hl := hst.levelsIn _ _ hc
    obtain ⟨nm, hnm⟩ := hnameK _ (hp.termNames.nodes _ _ hc)
    obtain ⟨ls, hls⟩ := forall₂_of_forall_ph _ (fun x hx => denotesLevel_total_of_arenas hp (hl x hx))
    exact ⟨_, .const hc hnm hls⟩
  | app hc _ _ ih1 ih2 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2
    exact ⟨_, .app hc h1 h2⟩
  | lam hc _ _ ih1 ih2 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2
    exact ⟨_, .lam hc h1 h2⟩
  | pi hc _ _ ih1 ih2 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2
    exact ⟨_, .pi hc h1 h2⟩
  | letE hc _ _ _ ih1 ih2 ih3 =>
    obtain ⟨t1, h1⟩ := ih1; obtain ⟨t2, h2⟩ := ih2; obtain ⟨t3, h3⟩ := ih3
    exact ⟨_, .letE hc h1 h2 h3⟩
  | proj hc _ ih =>
    obtain ⟨nm, hnm⟩ := hnameK _ (hp.termNames.nodes _ _ hc)
    obtain ⟨t1, h1⟩ := ih
    exact ⟨_, .proj hc hnm h1⟩
  | natLit hc => exact ⟨_, .natLit hc⟩
  | strLit hc => exact ⟨_, .strLit hc⟩

theorem denotesTerm_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {e : U32} (he : e.val < termLen s.t.scope) :
    ∃ t, DenotesTerm s e t :=
  denotesTerm_total_of_arenas hp.denotationArenas he

/-- Every installed row in a well-formed input (packed or unpacked, even failed) denotes some
`Model.Row`. Proof idea: `DeclNamesIn`, `DeclHandlesIn`, `QuotKindValid`, and
`denotes{Name,Level,Term}_total_of_arenas`. -/
theorem denotesRow_total_of_arenas {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : DenotationArenasOK s)
    (henvNames : EnvNamesIn rows (arenaLen s.env.names))
    (henvHandles : EnvHandlesIn s.t rows)
    (hquotValid : QuotKindValid rows)
    {h : U32} {raw : env.Decl} (hrow : rows h = some raw) :
    ∃ r, DenotesRow s raw r := by
  have hnameK : ∀ n : U32, n.val < arenaLen s.env.names → ∃ nm, DenotesName s n nm := fun n hn =>
    denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hn)
  have hnames := henvNames h raw hrow
  have hhand := henvHandles h raw hrow
  obtain ⟨hnm, hps, hkn⟩ := hnames
  obtain ⟨hty, hkh⟩ := hhand
  obtain ⟨nm, dnm⟩ := hnameK _ hnm
  obtain ⟨ps, dps⟩ := forall₂_of_forall_ph _ (fun x hx => hnameK x (hps x hx))
  obtain ⟨ty, dty⟩ := denotesTerm_total_of_arenas hp hty
  have hkind : ∃ k, DenotesKind s raw.kind k := by
    revert hkn hkh
    cases hk : raw.kind with
    | Axiom => intro _ _; exact ⟨.axiom, trivial⟩
    | Opaque => intro _ _; exact ⟨.opaque, trivial⟩
    | Definition vh hints =>
      intro _ hv
      obtain ⟨v, dv⟩ := denotesTerm_total_of_arenas hp hv
      exact ⟨.definition v (hintsOfRaw hints), dv, rfl⟩
    | Inductive np ni ctors rec refl nst all res idx =>
      intro hn hh
      obtain ⟨cs, dcs⟩ := forall₂_of_forall_ph _ (fun x hx => hnameK x (hn.1 x hx))
      obtain ⟨als, das⟩ := forall₂_of_forall_ph _ (fun x hx => hnameK x (hn.2 x hx))
      obtain ⟨ur, dur⟩ := denotesLevel_total_of_arenas hp hh.1
      obtain ⟨ui, dui⟩ := denotesLevel_total_of_arenas hp hh.2
      exact ⟨.former np.val ni.val cs rec refl nst.val als ur ui,
        rfl, rfl, dcs, rfl, rfl, rfl, das, dur, dui⟩
    | Constructor ind np nf =>
      intro hn _
      obtain ⟨ni, dni⟩ := hnameK _ hn
      exact ⟨.ctor ni np.val nf.val, dni, rfl, rfl⟩
    | Recursor np ni nm' nmin rules kf ind =>
      intro hn hh
      obtain ⟨ni', dni⟩ := hnameK _ hn.1
      obtain ⟨rs, drs⟩ := forall₂_of_forall_ph (R := DenotesRule s) _ (fun r hr => by
        obtain ⟨c, dc⟩ := hnameK _ (hn.2 r hr)
        obtain ⟨t, dt⟩ := denotesTerm_total_of_arenas hp (hh r hr)
        exact ⟨⟨c, r.nfields.val, t⟩, dc, rfl, dt⟩)
      exact ⟨.recursor np.val ni.val nm'.val nmin.val rs kf ni', rfl, rfl, rfl, rfl, drs, rfl, dni⟩
    | Quot str =>
      intro _ _
      obtain ⟨qk, hqk⟩ := Option.isSome_iff_exists.mp (hquotValid h raw str hrow hk)
      exact ⟨.quotient qk nm nm, hqk⟩
  obtain ⟨k, dk⟩ := hkind
  exact ⟨⟨nm, ps, ty, k, raw.unsafe_, raw.«partial»⟩, dnm, dps, dty, dk, rfl, rfl⟩

/-- Every installed row in a physically well-formed input (even failed) denotes some `Model.Row`. -/
theorem denotesRow_total_of_wf {s : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPhysFailed s rows) {h : U32} {raw : env.Decl}
    (hrow : rows h = some raw) :
    ∃ r, DenotesRow s raw r :=
  denotesRow_total_of_arenas hp.denotationArenas hp.envNames hp.envHandles hp.quotValid hrow

/-- Rollback/rewind reflection: any handle already in range at `s₀` denotes the same `Model.Name`,
`Model.ULevel`, or `Model.Term` in `s₀` as in any extension `s`.
Proof idea: `total_of_wf` at `s₀`, lifted along `ArenaExtends` (`arenaExtends_of_prefix_wf`),
unified by `Denotes*.functional`. -/
theorem denotesName_restrict {s₀ s : parse.Input} {rows₀ : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {n : U32} (hn : n.val < arenaLen s₀.env.name_keys) {nm : Model.Name}
    (h : DenotesName s n nm) : DenotesName s₀ n nm := by
  obtain ⟨nm₀, h₀⟩ := denotesName_total_of_wf hp₀.keys hn
  rw [DenotesName.functional h (DenotesName.mono hext h₀)]
  exact h₀

theorem denotesLevel_restrict {s₀ s : parse.Input} {rows₀ : U32 → Option env.Decl}
    (hp₀ : RepPhysFailed s₀ rows₀) (hext : ArenasExtend s₀ s)
    {l : U32} (hl : l.val < arenaLen s₀.t.u.levels) {u : Model.ULevel}
    (h : DenotesLevel s l u) : DenotesLevel s₀ l u := by
  obtain ⟨u₀, h₀⟩ := denotesLevel_total_of_wf hp₀ hl
  rw [DenotesLevel.functional h (DenotesLevel.mono hext h₀)]
  exact h₀

/-! ### Exhaustive term-store mutator physical frame lemmas -/

section Frames
open Leap.Refinement.Fixpoint

private theorem prefix_of_extends_ph {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α}
    (ha : ArenaWF a) (hb : ArenaWF b) (h : ArenaExtends a b) : arenaVals a <+: arenaVals b :=
  Layered.Check.arenaVals_prefix_of_extends ha hb h

private theorem termsPrefix_of_extend_ph {t t' : term.Terms} (hw : TermStoreWF t.scope)
    (hw' : TermStoreWF t'.scope) (hx : TermArenasExtend t.scope t'.scope)
    (hl : ArenaWF t.u.levels) (hl' : ArenaWF t'.u.levels)
    (hlx : ArenaExtends t.u.levels t'.u.levels) : TermsPrefix t t' :=
  ⟨prefix_of_extends_ph hw.packed hw'.packed hx.packed, prefix_of_extends_ph hw.extra hw'.extra hx.extra,
    prefix_of_extends_ph hw.level_args hw'.level_args hx.level_args,
    prefix_of_extends_ph hw.wide_masks hw'.wide_masks hx.wide_masks,
    prefix_of_extends_ph hw.nats hw'.nats hx.nats, prefix_of_extends_ph hw.strs hw'.strs hx.strs,
    prefix_of_extends_ph hl hl' hlx⟩

private theorem nodeNamesIn_of_same_ph {N : Nat} {old nd : expr_ast.Node} (h : NodeSame old nd)
    (hn : NodeNamesIn N nd) : NodeNamesIn N old := by
  cases old <;> cases nd <;> simp_all [NodeSame, NodeNamesIn]

private theorem termCell_some_of_lt_ph {L : verified_arena.Arena level_ast.Univ}
    {sc : scope_backend.Storage} (hok : StoreOK L sc) {k : Nat} (hk : k < termLen sc) :
    ∃ x, termCell sc k = some x := by
  have hb := hok.terms.store.packedBound
  have hk32 : k < 2 ^ UScalarTy.U32.numBits := by
    have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    have : termLen sc = arenaLen sc.packed := rfl
    omega
  have hval : (UScalar.ofNatCore k hk32 : U32).val = k := UScalar.ofNatCore_val_eq hk32
  obtain ⟨raw, hraw⟩ := hok.terms.decodes (UScalar.ofNatCore k hk32) (by rw [hval]; exact hk)
  have key : ∀ (e : U32) r, RawTermDenotes (termCell sc) e r → ∃ x, termCell sc e.val = some x :=
    fun e r h => by cases h <;> exact ⟨_, by assumption⟩
  have := key _ _ hraw
  rwa [hval] at this

/-- A single node push keeps every cell's names in range when the pushed node's are. -/
theorem node_push_names_ph {L : verified_arena.Arena level_ast.Univ}
    {sc sc' : scope_backend.Storage} {N : Nat} {nd : expr_ast.Node} {i : U32}
    (hok : StoreOK L sc) (hspec : NodeSpec sc nd (some i, sc'))
    (hn : ∀ k x, termCell sc k = some x → NodeNamesIn N x) (hnd : NodeNamesIn N nd) :
    ∀ k x, termCell sc' k = some x → NodeNamesIn N x := by
  obtain ⟨hwf', hx, ⟨old, hold, hsame⟩, hnew⟩ := hspec
  intro k x hk
  by_cases hlt : k < termLen sc
  · obtain ⟨y, hy⟩ := termCell_some_of_lt_ph hok hlt
    rw [hx.cells k y hy] at hk
    cases hk
    exact hn k _ hy
  · have hk' := termCell_some_lt hwf'.packed hk
    have hki := hnew k (by omega) hk'
    rw [hki, hold] at hk
    cases hk
    exact nodeNamesIn_of_same_ph hsame hnd

/-- `verified_level_store.intern` adds no level cell other than the interned node. -/
theorem intern_cells_ph {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32}
    {node : level_ast.Univ} {o : Option U32} (hw : LevelArenaWF source)
    (h : verified_level_store.intern source hints node = .ok (o, source', hints')) :
    ∀ i x, arenaCell source' i = some x → x = node ∨ arenaCell source i = some x := by
  unfold verified_level_store.intern at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlen' := arena_len_of_bounded hw.mem.bounded hlen
  obtain ⟨bf, hbf, h⟩ := bind_eq_ok h
  cases bf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact fun i x hx => .inr hx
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
            exact fun i x hx => .inr hx
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h
        exact fun i x hx => .inr hx
      · simp only [lift, bind_ok] at h
        split at h
        · cases Result.ok_injective h
          exact fun i x hx => .inr hx
        · rename_i hneMax _
          obtain ⟨source1, hpush, h⟩ := bind_eq_ok h
          obtain ⟨hints1, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hbound : arenaLen source < Usize.max := by
            rw [← hlen']
            have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
            have hle : len.val ≤ Usize.max := by scalar_tac
            have hne : len.val ≠ Usize.max := fun heq =>
              hneMax (UScalar.eq_of_val_eq (heq.trans hmax.symm))
            omega
          obtain ⟨-, -, -, hcases⟩ := level_arena_push_spec hw.mem hbound hpush
          intro i x hx
          rcases hcases i x hx with ⟨_, rfl⟩ | hold
          · exact .inl rfl
          · exact .inr hold

/-! #### Stores that read the same

Arenas with the same base and tail read the same cells; they may differ in their privacy flag and
lease count, which only the lease operations touch. -/

/-- Two arenas hold the same base and tail. -/
structure ArenaSame {α : Type} (a b : verified_arena.Arena α) : Prop where
  base : b.base = a.base
  tail : b.tail = a.tail

theorem ArenaSame.of_eq {α : Type} {a b : verified_arena.Arena α} (h : b = a) : ArenaSame a b :=
  ⟨by rw [h], by rw [h]⟩

theorem ArenaSame.symm {α : Type} {a b : verified_arena.Arena α} (h : ArenaSame a b) : ArenaSame b a :=
  ⟨h.base.symm, h.tail.symm⟩

theorem ArenaSame.cell {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (h : ArenaSame a b) :
    arenaCell b = arenaCell a := by
  obtain ⟨hb, ht⟩ := h
  cases a; cases b
  simp only at hb ht
  subst hb ht
  rfl

theorem ArenaSame.len {α : Type} {a b : verified_arena.Arena α} (h : ArenaSame a b) :
    arenaLen b = arenaLen a := by
  simp only [arenaLen, h.base, h.tail]

theorem ArenaSame.wf {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (h : ArenaSame a b)
    (hw : ArenaWF a) : ArenaWF b := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [h.cell]; exact hw.cells i (by rw [h.len] at hi; exact hi)
  · rw [h.cell]; exact hw.past i (by rw [h.len] at hi; exact hi)
  · rw [h.base]; exact hw.base
  · rw [h.len]; exact hw.bounded

theorem ArenaSame.vals {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (h : ArenaSame a b) :
    arenaVals b = arenaVals a := by
  unfold arenaVals
  rw [h.cell, h.len]

/-- Two arenas read the same: the second is in memory whenever the first is, with the same cells and
length. Freezing moves an arena's tail into its base and keeps its reads. -/
structure ArenaReads {α : Type} [ArenaRecord α] (a b : verified_arena.Arena α) : Prop where
  wf : ArenaWF a → ArenaWF b
  cell : arenaCell b = arenaCell a
  len : arenaLen b = arenaLen a

theorem ArenaSame.reads {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α} (h : ArenaSame a b) :
    ArenaReads a b :=
  ⟨h.wf, h.cell, h.len⟩

theorem ArenaReads.vals {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α} (h : ArenaReads a b)
    (hw : ArenaWF a) : arenaVals b = arenaVals a :=
  List.ext_getElem? fun k => by
    have h1 : arenaCell b k = (arenaVals b)[k]? := arenaCell_eq_vals (h.wf hw) k
    have h2 : arenaCell a k = (arenaVals a)[k]? := arenaCell_eq_vals hw k
    rw [← h1, ← h2, h.cell]

/-- A read through `Index::index` that answers on `a` answers the same on `b`. -/
private theorem ArenaReads.index {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (h : ArenaReads a b) {i : Usize} {x : α}
    (hx : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record a i = .ok x) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record b i = .ok x := by
  have hca : arenaCell a i.val = some x := by
    unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get at hx
    simp only [lift, bind_ok, alloc.sync.Arc.deref] at hx
    obtain ⟨o, ho, hx⟩ := bind_eq_ok hx
    have ho' : verified_arena.Arena.try_get ArenaRecord.record a i = .ok o := by
      unfold verified_arena.Arena.try_get; simp only [lift, bind_ok, alloc.sync.Arc.deref]; exact ho
    cases o with
    | none => simp [core.option.Option.expect] at hx
    | some y =>
      simp only [core.option.Option.expect] at hx
      cases Result.ok_injective hx
      exact arenaCell_of_try_get ho'
  have hc : arenaCell b i.val = some x := by rw [h.cell]; exact hca
  have ht : verified_arena.Arena.try_get ArenaRecord.record b i = .ok (some x) := by
    by_cases hex : ∃ o, verified_arena.Arena.try_get ArenaRecord.record b i = .ok o
    · obtain ⟨o, ho⟩ := hex
      rw [ho, ← hc, arenaCell_of_try_get ho]
    · unfold arenaCell at hc
      have hi : i.val ≤ Usize.max := by scalar_tac
      simp only [hi, ↓reduceDIte] at hc
      generalize_proofs p at hc
      have hidx : Usize.ofNatCore i.val p = i := UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq p)
      simp [hidx, hex] at hc
  unfold verified_arena.Arena.try_get at ht
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [lift, bind_ok, alloc.sync.Arc.deref] at ht ⊢
  rw [ht]
  simp [core.option.Option.expect]

private theorem ArenaReads.arenaLenCall {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (h : ArenaReads a b) (hw : ArenaWF a) :
    verified_arena.Arena.len b = verified_arena.Arena.len a := by
  have hex : ∀ x : verified_arena.Arena α, ∃ n, verified_arena.Arena.len x = .ok n := fun x => by
    unfold verified_arena.Arena.len
    simp [alloc.sync.Arc.deref, lift, storage.Base.impl.len]
  obtain ⟨na, hna⟩ := hex a
  obtain ⟨nb, hnb⟩ := hex b
  have h1 := arena_len_of_bounded hw.bounded hna
  have h2 := arena_len_of_bounded (h.wf hw).bounded hnb
  have hn : nb = na := UScalar.eq_of_val_eq (by rw [h1, h2, h.len])
  rw [hna, hnb, hn]

/-- `Arena::freeze` keeps an in-memory arena's reads. Its `Arc::get_mut` (through
`verified_exclusive::arc_exclusive_mut`) is discharged by `Layered.Check.arcGetMutLaw`. -/
private theorem arena_freeze_reads {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {b : Bool}
    (hw : ArenaWF a) (h : verified_arena.Arena.freeze a = .ok (b, a')) : ArenaReads a a' := by
  cases b with
  | true =>
    obtain ⟨hw', hl', hc'⟩ := Layered.Check.arena_freeze_wf hw h
    exact ⟨fun _ => hw', hc', hl'⟩
  | false =>
    unfold verified_arena.Arena.freeze at h
    obtain ⟨e, -, h⟩ := bind_eq_ok h
    split at h
    · cases (Prod.mk.inj (Result.ok_injective h)).1
    · split at h
      · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨id, rfl, rfl⟩
      · split at h
        · cases (Prod.mk.inj (Result.ok_injective h)).2; exact ⟨id, rfl, rfl⟩
        · obtain ⟨⟨b0, back⟩, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨b1, v⟩, -, h⟩ := bind_eq_ok h
          cases (Prod.mk.inj (Result.ok_injective h)).1

/-- Two stores whose term arenas read the same, with the same free-bound tail. -/
structure TermStoreSame (s s' : scope_backend.Storage) : Prop where
  packed : ArenaReads s.packed s'.packed
  extra : ArenaReads s.extra s'.extra
  level_args : ArenaReads s.level_args s'.level_args
  wide_masks : ArenaReads s.wide_masks s'.wide_masks
  nats : ArenaReads s.nats s'.nats
  strs : ArenaReads s.strs s'.strs
  free_bounds : ArenaReads s.free_bounds s'.free_bounds
  freeTail : s'.free_tail = s.free_tail
  freeTailBase : s.free_tail.val ≠ [] → s'.free_tail_base = s.free_tail_base
  baseLen : s'.base_len.val ≤ termLen s'
  baseBelowTail : s'.free_tail.val ≠ [] → s'.base_len.val ≤ s'.free_tail_base.val

/-- Two stores that read the same, hold the same caches, and keep `HintChainsOK`. -/
structure StoreSame (s s' : scope_backend.Storage) : Prop where
  terms : TermStoreSame s s'
  freeNames : s'.free_names = s.free_names
  subst : s'.subst_cache = s.subst_cache
  abstract : s'.abstract_cache = s.abstract_cache
  block : s'.block_cache = s.block_cache
  values : s'.values = s.values
  hints : HintChainsOK s'

theorem TermStoreSame.termCell {s s' : scope_backend.Storage} (h : TermStoreSame s s') :
    termCell s' = termCell s := by
  funext i
  simp only [Leap.EndStatement.termCell, Leap.EndStatement.constLevels, h.packed.cell, h.extra.cell,
    h.level_args.cell, h.nats.cell, h.strs.cell]

theorem TermStoreSame.termLen {s s' : scope_backend.Storage} (h : TermStoreSame s s') :
    termLen s' = termLen s := h.packed.len

theorem TermStoreSame.arenasEq {s s' : scope_backend.Storage} (h : TermStoreSame s s') (hw : TermStoreWF s) :
    TermArenasEq s' s :=
  ⟨h.packed.vals hw.packed, h.extra.vals hw.extra, h.level_args.vals hw.level_args,
    h.wide_masks.vals hw.wide_masks, h.nats.vals hw.nats, h.strs.vals hw.strs⟩

theorem TermStoreSame.wf {s s' : scope_backend.Storage} (h : TermStoreSame s s') (hw : TermStoreWF s) :
    TermStoreWF s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hw
  exact ⟨h.packed.wf a1, h.extra.wf a2, h.level_args.wf a3, h.wide_masks.wf a4, h.nats.wf a5,
    h.strs.wf a6, h.free_bounds.wf a7, by rw [h.packed.len]; exact a8,
    by rw [h.extra.len, h.packed.len]; exact a9, by rw [h.nats.len, h.packed.len]; exact a10,
    by rw [h.strs.len, h.packed.len]; exact a11, by rw [h.level_args.len]; exact a12,
    by rw [h.wide_masks.len]; exact a13⟩

private theorem lookup_loop_same {s s' : scope_backend.Storage}
    (hs : ArenaReads s.free_bounds s'.free_bounds) (e : U32) :
    ∀ (lo len : Usize) (r : _root_.Sum U32 Unit),
      scope_backend.Storage.free_bound_lookup_base_loop s e lo len = .ok r →
        lookupLoopOn s' e lo len = .ok r := by
  partial_induct scope_backend.Storage.free_bound_lookup_base_loop
  intro loop ih lo len r h
  unfold lookupLoopOn
  rw [scope_backend.Storage.free_bound_lookup_base_loop]
  dsimp only at h
  split at h
  · rename_i hlt
    simp only [hlt, ↓reduceIte, lift, bind_ok] at h ⊢
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    rw [hi1, bind_ok]
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    erw [hs.index ha, bind_ok]
    obtain ⟨id, hid, h⟩ := bind_eq_ok h
    rw [hid, bind_ok]
    obtain ⟨bd, hbd, h⟩ := bind_eq_ok h
    rw [hbd, bind_ok]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ih _ _ _ h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      split at h
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        exact ih _ _ _ h
      · rename_i hc2
        simp only [hc2, ↓reduceIte]
        exact h
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    exact h

theorem TermStoreSame.freeSlow {s s' : scope_backend.Storage} (h : TermStoreSame s s')
    (hw : ArenaWF s.free_bounds) {e f : U32}
    (hf : scope_backend.Storage.free_slow s e = .ok f) : scope_backend.Storage.free_slow s' e = .ok f := by
  rw [free_slow_eq] at hf ⊢
  have htb : tailBound s' e.val = tailBound s e.val := by
    by_cases hnil : s.free_tail.val = []
    · simp [tailBound, h.freeTail, hnil]
    · simp only [tailBound, h.freeTail, h.freeTailBase hnil]
  rw [htb]
  cases hb : tailBound s e.val with
  | some b => rw [hb] at hf; exact hf
  | none =>
    rw [hb] at hf
    obtain ⟨o, ho, hf⟩ := bind_eq_ok hf
    have ho' : scope_backend.Storage.free_bound_lookup_base s' e = .ok o := by
      unfold scope_backend.Storage.free_bound_lookup_base at ho ⊢
      rw [h.free_bounds.arenaLenCall hw]
      obtain ⟨len, hlen, ho⟩ := bind_eq_ok ho
      rw [hlen, bind_ok]
      split at ho
      · rename_i h0
        simp only [h0, ↓reduceIte]
        exact ho
      · rename_i h0
        simp only [h0, ↓reduceIte]
        obtain ⟨r, hr, ho⟩ := bind_eq_ok ho
        have hr' := lookup_loop_same h.free_bounds e _ _ _ hr
        unfold lookupLoopOn at hr'
        rw [hr', bind_ok]
        exact ho
    rw [ho', bind_ok]
    exact hf

/-- The term-store invariant holds of any store that reads the same. -/
theorem _root_.Layered.Terms.TermStoreOK.of_same {L L' : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} (hok : TermStoreOK L s) (hL : ArenaReads L L')
    (h : TermStoreSame s s') : TermStoreOK L' s' := by
  have hcell := h.termCell
  have hlen := h.termLen
  obtain ⟨hlw, hwf, hdec, hcells, hlin, htb, hfb⟩ := hok
  have hfc := h.free_bounds.cell
  refine ⟨hL.wf hlw, h.wf hwf, fun e he => ?_, fun e p raw hc hraw => ?_, fun e n hn => ?_,
    fun hne => ?_, ⟨fun i j a b hij ha hb => hfb.sorted i j a b hij (hfc ▸ ha) (hfc ▸ hb),
      fun i a ha => by rw [hlen]; exact hfb.inStore i a (hfc ▸ ha),
      fun hne i a ha => ?_, fun hne => ?_, fun hne e p hp hns hle => ?_, h.baseLen, h.baseBelowTail⟩⟩
  · rw [hcell]; exact hdec e (hlen ▸ he)
  · rw [h.packed.cell] at hc
    rw [hcell] at hraw
    have hm := (hcells e p raw hc hraw).mono (s' := s')
      (fun i x hx => by rw [h.wide_masks.cell]; exact hx) (fun f hf => h.freeSlow hwf.free_bounds hf)
    exact ⟨hm.freeInline, hm.freeSat, hm.short, hm.wideBound, hm.mask,
      fun hp => by rw [hL.cell]; exact hm.poly hp, hm.unaryB, hm.constEmpty⟩
  · rw [hcell] at hn
    rw [hL.len]
    exact hlin e n hn
  · have hne' : s.free_tail.val ≠ [] := by rw [← h.freeTail]; exact hne
    rw [h.freeTailBase hne', hlen]
    exact htb hne'
  · have hne' : s.free_tail.val ≠ [] := by rw [← h.freeTail]; exact hne
    rw [h.freeTailBase hne']
    exact hfb.belowTail hne' i a (hfc ▸ ha)
  · have hne' : s.free_tail.val ≠ [] := by rw [← h.freeTail]; exact hne
    rw [h.freeTailBase hne', h.freeTail, hlen]
    exact hfb.tailEnd hne'
  · have hne' : s.free_tail.val ≠ [] := by rw [← h.freeTail]; exact hne
    have htb' : tailBound s' e.val = tailBound s e.val := by
      simp only [tailBound, h.freeTail, h.freeTailBase hne']
    rw [htb']
    rw [h.freeTailBase hne'] at hle
    exact hfb.tailSat hne' e p (by rw [← h.packed.cell]; exact hp) hns hle

/-- `StoreOK` holds of any store that reads the same and holds the same caches. -/
theorem _root_.Layered.Terms.StoreOK.of_same {L L' : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} (hok : StoreOK L s) (hL : ArenaReads L L') (h : StoreSame s s') :
    StoreOK L' s' := by
  have hcell := h.terms.termCell
  obtain ⟨hterms, hfn, habs, hsub, hblk, hval, -⟩ := hok
  refine ⟨hterms.of_same hL h.terms, ⟨fun v idx hh => ?_, fun e v hc => ?_⟩, fun e t d r hh => ?_,
    fun e v d r hh => ?_, fun e d r hh => ?_, fun x hx => ?_, h.hints⟩
  · rw [h.freeNames] at hh; rw [hcell]; exact hfn.sound v idx hh
  · rw [hcell] at hc; rw [h.freeNames]; exact hfn.complete e v hc
  · rw [h.abstract] at hh; rw [hcell]; exact habs e t d r hh
  · rw [h.subst] at hh; rw [hcell]; exact hsub e v d r hh
  · rw [h.block] at hh; rw [hcell, h.values]; exact hblk e d r hh
  · rw [h.values] at hx; rw [hcell]; exact hval x hx

/-- `LevelArenaWF` holds of any level arena that reads the same. -/
theorem _root_.Leap.Refinement.Levels.LevelArenaWF.of_same {L L' : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF L)
    (hL : ArenaReads L L') : LevelArenaWF L' :=
  ⟨hL.wf hw.mem, fun i n hn => hw.earlier i n (by rw [← hL.cell]; exact hn),
    by rw [hL.cell]; exact hw.zeroAt0⟩

/-- The physical invariants hold of any terms that read the same and keep the instantiation memo. -/
theorem TermsPhysOK.of_same {t t' : term.Terms} (ht : TermsPhysOK t) (hs : StoreSame t.scope t'.scope)
    (hL : ArenaReads t.u.levels t'.u.levels) (hi : t'.instantiated = t.instantiated)
    (hp : t'.instance_params = t.instance_params) (hl : t'.instance_levels = t.instance_levels) :
    TermsPhysOK t' := by
  refine ⟨ht.store.of_same hL hs, ht.levels.of_same hL, ?_⟩
  obtain ⟨vals, hv, hc⟩ := ht.inst
  refine ⟨vals, by rw [hl, hL.cell]; exact hv, fun e r hlk => ?_⟩
  rw [hi] at hlk
  obtain ⟨raw, raw', h1, h2, h3⟩ := hc e r hlk
  refine ⟨raw, raw', by rw [hs.terms.termCell]; exact h1, by rw [hs.terms.termCell]; exact h2, ?_⟩
  rw [hp, hl, hL.cell]; exact h3

theorem TermNamesIn.of_same {t t' : term.Terms} {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hn : TermNamesIn t names) (hs : TermStoreSame t.scope t'.scope)
    (hL : ArenaReads t.u.levels t'.u.levels) : TermNamesIn t' names :=
  ⟨fun i u hu => hn.levels i u (by rw [← hL.cell]; exact hu),
    fun i n hc => hn.nodes i n (by rw [← hs.termCell]; exact hc)⟩

private theorem arena_retire_same {α : Type} {a a' : verified_arena.Arena α} {l : verified_arena.ArenaLease}
    (h : verified_arena.Arena.retire a l = .ok a') : ArenaSame a a' := by
  unfold verified_arena.Arena.retire at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

private theorem vec_eq_new_ph {α : Type} (v : alloc.vec.Vec α) (h : v.val = []) :
    alloc.vec.Vec.new α = v := by
  exact alloc.vec.Vec.ext _ _ (by rw [h]; rfl)

private theorem arena_fork_same {α : Type} {a c o : verified_arena.Arena α} {l : verified_arena.ArenaLease}
    (h : verified_arena.Arena.fork_leased a = .ok ((c, l), o)) : ArenaSame a c ∧ ArenaSame a o := by
  unfold verified_arena.Arena.fork_leased at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨_, hm1, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨a', ha', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hbt : b = true := by
    unfold massert at hm1
    split at hm1
    · assumption
    · simp at hm1
  have hb' : b = a.tail.val.isEmpty := by
    simp only [alloc.vec.Vec.is_empty] at hb
    exact (Result.ok_injective hb).symm
  have hempty : a.tail.val = [] := List.isEmpty_iff.mp (hb' ▸ hbt)
  simp only [lift] at ha'
  cases Result.ok_injective ha'
  exact ⟨⟨rfl, vec_eq_new_ph a.tail hempty⟩, ⟨rfl, rfl⟩⟩

private theorem cache_fork_eq {c c' : verified_cache.Cache} (h : verified_cache.Cache.fork c = .ok c') :
    c' = c := by
  unfold verified_cache.Cache.fork at h
  obtain ⟨hm, hcl, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨m', hm', hc, -⟩ := Leap.Refinement.Models.hashMap_clone_spec
    core.clone.CloneU128 core.clone.CloneU32 rustc_hash.FxBuildHasher.Insts.CoreCloneClone
    core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl) c.data
  rw [hcl] at hm'
  cases Result.ok_injective hm'
  obtain ⟨cd⟩ := c
  obtain ⟨cc, cb⟩ := cd
  simp only at hc
  subst hc
  rfl

private theorem cache_default_none {c : verified_cache.Cache}
    (h : verified_cache.Cache.Insts.CoreDefaultDefault.default = .ok c) {a b d v : U32} :
    ¬ CacheHas c a b d v := by
  unfold verified_cache.Cache.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  rintro ⟨k, -, hl⟩
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

theorem allCellNames_of_termNamesIn {t : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} (hn : TermNamesIn t names) :
    AllCellNames (arenaLen names) t.scope := fun k x hk => by
  have := hn.nodes k x hk
  cases x <;> exact this

private theorem termNamesIn_of_allCellNames {t : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (hl : ∀ i u, arenaCell t.u.levels i = some u → UnivNamesIn (arenaLen names) u)
    (hc : AllCellNames (arenaLen names) t.scope) : TermNamesIn t names :=
  ⟨hl, fun k x hk => by have := hc k x hk; cases x <;> exact this⟩

/-- Name-blind `Terms.level`: the physical invariants, the prefix, and the handle bound, with
`TermNamesIn` carried over whenever the interned level names handles in range. -/
theorem terms_level_terms_frame {t t' : term.Terms} {u : level_ast.Univ} {l : U32}
    (ht : TermsPhysOK t) (hcall : term.Terms.level t u = .ok (l, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ l.val < arenaLen t'.u.levels ∧
      ∀ names : verified_arena.Arena (alloc.sync.Arc Str), TermNamesIn t names →
        UnivNamesIn (arenaLen names) u → TermNamesIn t' names := by
  obtain ⟨-, hok, hw, hinst, hx, hc⟩ := terms_level_ok ht.store ht.levels ht.inst hcall
  unfold term.Terms.level at hcall
  obtain ⟨⟨i, u'⟩, hu', hcall⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  have hcells : ∀ j x, arenaCell u'.levels j = some x → x = u ∨ arenaCell t.u.levels j = some x := by
    unfold term.Universes.level at hu'
    obtain ⟨⟨o, a', m'⟩, hint, hu'⟩ := bind_eq_ok hu'
    obtain ⟨i1, _, hu'⟩ := bind_eq_ok hu'
    cases Result.ok_injective hu'
    exact intern_cells_ph ht.levels hint
  refine ⟨⟨hok, hw, hinst⟩,
    termsPrefix_of_extend_ph ht.store.terms.store ht.store.terms.store (TermArenasExtend.refl _)
      ht.levels.mem hw.mem hx, ArenaWF.some_lt hw.mem hc, fun names hn hu => ⟨fun j x hj => ?_, hn.nodes⟩⟩
  rcases hcells j x hj with rfl | hold
  · exact hu
  · exact hn.levels j x hold

/-- Name-blind `Terms.node`: the physical invariants, the prefix, and the handle bound, with
`TermNamesIn` carried over whenever the node names handles in range. -/
theorem terms_node_terms_frame {t t' : term.Terms} {nd : expr_ast.Node} {e : U32}
    (ht : TermsPhysOK t) (hcall : term.Terms.node t nd = .ok (e, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ e.val < termLen t'.scope ∧
      ∀ names : verified_arena.Arena (alloc.sync.Arc Str), TermNamesIn t names →
        NodeNamesIn (arenaLen names) nd → TermNamesIn t' names := by
  obtain ⟨hok', hx, hu, ⟨old, hold, -⟩⟩ := terms_node_store_ok ht.store hcall
  obtain ⟨-, hspec⟩ := terms_node_spec ht.store.terms.store hcall
  have hs : ScopeOnly t t' := terms_node_scope hcall
  exact ⟨⟨hok', by rw [hu]; exact ht.levels, ht.inst.scope_grow hs hx⟩,
    termsPrefix_of_extend_ph ht.store.terms.store hok'.terms.store hx ht.levels.mem
      (by rw [hu]; exact ht.levels.mem) (by rw [hu]; exact ArenaExtends.refl _),
    termCell_some_lt hok'.terms.store.packed hold,
    fun names hn hnd => ⟨by rw [hu]; exact hn.levels, node_push_names_ph ht.store hspec hn.nodes hnd⟩⟩

/-- `Terms.level` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `UnivNamesIn`. -/
theorem terms_level_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {u : level_ast.Univ} {l : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hu : UnivNamesIn (arenaLen names) u)
    (hcall : term.Terms.level t u = .ok (l, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ l.val < arenaLen t'.u.levels := by
  obtain ⟨-, hok, hw, hinst, hx, hc⟩ := terms_level_ok ht.store ht.levels ht.inst hcall
  unfold term.Terms.level at hcall
  obtain ⟨⟨i, u'⟩, hu', hcall⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  have hcells : ∀ j x, arenaCell u'.levels j = some x → x = u ∨ arenaCell t.u.levels j = some x := by
    unfold term.Universes.level at hu'
    obtain ⟨⟨o, a', m'⟩, hint, hu'⟩ := bind_eq_ok hu'
    obtain ⟨i1, _, hu'⟩ := bind_eq_ok hu'
    cases Result.ok_injective hu'
    exact intern_cells_ph ht.levels hint
  refine ⟨⟨hok, hw, hinst⟩, ⟨fun j x hj => ?_, hn.nodes⟩,
    termsPrefix_of_extend_ph ht.store.terms.store ht.store.terms.store (TermArenasExtend.refl _)
      ht.levels.mem hw.mem hx, ArenaWF.some_lt hw.mem hc⟩
  rcases hcells j x hj with rfl | hold
  · exact hu
  · exact hn.levels j x hold

/-- `Terms.node` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `NodeNamesIn`. -/
theorem terms_node_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {nd : expr_ast.Node} {e : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hnd : NodeNamesIn (arenaLen names) nd)
    (hcall : term.Terms.node t nd = .ok (e, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ e.val < termLen t'.scope := by
  obtain ⟨hok', hx, hu, ⟨old, hold, -⟩⟩ := terms_node_store_ok ht.store hcall
  obtain ⟨-, hspec⟩ := terms_node_spec ht.store.terms.store hcall
  have hs : ScopeOnly t t' := terms_node_scope hcall
  refine ⟨⟨hok', by rw [hu]; exact ht.levels, ht.inst.scope_grow hs hx⟩,
    ⟨by rw [hu]; exact hn.levels, node_push_names_ph ht.store hspec hn.nodes hnd⟩,
    termsPrefix_of_extend_ph ht.store.terms.store hok'.terms.store hx ht.levels.mem
      (by rw [hu]; exact ht.levels.mem) (by rw [hu]; exact ArenaExtends.refl _),
    termCell_some_lt hok'.terms.store.packed hold⟩

/-- `Terms.constant` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `n < names.len`. -/
theorem terms_constant_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {n : U32} {us : Slice U32} {e : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (hname : n.val < arenaLen names)
    (hcall : term.Terms.constant t n us = .ok (e, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ e.val < termLen t'.scope := by
  unfold term.Terms.constant at hcall
  obtain ⟨ua, -, hcall⟩ := bind_eq_ok hcall
  exact terms_node_phys_frame ht hn (nd := .Const n ua) hname hcall

/-- `Terms.app` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix`. -/
theorem terms_app_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {f a e : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.app t f a = .ok (e, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ e.val < termLen t'.scope := by
  unfold term.Terms.app at hcall
  exact terms_node_phys_frame ht hn (nd := .App f a) trivial hcall

/-- `Storage.free_variable` preserves `StoreOK`, `TermNamesIn`, and `arenaVals` prefix. -/
theorem storage_free_variable_phys_frame {t : term.Terms} {s' : scope_backend.Storage}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {v : U32} {oe : Option U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : scope_backend.Storage.free_variable t.scope v = .ok (oe, s')) :
    let t' := { t with scope := s' }
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧
    (∀ e, oe = some e → e.val < termLen t'.scope) := by
  intro t'
  have hspec := free_variable_spec ht.store.terms.store hcall
  cases oe with
  | none =>
    have hs : s' = t.scope := hspec
    subst hs
    exact ⟨ht, hn, TermsPrefix.refl t, fun e he => by cases he⟩
  | some i =>
    obtain ⟨hok', hx⟩ := free_variable_store_ok ht.store hcall
    obtain ⟨old, hold, -⟩ := hspec.2.2.1
    refine ⟨⟨hok', ht.levels, ht.inst.scope_grow rfl hx⟩,
      ⟨hn.levels, node_push_names_ph ht.store hspec hn.nodes trivial⟩,
      termsPrefix_of_extend_ph ht.store.terms.store hok'.terms.store hx ht.levels.mem ht.levels.mem
        (ArenaExtends.refl _), fun e he => ?_⟩
    cases he
    exact termCell_some_lt hok'.terms.store.packed hold

/-- `scope_adapter.close` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix`. -/
theorem terms_close_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e var depth res : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (he : e.val < termLen t.scope)
    (hcall : term.scope_adapter.close t e var depth = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  unfold term.scope_adapter.close at hcall
  obtain ⟨⟨target, t1⟩, hnode, hcall⟩ := bind_eq_ok hcall
  obtain ⟨ht1, hn1, hpre1, -⟩ := terms_node_phys_frame ht hn (nd := .Free var) trivial hnode
  obtain ⟨-, -, hu1, hfound⟩ := terms_node_store_ok ht.store hnode
  have hcellT : termCell t1.scope target.val = some (.Free var) := by
    obtain ⟨old, hc, hs⟩ := hfound
    cases old <;> simp only [NodeSame] at hs
    subst hs; exact hc
  obtain ⟨⟨o, s⟩, hcl, hcall⟩ := bind_eq_ok hcall
  unfold scope_backend.Storage.close at hcl
  obtain ⟨hst, hxs, hns, hres⟩ := close_atom_ok target var _ _ _ _ hcl ht1.store hcellT
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  cases o with
  | none => simp [core.option.Option.expect] at hi
  | some r' =>
    simp only [core.option.Option.expect] at hi
    cases Result.ok_injective hi
    have he1 : e.val < termLen t1.scope := by
      have := arenaLen_le_of_prefix_ph ht.store.terms.store.packed ht1.store.terms.store.packed hpre1.packed
      exact Nat.lt_of_lt_of_le he this
    obtain ⟨raw, hraw⟩ := ht1.store.terms.decodes e he1
    have hr := hres _ rfl raw hraw
    refine ⟨⟨hst, ht1.levels, ht1.inst.scope_grow rfl hxs⟩,
      termNamesIn_of_allCellNames hn1.levels (hns _ (allCellNames_of_termNamesIn hn1)),
      hpre1.trans (termsPrefix_of_extend_ph ht1.store.terms.store hst.terms.store hxs ht1.levels.mem
        ht1.levels.mem (ArenaExtends.refl _)), ?_⟩
    obtain ⟨x, hx⟩ := rawTermDenotes_cell hr
    exact termCell_some_lt hst.terms.store.packed hx

/-- `Terms.abstract_range` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix`. -/
theorem terms_abstract_range_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e lo hi res : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (he : e.val < termLen t.scope)
    (hcall : term.Terms.abstract_range t e lo hi = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  obtain ⟨hst, hx, hu, hns, hres⟩ := abstract_range_ok ht.store hcall
  have hs : ScopeOnly t t' := abstract_range_scope hcall
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  have hr := hres raw hraw
  refine ⟨⟨hst, by rw [hu]; exact ht.levels, ht.inst.scope_grow hs hx⟩,
    termNamesIn_of_allCellNames (by rw [hu]; exact hn.levels) (hns _ (allCellNames_of_termNamesIn hn)),
    termsPrefix_of_extend_ph ht.store.terms.store hst.terms.store hx ht.levels.mem
      (by rw [hu]; exact ht.levels.mem) (by rw [hu]; exact ArenaExtends.refl _), ?_⟩
  obtain ⟨x, hxc⟩ := rawTermDenotes_cell hr
  exact termCell_some_lt hst.terms.store.packed hxc

/-- `Terms.subst_many` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `e` and all
`values` are in range (`set_arguments` bound). -/
theorem terms_subst_many_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e res : U32} {values : Slice U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (he : e.val < termLen t.scope)
    (hvals : ∀ v ∈ values.val, v.val < termLen t.scope)
    (hcall : term.Terms.subst_many t e values = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  obtain ⟨te, hte⟩ := ht.store.terms.decodes e he
  obtain ⟨args, hargs⟩ := forall₂_of_forall_ph (R := RawTermDenotes (termCell t.scope)) values.val
    (fun v hv => ht.store.terms.decodes v (hvals v hv))
  obtain ⟨hsc, hst, hx, hr⟩ := terms_subst_many_ok ht.store hte hargs hcall
  have hns := terms_subst_many_names (N := arenaLen names) ht.store hte hargs
    (allCellNames_of_termNamesIn hn) hcall
  have hu : t'.u = t.u := by rw [hsc]
  refine ⟨⟨hst, by rw [hu]; exact ht.levels, ht.inst.scope_grow hsc hx⟩,
    termNamesIn_of_allCellNames (by rw [hu]; exact hn.levels) hns,
    termsPrefix_of_extend_ph ht.store.terms.store hst.terms.store hx ht.levels.mem
      (by rw [hu]; exact ht.levels.mem) (by rw [hu]; exact ArenaExtends.refl _), ?_⟩
  obtain ⟨x, hxc⟩ := rawTermDenotes_cell hr
  exact termCell_some_lt hst.terms.store.packed hxc

/-- `Terms.subst` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `e` and `v` are in
range. -/
theorem terms_subst_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e v res : U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (he : e.val < termLen t.scope) (hv : v.val < termLen t.scope)
    (hcall : term.Terms.subst t e v = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  obtain ⟨te, hte⟩ := ht.store.terms.decodes e he
  obtain ⟨tv, htv⟩ := ht.store.terms.decodes v hv
  obtain ⟨hsc, hst, hx, hr⟩ := terms_subst_ok ht.store hte htv hcall
  have hns : AllCellNames (arenaLen names) t'.scope := by
    unfold term.Terms.subst term.Terms.subst_at term.scope_adapter.single at hcall
    obtain ⟨⟨o, s⟩, hs, hcall⟩ := bind_eq_ok hcall
    obtain ⟨i, -, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact storage_single_names ht.store hte htv (allCellNames_of_termNamesIn hn) hs
  have hu : t'.u = t.u := by rw [hsc]
  refine ⟨⟨hst, by rw [hu]; exact ht.levels, ht.inst.scope_grow hsc hx⟩,
    termNamesIn_of_allCellNames (by rw [hu]; exact hn.levels) hns,
    termsPrefix_of_extend_ph ht.store.terms.store hst.terms.store hx ht.levels.mem
      (by rw [hu]; exact ht.levels.mem) (by rw [hu]; exact ArenaExtends.refl _), ?_⟩
  obtain ⟨x, hxc⟩ := rawTermDenotes_cell hr
  exact termCell_some_lt hst.terms.store.packed hxc

/-! #### Name handles through level substitution and `instantiate_levels`

Level substitution never interns a `Param` node: a substituted parameter becomes a handle from `us`,
which is already a cell, and the nodes it interns are `Succ`, `Max` and `IMax`. A node `go` writes
keeps the name of the cell it was read from. So every name handle stays below `arenaLen names`. -/

/-- Every `Param` name of a level arena is below `N`. -/
def LevelNamesIn (N : Nat) (A : verified_arena.Arena level_ast.Univ) : Prop :=
  ∀ i u, arenaCell A i = some u → UnivNamesIn N u

/-- Interning keeps the level arena well formed, for either result: a cache hit and a miss without
room leave the arena alone, and the push branch is `intern_spec`'s. -/
private theorem intern_arena_wf_ph {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ}
    {o : Option U32} (hw : LevelArenaWF source)
    (h : verified_level_store.intern source hints node = .ok (o, source', hints')) :
    LevelArenaWF source' := by
  unfold verified_level_store.intern at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlen' := arena_len_of_bounded hw.mem.bounded hlen
  obtain ⟨bf, hbf, h⟩ := bind_eq_ok h
  cases bf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hw
  | true =>
    have hfits := fits_spec hbf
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
          obtain ⟨bs, hbs, hs⟩ := bind_eq_ok hs
          cases bs with
          | false => simp at hs
          | true =>
            simp only [↓reduceIte, bind_ok] at hs
            cases Result.ok_injective hs
            exact hw
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h
        exact hw
      · next hneMax =>
        simp only [lift, bind_ok] at h
        split at h
        · cases Result.ok_injective h
          exact hw
        · next hleU32 =>
          obtain ⟨source1, hpush, h⟩ := bind_eq_ok h
          obtain ⟨hints1, _, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          have hbound : arenaLen source < Usize.max := by
            rw [← hlen']
            have hmax : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
            have hle : len.val ≤ Usize.max := by scalar_tac
            have hne : len.val ≠ Usize.max := fun heq =>
              hneMax (UScalar.eq_of_val_eq (heq.trans hmax.symm))
            omega
          obtain ⟨hw1, hext, hnew, hcases⟩ := level_arena_push_spec hw.mem hbound hpush
          refine ⟨hw1, ?_, hext 0 .Zero hw.zeroAt0⟩
          intro j n hj
          rcases hcases j n hj with ⟨rfl, rfl⟩ | hold
          · rw [← hlen']; exact hfits
          · exact hw.earlier j n hold

/-- Interning a level node keeps the arena well formed, and its `Param` names below `N` when the
node's are. Route: `intern_arena_wf_ph` (well-formedness for either result) and `intern_cells_ph`
(every cell of the result is the node or an old cell). -/
theorem level_intern_names {N : Nat} {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32} {node : level_ast.Univ}
    {o : Option U32} (hw : LevelArenaWF source) (hn : LevelNamesIn N source)
    (hnode : UnivNamesIn N node)
    (h : verified_level_store.intern source hints node = .ok (o, source', hints')) :
    LevelArenaWF source' ∧ LevelNamesIn N source' := by
  refine ⟨intern_arena_wf_ph hw h, fun i u hu => ?_⟩
  rcases intern_cells_ph hw h i u hu with rfl | hold
  · exact hnode
  · exact hn i u hold

/-- `make_max` keeps the level arena well formed and its names below `N`. Route: unfold and split
as `Check.TermsPrivExt.max_level_growth`; the returning branches keep the arena, the last interns
`.Max a b` (`level_intern_names`, `UnivNamesIn` of a `Max` is `True`). -/
theorem make_max_names {N : Nat} {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32} {a b : U32} {o : Option U32}
    (hw : LevelArenaWF source) (hn : LevelNamesIn N source)
    (h : verified_level_store.make_max source hints a b = .ok (o, source', hints')) :
    LevelArenaWF source' ∧ LevelNamesIn N source' := by
  unfold verified_level_store.make_max at h
  repeat' split at h
  all_goals first
    | exact level_intern_names hw hn (by trivial) h
    | (cases Result.ok_injective h; exact ⟨hw, hn⟩)

/-- `make_imax` keeps the level arena well formed and its names below `N`. Route: as
`Check.TermsPrivExt.imax_level_growth`: `make_max_names` or `level_intern_names` on `.IMax a b`;
`definitely_positive` leaves the arena alone. -/
theorem make_imax_names {N : Nat} {source source' : verified_arena.Arena level_ast.Univ}
    {hints hints' : verified_interner.Interner level_ast.Univ U32} {a b : U32} {o : Option U32}
    (hw : LevelArenaWF source) (hn : LevelNamesIn N source)
    (h : verified_level_store.make_imax source hints a b = .ok (o, source', hints')) :
    LevelArenaWF source' ∧ LevelNamesIn N source' := by
  unfold verified_level_store.make_imax at h
  repeat' split at h
  all_goals try (cases Result.ok_injective h; exact ⟨hw, hn⟩)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · exact make_max_names hw hn h
  · exact level_intern_names hw hn (by trivial) h

/-- `verified_level_subst.substitute` keeps the level arena well formed and its names below `N`.
Route: `partial_induct verified_level_subst.substitute`, arm by arm as
`Check.TermsPrivExt.level_substitute_growth`: `Zero` and `Param` return the arena unchanged, `Succ`
interns `.Succ a` (`level_intern_names`), `Max`/`IMax` end in `make_max_names`/`make_imax_names`. -/
theorem level_substitute_names (N : Nat) (ps us : Slice U32) :
    ∀ (a : verified_arena.Arena level_ast.Univ) (h : verified_interner.Interner level_ast.Univ U32)
      (i : U32) (out : Option U32 × verified_arena.Arena level_ast.Univ ×
        verified_interner.Interner level_ast.Univ U32),
      verified_level_subst.substitute a h i ps us = .ok out →
      LevelArenaWF a → LevelNamesIn N a → LevelArenaWF out.2.1 ∧ LevelNamesIn N out.2.1 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call hw hn
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact ⟨hw, hn⟩
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact ⟨hw, hn⟩
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left hw hn
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      obtain ⟨hwa, hna⟩ := ih _ _ _ _ left hw hn
      exact level_intern_names hwa hna (by trivial) intern
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    obtain ⟨hwa1, hna1⟩ := ih _ _ _ _ left hw hn
    cases v with
    | none => cases Result.ok_injective call; exact ⟨hwa1, hna1⟩
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      obtain ⟨hwa2, hna2⟩ := ih _ _ _ _ right hwa1 hna1
      cases w with
      | none => cases Result.ok_injective call; exact ⟨hwa2, hna2⟩
      | some v =>
        first
          | exact make_max_names hwa2 hna2 call
          | exact make_imax_names hwa2 hna2 call

/-- `Terms.subst_level` writes only the level arena, keeping it well formed and its names below
`N`. Route: unfold `term.Terms.subst_level` and `term.Universes.subst_level` (as
`Layered.Check.subst_level_growth` (in `Check/TermsPrivExt.lean`)), then `level_substitute_names`. -/
theorem terms_subst_level_names {N : Nat} {t t1 : term.Terms} {l i : U32} {ps us : Slice U32}
    (hw : LevelArenaWF t.u.levels) (hn : LevelNamesIn N t.u.levels)
    (h : term.Terms.subst_level t l ps us = .ok (i, t1)) :
    t1 = { t with u := t1.u } ∧ LevelArenaWF t1.u.levels ∧ LevelNamesIn N t1.u.levels := by
  unfold term.Terms.subst_level at h
  obtain ⟨⟨_, _⟩, sub, h⟩ := bind_eq_ok h
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective h
    exact ⟨rfl, level_substitute_names N ps us _ _ _ _ run hw hn⟩
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

/-- A `u`-only update of a terms record whose base differs only in `u` from another gives the same
record with that base. -/
private theorem terms_update_u_congr {t t' : term.Terms} {x : term.Universes}
    (h : t' = { t with u := t'.u }) : { t' with u := x } = { t with u := x } := by
  have h1 : t'.scope = t.scope := by rw [h]
  have h2 : t'.instantiated = t.instantiated := by rw [h]
  have h3 : t'.instance_params = t.instance_params := by rw [h]
  have h4 : t'.instance_levels = t.instance_levels := by rw [h]
  obtain ⟨s, u, i, p, l⟩ := t
  obtain ⟨s', u', i', p', l'⟩ := t'
  simp_all

/-- The `subst_levels` loop writes only the level arena, keeping it well formed and its names below
`N`. Route: `partial_induct term.Terms.instantiate_levels.subst_levels_loop` (template
`Layered.Check.subst_levels_loop_growth`) with `terms_subst_level_names`. -/
theorem subst_levels_loop_names (N : Nat) (ps us : Slice U32) :
    ∀ (iter : core.slice.iter.Iter U32) (t : term.Terms) (out : alloc.vec.Vec U32)
      (res : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t out = .ok res →
      LevelArenaWF t.u.levels → LevelNamesIn N t.u.levels →
      res.1 = { t with u := res.1.u } ∧ LevelArenaWF res.1.u.levels ∧
        LevelNamesIn N res.1.u.levels := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call hw hn
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact ⟨rfl, hw, hn⟩
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    obtain ⟨h1, hw1, hn1⟩ := terms_subst_level_names hw hn sub
    obtain ⟨h2, hw2, hn2⟩ := ih next t' v' out call hw1 hn1
    exact ⟨h2.trans (terms_update_u_congr (x := out.1.u) h1), hw2, hn2⟩

/-- `subst_levels` writes only the level arena, keeping its names below `N`. Route: unfold as
`Check.subst_levels_ok`, then `subst_levels_loop_names`. -/
theorem subst_levels_names {N : Nat} {t t1 : term.Terms} {ls ps us : Slice U32}
    {ua : expr_ast.universe_args.UniverseArgs}
    (hw : LevelArenaWF t.u.levels) (hn : LevelNamesIn N t.u.levels)
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = .ok (ua, t1)) :
    t1 = { t with u := t1.u } ∧ LevelArenaWF t1.u.levels ∧ LevelNamesIn N t1.u.levels := by
  unfold term.Terms.instantiate_levels.subst_levels at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, v1⟩, loop, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact subst_levels_loop_names N ps us iter t _ (t1, v1) loop hw hn

/-- `Terms.subst_level` keeps `StoreOK`, `LevelArenaWF` and the terms' names. Route:
`terms_subst_level_names` (the scope is unchanged, so `TermNamesIn.nodes` carries over);
`Layered.Check.subst_level_growth` (in `Check/TermsPrivExt.lean`) (make it public) with `ArenaGrowth.cells` gives
`ArenaExtends t.u.levels t1.u.levels`, then `StoreOK.mono_levels`. -/
theorem go_subst_level_step {names : verified_arena.Arena (alloc.sync.Arc Str)} {t t1 : term.Terms}
    {l i : U32} {ps us : Slice U32}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hn : TermNamesIn t names)
    (h : term.Terms.subst_level t l ps us = .ok (i, t1)) :
    StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧ TermNamesIn t1 names := by
  obtain ⟨heq, hw1, hn1⟩ := terms_subst_level_names (N := arenaLen names) hw hn.levels h
  have hx : ArenaExtends t.u.levels t1.u.levels :=
    (Layered.Check.subst_level_growth h).levels.cells hw.mem hw1.mem
  refine ⟨by rw [heq]; exact hok.mono_levels hx hw1.mem, hw1, ?_⟩
  rw [heq]
  exact ⟨hn1, hn.nodes⟩

/-- `instantiate_levels.subst_levels` keeps `StoreOK`, `LevelArenaWF` and the terms' names. Route:
as `go_subst_level_step`, with `subst_levels_names` and `Layered.Check.subst_levels_growth`. -/
theorem go_subst_levels_step {names : verified_arena.Arena (alloc.sync.Arc Str)} {t t1 : term.Terms}
    {ls ps us : Slice U32} {ua : expr_ast.universe_args.UniverseArgs}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hn : TermNamesIn t names)
    (h : term.Terms.instantiate_levels.subst_levels t ls ps us = .ok (ua, t1)) :
    StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧ TermNamesIn t1 names := by
  obtain ⟨heq, hw1, hn1⟩ := subst_levels_names (N := arenaLen names) hw hn.levels h
  have hx : ArenaExtends t.u.levels t1.u.levels :=
    (Layered.Check.subst_levels_growth h).levels.cells hw.mem hw1.mem
  refine ⟨by rw [heq]; exact hok.mono_levels hx hw1.mem, hw1, ?_⟩
  rw [heq]
  exact ⟨hn1, hn.nodes⟩

/-- The names a `Storage::view_node` view carries are those of the viewed cell. Route: `view_node`
reads the packed cell at `e` (`arenaCell_of_index`), so `e` is in range and `termCell t.scope e` is
some `n` (`hok.terms.decodes`, `rawTermDenotes_cell`); `Check.view_node_cell` relates the view to
`n`, and `hn.nodes` bounds `n`'s names. -/
theorem go_view_names {names : verified_arena.Arena (alloc.sync.Arc Str)} {t : term.Terms} {e : U32}
    {nv : scope_backend.NodeView}
    (hok : StoreOK t.u.levels t.scope) (hn : TermNamesIn t names)
    (h : scope_backend.Storage.view_node t.scope e = .ok nv) :
    match nv with
    | .Const c _ => c.val < arenaLen names
    | .Proj n _ _ => n.val < arenaLen names
    | _ => True := by
  have h0 := h
  unfold scope_backend.Storage.view_node at h
  simp only [lift, bind_ok] at h
  obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
  have hcellp : arenaCell t.scope.packed e.val = some pn := by
    have := hok.terms.store.packed.arenaCell_of_packed_uncached hpn
    rwa [cast_usize_val] at this
  have hlt : e.val < termLen t.scope := hok.terms.store.packed.some_lt hcellp
  obtain ⟨n, hcell⟩ : ∃ n, termCell t.scope e.val = some n := by
    obtain ⟨raw, hraw⟩ := hok.terms.decodes e hlt
    cases hraw <;> exact ⟨_, ‹termCell t.scope e.val = some _›⟩
  have hv := view_node_cell hok.terms.store.packed hok.terms.store.extra h0 hcell
  cases nv <;> simp only at hv ⊢
  case «Const» c empty =>
    obtain ⟨p, ls, us, -, -, -, hn', -⟩ := hv
    have := hn.nodes e.val n hcell
    rwa [hn'] at this
  case «Proj» n' i s =>
    obtain rfl := hv
    exact hn.nodes e.val _ hcell

/-- Writing a name-bounded node keeps `StoreOK`, `LevelArenaWF` and the terms' names. Route:
`terms_node_store_ok` (`StoreOK`, levels unchanged), `terms_node_spec` with `node_push_names_ph`. -/
theorem go_write_names {names : verified_arena.Arena (alloc.sync.Arc Str)} {t t' : term.Terms}
    {nd : expr_ast.Node} {r : U32}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels) (hn : TermNamesIn t names)
    (hnd : NodeNamesIn (arenaLen names) nd) (h : term.Terms.node t nd = .ok (r, t')) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ TermNamesIn t' names := by
  obtain ⟨hok', -, hu, ⟨old, hold, -⟩⟩ := terms_node_store_ok hok h
  obtain ⟨-, hspec⟩ := terms_node_spec hok.terms.store h
  exact ⟨hok', by rw [hu]; exact hw,
    ⟨by rw [hu]; exact hn.levels, node_push_names_ph hok hspec hn.nodes hnd⟩⟩

/-- `instantiate_levels.go` keeps `StoreOK`, `LevelArenaWF` and every name handle of the terms below
`arenaLen names`. Route: `partial_induct term.Terms.instantiate_levels.go`. The memo reads and
inserts, `polymorphic_at`, `same_node` and `view_node` leave the terms alone. In the arm that builds a
node, split on the `Sum` result first and do the node-kind analysis in its equation (as in the
importer): `Sort` is `go_subst_level_step`, `Const` with arguments `go_subst_levels_step`,
App/Lam/Pi/Let/Proj chain the induction hypothesis over their children; the node is then written by
`go_write_names`, whose name premise is `trivial` except `Const`/`Proj` (`go_view_names` on the
view read from `t`). -/
theorem inst_go_names {names : verified_arena.Arena (alloc.sync.Arc Str)} (ps us : Slice U32) :
    ∀ (t : term.Terms) (e : U32) (cache : InstMap) (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = .ok out →
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → TermNamesIn t names →
      StoreOK out.2.1.u.levels out.2.1.scope ∧ LevelArenaWF out.2.1.u.levels ∧
        TermNamesIn out.2.1 names := by
  partial_induct term.Terms.instantiate_levels.go
  intro go ih t e cache out h hok hw hn
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨o, -, h⟩ := bind_eq_ok h
    cases o with
    | some r => cases Result.ok_injective h; exact ⟨hok, hw, hn⟩
    | none =>
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
      cases Result.ok_injective hs1
      obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
      have hvn := go_view_names hok hn hnv
      obtain ⟨s2, hstep, h⟩ := bind_eq_ok h
      cases s2 with
      | inr q =>
        have hq : q.2.1 = t := by
          cases nv with
          | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ =>
            unwind hstep
            all_goals cases Result.ok_injective hstep
          | _ => cases Result.ok_injective hstep; rfl
        cases Result.ok_injective h
        rw [hq]; exact ⟨hok, hw, hn⟩
      | inl q =>
        obtain ⟨t2, cache1, nd⟩ := q
        have hmid : StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ TermNamesIn t2 names ∧
            NodeNamesIn (arenaLen names) nd := by
          cases nv with
          | «Sort» l =>
            obtain ⟨⟨i, t1⟩, hsl, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            obtain ⟨hok1, hw1, hn1⟩ := go_subst_level_step hok hw hn hsl
            exact ⟨hok1, hw1, hn1, trivial⟩
          | Const c empty =>
            obtain ⟨⟨t1, ls⟩, hsel, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            split at hsel
            · obtain ⟨ls1, -, hsel⟩ := bind_eq_ok hsel
              cases Result.ok_injective hsel
              exact ⟨hok, hw, hn, hvn⟩
            · obtain ⟨s3, -, hsel⟩ := bind_eq_ok hsel
              obtain ⟨args, -, hsel⟩ := bind_eq_ok hsel
              obtain ⟨s4, -, hsel⟩ := bind_eq_ok hsel
              obtain ⟨⟨ls1, t2'⟩, hsls, hsel⟩ := bind_eq_ok hsel
              cases Result.ok_injective hsel
              obtain ⟨hok1, hw1, hn1⟩ := go_subst_levels_step hok hw hn hsls
              exact ⟨hok1, hw1, hn1, hvn⟩
          | App a b1 =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t2', c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            obtain ⟨hok1, hw1, hn1⟩ := ih t a cache _ h1 hok hw hn
            obtain ⟨hok2, hw2, hn2⟩ := ih t1 b1 c1 _ h2 hok1 hw1 hn1
            exact ⟨hok2, hw2, hn2, trivial⟩
          | Lam a b1 =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t2', c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            obtain ⟨hok1, hw1, hn1⟩ := ih t a cache _ h1 hok hw hn
            obtain ⟨hok2, hw2, hn2⟩ := ih t1 b1 c1 _ h2 hok1 hw1 hn1
            exact ⟨hok2, hw2, hn2, trivial⟩
          | Pi a b1 =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t2', c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            obtain ⟨hok1, hw1, hn1⟩ := ih t a cache _ h1 hok hw hn
            obtain ⟨hok2, hw2, hn2⟩ := ih t1 b1 c1 _ h2 hok1 hw1 hn1
            exact ⟨hok2, hw2, hn2, trivial⟩
          | Let a b1 c =>
            obtain ⟨⟨i, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i1, t2', c2⟩, h2, hstep⟩ := bind_eq_ok hstep
            obtain ⟨⟨i2, t3', c3⟩, h3, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            obtain ⟨hok1, hw1, hn1⟩ := ih t a cache _ h1 hok hw hn
            obtain ⟨hok2, hw2, hn2⟩ := ih t1 b1 c1 _ h2 hok1 hw1 hn1
            obtain ⟨hok3, hw3, hn3⟩ := ih t2' c c2 _ h3 hok2 hw2 hn2
            exact ⟨hok3, hw3, hn3, trivial⟩
          | Proj n i a =>
            obtain ⟨⟨i1, t1, c1⟩, h1, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            obtain ⟨hok1, hw1, hn1⟩ := ih t a cache _ h1 hok hw hn
            exact ⟨hok1, hw1, hn1, hvn⟩
          | _ => cases Result.ok_injective hstep
        obtain ⟨hok2, hw2, hn2, hnd⟩ := hmid
        obtain ⟨s3, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨_, c2⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact ⟨hok2, hw2, hn2⟩
        · obtain ⟨⟨r, t3⟩, hnode, h⟩ := bind_eq_ok h
          obtain ⟨⟨_, c2⟩, -, h⟩ := bind_eq_ok h
          cases Result.ok_injective h
          exact go_write_names hok2 hw2 hn2 hnd hnode
  · cases Result.ok_injective h; exact ⟨hok, hw, hn⟩

/-- `Terms.instantiate_levels` preserves `TermsPhysOK`, `TermNamesIn`, and `TermsPrefix` when `e`
and all `us` are in range (`instance_levels` bound).
Route: `TermsPhysOK t'`, the prefix and the result bound from `Check.instantiate_levels_ok`
(`LvlEval` of `us` from `lvlEval_exists` with `hus`; `termsPrefix_of_extend_ph`;
`rawTermDenotes_cell` for the bound). `TermNamesIn t'`: the empty-parameter and identity branches
return `t`, the `go` branches only swap the instantiation memo around `inst_go_names`. -/
theorem terms_instantiate_levels_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} {e res : U32} {ps us : Slice U32}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (he : e.val < termLen t.scope)
    (hus : ∀ l ∈ us.val, l.val < arenaLen t.u.levels)
    (hcall : term.Terms.instantiate_levels t e ps us = .ok (res, t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ res.val < termLen t'.scope := by
  obtain ⟨vals, hvals⟩ := forall₂_of_forall_ph (R := Layered.Nbe.LvlEval (arenaCell t.u.levels)) us.val
    (fun l hl => lvlEval_exists ht.levels l.val l rfl (hus l hl))
  obtain ⟨hxt, hxl, hok', hw', hinst', hden⟩ :=
    instantiate_levels_ok ht.store ht.levels hvals ht.inst hcall
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  obtain ⟨raw', hraw', -⟩ := hden raw hraw
  obtain ⟨x, hxc⟩ := rawTermDenotes_cell hraw'
  have hlt : res.val < termLen t'.scope := termCell_some_lt hok'.terms.store.packed hxc
  have hpref : TermsPrefix t t' :=
    termsPrefix_of_extend_ph ht.store.terms.store hok'.terms.store hxt ht.levels.mem hw'.mem hxl
  have hn' : TermNamesIn t' names := by
    unfold term.Terms.instantiate_levels at hcall
    obtain ⟨b, -, hcall⟩ := bind_eq_ok hcall
    split at hcall
    · cases Result.ok_injective hcall; exact hn
    · obtain ⟨s, -, hcall⟩ := bind_eq_ok hcall
      obtain ⟨b1, -, hcall⟩ := bind_eq_ok hcall
      split at hcall
      · obtain ⟨b2, -, hcall⟩ := bind_eq_ok hcall
        split at hcall
        · cases Result.ok_injective hcall; exact hn
        · obtain ⟨⟨cache, hm⟩, -, hcall⟩ := bind_eq_ok hcall
          obtain ⟨b3, -, hcall⟩ := bind_eq_ok hcall
          split at hcall
          · obtain ⟨c1, -, hcall⟩ := bind_eq_ok hcall
            obtain ⟨v, -, hcall⟩ := bind_eq_ok hcall
            obtain ⟨v1, -, hcall⟩ := bind_eq_ok hcall
            obtain ⟨v2, -, hcall⟩ := bind_eq_ok hcall
            obtain ⟨v3, -, hcall⟩ := bind_eq_ok hcall
            obtain ⟨⟨r1, self1, c2⟩, hgo, hcall⟩ := bind_eq_ok hcall
            cases Result.ok_injective hcall
            have h1 := (inst_go_names ps us _ e c1 _ hgo ht.store ht.levels ⟨hn.levels, hn.nodes⟩).2.2
            exact ⟨h1.levels, h1.nodes⟩
          · obtain ⟨b4, -, hcall⟩ := bind_eq_ok hcall
            split at hcall
            · obtain ⟨c1, -, hcall⟩ := bind_eq_ok hcall
              obtain ⟨v, -, hcall⟩ := bind_eq_ok hcall
              obtain ⟨v1, -, hcall⟩ := bind_eq_ok hcall
              obtain ⟨v2, -, hcall⟩ := bind_eq_ok hcall
              obtain ⟨v3, -, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨r1, self1, c2⟩, hgo, hcall⟩ := bind_eq_ok hcall
              cases Result.ok_injective hcall
              have h1 := (inst_go_names ps us _ e c1 _ hgo ht.store ht.levels ⟨hn.levels, hn.nodes⟩).2.2
              exact ⟨h1.levels, h1.nodes⟩
            · obtain ⟨⟨r1, self1, c2⟩, hgo, hcall⟩ := bind_eq_ok hcall
              cases Result.ok_injective hcall
              have h1 := (inst_go_names ps us _ e cache _ hgo ht.store ht.levels ⟨hn.levels, hn.nodes⟩).2.2
              exact ⟨h1.levels, h1.nodes⟩
      · cases Result.ok_injective hcall; exact hn
  exact ⟨⟨hok', hw', hinst'⟩, hn', hpref, hlt⟩

/-- `Terms.freeze` preserves `TermsPhysOK`, `TermNamesIn`, and the node and level arenas' values, and
flushes the free tail. On the pure host, its `Arc::get_mut` sites are the `arc_exclusive_mut` of
each `Arena::freeze` (seven term arenas and the level arena), handled by `ReplyOK.arcGetMut`. -/
theorem terms_freeze_phys_frame {t t' : term.Terms}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.freeze t = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t.scope ∧
    arenaVals t'.u.levels = arenaVals t.u.levels ∧ t'.scope.free_tail.val = [] := by
  unfold term.Terms.freeze at hcall
  obtain ⟨⟨b, sc⟩, hsc, hc1⟩ := bind_eq_ok hcall
  obtain ⟨uMb, hm, hc2⟩ := bind_eq_ok hc1
  cases uMb
  have hbt : b = true := massert_ok hm
  subst hbt
  obtain ⟨u, hu, hc3⟩ := bind_eq_ok hc2
  cases Result.ok_injective hc3
  unfold term.Universes.freeze at hu
  obtain ⟨⟨bl, al⟩, hal, hu⟩ := bind_eq_ok hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨_, im⟩, _, hu⟩ := bind_eq_ok hu
  obtain ⟨_, _, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  have hL : ArenaReads t.u.levels al := arena_freeze_reads ht.levels.mem hal
  unfold scope_backend.Storage.freeze at hsc
  obtain ⟨lb, _, hsc⟩ := bind_eq_ok hsc
  cases lb
  case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at hsc
  obtain ⟨lb, _, hsc⟩ := bind_eq_ok hsc
  cases lb
  case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at hsc
  obtain ⟨lb, _, hsc⟩ := bind_eq_ok hsc
  cases lb
  case true => cases (Prod.mk.inj (Result.ok_injective hsc)).1
  simp only [Bool.false_eq_true, ↓reduceIte] at hsc
  obtain ⟨s1, hs1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨b3, a⟩, ha, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, th, ok1⟩, hif, hsc⟩ := bind_eq_ok hsc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsc)
  obtain ⟨⟨fb, ft, ftb, rfl⟩, htail1, hok1⟩ := flush_free_tail_spec ht.store.terms hs1
  have hw1 := hok1.store
  have hif' : verified_arena.Arena.freeze (t.scope.extra) = .ok (true, a1) ∧
      verified_arena.Arena.freeze (t.scope.level_args) = .ok (true, a2) ∧
      verified_arena.Arena.freeze (t.scope.wide_masks) = .ok (true, a3) ∧
      verified_arena.Arena.freeze (t.scope.nats) = .ok (true, a4) ∧
      verified_arena.Arena.freeze (t.scope.strs) = .ok (true, a5) ∧
      verified_arena.Arena.freeze fb = .ok (true, a6) ∧
      verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord t.scope.hints.heads = .ok (true, th.heads) ∧
      verified_interner.Interner.freeze U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.marker.CopyU32 core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord t.scope.hints.previous = .ok (true, th.previous) ∧
      th.min_id = t.scope.hints.min_id ∧ th.private = t.scope.hints.private := by
    simp only at hif
    cases hb3 : b3
    case false => rw [hb3] at hif; simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    rw [hb3] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b4, a7⟩, ha7, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b4
    case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b5, a8⟩, ha8, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b5
    case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b6, a9⟩, ha9, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b6
    case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b7, a10⟩, ha10, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b7
    case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b8, a11⟩, ha11, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b8
    case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b9, a12⟩, ha12, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b9
    case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b10, im0⟩, him0, hif⟩ := bind_eq_ok hif
    simp only [Aeneas.Std.uncurry_apply_pair] at hif
    cases b10
    case false => simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, and_false] at hif
    simp only [↓reduceIte] at hif
    obtain ⟨⟨b11, im1⟩, him1, hif⟩ := bind_eq_ok hif
    obtain ⟨e1, hq⟩ := Prod.mk.inj (Result.ok_injective hif)
    obtain ⟨e2, hq⟩ := Prod.mk.inj hq
    obtain ⟨e3, hq⟩ := Prod.mk.inj hq
    obtain ⟨e4, hq⟩ := Prod.mk.inj hq
    obtain ⟨e5, hq⟩ := Prod.mk.inj hq
    obtain ⟨e6, hq⟩ := Prod.mk.inj hq
    obtain ⟨e7, e8⟩ := Prod.mk.inj hq
    subst e8
    exact ⟨by rw [← e1]; exact ha7, by rw [← e2]; exact ha8, by rw [← e3]; exact ha9,
      by rw [← e4]; exact ha10, by rw [← e5]; exact ha11, by rw [← e6]; exact ha12,
      by rw [← e7]; exact him0, by rw [← e7]; exact him1, by rw [← e7], by rw [← e7]⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, hfH, hfP, hminEq, hprivEq⟩ := hif'
  have hTS : TermStoreSame { t.scope with free_bounds := fb, free_tail := ft, free_tail_base := ftb }
      { t.scope with packed := a, extra := a1, level_args := a2, wide_masks := a3, nats := a4, strs := a5, free_bounds := a6, free_tail := ft, free_tail_base := ftb, hints := th } :=
    ⟨arena_freeze_reads hw1.packed ha, arena_freeze_reads hw1.extra h1, arena_freeze_reads hw1.level_args h2,
      arena_freeze_reads hw1.wide_masks h3, arena_freeze_reads hw1.nats h4, arena_freeze_reads hw1.strs h5,
      arena_freeze_reads hw1.free_bounds h6, rfl, fun _ => rfl,
      by
        have hl : arenaLen a = arenaLen t.scope.packed := (arena_freeze_reads hw1.packed ha).len
        have hb : t.scope.base_len.val ≤ arenaLen t.scope.packed := hok1.freeBounds.baseLen
        change t.scope.base_len.val ≤ arenaLen a
        omega,
      fun h0 => (h0 htail1).elim⟩
  have hc1 : HintChainsOK { t.scope with free_bounds := fb, free_tail := ft, free_tail_base := ftb } :=
    ht.store.hints.of_arenas_extend ht.store.terms.store hw1 ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩ le_rfl rfl rfl
  have hcF : HintChainsOK { t.scope with packed := a, extra := a1, level_args := a2, wide_masks := a3, nats := a4, strs := a5, free_bounds := a6, free_tail := ft, free_tail_base := ftb, hints := th } :=
    hc1.of_freeze hw1 (hTS.wf hw1)
      ⟨fun i x hx => by rw [hTS.packed.cell]; exact hx,
       fun i x hx => by rw [hTS.extra.cell]; exact hx,
       fun i x hx => by rw [hTS.level_args.cell]; exact hx,
       fun i x hx => by rw [hTS.wide_masks.cell]; exact hx,
       fun i x hx => by rw [hTS.nats.cell]; exact hx,
       fun i x hx => by rw [hTS.strs.cell]; exact hx⟩
      hTS.termLen rfl hminEq hprivEq hfH hfP
  have hP1 : TermsPhysOK { t with scope := { t.scope with free_bounds := fb, free_tail := ft, free_tail_base := ftb } } :=
    ⟨⟨hok1, ⟨ht.store.freeNames.sound, ht.store.freeNames.complete⟩, ht.store.abstracts, ht.store.substs,
      ht.store.blocks, ht.store.values, hc1⟩, ht.levels, ht.inst⟩
  have hN1 : TermNamesIn { t with scope := { t.scope with free_bounds := fb, free_tail := ft, free_tail_base := ftb } } names :=
    ⟨hn.levels, hn.nodes⟩
  have hE := hTS.arenasEq hw1
  exact ⟨hP1.of_same ⟨hTS, rfl, rfl, rfl, rfl, rfl, hcF⟩ hL rfl rfl rfl, hN1.of_same hTS hL,
    ⟨hE.packed, hE.extra, hE.level_args, hE.wide_masks, hE.nats, hE.strs⟩, hL.vals ht.levels.mem, htail1⟩

/-- `Terms.fork_leased` of a store with an empty free tail yields a worker fork and an owner that both
keep `TermsPhysOK`, `TermNamesIn` (the fork with `base_len = termLen`) and the arenas' values; the fork
starts with an empty free tail and the owner keeps its own. -/
theorem terms_fork_leased_phys_frame {t fork owner : term.Terms} {lease : term.TermsLease}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names) (htail : t.scope.free_tail.val = [])
    (hcall : term.Terms.fork_leased t = .ok ((fork, lease), owner)) :
    TermsPhysOK fork ∧ TermNamesIn fork names ∧
    TermArenasEq fork.scope t.scope ∧
    arenaVals fork.u.levels = arenaVals t.u.levels ∧ fork.scope.free_tail.val = [] ∧
    TermsPhysOK owner ∧ TermNamesIn owner names ∧
    TermArenasEq owner.scope t.scope ∧
    arenaVals owner.u.levels = arenaVals t.u.levels ∧ owner.scope.free_tail = t.scope.free_tail := by
  unfold term.Terms.fork_leased at hcall
  obtain ⟨⟨⟨sc, scl⟩, s⟩, hsc, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨u, ll, ml⟩, u1⟩, hu, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hm, hhm, hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold scope_backend.Storage.fork_leased at hsc
  obtain ⟨⟨⟨p0, _⟩, p1⟩, hp, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨e0, _⟩, e1⟩, he, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨l0, _⟩, l1⟩, hl, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨w0, _⟩, w1⟩, hw, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨n0, _⟩, n1⟩, hn', hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨s0, _⟩, s1⟩, hs, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨f0, _⟩, f1⟩, hf, hsc⟩ := bind_eq_ok hsc
  obtain ⟨⟨⟨th0, _⟩, th1⟩, hth, hsc⟩ := bind_eq_ok hsc
  obtain ⟨c, hc, hsc⟩ := bind_eq_ok hsc
  obtain ⟨c1, hc1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨c2, hc2, hsc⟩ := bind_eq_ok hsc
  obtain ⟨c3, hc3, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i, hi, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  unfold term.Universes.fork_leased at hu
  obtain ⟨⟨⟨lv0, _⟩, lv1⟩, hlv, hu⟩ := bind_eq_ok hu
  obtain ⟨⟨⟨mp0, _⟩, mp1⟩, _, hu⟩ := bind_eq_ok hu
  cases Result.ok_injective hu
  have hP := arena_fork_same hp
  have hE := arena_fork_same he
  have hLa := arena_fork_same hl
  have hW := arena_fork_same hw
  have hN := arena_fork_same hn'
  have hS' := arena_fork_same hs
  have hF := arena_fork_same hf
  have hLv := arena_fork_same hlv
  have hTC : TermStoreSame t.scope { packed := p0, extra := e0, level_args := l0, wide_masks := w0,
                                     nats := n0, strs := s0, free_bounds := f0, free_tail := alloc.vec.Vec.new U32,
                                     free_tail_base := core.num.Usize.MAX, hints := th0, free_names := c, subst_cache := c1,
                                     abstract_cache := c2, block_cache := c3, values := alloc.vec.Vec.new U32, base_len := i }:=
    ⟨hP.1.reads, hE.1.reads, hLa.1.reads, hW.1.reads, hN.1.reads, hS'.1.reads, hF.1.reads, vec_eq_new_ph t.scope.free_tail htail,
      fun hne => absurd htail hne, by
        have := arena_len_of_bounded (hP.2.wf ht.store.terms.store.packed).bounded hi
        have h1 := hP.1.len
        have h2 := hP.2.len
        simp only [termLen]
        omega, fun hne => absurd rfl hne⟩
  have hTO : TermStoreSame t.scope { t.scope with packed := p1, extra := e1, level_args := l1,
                                                  wide_masks := w1, nats := n1, strs := s1, free_bounds := f1, hints := th1 }:=
    ⟨hP.2.reads, hE.2.reads, hLa.2.reads, hW.2.reads, hN.2.reads, hS'.2.reads, hF.2.reads, rfl, fun _ => rfl,
      by have h1 := hP.2.len; have h2 := ht.store.terms.freeBounds.baseLen; simp only [termLen] at h2 ⊢; omega, ht.store.terms.freeBounds.baseBelowTail⟩
  have hcell := hTC.termCell
  have hcEq := cache_fork_eq hc
  obtain ⟨hterms, hfn, -, -, -, -, hch⟩ := ht.store
  have hwf0 := ht.store.terms.store
  have hblF : i.val = termLen t.scope := by
    have := arena_len_of_bounded (hP.2.wf hwf0.packed).bounded hi
    have h2 := hP.2.len
    simp only [termLen]; omega
  obtain ⟨hcF, hcO⟩ := hch.of_fork_leased hwf0 (hTC.wf hwf0) (hTO.wf hwf0)
    ⟨fun k x hx => by rw [hTC.packed.cell]; exact hx,
     fun k x hx => by rw [hTC.extra.cell]; exact hx,
     fun k x hx => by rw [hTC.level_args.cell]; exact hx,
     fun k x hx => by rw [hTC.wide_masks.cell]; exact hx,
     fun k x hx => by rw [hTC.nats.cell]; exact hx,
     fun k x hx => by rw [hTC.strs.cell]; exact hx⟩
    hTC.termLen hblF
    ⟨fun k x hx => by rw [hTO.packed.cell]; exact hx,
     fun k x hx => by rw [hTO.extra.cell]; exact hx,
     fun k x hx => by rw [hTO.level_args.cell]; exact hx,
     fun k x hx => by rw [hTO.wide_masks.cell]; exact hx,
     fun k x hx => by rw [hTO.nats.cell]; exact hx,
     fun k x hx => by rw [hTO.strs.cell]; exact hx⟩
    hTO.termLen rfl hth
  refine ⟨⟨⟨hterms.of_same hLv.1.reads hTC, ⟨fun v idx hh => ?_, fun e v hc' => ?_⟩,
      fun e t d r hh => (cache_default_none hc2 hh).elim, fun e v d r hh => (cache_default_none hc1 hh).elim,
      fun e d r hh => (cache_default_none hc3 hh).elim, fun x hx => ?_, hcF⟩,
    ht.levels.of_same hLv.1.reads, ?_⟩, hn.of_same hTC hLv.1.reads, hTC.arenasEq hwf0, hLv.1.vals, rfl,
    ht.of_same ⟨hTO, rfl, rfl, rfl, rfl, rfl, hcO⟩ hLv.2.reads rfl rfl rfl, hn.of_same hTO hLv.2.reads, hTO.arenasEq hwf0,
    hLv.2.vals, rfl⟩
  · simp only at hh
    rw [hcEq] at hh
    simp only [hcell]
    exact hfn.sound v idx hh
  · simp only [hcell] at hc'
    simp only [hcEq]
    exact hfn.complete e v hc'
  · simp [alloc.vec.Vec.new] at hx
  · unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    refine ⟨[], by simp [alloc.vec.Vec.new], fun e r hlk => ?_⟩
    simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hlk

/-- `Terms.retire` touches only lease counts, preserving `TermsPhysOK`, `TermNamesIn`, and `arenaVals`. -/
theorem terms_retire_phys_frame {t t' : term.Terms} {lease : term.TermsLease}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht : TermsPhysOK t) (hn : TermNamesIn t names)
    (hcall : term.Terms.retire t lease = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t.scope ∧
    arenaVals t'.u.levels = arenaVals t.u.levels ∧ t'.scope.free_tail = t.scope.free_tail := by
  unfold term.Terms.retire at hcall
  obtain ⟨s', hs', hcall⟩ := bind_eq_ok hcall
  obtain ⟨u', hu', hcall⟩ := bind_eq_ok hcall
  cases Result.ok_injective hcall
  unfold scope_backend.Storage.retire at hs'
  obtain ⟨a, ha, hs'⟩ := bind_eq_ok hs'
  obtain ⟨a1, ha1, hs'⟩ := bind_eq_ok hs'
  obtain ⟨a2, ha2, hs'⟩ := bind_eq_ok hs'
  obtain ⟨a3, ha3, hs'⟩ := bind_eq_ok hs'
  obtain ⟨a4, ha4, hs'⟩ := bind_eq_ok hs'
  obtain ⟨a5, ha5, hs'⟩ := bind_eq_ok hs'
  obtain ⟨a6, ha6, hs'⟩ := bind_eq_ok hs'
  obtain ⟨th, hth, hs'⟩ := bind_eq_ok hs'
  cases Result.ok_injective hs'
  unfold term.Universes.retire at hu'
  obtain ⟨al, hal, hu'⟩ := bind_eq_ok hu'
  obtain ⟨m, _, hu'⟩ := bind_eq_ok hu'
  cases Result.ok_injective hu'
  have hL := arena_retire_same hal
  let sRet : scope_backend.Storage :=
    { t.scope with packed := a, extra := a1, level_args := a2, wide_masks := a3, nats := a4,
                   strs := a5, free_bounds := a6, hints := th }
  have hS : TermStoreSame t.scope sRet :=
    ⟨(arena_retire_same ha).reads, (arena_retire_same ha1).reads, (arena_retire_same ha2).reads,
      (arena_retire_same ha3).reads, (arena_retire_same ha4).reads, (arena_retire_same ha5).reads,
      (arena_retire_same ha6).reads, rfl, fun _ => rfl,
      by have h1 := (arena_retire_same ha).len; have h2 := ht.store.terms.freeBounds.baseLen; simp only [termLen, sRet] at h2 ⊢; omega,
      ht.store.terms.freeBounds.baseBelowTail⟩
  have hcR : HintChainsOK sRet :=
    ht.store.hints.of_retire ht.store.terms.store (hS.wf ht.store.terms.store)
      ⟨fun k x hx => by rw [hS.packed.cell]; exact hx,
       fun k x hx => by rw [hS.extra.cell]; exact hx,
       fun k x hx => by rw [hS.level_args.cell]; exact hx,
       fun k x hx => by rw [hS.wide_masks.cell]; exact hx,
       fun k x hx => by rw [hS.nats.cell]; exact hx,
       fun k x hx => by rw [hS.strs.cell]; exact hx⟩
      hS.termLen rfl hth
  exact ⟨ht.of_same ⟨hS, rfl, rfl, rfl, rfl, rfl, hcR⟩ hL.reads rfl rfl rfl, hn.of_same hS hL.reads,
    hS.arenasEq ht.store.terms.store, hL.vals, rfl⟩

/-- Truncating an in-memory arena to the length of an earlier prefix reads that prefix again. The
truncation's `Arc::get_mut` is discharged by `Layered.Check.arcGetMutLaw`. -/
private theorem arena_truncate_reads {α : Type} [ArenaRecord α] {a0 a a' : verified_arena.Arena α} {n : Usize}
    (hw0 : ArenaWF a0) (hw : ArenaWF a) (hpre : arenaVals a0 <+: arenaVals a)
    (hn : n.val = arenaLen a0) (h : verified_arena.Arena.truncate a n = .ok (true, a')) :
    ArenaReads a0 a' := by
  obtain ⟨hw', hv⟩ := arena_truncate_vals hw h
  have hv' : arenaVals a' = arenaVals a0 := by
    rw [hv, hn, ← arenaVals_length hw0]
    exact (List.prefix_iff_eq_take.mp hpre).symm
  exact ⟨fun _ => hw', funext fun k => by rw [arenaCell_eq_vals hw', arenaCell_eq_vals hw0, hv'],
    by rw [← arenaVals_length hw', ← arenaVals_length hw0, hv']⟩

/-- Draining an in-memory arena from the length of an earlier prefix reads that prefix again. -/
private theorem arena_drain_reads {α : Type} [ArenaRecord α] {a0 a a' : verified_arena.Arena α} {n : Usize}
    {rem : alloc.vec.Vec α} (hw0 : ArenaWF a0) (hw : ArenaWF a)
    (hpre : arenaVals a0 <+: arenaVals a) (hn : n.val = arenaLen a0)
    (h : verified_arena.Arena.drain_from a n = .ok (some rem, a')) : ArenaReads a0 a' := by
  obtain ⟨hw', hv⟩ := arena_drain_vals hw h
  have hv' : arenaVals a' = arenaVals a0 := by
    rw [hv, hn, ← arenaVals_length hw0]
    exact (List.prefix_iff_eq_take.mp hpre).symm
  exact ⟨fun _ => hw', funext fun k => by rw [arenaCell_eq_vals hw', arenaCell_eq_vals hw0, hv'],
    by rw [← arenaVals_length hw', ← arenaVals_length hw0, hv']⟩

/-- A successful truncation keeps exactly the cells below `n`. -/
private theorem truncate_cells {α : Type} [ArenaRecord α] {a a' : verified_arena.Arena α} {n : Usize}
    (hw : ArenaWF a) (h : verified_arena.Arena.truncate a n = .ok (true, a')) :
    ArenaWF a' ∧ ∀ i x, arenaCell a' i = some x ↔ i < n.val ∧ arenaCell a i = some x := by
  obtain ⟨hw', hv⟩ := arena_truncate_vals hw h
  refine ⟨hw', fun i x => ?_⟩
  rw [arenaCell_eq_vals hw', arenaCell_eq_vals hw, hv, List.getElem?_take]
  by_cases hi : i < n.val <;> simp [hi]

private theorem release_none {c c' : verified_cache.Cache} {a b d v : U32}
    (hr : verified_cache.Cache.release c = .ok c') : ¬ CacheHas c' a b d v := by
  rw [Leap.Refinement.Models.cache_release_capacity_indep] at hr
  cases Result.ok_injective hr
  rintro ⟨k, -, hl⟩
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

/-- `Storage::rewind` of `s` to the checkpoint of an earlier prefix `s₀` gives back `s₀`'s node arenas
and the store invariant, with the free-bound tables and free-name cache of `s` cut at `s₀`'s length. -/
theorem storeOK_rewind {L₀ L L' : verified_arena.Arena level_ast.Univ} {s₀ s s' : scope_backend.Storage}
    {cp : scope_backend.StorageCheckpoint}
    (hok₀ : StoreOK L₀ s₀) (hok : StoreOK L s)
    (hpP : arenaVals s₀.packed <+: arenaVals s.packed) (hpE : arenaVals s₀.extra <+: arenaVals s.extra)
    (hpLA : arenaVals s₀.level_args <+: arenaVals s.level_args)
    (hpW : arenaVals s₀.wide_masks <+: arenaVals s.wide_masks)
    (hpN : arenaVals s₀.nats <+: arenaVals s.nats) (hpS : arenaVals s₀.strs <+: arenaVals s.strs)
    (hcP : cp.packed.val = arenaLen s₀.packed) (hcE : cp.extra.val = arenaLen s₀.extra)
    (hcLA : cp.level_args.val = arenaLen s₀.level_args) (hcW : cp.wide_masks.val = arenaLen s₀.wide_masks)
    (hcN : cp.nats.val = arenaLen s₀.nats) (hcS : cp.strs.val = arenaLen s₀.strs)
    (hbl : s.base_len.val ≤ termLen s₀) (hL : ArenaReads L₀ L')
    (h : scope_backend.Storage.rewind s cp = .ok (true, s')) :
    StoreOK L' s' ∧ termCell s' = termCell s₀ ∧ TermArenasEq s' s₀ := by
  have hw₀ := hok₀.terms.store
  have hw := hok.terms.store
  have hfb := hok.terms.freeBounds
  obtain ⟨keep, hk1, hk2, tP, tE, tLA, tW, tN, tS, tF, hret, hrs, hra, hrb, hvals, hbase, htail⟩ :=
    storage_rewind_post hw.free_bounds hfb.sorted h
  have rP := arena_truncate_reads hw₀.packed hw.packed hpP hcP tP
  have rE := arena_truncate_reads hw₀.extra hw.extra hpE hcE tE
  have rLA := arena_truncate_reads hw₀.level_args hw.level_args hpLA hcLA tLA
  have rW := arena_truncate_reads hw₀.wide_masks hw.wide_masks hpW hcW tW
  have rN := arena_truncate_reads hw₀.nats hw.nats hpN hcN tN
  have rS := arena_truncate_reads hw₀.strs hw.strs hpS hcS tS
  obtain ⟨hwF, hfcell⟩ := truncate_cells hw.free_bounds tF
  have hx : TermArenasExtend s₀ s :=
    ⟨arenaExtends_of_prefix_ph hw₀.packed hw.packed hpP, arenaExtends_of_prefix_ph hw₀.extra hw.extra hpE,
      arenaExtends_of_prefix_ph hw₀.level_args hw.level_args hpLA,
      arenaExtends_of_prefix_ph hw₀.wide_masks hw.wide_masks hpW,
      arenaExtends_of_prefix_ph hw₀.nats hw.nats hpN, arenaExtends_of_prefix_ph hw₀.strs hw.strs hpS⟩
  have hcell : termCell s' = termCell s₀ := by
    funext i
    simp only [Leap.EndStatement.termCell, Leap.EndStatement.constLevels, rP.cell, rE.cell,
      rLA.cell, rN.cell, rS.cell]
  have hlen : termLen s' = termLen s₀ := rP.len
  have hcpl : cp.packed.val = termLen s₀ := hcP
  have hagree : ∀ i, i < termLen s₀ → termCell s i = termCell s₀ i := fun i hi => by
    obtain ⟨x, hxc⟩ := termCell_some_of_lt_ph hok₀ hi
    rw [hxc]
    exact hx.cells _ _ hxc
  have hsorted' : ∀ (i j : Nat) a b, i < j → arenaCell s'.free_bounds i = some a →
      arenaCell s'.free_bounds j = some b → boundId a < boundId b :=
    fun i j a b hij ha hb => hfb.sorted i j a b hij ((hfcell i a).mp ha).2 ((hfcell j b).mp hb).2
  have htb : ∀ e : Nat, e < cp.packed.val → tailBound s' e = tailBound s e := by
    intro e he
    rcases htail with ⟨hnil, hcase⟩ | ⟨hlt, hbase', htake⟩
    · have h1 : tailBound s' e = none := by simp [tailBound, hnil]
      rw [h1]
      by_cases hne : s.free_tail.val = []
      · simp [tailBound, hne]
      · have hlt2 : e < s.free_tail_base.val := by
          rcases hcase with hc | hc
          · omega
          · have := hfb.baseBelowTail hne
            rw [hc] at he
            omega
        simp [tailBound, show ¬ s.free_tail_base.val ≤ e by omega]
    · unfold tailBound
      rw [hbase', htake]
      by_cases hle : s.free_tail_base.val ≤ e
      · simp only [hle, ↓reduceIte, List.getElem?_take,
          show e - s.free_tail_base.val < cp.packed.val - s.free_tail_base.val by omega]
      · simp only [hle, ↓reduceIte]
  have hslow : ∀ (e f : U32), e.val < cp.packed.val → scope_backend.Storage.free_slow s e = .ok f →
      scope_backend.Storage.free_slow s' e = .ok f := by
    intro e f he hf
    rw [free_slow_eq] at hf ⊢
    rw [htb e.val he]
    cases htb' : tailBound s e.val with
    | some b => rw [htb'] at hf; exact hf
    | none =>
      rw [htb'] at hf
      obtain ⟨o, ho, hf⟩ := bind_eq_ok hf
      obtain ⟨k, a, hka, hida⟩ : ∃ k a, arenaCell s.free_bounds k = some a ∧ boundId a = e.val := by
        cases o with
        | none => simp [core.option.Option.expect] at hf
        | some f' => exact lookup_base_found ho
      rw [lookup_base_complete hw.free_bounds hfb.sorted hka hida] at ho
      cases Result.ok_injective ho
      have hkk : k < keep.val := by
        by_contra hge
        have := hk2 k a (by omega) hka
        omega
      rw [lookup_base_complete hwF hsorted' ((hfcell k a).mpr ⟨hkk, hka⟩) hida, bind_ok]
      exact hf
  have hfb' : FreeBoundsOK s' := by
    refine ⟨hsorted', fun i a ha => ?_, fun hne i a ha => ?_, fun hne => ?_, fun hne e p hp hns hle => ?_,
      ?_, fun hne => ?_⟩
    · obtain ⟨hik, hia⟩ := (hfcell i a).mp ha
      have := hk1 i a hik hia
      rw [hlen]
      omega
    · rcases htail with ⟨hnil, -⟩ | ⟨hlt, hbase', htake⟩
      · exact absurd hnil hne
      · have hne0 : s.free_tail.val ≠ [] := fun h0 => hne (by rw [htake, h0]; simp)
        rw [hbase']
        exact hfb.belowTail hne0 i a ((hfcell i a).mp ha).2
    · rcases htail with ⟨hnil, -⟩ | ⟨hlt, hbase', htake⟩
      · exact absurd hnil hne
      · rw [hbase', htake, List.length_take, hlen]
        omega
    · rcases htail with ⟨hnil, -⟩ | ⟨hlt, hbase', htake⟩
      · exact absurd hnil hne
      · have hne0 : s.free_tail.val ≠ [] := fun h0 => hne (by rw [htake, h0]; simp)
        rw [rP.cell] at hp
        have he : e.val < cp.packed.val := by rw [hcP]; exact ArenaWF.some_lt hw₀.packed hp
        rw [hbase'] at hle
        obtain ⟨b, hb⟩ := hfb.tailSat hne0 e p (hx.packed _ _ hp) hns hle
        exact ⟨b, by rw [htb e.val he]; exact hb⟩
    · rw [hbase, hlen]
      exact hbl
    · rcases htail with ⟨hnil, -⟩ | ⟨hlt, hbase', htake⟩
      · exact absurd hnil hne
      · have hne0 : s.free_tail.val ≠ [] := fun h0 => hne (by rw [htake, h0]; simp)
        rw [hbase, hbase']
        exact hfb.baseBelowTail hne0
  have hterms : TermStoreOK L' s' := by
    obtain ⟨hlw₀, -, hdec₀, hcells₀, hlin₀, -, -⟩ := hok₀.terms
    refine ⟨hL.wf hlw₀, ⟨rP.wf hw₀.packed, rE.wf hw₀.extra, rLA.wf hw₀.level_args, rW.wf hw₀.wide_masks,
      rN.wf hw₀.nats, rS.wf hw₀.strs, hwF, by rw [rP.len]; exact hw₀.packedBound,
      by rw [rE.len, rP.len]; exact hw₀.extraLe, by rw [rN.len, rP.len]; exact hw₀.natsLe,
      by rw [rS.len, rP.len]; exact hw₀.strsLe, by rw [rLA.len]; exact hw₀.levelArgsBound,
      by rw [rW.len]; exact hw₀.wideMasksBound⟩, fun e he => ?_, fun e p raw hc hraw => ?_,
      fun e n hn => ?_, fun hne => ?_, hfb'⟩
    · rw [hcell]
      exact hdec₀ e (hlen ▸ he)
    · rw [rP.cell] at hc
      rw [hcell] at hraw
      have hm₀ := hcells₀ e p raw hc hraw
      refine ⟨hm₀.freeInline, fun hs => ?_, hm₀.short, fun hmx => ?_,
        fun hmx => (hm₀.mask hmx).mono (fun i x hx' => by rw [rW.cell]; exact hx'),
        fun hp => by rw [hL.cell]; exact hm₀.poly hp, hm₀.unaryB, hm₀.constEmpty⟩
      · have hm := hok.terms.cells e p raw (hx.packed _ _ hc) (hraw.mono hx.cells)
        obtain ⟨f, hf, hf2, hf3⟩ := hm.freeSat hs
        exact ⟨f, hslow e f (by rw [hcP]; exact ArenaWF.some_lt hw₀.packed hc) hf, hf2, hf3⟩
      · obtain ⟨hz, w, hw1, hw2, hw3⟩ := hm₀.wideBound hmx
        exact ⟨hz, w, by rw [rW.cell]; exact hw1, hw2, hw3⟩
    · rw [hcell] at hn
      rw [hL.len]
      exact hlin₀ e n hn
    · rcases htail with ⟨hnil, -⟩ | ⟨hlt, hbase', htake⟩
      · exact absurd hnil hne
      · rw [hbase', hlen]
        omega
  have hHints' : HintChainsOK s' := by
    have hxt' : TermArenasExtend s' s :=
      ⟨fun i x hx' => hx.packed i x (by rw [rP.cell] at hx'; exact hx'),
       fun i x hx' => hx.extra i x (by rw [rE.cell] at hx'; exact hx'),
       fun i x hx' => hx.level_args i x (by rw [rLA.cell] at hx'; exact hx'),
       fun i x hx' => hx.wide_masks i x (by rw [rW.cell] at hx'; exact hx'),
       fun i x hx' => hx.nats i x (by rw [rN.cell] at hx'; exact hx'),
       fun i x hx' => hx.strs i x (by rw [rS.cell] at hx'; exact hx')⟩
    have hcpLe : cp.packed.val ≤ termLen s := by
      rw [hcP]
      have := hpP.length_le
      rwa [arenaVals_length hw₀.packed, arenaVals_length hw.packed] at this
    exact storage_rewind_hints hok.hints hw hterms.store hxt' (by rw [hlen, ← hcpl]) hcpLe (by omega)
      (fun i hi => by
        obtain ⟨raw, hraw⟩ := hterms.decodes i hi
        cases hraw <;> exact ⟨_, by assumption⟩)
      h
  obtain ⟨out, hout, hlu⟩ := Leap.Refinement.Models.cache_retain_below_order_indep s.free_names cp.packed
  have hfn : s'.free_names = out := Result.ok_injective (hret.symm.trans hout)
  refine ⟨⟨hterms, ⟨fun v idx hh => ?_, fun e v hc => ?_⟩, fun e t d r hh => (release_none hra hh).elim,
      fun e v d r hh => (release_none hrs hh).elim, fun e d r hh => (release_none hrb hh).elim,
      fun x hx' => by simp [hvals] at hx', hHints'⟩, hcell,
    ⟨rP.vals hw₀.packed, rE.vals hw₀.extra, rLA.vals hw₀.level_args, rW.vals hw₀.wide_masks,
      rN.vals hw₀.nats, rS.vals hw₀.strs⟩⟩
  · obtain ⟨k, hk, hl⟩ := hh
    rw [hfn, hlu k] at hl
    cases hsl : s.free_names.data.contents.lookup k with
    | none => simp [hsl] at hl
    | some w =>
      by_cases hwlt : w.val < cp.packed.val
      · simp only [hsl, hwlt, ↓reduceIte, Option.some.injEq] at hl
        subst hl
        have h1 := hok.freeNames.sound v w ⟨k, hk, hsl⟩
        rw [hcell, ← hagree w.val (by omega)]
        exact h1
      · simp [hsl, hwlt] at hl
  · rw [hcell] at hc
    have hlt : e.val < termLen s₀ := termCell_some_lt hw₀.packed hc
    have hs : termCell s e.val = some (.Free v) := by rw [hagree _ hlt]; exact hc
    obtain ⟨k, hk, hl⟩ := hok.freeNames.complete e v hs
    refine ⟨k, hk, ?_⟩
    rw [hfn, hlu k, hl]
    simp [show e.val < cp.packed.val by omega]

/-- Rewinding terms that extend a checkpointed store to that checkpoint gives a well-formed store with
the checkpointed store's cells and level values. -/
theorem terms_rewind_store_frame {t₀ t t' : term.Terms} {cp : term.TermsCheckpoint}
    (ht₀ : TermsPhysOK t₀) (ht : TermsPhysOK t) (hpre : TermsPrefix t₀ t)
    (hbl : t.scope.base_len.val ≤ termLen t₀.scope)
    (hcp : term.Terms.checkpoint t₀ = .ok cp)
    (hcall : term.Terms.rewind t cp = .ok t') :
    TermsPhysOK t' ∧ TermArenasEq t'.scope t₀.scope ∧
    arenaVals t'.u.levels = arenaVals t₀.u.levels := by
  have hw₀ := ht₀.store.terms.store
  unfold term.Terms.checkpoint at hcp
  obtain ⟨sc, hsc, hcp⟩ := bind_eq_ok hcp
  obtain ⟨il, hil, hcp⟩ := bind_eq_ok hcp
  cases Result.ok_injective hcp
  unfold scope_backend.Storage.checkpoint at hsc
  obtain ⟨i0, hi0, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i1, hi1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i2, hi2, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i3, hi3, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i4, hi4, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i5, hi5, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  unfold term.Terms.rewind at hcall
  obtain ⟨t1, ht1, hc1⟩ := bind_eq_ok hcall
  obtain ⟨u', hu', hc2⟩ := bind_eq_ok hc1
  cases Result.ok_injective hc2
  unfold term.Terms.rewind_nodes at ht1
  obtain ⟨hm, hhm, ht1⟩ := bind_eq_ok ht1
  obtain ⟨vp, -, ht1⟩ := bind_eq_ok ht1
  obtain ⟨vl, hvl, ht1⟩ := bind_eq_ok ht1
  obtain ⟨⟨b, s'⟩, hs', ht2⟩ := bind_eq_ok ht1
  obtain ⟨uMb, hmb, ht3⟩ := bind_eq_ok ht2
  cases uMb
  have hbt : b = true := massert_ok hmb
  subst hbt
  cases Result.ok_injective ht3
  unfold term.Universes.rewind at hu'
  obtain ⟨⟨bl, al, im⟩, hlr, hu1⟩ := bind_eq_ok hu'
  obtain ⟨uMl, hml, hu2⟩ := bind_eq_ok hu1
  cases uMl
  have hblt : bl = true := massert_ok hml
  subst hblt
  cases Result.ok_injective hu2
  unfold verified_level_store.rewind at hlr
  obtain ⟨⟨o, src1⟩, hdr, hlr⟩ := bind_eq_ok hlr
  rcases o with _ | removed
  · cases (Prod.mk.inj (Result.ok_injective hlr)).1
  obtain ⟨_, _, hlr⟩ := bind_eq_ok hlr
  obtain ⟨-, hq⟩ := Prod.mk.inj (Result.ok_injective hlr)
  obtain ⟨hsrc, -⟩ := Prod.mk.inj hq
  subst hsrc
  have hLr : ArenaReads t₀.u.levels src1 :=
    arena_drain_reads ht₀.levels.mem ht.levels.mem hpre.levels (arena_len_of_bounded ht₀.levels.mem.bounded hil) hdr
  obtain ⟨hst', hcell', hEq⟩ := storeOK_rewind ht₀.store ht.store hpre.packed hpre.extra hpre.level_args
    hpre.wide_masks hpre.nats hpre.strs (arena_len_of_bounded hw₀.packed.bounded hi0)
    (arena_len_of_bounded hw₀.extra.bounded hi1) (arena_len_of_bounded hw₀.level_args.bounded hi2)
    (arena_len_of_bounded hw₀.wide_masks.bounded hi3) (arena_len_of_bounded hw₀.nats.bounded hi4)
    (arena_len_of_bounded hw₀.strs.bounded hi5) hbl hLr hs'
  refine ⟨⟨hst', ht₀.levels.of_same hLr, [], ?_, fun e r hlk => ?_⟩, hEq, hLr.vals ht₀.levels.mem⟩
  · rw [← (Result.ok_injective hvl : alloc.vec.Vec.new U32 = vl)]
    exact .nil
  · rw [← (Result.ok_injective hhm)] at hlk
    simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hlk

/-- `Terms.rewind` to checkpoint `cp` of an earlier prefix `t₀` restores `TermsPhysOK`,
`TermNamesIn`, and exact `arenaVals` of `t₀` (preserving `EnvHandlesIn t₀ rows` for any row table
valid at `t₀`, such as after `rollback` or `check_zero_rank`). The shared prefix `base_len` of `t` lies
within `t₀`: an owner keeps it at `0`, and a worker's is fixed at its fork, before `t₀`. Each
`Arena::truncate`/`drain_from` that cuts into a base reaches `Arc::get_mut` through
`arc_exclusive_mut`, discharged by `Layered.Check.arcGetMutLaw`. -/
theorem terms_rewind_phys_frame {t₀ t t' : term.Terms} {cp : term.TermsCheckpoint}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (ht₀ : TermsPhysOK t₀) (hn₀ : TermNamesIn t₀ names)
    (ht : TermsPhysOK t) (hpre : TermsPrefix t₀ t)
    (hbl : t.scope.base_len.val ≤ termLen t₀.scope)
    (hcp : term.Terms.checkpoint t₀ = .ok cp)
    (hcall : term.Terms.rewind t cp = .ok t') :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧
    TermArenasEq t'.scope t₀.scope ∧
    arenaVals t'.u.levels = arenaVals t₀.u.levels := by
  obtain ⟨hp, hEq, hvals⟩ := terms_rewind_store_frame ht₀ ht hpre hbl hcp hcall
  have hcell : termCell t'.scope = termCell t₀.scope := hEq.cells_eq hp.store.terms.store ht₀.store.terms.store
  have hlc : ∀ i, arenaCell t'.u.levels i = arenaCell t₀.u.levels i := fun i => by
    rw [arenaCell_eq_vals hp.store.terms.levelsWF, arenaCell_eq_vals ht₀.store.terms.levelsWF, hvals]
  exact ⟨hp, ⟨fun i u hu => hn₀.levels i u (by rw [← hlc]; exact hu),
    fun i n hc => hn₀.nodes i n (by rw [← hcell]; exact hc)⟩, hEq, hvals⟩

end Frames

end Layered.Stateful

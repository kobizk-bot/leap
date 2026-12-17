import Layered.Check.InputShape
import Layered.Check.NameTables
import Layered.Check.InputBuilders
import Layered.Check.EnvTransaction
import Layered.Check.EnvInsert
import LeapRefinement.EndStatement.Statement
import Layered.Check.Fingerprints

/-!
# The physical core of a live input

`InputCore inp rows k` is what every live input satisfies after every returned call, on either verdict and also on a failed input, with `k` open frames: its declaration rows, its name tables and keys, its well-formed term and level arenas, idle module views and fingerprint caches valid at the input.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-- The length of a map with `U32` keys. -/
noncomputable abbrev mapLen {V : Type} (m : storage.Map U32 V) : Result Usize :=
  storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash m

/-- Two `U32`-keyed storage maps with the same snapshot and flat base report the same length. -/
theorem mapLen_snap {V : Type} {a b : storage.Map U32 V}
    (snapshot : mapSnap a = mapSnap b) (base : a.flat = b.flat) :
    mapLen a = mapLen b := by
  have overlaySame := congrArg Prod.fst snapshot
  have sizes := fmLook_keys_length (congrArg Prod.fst overlaySame)
  have len := congrArg Prod.snd snapshot
  unfold mapLen storage.Map.impl.len
  rw [base]
  cases b.flat <;> simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
  · unfold std.collections.hash.map.HashMap.len
    exact congrArg Result.ok (UScalar.eq_of_val_eq sizes)
  · exact congrArg Result.ok len

/-- A map with no flat table and no local entries. -/
def MapEmpty {K V : Type} (m : storage.Map K V) : Prop :=
  m.flat = none ∧ m.«local».contents.entries = []

theorem MapEmpty.len {V : Type} {m : storage.Map U32 V} (h : MapEmpty m) : mapLen m = Result.ok 0#usize := by
  unfold mapLen storage.Map.impl.len
  simp only [core.option.Option.is_none, h.1, Option.isNone, ↓reduceIte,
    std.collections.hash.map.HashMap.len, h.2]
  rfl

theorem MapEmpty.get {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] {m : storage.Map U32 V} (h : MapEmpty m) (n : U32) :
    lookupU32Key m n = Result.ok none := by
  obtain ⟨hf, he⟩ := h
  unfold lookupU32Key storage.Map.get
  have hb : (core.borrow.Borrow.Blanket U32) = ⟨fun x => (Result.ok x : Result U32)⟩ := rfl
  rw [hb]
  rw [Leap.Refinement.Models.hashMap_get_spec _ _ _ Leap.Refinement.Models.eqSpec_u32 m.local n]
  simp only [KernelModel.FiniteMap.lookup, he, List.find?_nil, Option.map_none, bind_ok]
  simp [hf, core.option.Option.is_none, Option.isNone]

theorem mapEmpty_default {K V : Type} {m : storage.Map K V}
    (h : storage.Map.Insts.CoreDefaultDefault.default K V = Result.ok m) : MapEmpty m ∧ m.undo = none := by
  unfold storage.Map.Insts.CoreDefaultDefault.default at h
  obtain ⟨hm, hhm, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
  obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
  cases Result.ok_injective hhm
  exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- An empty map with `k` open checkpoints, each of which saved the empty state. -/
def MapIdle {V : Type} [Leap.EndStatement.MapRecord (U32 × V)] (m : storage.Map U32 V) (k : Nat) : Prop :=
  mapLen m = Result.ok 0#usize ∧ (∀ n, lookupU32Key m n = Result.ok none) ∧ Journaled m (List.replicate k (mapSnap m))

/-- The module views of an input that never entered a module, with `k` open frames. -/
structure ViewsIdle (inp : parse.Input) (k : Nat) : Prop where
  root : inp.root = false
  current : inp.views.current = none
  localMap : mapLen inp.views.«local» = Result.ok 0#usize ∧ ∀ n, lookupU32Key inp.views.«local» n = Result.ok none
  minted : mapLen inp.views.minted = Result.ok 0#usize ∧ ∀ n, lookupU32Key inp.views.minted n = Result.ok none
  copies : MapIdle inp.views.copies k
  copyOf : MapIdle inp.views.copy_of k
  ownerBase : inp.views.owners.base = none
  ownerEntries : inp.views.owners.local.contents.entries = []
  ownerStoredLen : inp.views.owners.len = 0#usize
  ownerLen : storage.packed.OwnerMap.impl.len inp.views.owners = Result.ok 0#usize
  ownerGet : ∀ n, storage.packed.OwnerMap.lookup_entry inp.views.owners n = Result.ok none
  /-- No partial definition is masked by an axiom. -/
  partialDefs : inp.views.partial_definitions.val = []
  ownerUndo : match inp.views.owners.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)
  /-- The closure table is unpacked, with as many values as its length. -/
  closuresUnpacked : inp.views.closures.flat = none ∧
    inp.views.closures.values.val.length = inp.views.closures.len.val

theorem ViewsIdle.congr {inp inp' : parse.Input} {k : Nat} (h : ViewsIdle inp k) (hv : inp'.views = inp.views)
    (hr : inp'.root = inp.root) : ViewsIdle inp' k := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, closuresUp⟩ := h
  exact ⟨by rw [hr]; exact v1, by rw [hv]; exact v2, by rw [hv]; exact v3, by rw [hv]; exact v4,
    by rw [hv]; exact v5, by rw [hv]; exact v6, by rw [hv]; exact v7, by rw [hv]; exact v8, by rw [hv]; exact v9,
    by rw [hv]; exact v10, by rw [hv]; exact v11, by rw [hv]; exact v12, by rw [hv]; exact v13,
    by rw [hv]; exact closuresUp⟩

/-- The default views have no closure table and no materialized closures. -/
theorem views_default_closures {mv : parse.views.ModuleViews}
    (h : parse.views.ModuleViews.Insts.CoreDefaultDefault.default = Result.ok mv) :
    mv.closures.flat = none ∧ mv.closures.values.val.length = mv.closures.len.val := by
  unfold parse.views.ModuleViews.Insts.CoreDefaultDefault.default at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  iterate 15 obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold storage.Base.Insts.CoreDefaultDefault.default storage.Base.new at hb2
  cases Result.ok_injective hb2
  exact ⟨rfl, rfl⟩

/-- Truncating an unpacked base keeps it unpacked, with as many values as its length. -/
theorem base_truncate_unpacked {T : Type} {b b' : storage.Base T} {n : Usize}
    (h : storage.Base.truncate b n = Result.ok b')
    (hu : b.flat = none) (hlen : b.values.val.length = b.len.val) :
    b'.flat = none ∧ b'.values.val.length = b'.len.val := by
  simp only [storage.Base.truncate, hu, alloc.vec.Vec.truncate, bind_ok, lift,
    core.cmp.impls.OrdUsize.min] at h
  cases Result.ok_injective h
  refine ⟨rfl, ?_⟩
  simp only [alloc.vec.Vec.from_val, List.length_take, hlen]
  split <;> simp_all [UScalar.lt_equiv]
  omega

/-- Every occupied cell of `a` is occupied by the same value in `b`. -/
def CellsKept {α : Type} (a b : Nat → Option α) : Prop := ∀ i x, a i = some x → b i = some x

/-- `b` keeps every cell and every declaration row of `a`. -/
structure InputCellsLe (a b : parse.Input) : Prop where
  nodes : CellsKept (termCell a.t.scope) (termCell b.t.scope)
  levels : CellsKept (arenaCell a.t.u.levels) (arenaCell b.t.u.levels)
  keys : CellsKept (arenaCell a.env.name_keys) (arenaCell b.env.name_keys)
  decls : ∀ n d, lookupDeclInMap a.env.decls n = Result.ok (some d) → ∃ d', lookupDeclInMap b.env.decls n = Result.ok (some d')

theorem InputCellsLe.refl (a : parse.Input) : InputCellsLe a a :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ d h => ⟨d, h⟩⟩

/-- Under idle views a name's declaration identity is `Local 0` at its own row exactly when the row is present. -/
theorem declaration_identity_idle {inp : parse.Input} {k : Nat} (hv : ViewsIdle inp k) (n : U32)
    {d : parse.DeclarationIdentity} :
    parse.views.Input.declaration_identity inp n = Result.ok (some d) ↔
      d = { module := .Local 0#u32, row := n } ∧ ∃ x, lookupDeclInMap inp.env.decls n = Result.ok (some x) := by
  have hdr : storage.packed.OwnerMap.declaration_row inp.views.owners n = Result.ok none := by
    unfold storage.packed.OwnerMap.declaration_row
    rw [hv.ownerGet n, bind_ok]
    rfl
  have how : storage.packed.OwnerMap.owner inp.views.owners n = Result.ok none := by
    unfold storage.packed.OwnerMap.owner
    rw [hv.ownerGet n, bind_ok]
    rfl
  unfold parse.views.Input.declaration_identity
  rw [hdr, bind_ok]
  simp only
  rw [how, bind_ok]
  simp only [bind_ok]
  unfold env.Environment.impl.decls storage.Map.contains_key
  simp only [bind_ok]
  have hget : Kernel.storage.Map.get Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
      Kernel.U32.Insts.Leap_kernelStorageStableHash (Kernel.core.borrow.Borrow.Blanket U32)
      Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
      (alloc.sync.Arc.deref inp.env.decls) n = lookupDeclInMap inp.env.decls n := rfl
  rw [hget]
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
    cases Result.ok_injective hb
    cases o with
    | none => simp [core.option.Option.is_some] at h
    | some x =>
      simp [core.option.Option.is_some] at h
      exact ⟨h.symm, x, ho⟩
  · rintro ⟨rfl, x, hx⟩
    rw [hx]
    simp [bind_ok, core.option.Option.is_some]

/-- A name key read answers the arena's cell. -/
theorem name_key_cell_of {ev : env.Environment} {n : U32} {k : env.NameKey}
    (h : env.Environment.name_key ev n = Result.ok k) : arenaCell ev.name_keys n.val = some k := by
  unfold env.Environment.name_key at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  have hiv : i.val = n.val := by rw [← Result.ok_injective hi, Layered.Terms.cast_usize_val]
  rw [← hiv]
  exact arenaCell_of_index h

/-- A name key at an occupied cell reads back. -/
theorem name_key_of_cell {ev : env.Environment} {n : U32} {k : env.NameKey}
    (h : arenaCell ev.name_keys n.val = some k) : env.Environment.name_key ev n = Result.ok k := by
  unfold env.Environment.name_key
  simp only [lift, bind_ok]
  have h' : arenaCell ev.name_keys (UScalar.cast .Usize n).val = some k := by
    rw [Layered.Terms.cast_usize_val]; exact h
  exact Layered.Terms.arena_index_of_cell h'

/-- Cell extension between two inputs with idle views carries the fingerprint lookups. -/
theorem fingerprintsAgree_of_cells {a b : parse.Input} {ka kb : Nat} (hcl : InputCellsLe a b)
    (hva : ViewsIdle a ka) (hvb : ViewsIdle b kb) : FingerprintsAgree a b := by
  refine ⟨fun e nd h => hcl.nodes e.val nd h, fun l u hi => ?_, fun n k hk => ?_, fun n d hd => ?_⟩
  · exact Layered.Terms.arena_index_of_cell (hcl.levels _ _ (arenaCell_of_index hi))
  · exact name_key_of_cell (hcl.keys _ _ (name_key_cell_of hk))
  · obtain ⟨rfl, x, hx⟩ := (declaration_identity_idle hva n).mp hd
    obtain ⟨x', hx'⟩ := hcl.decls n x hx
    exact (declaration_identity_idle hvb n).mpr ⟨rfl, x', hx'⟩

/-- The nine exact flat parts of a term store: every term, metadata, level and level-map arena keeps its backing
(`base.flat`) across a terms rewrite. -/
def TermsFlatBasesKept (a b : term.Terms) : Prop :=
  b.scope.packed.base.flat = a.scope.packed.base.flat ∧
  b.scope.extra.base.flat = a.scope.extra.base.flat ∧
  b.scope.level_args.base.flat = a.scope.level_args.base.flat ∧
  b.scope.wide_masks.base.flat = a.scope.wide_masks.base.flat ∧
  b.scope.nats.base.flat = a.scope.nats.base.flat ∧
  b.scope.strs.base.flat = a.scope.strs.base.flat ∧
  b.scope.free_bounds.base.flat = a.scope.free_bounds.base.flat ∧
  b.u.levels.base.flat = a.u.levels.base.flat ∧
  b.u.map.base.flat = a.u.map.base.flat

theorem TermsFlatBasesKept.refl (a : term.Terms) : TermsFlatBasesKept a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TermsFlatBasesKept.trans {a b c : term.Terms}
    (h1 : TermsFlatBasesKept a b) (h2 : TermsFlatBasesKept b c) : TermsFlatBasesKept a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩

structure InputCore (inp : parse.Input) (rows : U32 → Option env.Decl) (k : Nat) : Prop where
  rows : EnvRows inp.env rows
  partialShape : PartialShape inp.env
  keys : NameKeysOK inp.env
  compactNone : inp.env.compact_name_intern = none
  store : StoreOK inp.t.u.levels inp.t.scope
  levels : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  unpacked : InputUnpacked inp
  views : ViewsIdle inp k
  fingerprints : FingerprintsValidFor inp inp.fingerprints

/-- The fingerprint caches of the core stay valid at an input with idle views that keeps every cell and row and the same caches. -/
theorem InputCore.fingerprintsTo {a b : parse.Input} {rows : U32 → Option env.Decl} {k k' : Nat}
    (hc : InputCore a rows k) (hcl : InputCellsLe a b) (hfp : b.fingerprints = a.fingerprints)
    (hvb : ViewsIdle b k') : FingerprintsValidFor b b.fingerprints := by
  rw [hfp]
  exact hc.fingerprints.mono (fingerprintsAgree_of_cells hcl hc.views hvb)

/-- A call that leaves the environment, terms, views, root flag and fingerprint caches alone keeps the core. -/
theorem InputCore.congr {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    (h : InputCore inp rows k) (he : inp'.env = inp.env) (ht : inp'.t = inp.t) (hv : inp'.views = inp.views)
    (hr : inp'.root = inp.root) (hf : inp'.fingerprints = inp.fingerprints) : InputCore inp' rows k := by
  have hc : InputCellsLe inp inp' :=
    ⟨fun _ _ h => by rw [ht]; exact h, fun _ _ h => by rw [ht]; exact h, fun _ _ h => by rw [he]; exact h,
      fun _ d h => ⟨d, by rw [he]; exact h⟩⟩
  have hvi := h.views.congr hv hr
  have hfp := h.fingerprintsTo hc hf hvi
  have hu : InputUnpacked inp' := by
    have h7 := h.unpacked
    unfold InputUnpacked at h7 ⊢
    rw [he, ht]
    exact h7
  obtain ⟨h1, h2, h3, h3c, h4, h5, h6, -, -, -⟩ := h
  exact ⟨by rw [he]; exact h1, by rw [he]; exact h2, by rw [he]; exact h3, by rw [he]; exact h3c,
    by rw [ht]; exact h4, by rw [ht]; exact h5, by rw [ht]; exact h6, hu, hvi, hfp⟩

end Layered.Session

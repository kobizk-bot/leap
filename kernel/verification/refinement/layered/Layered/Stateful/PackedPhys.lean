import Layered.Stateful.Phys
import Layered.Session.Transactions
import Layered.Check.WriterDecodes
import Layered.Stateful.Rep
import LeapRefinement.Host.Accessors

/-!
# The storage reads of the checked inductive block

`RepStoreCore` collects the physical facts the block check reads that hold in both storage representations:
the unpacked bases of a session input (`RepPhys`) and the flat and packed bases of a module input (`RepPacked`,
`L/Stateful/Module.lean`). A flat map's entries are backed where the map is flat.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Check Layered.Sim Layered.Session Leap.Host.Accessors

namespace Layered.Stateful

/-- The physical facts the checked block reads, in either storage representation. -/
structure RepStoreCore (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  unleased : Unleased s
  compactNone : s.env.compact_name_intern = none
  depsTail : MemoTailClear s.dependencies
  hintBasesUnpacked :
    (alloc.sync.Arc.deref s.t.scope.hints.heads.base).flat = none ∧
    (alloc.sync.Arc.deref s.t.scope.hints.previous.base).flat = none
  declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameIntern : ∀ fm, s.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  levelMap : ∀ fm, s.t.u.map.base.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- A session input's unpacked storage gives the common core: every map is unpacked. -/
theorem RepPhysFailed.storeCore {s : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) : RepStoreCore s rows := by
  obtain ⟨_, _, _, _, _, _, _, _, levelMapFlat, _, _, nameMapFlat, internFlat, declsFlat⟩ := h.unpacked
  exact
    { envRows := h.envRows, keys := h.keys, terms := h.terms, termNames := h.termNames,
      envNames := h.envNames, envHandles := h.envHandles, quotValid := h.quotValid,
      unleased := h.unleased, compactNone := h.compactNone, depsTail := h.depsTail,
      hintBasesUnpacked := h.hintBasesUnpacked,
      declMap := fun fm flat => by
        change s.env.decls.flat = some fm at flat
        rw [declsFlat] at flat; cases flat
      nameMap := fun fm flat => by
        change s.env.name_map.flat = some fm at flat
        rw [nameMapFlat] at flat; cases flat
      nameIntern := fun fm flat => by rw [internFlat] at flat; cases flat
      levelMap := fun fm flat => by rw [levelMapFlat] at flat; cases flat }

/-- The reads of the common core in either lease mode, `RepStoreCore` without `unleased`. -/
structure RepStoreReads (s : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s.env rows
  keys : NameKeysOK s.env
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  envNames : EnvNamesIn rows (arenaLen s.env.names)
  envHandles : EnvHandlesIn s.t rows
  quotValid : QuotKindValid rows
  compactNone : s.env.compact_name_intern = none
  depsTail : MemoTailClear s.dependencies
  hintBasesUnpacked :
    (alloc.sync.Arc.deref s.t.scope.hints.heads.base).flat = none ∧
    (alloc.sync.Arc.deref s.t.scope.hints.previous.base).flat = none
  declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameIntern : ∀ fm, s.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  levelMap : ∀ fm, s.t.u.map.base.flat = some fm →
    FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries

/-- The reads of the common core. -/
theorem RepStoreCore.reads {s : parse.Input} {rows : U32 → Option env.Decl} (h : RepStoreCore s rows) :
    RepStoreReads s rows :=
  { envRows := h.envRows, keys := h.keys, terms := h.terms, termNames := h.termNames, envNames := h.envNames,
    envHandles := h.envHandles, quotValid := h.quotValid, compactNone := h.compactNone, depsTail := h.depsTail,
    hintBasesUnpacked := h.hintBasesUnpacked, declMap := h.declMap, nameMap := h.nameMap,
    nameIntern := h.nameIntern, levelMap := h.levelMap }

/-- The reads and `Unleased` give the common core. -/
theorem RepStoreCore.of_reads {s : parse.Input} {rows : U32 → Option env.Decl} (h : RepStoreReads s rows)
    (unleased : Unleased s) : RepStoreCore s rows :=
  { envRows := h.envRows, keys := h.keys, terms := h.terms, termNames := h.termNames, envNames := h.envNames,
    envHandles := h.envHandles, quotValid := h.quotValid, unleased := unleased, compactNone := h.compactNone,
    depsTail := h.depsTail, hintBasesUnpacked := h.hintBasesUnpacked, declMap := h.declMap, nameMap := h.nameMap,
    nameIntern := h.nameIntern, levelMap := h.levelMap }

/-- Packed `TermHints` well-formedness (`hint_index.rs`): when `packed = some hi`, its node and
name bounds fit inside `sc` and `names`, and its backing image has all 20 format-v10 sections. -/
def HintIndexOK (h : scope_backend.TermHints) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ hi, h.packed = some hi →
    hi.nodes.val ≤ termLen sc ∧
    hi.names.val ≤ arenaLen names ∧
    hi.image.sections.val.length = 20

/-- UTF-8 validity of every string literal cell, as in `PackedTermsPhysOK.strsUtf8`. -/
def StrsUtf8 (t : term.Terms) : Prop :=
  ∀ (i : Nat) (str : alloc.sync.Arc String), arenaCell t.scope.strs i = some str →
    ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
      alloc.string.String.from_utf8 v = .ok (.Ok str)

/-- UTF-8 validity of every display cell, as in `PackedNameKeysOK.displayUtf8`. -/
def DisplaysUtf8 (ev : env.Environment) : Prop :=
  ∀ (i : Nat) (nm : alloc.sync.Arc Str), arenaCell ev.names i = some nm → (strToUTF8? nm).isSome

/-- What the block keeps of packed storage from the entry `s` to `s'`, on both exits. The flat
bases and maps are unchanged, the term store keeps its representation, and the packed-only facts of `RepPacked` carry
over, so the module caller rebuilds `RepPacked` and `RepMarksM` without a second walk over the run. -/
structure BlockPackedFrame (s s' : parse.Input) : Prop where
  terms : TermsBackingKept s.t s'.t
  termBases : s'.t.scope.packed.base.flat = s.t.scope.packed.base.flat ∧
    s'.t.scope.extra.base.flat = s.t.scope.extra.base.flat ∧
    s'.t.scope.level_args.base.flat = s.t.scope.level_args.base.flat ∧
    s'.t.scope.wide_masks.base.flat = s.t.scope.wide_masks.base.flat ∧
    s'.t.scope.nats.base.flat = s.t.scope.nats.base.flat ∧
    s'.t.scope.strs.base.flat = s.t.scope.strs.base.flat ∧
    s'.t.scope.free_bounds.base.flat = s.t.scope.free_bounds.base.flat ∧
    s'.t.u.levels.base.flat = s.t.u.levels.base.flat ∧
    s'.t.u.map.base.flat = s.t.u.map.base.flat
  envBases : s'.env.names.base.flat = s.env.names.base.flat ∧
    s'.env.name_keys.base.flat = s.env.name_keys.base.flat ∧
    s'.env.name_map.flat = s.env.name_map.flat ∧
    s'.env.name_intern.flat = s.env.name_intern.flat ∧
    s'.env.decls.flat = s.env.decls.flat
  strsUtf8 : StrsUtf8 s.t → StrsUtf8 s'.t
  displayUtf8 : DisplaysUtf8 s.env → DisplaysUtf8 s'.env
  hintIndex : HintIndexOK s.t.scope.hints s.t.scope s.env.names →
    HintIndexOK s'.t.scope.hints s'.t.scope s'.env.names
  hintChains : Layered.Check.HintChainsOK s.t.scope → Layered.Check.HintChainsOK s'.t.scope
  extending : ∀ img, Layered.Check.ExtendingBaseOK s img → Layered.Check.ExtendingBaseOK s' img

/-- An input keeps its own packed storage. -/
theorem BlockPackedFrame.refl (s : parse.Input) : BlockPackedFrame s s := by
  refine ⟨?_, ?_, ?_, id, id, id, id, fun _ => id⟩
  · simp [TermsBackingKept]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The packed-storage frames of consecutive steps compose. -/
theorem BlockPackedFrame.trans {s₁ s₂ s₃ : parse.Input} (h₁ : BlockPackedFrame s₁ s₂)
    (h₂ : BlockPackedFrame s₂ s₃) : BlockPackedFrame s₁ s₃ := by
  have k₁ := h₁.terms
  have k₂ := h₂.terms
  simp only [TermsBackingKept] at k₁ k₂
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    a23⟩ := k₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22,
    b23⟩ := k₂
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := h₁.termBases
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := h₂.termBases
  obtain ⟨e1, e2, e3, e4, e5⟩ := h₁.envBases
  obtain ⟨f1, f2, f3, f4, f5⟩ := h₂.envBases
  refine ⟨?_, ⟨q1.trans p1, q2.trans p2, q3.trans p3, q4.trans p4, q5.trans p5, q6.trans p6, q7.trans p7,
    q8.trans p8, q9.trans p9⟩, ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5⟩,
    h₂.strsUtf8 ∘ h₁.strsUtf8, h₂.displayUtf8 ∘ h₁.displayUtf8, h₂.hintIndex ∘ h₁.hintIndex,
    h₂.hintChains ∘ h₁.hintChains, fun img => h₂.extending img ∘ h₁.extending img⟩
  simp only [TermsBackingKept]
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8,
    b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15,
    b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22,
    b23 ∘ a23⟩

/-- Unpacked storage is kept by the packed-storage frame, so a session input's failed physical
facts follow from the common core at the output. -/
theorem RepPhysFailed.of_core_frame {s s' : parse.Input} {rows rows' : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) (core : RepStoreCore s' rows') (frame : BlockPackedFrame s s') :
    RepPhysFailed s' rows' := by
  have kept := frame.terms
  simp only [TermsBackingKept] at kept
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, packedEq, baseEq, -⟩ := kept
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := h.unpacked
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := frame.termBases
  obtain ⟨e1, e2, e3, e4, e5⟩ := frame.envBases
  exact
    { envRows := core.envRows, keys := core.keys, terms := core.terms, termNames := core.termNames,
      envNames := core.envNames, envHandles := core.envHandles, quotValid := core.quotValid,
      unpacked := ⟨p1.trans u1, p2.trans u2, p3.trans u3, p4.trans u4, p5.trans u5, p6.trans u6, p7.trans u7,
        p8.trans u8, p9.trans u9, e1.trans u10, e2.trans u11, e3.trans u12, e4.trans u13, e5.trans u14⟩
      freshBase := ⟨packedEq.trans h.freshBase.1, baseEq.trans h.freshBase.2⟩
      compactNone := core.compactNone, unleased := core.unleased, depsTail := core.depsTail,
      hintBasesUnpacked := core.hintBasesUnpacked }

/-- The reads the block makes of the views. The S0 literal check and the S7 dependency walks read the
closure table when a view is current. -/
structure BlockViewReads (s : parse.Input) : Prop where
  closures : ∀ current, s.views.current = some current →
    FlatBaseOK GetKind.VecU64.kind.record s.views.closures

/-- The reads of the marks that the block makes. -/
structure BlockMarksReads (s : parse.Input) (g : RepGhost) : Prop where
  holders : s.env.decls_ledger.holders.val = []
  savedUndo : s.env.saved_decls_undo = 0#usize
  journaled : EnvJournaled s.env (g.marks.reverse.map (·.e0))
  readers : IndexIdle s.names ([0#u32]) g.marks.length ∧
    IndexIdle s.levels ([0#u32]) g.marks.length ∧
    IndexIdle s.exprs ([]) g.marks.length
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  depUndo : ∀ m ∈ g.marks, DepUndoAt s m
  outermost : g.marks = [] → s.dependency_undo.val = []

/-- The input fields the block does not write. -/
def BlockFrame (s s' : parse.Input) : Prop :=
  s'.views = s.views ∧ s'.root = s.root ∧ s'.root_view = s.root_view ∧ s'.transaction = s.transaction ∧
    s'.fingerprints = s.fingerprints

/-- The mark constants kept from the entry `s` to `s'`. -/
def BlockMarksKept (s s' : parse.Input) : Prop :=
  s'.base_verdicts = s.base_verdicts ∧ s'.threads = s.threads

end Layered.Stateful

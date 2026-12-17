module

public import Model.Module.Section
public import Model.Inductive.Exports

/-!
# Module-layer transition system (`KM.Step`) and invariant (`KM.Inv`) (milestone 6a §2.3)

Helper predicates (`freshNative`, `NoUnowned`, `ImportsInstalled`, `ValidMask`, `maskOf`,
`ImportsEntered`, `AllChecked`, `SectionsMatch`, `IsCopyOf`, `MarksPaired`, `ArtifactsClosed`,
`ViewOK`, `FixedNamesUnrelocated`, `QuotUnique`), module calls and outcomes (`MCall`, `MOutcome`),
the transition relation `KM.Step`, snapshot/freeze state constructors (`FrozenK`,
`KM.loadBootstrap`, `KM.thaw`), the invariant `KM.Inv`, and preservation theorems
(`KM.inv_init`, `KM.inv_step`, `KM.inv_loadBootstrap`, `KM.inv_thaw`, `KM.sound_of_inv`).
-/

@[expose] public section

namespace Model

/-! ### Helper predicates for `KM.Step` and `KM.Inv` (§2.3) -/

/-- `n` is a kernel-minted copy of `base` (`views.rs:744-747`). -/
def IsCopyOf (base n : Name) : Prop :=
  ∃ k : Nat, n = .num (.str base "_leap_copy") k

/-- Native module identity `(i, s)` is non-empty and fresh in `k` (`views.rs:533-540`). -/
def freshNative (i : ModIdx) (s : String) (k : KM) : Prop :=
  s ≠ "" ∧
  (∀ p ∈ k.natives, p.1 ≠ i ∧ p.2 ≠ s) ∧
  (∀ a ∈ k.artifacts, a.1 ≠ i ∧ a.2.2.name ≠ s) ∧
  (∀ v, k.view = some v → v.module ≠ i)

/-- Every entry installed in `k` is owned by some module (`artifact/mod.rs:210`). -/
def NoUnowned (k : KM) : Prop :=
  ∀ e ∈ k.entries, e.owner.isSome

/-- Every entry installed in `k` has been checked (`snapshot.rs`, `snapshot/thaw.rs`). -/
def AllChecked (k : KM) : Prop :=
  ∀ e ∈ k.entries, e.checked = true

/-- All direct imports of `M` are installed in `k` with matching hash and toolchain, and `M`
itself is registered under `M.name` and not yet installed (`artifact/mod.rs:40-42, 178-188, 207`). -/
def ImportsInstalled (k : KM) (M : ModuleArg) : Prop :=
  k.nativeNameOf M.index = some M.name ∧
  k.artifactOf M.index = none ∧
  ∀ p ∈ M.imports,
    ∃ art, k.artifactOf p.1 = some art ∧ art.hash = p.2 ∧ art.toolchain = M.toolchain

/-- Root view entry precondition (`views.rs:627-638, 181-198`): `i` is not a registered native
module and not already installed, `s` is non-empty and fresh among installed artifact names, and
every direct import in `imports` is installed. -/
def ImportsEntered (k : KM) (i : ModIdx) (s : String) (imports : List ModIdx) : Prop :=
  k.nativeNameOf i = none ∧
  k.artifactOf i = none ∧
  (∀ a ∈ k.artifacts, a.2.2.name ≠ s) ∧
  ∀ imp ∈ imports, (k.artifactOf imp).isSome

/-- Partial-axiom mask precondition (`views.rs:222-257, 649`): every `(modIdx, actualName)` names
an installed partial (non-unsafe) row owned by a module in `allowedMods`, and non-empty masks
require all earlier entries to be checked. -/
def ValidMask (k : KM) (allowedMods : List ModIdx) (axioms : List (ModIdx × Name)) : Prop :=
  (axioms ≠ [] → AllChecked k) ∧
  ∀ p ∈ axioms,
    p.1 ∈ allowedMods ∧
    k.ownerOf p.2 = some p.1 ∧
    ∃ r, findRow k.toK.entries p.2 = some r ∧ r.partialFlag = true ∧ r.unsafeFlag = false

/-- Build the `MaskedDef` list for `axioms` from `k`'s installed rows (`views.rs:253`). -/
def maskOf (k : KM) (axioms : List (ModIdx × Name)) : List MaskedDef :=
  axioms.filterMap fun (_, n) =>
    (findRow k.toK.entries n).map fun r => ⟨n, r⟩

/-- `secs` matches `k.artifacts` one-to-one with matching hashes and toolchain `tc`
(`snapshot.rs:103-112`, `artifact/io/bootstrap.rs`). -/
def SectionsMatch (k : KM) (secs : List (ModIdx × Digest)) (tc : Digest) : Prop :=
  (secs.map Prod.fst).Nodup ∧
  (∀ p ∈ secs, ∃ art, k.artifactOf p.1 = some art ∧ art.hash = p.2 ∧ art.toolchain = tc) ∧
  (∀ a ∈ k.artifacts, (a.1, a.2.2.hash) ∈ secs)

/-- Declaration-level dependency, visibility, and module checks for `declareNow` /
`declareDeferred` (`parse.rs:1578-1622`, `views.rs:799-809, 953-961`, §2.3). -/
def DeclareViewOK (k : KM) (d : Decl) (sp : List Name) (rs : List Row) : Prop :=
  (k.isRoot = true → k.view.isSome) ∧
  (∀ n ∈ sp, n ∈ fixedNames ∧ n ∈ spelledNames ∧
    n ∈ (allRows k.toK.entries).map (·.name) ∧ Visible k n) ∧
  (∀ n ∈ d.mentions ++ rs.flatMap Row.refs,
    (n ∈ (allRows k.toK.entries).map (·.name) ∧ Visible k n) ∨ n ∈ rs.map (·.name)) ∧
  (∀ r ∈ rs, ∀ qk fam eqName,
    r.kind = .quotient qk fam eqName → qk ≠ .type →
    k.ownerOf fam = k.view.map (·.module)) ∧
  ((∃ r ∈ rs, r.safe = true ∧ RowHasNatTree r) →
    ∀ nm ∈ natLitNames, nm ∈ (logical k.toK.entries).map (·.name) ∧ Visible k nm) ∧
  ((∃ r ∈ rs, r.safe = true ∧ RowHasStrTree r) →
    ∀ nm ∈ strLitNames, nm ∈ (logical k.toK.entries).map (·.name) ∧ Visible k nm)

/-! ### Module calls, outcomes, and `KM.Step` -/

/-- Calls on a single `KM` state (lifted 1a calls plus module/root/artifact/snapshot calls). -/
inductive MCall where
  | session (c : Call)
  | nameNative (i : ModIdx) (s : String)
  | beginModule (M : ModuleArg)
  | commitModule (M : ModuleArg) (prov : Provenance)
  | importModule (M : ModuleArg) (bytes : List UInt8) (hash : Digest)
  | rollbackModule
  | enterRootView (i : ModIdx) (s : String) (imports : List ModIdx) (axioms : List (ModIdx × Name))
  | writeBootstrap (path : String) (secs : List (ModIdx × Digest)) (tc : Digest)
  deriving DecidableEq

/-- Outcomes of `KM.Step`. -/
inductive MOutcome where
  | ok
  | err
  | answer (a : QueryAnswer)
  | section (bytes : List UInt8) (hash : Digest)
  | bytes (imgBytes : List UInt8)
  deriving DecidableEq

/-- `KM.Step blake3 k c o k'`: transition relation of the module-layer model (§2.3),
parameterized by `blake3 : List UInt8 → Digest`. -/
inductive KM.Step (blake3 : List UInt8 → Digest) : KM → MCall → MOutcome → KM → Prop where
  | other {k o} :
      KM.Step blake3 k (.session .other) o k
  | declareIdentical {k d} :
      k.failed = false → Identical k.effectiveEntries d →
      KM.Step blake3 k (.session (.declare d)) .ok k
  | declareNow {k d sp rs} :
      k.failed = false → Immediate d →
      RowsOf k.toK.entries d rs → Checks sp k.toK.entries d rs →
      (∀ np types, d = .inductive np types →
        (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        RefsInCone sp k.toK.entries d rs) →
      DeclareViewOK k d sp rs →
      KM.Step blake3 k (.session (.declare d)) .ok
        { k with entries := k.entries ++ [⟨⟨d, rs, true, sp⟩, k.view.map (·.module), false⟩] }
  | declareDeferred {k d sp rs} :
      k.failed = false → ¬ Immediate d →
      RowsOf k.toK.entries d rs →
      DeclareViewOK k d sp rs →
      KM.Step blake3 k (.session (.declare d)) .ok
        { k with entries := k.entries ++ [⟨⟨d, rs, false, sp⟩, k.view.map (·.module), false⟩] }
  | declareRefused {k d} :
      KM.Step blake3 k (.session (.declare d)) .err { k with failed := true }
  | flush {k} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.session .flush) .ok k.flushed
  | flushRefused {k} :
      KM.Step blake3 k (.session .flush) .err { k with failed := true }
  | query {k q a} :
      k.failed = false → k.toK.FlushOK → Answers k.flushed.toK.entries q a →
      KM.Step blake3 k (.session (.query q)) (.answer a) k.flushed
  | checkpoint {k} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.session .checkpoint) .ok
        { k.flushed with marks := ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ :: k.marks }
  | commit {k m ms} :
      k.failed = false → k.toK.FlushOK →
      k.marks = m :: ms → m.kind = .session → (m.view = none → k.view = none) →
      KM.Step blake3 k (.session .commit) .ok { k.flushed with marks := ms }
  | rollback {k m ms} :
      k.marks = m :: ms → m.kind = .session →
      KM.Step blake3 k (.session .rollback) .ok
        { k with
          entries := k.entries.take m.len
          marks := ms
          artifacts := k.artifactsAt m.artLen
          view := m.view
          masked := m.masked
          failed := false }
  | sessionRefusedBefore {k c} :
      ((∃ d, c = .declare d) ∨ (∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit ∨ c = .rollback) →
      KM.Step blake3 k (.session c) .err k
  | sessionRefusedInFlush {k c} :
      ((∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit) →
      KM.Step blake3 k (.session c) .err { k with failed := true }
  | sessionRefusedAfter {k c} :
      ((∃ q, c = .query q) ∨ c = .checkpoint) → k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.session c) .err k.flushed
  | nameNative {k i s} :
      k.failed = false → k.marks = [] → freshNative i s k →
      KM.Step blake3 k (.nameNative i s) .ok { k with natives := (i, s) :: k.natives }
  | nameNativeRefused {k i s} :
      KM.Step blake3 k (.nameNative i s) .err k
  | beginModule {k M} :
      k.failed = false → k.isRoot = false → k.view = none →
      NoUnowned k → ImportsInstalled k M →
      ValidMask k.flushed (closureOf' k (M.imports.map Prod.fst)) M.partialAxioms →
      k.toK.FlushOK →
      KM.Step blake3 k (.beginModule M) .ok
        { k.flushed with
          marks := ⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩ ::
                   ⟨k.entries.length, k.artifacts.length, .modOuter, k.view, k.masked⟩ :: k.marks
          view := some ⟨M.index, closureOf k M, false⟩
          masked := maskOf k.flushed M.partialAxioms }
  | beginModuleRefusedBefore {k M} :
      KM.Step blake3 k (.beginModule M) .err k
  | beginModuleRefusedInFlush {k M} :
      KM.Step blake3 k (.beginModule M) .err { k with failed := true }
  | beginModuleRefusedAfter {k M} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.beginModule M) .err k.flushed
  | commitModule {k M prov v mIn mOut ms σ bytes h} :
      k.failed = false → k.view = some v → v.module = M.index →
      (∀ o, o ∈ v.closure ↔ o ∈ closureOf k M) →
      k.toK.FlushOK →
      k.marks = mIn :: mOut :: ms → mIn.kind = .modInner → mOut.kind = .modOuter →
      (∀ e ∈ k.entries, e.owner = some M.index →
        ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) →
      SectionOf k.flushed M σ → Encodes σ bytes → blake3 bytes = h →
      KM.Step blake3 k (.commitModule M prov) (.section bytes h)
        { k.flushed with
          marks := ms
          view := mOut.view
          masked := mOut.masked
          artifacts := (M.index, k.entries.length,
            ⟨M.name, h, M.toolchain, prov, M.imports.map Prod.fst,
              rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts }
  | commitModuleRefused {k M prov mIn mOut ms} :
      k.marks = mIn :: mOut :: ms → mIn.kind = .modInner → mOut.kind = .modOuter →
      KM.Step blake3 k (.commitModule M prov) .err
        { k with
          entries := k.entries.take mOut.len
          marks := ms
          artifacts := k.artifactsAt mOut.artLen
          failed := false
          view := mOut.view
          masked := mOut.masked }
  | commitModuleUnowned {k M prov} :
      KM.Step blake3 k (.commitModule M prov) .err k
  | importModule {k M bytes h σ ν new} :
      k.failed = false → k.view = none → NoUnowned k → k.toK.FlushOK →
      blake3 bytes = h → Encodes σ bytes → RefsInstalled k.flushed M σ →
      Realized k.flushed M σ ν new →
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name) →
      (∀ i (hi : i < new.length),
        let e := new[i]'hi
        let pre := (k.flushed.entries ++ new.take i).map (·.toEntry)
        let kExt := { k.flushed with entries := k.flushed.entries ++ new }
        RowsOf pre e.decl e.rows ∧
        Checks e.spelled pre e.decl e.rows ∧
        (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
          n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∧
        (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
          (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∨ n ∈ e.rows.map (·.name)) ∧
        (∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
          ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
            ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) ∧
        (∀ np types, e.decl = .inductive np types →
          (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
          RefsInCone e.spelled pre e.decl e.rows) ∧
        ((∃ r ∈ e.rows, r.safe = true ∧ RowHasNatTree r) →
          ∀ nm ∈ natLitNames, nm ∈ (logical pre).map (·.name) ∧ VisibleInClosure kExt M nm) ∧
        ((∃ r ∈ e.rows, r.safe = true ∧ RowHasStrTree r) →
          ∀ nm ∈ strLitNames, nm ∈ (logical pre).map (·.name) ∧ VisibleInClosure kExt M nm)) →
      KM.Step blake3 k (.importModule M bytes h) .ok
        { k.flushed with
          entries := k.flushed.entries ++ new
          artifacts := (M.index, k.flushed.entries.length + new.length,
            ⟨M.name, h, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) ::
            k.artifacts }
  | importModuleRefusedBefore {k M bytes h} :
      KM.Step blake3 k (.importModule M bytes h) .err k
  | importModuleRefusedInFlush {k M bytes h} :
      KM.Step blake3 k (.importModule M bytes h) .err { k with failed := true }
  | importModuleRefusedAfter {k M bytes h} :
      k.failed = false → k.toK.FlushOK →
      KM.Step blake3 k (.importModule M bytes h) .err k.flushed
  | rollbackModule {k mIn mOut ms} :
      k.marks = mIn :: mOut :: ms → mIn.kind = .modInner → mOut.kind = .modOuter →
      KM.Step blake3 k .rollbackModule .ok
        { k with
          entries := k.entries.take mOut.len
          marks := ms
          artifacts := k.artifactsAt mOut.artLen
          failed := false
          view := mOut.view
          masked := mOut.masked }
  | rollbackModuleRefused {k} :
      KM.Step blake3 k .rollbackModule .err k
  | enterRootView {k i s imports axioms} :
      k.failed = false → k.isRoot = true → k.marks ≠ [] → k.view = none →
      ImportsEntered k i s imports →
      ValidMask k (closureOf' k imports) axioms →
      KM.Step blake3 k (.enterRootView i s imports axioms) .ok
        { k with
          view := some ⟨i, i :: closureOf' k imports, true⟩
          masked := maskOf k axioms }
  | enterRootViewRefused {k i s imports axioms} :
      KM.Step blake3 k (.enterRootView i s imports axioms) .err k
  | writeBootstrap {k path secs tc imgBytes} :
      k.failed = false → k.isRoot = false → k.marks = [] → k.view = none →
      AllChecked k → NoUnowned k → SectionsMatch k secs tc →
      KM.Step blake3 k (.writeBootstrap path secs tc) (.bytes imgBytes) k
  | writeBootstrapRefused {k path secs tc} :
      KM.Step blake3 k (.writeBootstrap path secs tc) .err k

/-! ### Snapshot load, freeze, and thaw (§2.3) -/

/-- Frozen model state produced by `freeze` on a quiescent non-root `KM`. -/
abbrev FrozenK := KM

/-- Quiescence precondition shared by `writeBootstrap` and `freeze`. -/
def KM.Quiescent (k : KM) : Prop :=
  k.failed = false ∧ k.isRoot = false ∧ k.marks = [] ∧ k.view = none ∧ AllChecked k

/-- Initialize a new `KM` from a bootstrap snapshot writer state `k_W` (`loadBootstrap`). -/
def KM.loadBootstrap (k_W : KM) (isRoot : Bool) : KM :=
  { k_W with
    natives := k_W.natives.filter fun p => (k_W.artifactOf p.1).isSome
    marks := []
    view := none
    masked := []
    isRoot := isRoot }

/-- Initialize a new `KM` from a frozen state `fr` (`thaw`). -/
def KM.thaw (fr : FrozenK) : KM :=
  { fr with isRoot := false }

/-! ### `KM.Inv` (§2.3) -/

/-- `modInner` sits directly on `modOuter` with matching `(len, none, [])` (since `beginModule`
requires `view = none`), no nested module marks exist beneath `modOuter`, and `modOuter` sits
directly under `modInner`. -/
inductive MarksPaired : List Mark → Prop where
  | nil : MarksPaired []
  | session {m : Mark} {ms : List Mark} :
      m.kind = .session → MarksPaired ms → MarksPaired (m :: ms)
  | modPair {mIn mOut : Mark} {ms : List Mark} :
      mIn.kind = .modInner → mOut.kind = .modOuter →
      mIn.len = mOut.len → mIn.view = none → mOut.view = none →
      mIn.masked = [] → mOut.masked = [] →
      (∀ m ∈ ms, m.kind = .session) →
      MarksPaired ms → MarksPaired (mIn :: mOut :: ms)

/-- Every direct import of an installed artifact appears earlier (in the tail of `k.artifacts`),
giving closure and topological acyclicity simultaneously. -/
inductive ArtifactsClosed : List (ModIdx × Nat × Installed) → Prop where
  | nil : ArtifactsClosed []
  | cons {idx : ModIdx} {ts : Nat} {art : Installed} {rest : List (ModIdx × Nat × Installed)} :
      (∀ d ∈ art.direct, ∃ p ∈ rest, p.1 = d ∧ p.2.2.toolchain = art.toolchain) →
      ArtifactsClosed rest →
      ArtifactsClosed ((idx, ts, art) :: rest)

/-- Well-formedness of a `(view, masked)` pair at entry prefix length `bound` and saved artifact
suffix count `artBound` (`k.artifactsAt artBound`). -/
def ViewOK (k : KM) (bound artBound : Nat) (v? : Option View) (masked : List MaskedDef) : Prop :=
  match v? with
  | none => masked = []
  | some v =>
      v.root = k.isRoot ∧
      v.module ∈ v.closure ∧
      (∀ p ∈ k.artifactsAt artBound, p.1 ≠ v.module) ∧
      (∀ o ∈ v.closure, o ≠ v.module →
        ∃ p ∈ k.artifactsAt artBound, p.1 = o ∧
          ∀ d ∈ p.2.2.direct, d ∈ v.closure) ∧
      (∀ m ∈ masked,
        ∃ r, findRow ((k.entries.take bound).map (·.toEntry)) m.actualName = some r ∧
          m.original = r ∧ r.partialFlag = true ∧ r.unsafeFlag = false)

/-- In native modules, no row is a relocated copy of any `fixedNames` entry. -/
def FixedNamesUnrelocated (k : KM) : Prop :=
  ∀ e ∈ k.entries, ∀ o, e.owner = some o → (k.artifactOf o).isSome →
    ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name

/-- Per-family quotient uniqueness and same-module ownership (`views.rs:953-995`). -/
def QuotUnique (k : KM) : Prop :=
  ∀ (i₁ : Nat) (e₁ : MEntry), k.entries[i₁]? = some e₁ → ∀ r₁ ∈ e₁.rows, ∀ qk fam eqName,
    r₁.kind = .quotient qk fam eqName → qk ≠ .type →
    (∃ eQ ∈ k.entries, ∃ rQ ∈ eQ.rows,
      rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName ∧ e₁.owner = eQ.owner) ∧
    (∀ (i₂ : Nat) (e₂ : MEntry), k.entries[i₂]? = some e₂ → ∀ r₂ ∈ e₂.rows, ∀ eqName₂,
      r₂.kind = .quotient qk fam eqName₂ → i₁ = i₂ ∧ r₁ = r₂)

/-- Reachable-state invariant of the module-layer model `KM` (§2.3). -/
structure KM.Inv (k : KM) : Prop where
  base : Model.Inv k.toK
  marksPaired : MarksPaired k.marks
  rootNoModMarks : k.isRoot = true → ∀ m ∈ k.marks, m.kind = .session
  nativesNodup :
    (k.natives.map Prod.fst).Nodup ∧
    (k.natives.map Prod.snd).Nodup ∧
    ∀ p ∈ k.natives, p.2 ≠ ""
  artifactsMono :
    (k.artifacts.map fun p => p.2.1).Pairwise (· ≥ ·) ∧
    ∀ p ∈ k.artifacts, p.2.1 ≤ k.entries.length
  artifactsNodup :
    (k.artifacts.map Prod.fst).Nodup ∧
    (k.artifacts.map fun p => p.2.2.name).Nodup ∧
    ∀ p ∈ k.artifacts, k.nativeNameOf p.1 = some p.2.2.name
  artifactsClosed : ArtifactsClosed k.artifacts
  artifactRows :
    ∀ p ∈ k.artifacts,
      p.2.2.rows = rowNamesOf ((k.entries.take p.2.1).filter (·.owner == some p.1)) ∧
      ∀ (i : Nat) (e : MEntry), p.2.1 ≤ i → k.entries[i]? = some e → e.owner ≠ some p.1
  ownersClosed :
    ∀ e ∈ k.entries, ∀ o, e.owner = some o →
      (k.artifactOf o).isSome ∨ k.view.map (·.module) = some o
  viewOK : ViewOK k k.entries.length k.artifacts.length k.view k.masked
  marksArtLen :
    (k.marks.map (·.artLen)).Pairwise (· ≥ ·) ∧
    ∀ mk ∈ k.marks, mk.artLen ≤ k.artifacts.length ∧ ∀ p ∈ k.artifactsAt mk.artLen, p.2.1 ≤ mk.len
  viewNeedsMark : k.view.isSome → ∃ mk ∈ k.marks, mk.view = none
  marksView : ∀ (i : Nat) (mk : Mark), k.marks[i]? = some mk → mk.view.isSome →
    mk.view = k.view ∧ ∀ m' ∈ k.marks.take i, m'.kind = .session ∧ m'.view = mk.view
  rootOwned : k.isRoot = true → NoUnowned k
  viewOwned : k.view.isSome → NoUnowned k
  ownedPrefix : ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e → e.owner.isSome →
    ∀ j < i, ∀ (e' : MEntry), k.entries[j]? = some e' → e'.owner.isSome
  modMarksNeedView : k.view = none → ∀ m ∈ k.marks, m.kind = .session
  sessionNoneNoMod : ∀ (i : Nat) (mk : Mark), k.marks[i]? = some mk →
    mk.kind = .session → mk.view = none → ∀ m' ∈ k.marks.drop (i + 1), m'.kind = .session
  nonRootViewModMark : k.isRoot = false → k.view.isSome → ∃ mk ∈ k.marks, mk.kind = .modInner
  marksViewOK :
    ∀ mk ∈ k.marks,
      ViewOK k mk.len mk.artLen mk.view mk.masked ∧
      (∀ e ∈ k.entries.take mk.len, ∀ o, e.owner = some o →
        (∃ p ∈ k.artifactsAt mk.artLen, p.1 = o) ∨ mk.view.map (·.module) = some o)
  fixedUnrelocated : FixedNamesUnrelocated k
  quotUnique : QuotUnique k
  spelledVisible :
    ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e →
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows (k.toK.entries.take i)).map (·.name) ∧ VisibleAt k e.owner n)
  depsVisible :
    ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e →
      ∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows (k.toK.entries.take i)).map (·.name) ∨ n ∈ e.rows.map (·.name)) ∧
        VisibleAt k e.owner n
  natLitSafe :
    ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e →
      (∃ r ∈ e.rows, r.safe = true ∧ RowHasNatTree r) →
      ∀ nm ∈ natLitNames,
        nm ∈ (logical (k.toK.entries.take i)).map (·.name) ∧ VisibleAt k e.owner nm
  strLitSafe :
    ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e →
      (∃ r ∈ e.rows, r.safe = true ∧ RowHasStrTree r) →
      ∀ nm ∈ strLitNames,
        nm ∈ (logical (k.toK.entries.take i)).map (·.name) ∧ VisibleAt k e.owner nm

/-! ### Proof helpers -/

theorem KM.toK_entries (k : KM) : k.toK.entries = k.entries.map (·.toEntry) := rfl

theorem KM.toK_marks (k : KM) : k.toK.marks = k.marks.map (·.len) := rfl

/-- Two entries of a list whose row names are pairwise distinct and which share a row name are
equal. -/
theorem entry_eq_of_names_nodup {L : List MEntry}
    (hnd : ((L.flatMap (·.rows)).map (·.name)).Nodup)
    {e₁ e₂ : MEntry} (h₁ : e₁ ∈ L) (h₂ : e₂ ∈ L) {r₁ r₂ : Row} (hr₁ : r₁ ∈ e₁.rows)
    (hr₂ : r₂ ∈ e₂.rows) (hn : r₁.name = r₂.name) : e₁ = e₂ := by
  induction L with
  | nil => cases h₁
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append] at hnd
    have ⟨_, hndL, hdisj⟩ := List.nodup_append.mp hnd
    have hmemA : ∀ r ∈ a.rows, r.name ∈ a.rows.map (·.name) := fun r hr => List.mem_map_of_mem hr
    have hmemL : ∀ e ∈ L, ∀ r ∈ e.rows, r.name ∈ (L.flatMap (·.rows)).map (·.name) :=
      fun e he r hr => List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, he, hr⟩)
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd hn (hdisj _ (hmemA r₁ hr₁) _ (hmemL e₂ h₂' r₂ hr₂))
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd hn.symm (hdisj _ (hmemA r₂ hr₂) _ (hmemL e₁ h₁' r₁ hr₁))
      · exact ih hndL h₁' h₂'

theorem allRows_toK (k : KM) : allRows k.toK.entries = k.entries.flatMap (·.rows) := by
  simp [allRows, KM.toK, List.flatMap_map]

theorem mem_toK_take {k : KM} {i : Nat} {e : Entry} (he : e ∈ k.toK.entries.take i) :
    ∃ me ∈ k.entries, ∃ j, k.entries[j]? = some me ∧ j < i ∧ me.toEntry = e := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hji : j < i := by
    by_contra hge
    rw [List.getElem?_take_eq_none (by omega)] at hj
    cases hj
  rw [List.getElem?_take_of_lt hji] at hj
  simp only [KM.toK, List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨me, hme, rfl⟩ := hj
  exact ⟨me, List.mem_of_getElem? hme, j, hme, hji, rfl⟩

theorem VisibleAt_some_iff {k : KM} {o : ModIdx} {n : Name} :
    VisibleAt k (some o) n ↔ ∀ ow, k.ownerOf n = some ow → ow ∈ closureOfAt k o := by
  unfold VisibleAt
  cases k.ownerOf n <;> simp

theorem closureOfAt_of_view_some {k : KM} {v : View} (hv : k.view = some v) (o : ModIdx) :
    closureOfAt k o = if v.module = o then v.closure else closureReach k.artifacts ([o]) := by
  simp [closureOfAt, hv]

theorem closureOfAt_of_view_none {k : KM} (hv : k.view = none) (o : ModIdx) :
    closureOfAt k o = closureReach k.artifacts ([o]) := by
  simp [closureOfAt, hv]

theorem ArtifactsClosed.direct_mem {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {p : ModIdx × Nat × Installed} (hp : p ∈ arts) {d : ModIdx}
    (hd : d ∈ p.2.2.direct) : ∃ q ∈ arts, q.1 = d := by
  induction hcl with
  | nil => cases hp
  | @cons idx ts art rest hdir _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨q, hq, hqd, _⟩ := hdir d hd
      exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩
    · obtain ⟨q, hq, hqd⟩ := ih hp
      exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩

theorem ArtifactsClosed.direct_toolchain {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) (hnd : (arts.map Prod.fst).Nodup)
    {p q : ModIdx × Nat × Installed} (hp : p ∈ arts) (hq : q ∈ arts)
    (hd : q.1 ∈ p.2.2.direct) : q.2.2.toolchain = p.2.2.toolchain := by
  induction hcl with
  | nil => cases hp
  | @cons idx ts art rest hdir hrest ih =>
    have hnd0 := hnd
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp'
    · obtain ⟨q', hq', hq'1, hq'tc⟩ := hdir q.1 hd
      have hsame : q = q' := List.inj_on_of_nodup_map hnd0 hq
        (List.mem_cons_of_mem _ hq') hq'1.symm
      exact hsame ▸ hq'tc
    · rcases List.mem_cons.mp hq with rfl | hq'
      · obtain ⟨q', hq'', hq'1⟩ := hrest.direct_mem hp' hd
        exact absurd (List.mem_map.mpr ⟨q', hq'', hq'1⟩) hnd.1
      · exact ih hnd.2 hp' hq'

theorem closureReach_toolchain {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) (hnd : (arts.map Prod.fst).Nodup)
    {seeds : List ModIdx} {tc : Digest}
    (hseeds : ∀ s ∈ seeds, ∀ p ∈ arts, p.1 = s → p.2.2.toolchain = tc)
    {m : ModIdx} (hm : m ∈ closureReach arts seeds) :
    ∀ p ∈ arts, p.1 = m → p.2.2.toolchain = tc :=
  closureReach_ind (P := fun x => ∀ p ∈ arts, p.1 = x → p.2.2.toolchain = tc)
    (fun s hs => hseeds s hs)
    (fun x ts art d hart hx hd p hp hpd => by
      have hxtc := hx (x, ts, art) hart rfl
      have hdtc := hcl.direct_toolchain hnd hart hp (hpd.symm ▸ hd)
      exact hdtc.trans hxtc)
    m hm

theorem mem_closureReach_single {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {o m : ModIdx} (hm : m ∈ closureReach arts ([o])) :
    m = o ∨ ∃ p ∈ arts, p.1 = m :=
  closureReach_ind (P := fun m => m = o ∨ ∃ p ∈ arts, p.1 = m)
    (fun x hx => Or.inl (by simpa using hx))
    (fun _ _ _ _ hart _ hd => Or.inr (hcl.direct_mem hart hd)) m hm

theorem eq_of_mem_of_key_nodup {arts : List (ModIdx × Nat × Installed)}
    (hnd : (arts.map Prod.fst).Nodup) {p q : ModIdx × Nat × Installed} (hp : p ∈ arts)
    (hq : q ∈ arts) (hpq : p.1 = q.1) : p = q :=
  List.inj_on_of_nodup_map hnd hp hq hpq

/-- Row names a `RowsOf` layout installs are distinct and absent from the rows before it. -/
theorem rowsOf_names {before : List Entry} {d : Decl} {rs : List Row} (h : RowsOf before d rs) :
    (rs.map (·.name)).Nodup ∧ ∀ r ∈ rs, r.name ∉ (allRows before).map (·.name) := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, hfr, _, rfl⟩ := h
      exact ⟨List.nodup_singleton _, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      exact ⟨List.nodup_singleton _, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, hfr, _, rfl⟩ := h
      exact ⟨List.nodup_singleton _, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      exact ⟨List.nodup_singleton _, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      exact ⟨List.nodup_singleton _, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
  | «theorem» sig v =>
    obtain ⟨_, hfr, _, rfl⟩ := h
    exact ⟨List.nodup_singleton _, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, hfr, _, rfl⟩ := h
      exact ⟨List.nodup_singleton _, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
    · obtain ⟨_, _, hfr, _, rfl⟩ := h
      exact ⟨List.nodup_singleton _, fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, hfr, _, _, _, _, _, _, _, rfl⟩ := h
    exact ⟨List.nodup_singleton _, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hfr.2.1⟩
  | «inductive» np types =>
    have hb := BlockRows.fresh h
    refine ⟨hb.1, fun r hr hm => ?_⟩
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
    obtain ⟨_, hlog, hflag, _⟩ := hb.2 r hr
    cases hs : (!x.unsafeFlag && !x.partialFlag)
    · apply hflag
      rw [← hxn]
      refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
      revert hs
      cases x.unsafeFlag <;> cases x.partialFlag <;> simp
    · apply hlog
      rw [← hxn]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hx, hs⟩)
  | mutualDefs defs sf =>
    obtain ⟨_, _, hndn, hall, rfl⟩ := h
    refine ⟨by simpa [List.map_map, Function.comp_def] using hndn, fun r hr => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    exact (hall m hm).2.1.2.1

/-- A quotient-kind row comes from a quotient declaration's single safe row. -/
theorem rowsOf_quot {before : List Entry} {d : Decl} {rs : List Row} (h : RowsOf before d rs)
    {r : Row} {qk : QuotKind} {fam eqName : Name} (hr : r ∈ rs)
    (hk : r.kind = .quotient qk fam eqName) :
    rs = [r] ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
      (qk ≠ .type → (∃ rQ ∈ logical before, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) ∧
        ¬ ∃ r' ∈ logical before, ∃ eq', r'.kind = .quotient qk fam eq') := by
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr; subst hr; cases hk
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
    · obtain ⟨_, _, _, _, rfl⟩ := h
      simp only [List.mem_singleton] at hr; subst hr; cases hk
  | quotient sig qk' =>
    obtain ⟨fam', mk', eq', _, _, _, _, _, _, _, hnt, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [Kind.quotient.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨rfl, rfl, rfl, hnt⟩
  | «inductive» np types => exact absurd hk (BlockRows.not_quotient h r hr qk fam eqName)
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    cases hk

theorem getElem?_append_singleton {α : Type} {L : List α} {x y : α} {i : Nat}
    (h : (L ++ [x])[i]? = some y) :
    (i < L.length ∧ L[i]? = some y) ∨ (i = L.length ∧ y = x) := by
  by_cases hi : i < L.length
  · left
    rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (by omega)] at h
    have h0 : i - L.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at h
      cases h
    rw [h0] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨by omega, h.symm⟩

/-- 1a's invariant is preserved by appending one entry whose layout and checks hold. -/
theorem inv_append_entry {K0 : K} (h : Model.Inv K0) {d : Decl} {rs : List Row} {ck : Bool}
    {sp : List Name} (hrows : RowsOf K0.entries d rs)
    (hchk : ck = true → Checks sp K0.entries d rs) (hsp : sp ⊆ spelledNames)
    (hrefs : ∀ np types, d = .inductive np types →
      (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
      RefsInCone sp K0.entries d rs) :
    Model.Inv { K0 with entries := K0.entries ++ [⟨d, rs, ck, sp⟩] } where
  rows i e hi := by
    rcases getElem?_append_singleton hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h.rows i e hi
    · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hrows
  checks i e hi hck := by
    rcases getElem?_append_singleton hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h.checks i e hi hck
    · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hchk hck
  spelled i e hi := by
    rcases getElem?_append_singleton hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · exact h.spelled i e hi
    · exact hsp
  refsInCone i e hi np types hd hsafe := by
    rcases getElem?_append_singleton hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h.refsInCone i e hi np types hd hsafe
    · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact hrefs np types hd hsafe
  marks := ⟨h.marks.1, fun m hm => by
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact Nat.le_trans (h.marks.2 m hm) (Nat.le_succ _)⟩

theorem findRow_append_of_some {A B : List Entry} {n : Name} {r : Row}
    (h : findRow A n = some r) : findRow (A ++ B) n = some r := by
  unfold findRow at *
  rw [allRows, List.flatMap_append, List.find?_append]
  rw [allRows] at h
  rw [h]
  rfl

theorem KM.ownerOf_append_of_mem {k k' : KM} {new : List MEntry}
    (he : k'.entries = k.entries ++ new) {n : Name}
    (hn : n ∈ (allRows k.toK.entries).map (·.name)) : k'.ownerOf n = k.ownerOf n := by
  rw [allRows_toK] at hn
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
  obtain ⟨e, he', hre⟩ := List.mem_flatMap.mp hr
  unfold KM.ownerOf
  rw [he, List.find?_append]
  cases hf : k.entries.find? (fun e => e.rows.any (·.name == r.name)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf e he'
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
    exact this r hre rfl
  | some x => rfl

theorem KM.ownerOf_append_of_not_mem {k k' : KM} {new : List MEntry}
    (he : k'.entries = k.entries ++ new) {n : Name}
    (hn : n ∉ (allRows k.toK.entries).map (·.name)) :
    k'.ownerOf n = (new.find? (fun e => e.rows.any (·.name == n))).bind (·.owner) := by
  unfold KM.ownerOf
  rw [he, List.find?_append]
  have hnone : k.entries.find? (fun e => e.rows.any (·.name == n)) = none := by
    rw [List.find?_eq_none]
    intro e he' hany
    obtain ⟨r, hr, hrn⟩ := List.any_eq_true.mp hany
    exact hn (by
      rw [allRows_toK]
      exact List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨e, he', hr⟩, by simpa using hrn⟩)
  rw [hnone]
  rfl

theorem VisibleAt_congr {k k' : KM} {o : Option ModIdx} {n : Name}
    (hown : k'.ownerOf n = k.ownerOf n) (hv : k'.view = k.view)
    (ha : k'.artifacts = k.artifacts) :
    VisibleAt k' o n ↔ VisibleAt k o n := by
  have hc : ∀ x, closureOfAt k' x = closureOfAt k x := fun x => by
    simp only [closureOfAt, hv, ha]
  cases o with
  | none => exact Iff.rfl
  | some o => simp only [VisibleAt_some_iff, hown, hc]

theorem ViewOK_congr {k k' : KM} {b a : Nat} (he : k'.entries.take b = k.entries.take b)
    (hr : k'.isRoot = k.isRoot) (ha : k'.artifactsAt a = k.artifactsAt a)
    {v : Option View} {m : List MaskedDef} : ViewOK k' b a v m ↔ ViewOK k b a v m := by
  cases v with
  | none => exact Iff.rfl
  | some v => simp only [ViewOK, hr, ha, he]

theorem mem_logical_toK {k : KM} {r : Row} (hr : r ∈ logical k.toK.entries) :
    ∃ e ∈ k.entries, r ∈ e.rows := by
  have := (List.mem_filter.mp hr).1
  rw [← allRows, allRows_toK] at this
  exact List.mem_flatMap.mp this

theorem KM.toK_getElem? {k : KM} {i : Nat} {e : MEntry} (he : k.entries[i]? = some e) :
    k.toK.entries[i]? = some e.toEntry := by
  simp [KM.toK, he]

/-- An installed quotient-kind row is safe, hence logical. -/
theorem quot_row_logical {k : KM} (h : KM.Inv k) {i : Nat} {e : MEntry}
    (he : k.entries[i]? = some e) {r : Row} (hr : r ∈ e.rows) {qk : QuotKind} {fam eqName : Name}
    (hk : r.kind = .quotient qk fam eqName) : r ∈ logical k.toK.entries := by
  obtain ⟨_, hu, hp, _⟩ := rowsOf_quot (h.base.rows i _ (KM.toK_getElem? he)) hr hk
  refine List.mem_filter.mpr ⟨?_, by simp [hu, hp]⟩
  exact List.mem_flatMap.mpr ⟨e.toEntry, List.mem_map_of_mem (List.mem_of_getElem? he), hr⟩

theorem KM.marks_len_le {k : KM} (h : KM.Inv k) : ∀ mk ∈ k.marks, mk.len ≤ k.entries.length := by
  intro mk hmk
  have := h.base.marks.2 mk.len (List.mem_map_of_mem hmk)
  simpa [KM.toK] using this

theorem KM.artifactOf_isSome_iff {k : KM} {idx : ModIdx} :
    (k.artifactOf idx).isSome ↔ ∃ p ∈ k.artifacts, p.1 = idx := by
  simp [KM.artifactOf, List.find?_isSome]

/-- A direct import of an installed artifact was installed no later than the importer. -/
theorem ArtifactsClosed.direct_ts_le : ∀ {arts : List (ModIdx × Nat × Installed)},
    ArtifactsClosed arts → (arts.map fun p => p.2.1).Pairwise (· ≥ ·) →
    (arts.map Prod.fst).Nodup →
    ∀ {p q : ModIdx × Nat × Installed}, p ∈ arts → q ∈ arts → q.1 ∈ p.2.2.direct →
      q.2.1 ≤ p.2.1
  | [], _, _, _, _, _, hp, _, _ => by cases hp
  | (idx, ts, art) :: rest, hcl, hmono, hnd, p, q, hp, hq, hd => by
    cases hcl with
    | cons hdir hrest =>
      simp only [List.map_cons, List.pairwise_cons, List.nodup_cons] at hmono hnd
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · exact le_refl _
      · exact hmono.1 _ (List.mem_map_of_mem hq')
      · exfalso
        obtain ⟨q', hq'', hq'1⟩ := hrest.direct_mem hp' hd
        exact hnd.1 (List.mem_map.mpr ⟨q', hq'', hq'1⟩)
      · exact ArtifactsClosed.direct_ts_le hrest hmono.2 hnd.2 hp' hq' hd

/-- Every artifact reachable from `o` was installed no later than `o`. -/
theorem closureReach_ts_le {arts : List (ModIdx × Nat × Installed)} (hcl : ArtifactsClosed arts)
    (hmono : (arts.map fun p => p.2.1).Pairwise (· ≥ ·)) (hnd : (arts.map Prod.fst).Nodup)
    {o : ModIdx} {tso : Nat} {arto : Installed} (ho : (o, tso, arto) ∈ arts) :
    ∀ m ∈ closureReach arts ([o]), ∀ ts art, (m, ts, art) ∈ arts → ts ≤ tso := by
  intro m hm
  refine closureReach_ind (P := fun m => ∀ ts art, (m, ts, art) ∈ arts → ts ≤ tso) ?_ ?_ m hm
  · intro x hx ts art hxa
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    have := eq_of_mem_of_key_nodup hnd hxa ho rfl
    simp only [Prod.mk.injEq] at this
    omega
  · intro m ts art d hart hP hd ts' art' hda
    exact le_trans (ArtifactsClosed.direct_ts_le hcl hmono hnd hart hda hd) (hP ts art hart)

theorem closureReach_mono_arts {arts arts' : List (ModIdx × Nat × Installed)}
    (hsub : ∀ p ∈ arts', p ∈ arts) {seeds : List ModIdx} :
    ∀ m ∈ closureReach arts' seeds, m ∈ closureReach arts seeds := by
  intro m hm
  exact closureReach_ind (P := fun x => x ∈ closureReach arts seeds)
    (fun x hx => closureReach_self _ _ hx)
    (fun _ _ _ _ hart hP hd => closureReach_closed hP (hsub _ hart) hd) m hm

/-- Truncating the artifact list at a timestamp `L` keeps the closure of an artifact installed at or
before `L`. -/
theorem closureReach_filter_of_ts {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) (hmono : (arts.map fun p => p.2.1).Pairwise (· ≥ ·))
    (hnd : (arts.map Prod.fst).Nodup) {o : ModIdx} {tso : Nat} {arto : Installed}
    (ho : (o, tso, arto) ∈ arts) {L : Nat} (hL : tso ≤ L) :
    ∀ m ∈ closureReach arts ([o]), m ∈ closureReach (arts.filter fun p => p.2.1 ≤ L) ([o]) := by
  intro m hm
  refine (closureReach_sublist_closed (arts' := arts.filter fun p => p.2.1 ≤ L)
    (fun p hp => (List.mem_filter.mp hp).1) ?_ m).mp hm
  intro m' hm' ts art hart
  refine List.mem_filter.mpr ⟨hart, ?_⟩
  have := closureReach_ts_le hcl hmono hnd ho m'
    (closureReach_mono_arts (fun p hp => (List.mem_filter.mp hp).1) m' hm') ts art hart
  simp only [decide_eq_true_eq]
  omega

/-- 1a's invariant restricted to an entry prefix with a new mark stack. -/
theorem inv_take_marks {K0 : K} (h : Model.Inv K0) {L : Nat} (hL : L ≤ K0.entries.length)
    {ms : List Nat} (f : Bool) (hpw : ms.Pairwise (· ≥ ·)) (hle : ∀ m ∈ ms, m ≤ L) :
    Model.Inv ⟨K0.entries.take L, ms, f⟩ where
  rows i e hi := by
    have hlt : i < L := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hi
      cases hi
    rw [List.getElem?_take_of_lt hlt] at hi
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    exact h.rows i e hi
  checks i e hi hck := by
    have hlt : i < L := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hi
      cases hi
    rw [List.getElem?_take_of_lt hlt] at hi
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    exact h.checks i e hi hck
  spelled i e hi := by
    have hlt : i < L := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hi
      cases hi
    rw [List.getElem?_take_of_lt hlt] at hi
    exact h.spelled i e hi
  refsInCone i e hi np types hd hsafe := by
    have hlt : i < L := by
      by_contra hge
      rw [List.getElem?_eq_none (by simp; omega)] at hi
      cases hi
    rw [List.getElem?_take_of_lt hlt] at hi
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    exact h.refsInCone i e hi np types hd hsafe
  marks := ⟨hpw, fun m hm => by
    simp only [List.length_take]
    exact Nat.le_trans (hle m hm) (Nat.le_min.mpr ⟨le_refl _, hL⟩)⟩

theorem getElem?_take_some {α : Type} {L : List α} {n i : Nat} {x : α}
    (h : (L.take n)[i]? = some x) : i < n ∧ L[i]? = some x := by
  have hlt : i < n := by
    by_contra hge
    rw [List.getElem?_eq_none (by simp; omega)] at h
    cases h
  exact ⟨hlt, by rwa [List.getElem?_take_of_lt hlt] at h⟩

theorem ArtifactsClosed.drop {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) : ∀ n, ArtifactsClosed (arts.drop n) := by
  induction hcl with
  | nil => intro n; simp [ArtifactsClosed.nil]
  | cons _ _ ih =>
    intro n
    cases n with
    | zero => exact ArtifactsClosed.cons ‹_› ‹_›
    | succ m => simpa [List.drop_succ_cons] using ih m

/-- Dropping a prefix of `arts` keeps the closure of any artifact that stays in the suffix. -/
theorem closureReach_drop_of_mem {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) (hnd : (arts.map Prod.fst).Nodup)
    {n : Nat} {o : ModIdx} {tso : Nat} {arto : Installed}
    (ho : (o, tso, arto) ∈ arts.drop n) :
    ∀ m ∈ closureReach arts ([o]), m ∈ closureReach (arts.drop n) ([o]) := by
  intro m hm
  have hclDrop : ArtifactsClosed (arts.drop n) := hcl.drop n
  have hsub : ∀ p ∈ arts.drop n, p ∈ arts := fun p hp => List.mem_of_mem_drop hp
  exact (closureReach_ind
    (P := fun x => x ∈ closureReach (arts.drop n) ([o]) ∧ ∃ p ∈ arts.drop n, p.1 = x)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact ⟨closureReach_self _ _ (List.mem_singleton_self _), (x, tso, arto), ho, rfl⟩)
    (fun x ts art d hart hx hd => by
      obtain ⟨hxMem, p, hpDrop, hpx⟩ := hx
      have hpEq : p = (x, ts, art) := eq_of_mem_of_key_nodup hnd (hsub p hpDrop) hart hpx
      subst hpEq
      exact ⟨closureReach_closed hxMem hpDrop hd, hclDrop.direct_mem hpDrop hd⟩) m hm).1

theorem ViewOK_sub {k k' : KM} {b a a' : Nat} (he : k'.entries.take b = k.entries.take b)
    (hr : k'.isRoot = k.isRoot) (ha : k'.artifactsAt a' = k.artifactsAt a)
    {v : Option View} {m : List MaskedDef} (hv : ViewOK k b a v m) : ViewOK k' b a' v m := by
  cases v with
  | none => exact hv
  | some v =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hv
    exact ⟨h1.trans hr.symm, h2, by rw [ha]; exact h3, by rw [ha]; exact h4, by rw [he]; exact h5⟩

theorem mem_closureReach_seeds {arts : List (ModIdx × Nat × Installed)}
    (hcl : ArtifactsClosed arts) {seeds : List ModIdx} {m : ModIdx}
    (hm : m ∈ closureReach arts seeds) : m ∈ seeds ∨ ∃ p ∈ arts, p.1 = m :=
  closureReach_ind (P := fun m => m ∈ seeds ∨ ∃ p ∈ arts, p.1 = m) (fun _ hx => Or.inl hx)
    (fun _ _ _ _ hart _ hd => Or.inr (hcl.direct_mem hart hd)) m hm

theorem VisibleAt_mono {k k' : KM} {o : Option ModIdx} {n : Name}
    (hown : k'.ownerOf n = k.ownerOf n)
    (hcl : ∀ o' ow, o = some o' → ow ∈ closureOfAt k o' → ow ∈ closureOfAt k' o') :
    VisibleAt k o n → VisibleAt k' o n := by
  cases o with
  | none => intro _; trivial
  | some o' =>
    intro hv
    refine VisibleAt_some_iff.mpr fun ow how => ?_
    rw [hown] at how
    exact hcl o' ow rfl (VisibleAt_some_iff.mp hv ow how)

theorem maskOf_mem {k : KM} {axioms : List (ModIdx × Name)} {m : MaskedDef}
    (hm : m ∈ maskOf k axioms) :
    ∃ p ∈ axioms, findRow k.toK.entries p.2 = some m.original ∧ m.actualName = p.2 := by
  unfold maskOf at hm
  obtain ⟨⟨a, n⟩, hp, hpm⟩ := List.mem_filterMap.mp hm
  simp only [Option.map_eq_some_iff] at hpm
  obtain ⟨r, hr, rfl⟩ := hpm
  exact ⟨(a, n), hp, hr, rfl⟩

/-- The closure of a freshly installed artifact contains its own index and its imports' closure. -/
theorem closureOf_sub_cons {arts : List (ModIdx × Nat × Installed)} {idx : ModIdx} {ts : Nat}
    {art : Installed} {imports : List ModIdx} (hdir : art.direct = imports) :
    ∀ ow, ow ∈ idx :: closureReach arts imports →
      ow ∈ closureReach ((idx, ts, art) :: arts) ([idx]) := by
  intro ow how
  rcases List.mem_cons.mp how with rfl | how
  · exact closureReach_self _ _ (List.mem_singleton_self _)
  · refine closureReach_ind (P := fun x => x ∈ closureReach ((idx, ts, art) :: arts) ([idx]))
      ?_ ?_ ow how
    · intro x hx
      exact closureReach_closed (closureReach_self _ _ (List.mem_singleton_self _))
        (List.mem_cons_self ..) (by rw [hdir]; exact hx)
    · intro m ts' art' d hart hP hd
      exact closureReach_closed hP (List.mem_cons_of_mem _ hart) hd

theorem KM.nativeNameOf_inj {k : KM} (hnd : (k.natives.map Prod.snd).Nodup) {i j : ModIdx}
    {s : String} (hi : k.nativeNameOf i = some s) (hj : k.nativeNameOf j = some s) : i = j := by
  unfold KM.nativeNameOf at hi hj
  simp only [Option.map_eq_some_iff] at hi hj
  obtain ⟨p, hp, rfl⟩ := hi
  obtain ⟨q, hq, hqs⟩ := hj
  have hpi := List.find?_some (p := fun p : ModIdx × String => p.1 == i) hp
  have hqj := List.find?_some (p := fun p : ModIdx × String => p.1 == j) hq
  have := List.inj_on_of_nodup_map hnd (List.mem_of_find?_eq_some hp)
    (List.mem_of_find?_eq_some hq) hqs.symm
  subst this
  simp only [beq_iff_eq] at hpi hqj
  exact hpi.symm.trans hqj

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b := by
  intro l₁ l₂ h a ha
  obtain ⟨b, _, hR⟩ := List.Forall₂.mem_left h ha
  exact ⟨b, hR⟩

theorem getElem?_append_cases {α : Type} {L N : List α} {i : Nat} {y : α}
    (h : (L ++ N)[i]? = some y) :
    (i < L.length ∧ L[i]? = some y) ∨ (∃ j, i = L.length + j ∧ N[j]? = some y) := by
  by_cases hi : i < L.length
  · left
    rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (by omega)] at h
    exact ⟨i - L.length, by omega, h⟩

/-- 1a's invariant is preserved by appending entries whose layouts and checks hold in order. -/
theorem inv_append_entries {K0 : K} (h : Model.Inv K0) (N : List Entry)
    (hN : ∀ j e, N[j]? = some e → RowsOf (K0.entries ++ N.take j) e.decl e.rows ∧
      (e.checked = true → Checks e.spelled (K0.entries ++ N.take j) e.decl e.rows) ∧
      e.spelled ⊆ spelledNames ∧
      (∀ np types, e.decl = .inductive np types →
        (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        RefsInCone e.spelled (K0.entries ++ N.take j) e.decl e.rows)) :
    Model.Inv { K0 with entries := K0.entries ++ N } where
  rows i e hi := by
    rcases getElem?_append_cases hi with ⟨hlt, hi⟩ | ⟨j, rfl, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h.rows i e hi
    · rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      exact (hN j e hj).1
  checks i e hi hck := by
    rcases getElem?_append_cases hi with ⟨hlt, hi⟩ | ⟨j, rfl, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h.checks i e hi hck
    · rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      exact (hN j e hj).2.1 hck
  spelled i e hi := by
    rcases getElem?_append_cases hi with ⟨hlt, hi⟩ | ⟨j, rfl, hj⟩
    · exact h.spelled i e hi
    · exact (hN j e hj).2.2.1
  refsInCone i e hi np types hd hsafe := by
    rcases getElem?_append_cases hi with ⟨hlt, hi⟩ | ⟨j, rfl, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact h.refsInCone i e hi np types hd hsafe
    · rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      exact (hN j e hj).2.2.2 np types hd hsafe
  marks := ⟨h.marks.1, fun m hm => by
    simp only [List.length_append]
    exact Nat.le_trans (h.marks.2 m hm) (Nat.le_add_right _ _)⟩

theorem find?_filter_of_find? {α : Type} {l : List α} {p q : α → Bool} {a : α}
    (h : l.find? p = some a) (hq : q a = true) : (l.filter q).find? p = some a := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    cases hpx : p x with
    | true =>
      simp only [List.find?_cons, hpx, Option.some.injEq] at h
      subst h
      simp [hq, hpx]
    | false =>
      simp only [List.find?_cons, hpx] at h
      by_cases hqx : q x = true
      · simp [hqx, hpx, ih h]
      · simp [hqx, ih h]

/-! ### Invariant helpers and preservation theorems -/

/-- `KM.Inv` holds on `KM.init root`.
Proof idea: every list is empty, so all universal clauses hold vacuously and `base := inv_init`. -/
theorem KM.inv_init (root : Bool) : KM.Inv (KM.init root) := by
  constructor
  all_goals first
    | exact MarksPaired.nil
    | exact ArtifactsClosed.nil
    | (rw [KM.toK_init]; exact Model.inv_init)
    | simp [KM.init, ViewOK, FixedNamesUnrelocated, QuotUnique, NoUnowned]

/-- All installed row names in `k` are distinct (follows from `base.rows` + `FreshName`).
Proof idea: induct on `k.entries` backwards, using `RowsOf` freshness at each step. -/
theorem KM.allRows_names_nodup {k : KM} (h : KM.Inv k) :
    ((allRows k.toK.entries).map (·.name)).Nodup := by
  suffices hn : ∀ n, ((allRows (k.toK.entries.take n)).map (·.name)).Nodup by
    have := hn k.toK.entries.length
    rwa [List.take_length] at this
  intro n
  induction n with
  | zero => simp [allRows]
  | succ n ih =>
    by_cases hlt : n < k.toK.entries.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hlt]
      have he : k.toK.entries[n]? = some k.toK.entries[n] := List.getElem?_eq_getElem hlt
      obtain ⟨hnd, hfr⟩ := rowsOf_names (h.base.rows n _ he)
      simp only [Option.toList_some, allRows, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_append]
      refine List.nodup_append.mpr ⟨ih, hnd, fun a ha b hb hab => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      exact hfr r hr (hab ▸ ha)
    · rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at ih
      exact ih

/-- In a valid state, `ownerOf` of an installed row name is its entry's owner. -/
theorem KM.ownerOf_of_mem {k : KM} (h : KM.Inv k) {e : MEntry} (he : e ∈ k.entries)
    {r : Row} (hr : r ∈ e.rows) : k.ownerOf r.name = e.owner := by
  have hnd : ((k.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    simpa [allRows_toK] using KM.allRows_names_nodup h
  unfold KM.ownerOf
  cases hf : k.entries.find? (fun e => e.rows.any (·.name == r.name)) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
    exact absurd rfl (this r hr)
  | some e' =>
    have hmem := List.mem_of_find?_eq_some hf
    obtain ⟨r', hr', hn⟩ := List.any_eq_true.mp
      (List.find?_some (p := fun e : MEntry => e.rows.any fun x => x.name == r.name) hf)
    have := entry_eq_of_names_nodup hnd hmem he hr' hr (by simpa using hn)
    subst this
    rfl

/-- Every row in `allRows k.toK.entries` named by an active mask entry has `partialFlag = true`. -/
private theorem KM.inv_masked_partial {k : KM} (h : KM.Inv k) {r : Row} (hr : r ∈ allRows k.toK.entries)
    {m : MaskedDef} (hm : m ∈ k.masked) (hmn : m.actualName = r.name) : r.partialFlag = true := by
  have hvok := h.viewOK
  cases hv : k.view with
  | none =>
    rw [hv] at hvok
    simp only [ViewOK] at hvok
    rw [hvok] at hm
    cases hm
  | some v =>
    rw [hv] at hvok
    obtain ⟨_, _, _, _, hmask⟩ := hvok
    obtain ⟨r', hfind, _, hpart, _⟩ := hmask m hm
    rw [List.take_of_length_le (by simp)] at hfind
    have hr'mem : r' ∈ allRows k.toK.entries := List.mem_of_find?_eq_some hfind
    have hr'n : r'.name = m.actualName := by simpa using List.find?_some hfind
    have := List.inj_on_of_nodup_map (KM.allRows_names_nodup h) hr hr'mem (hmn.symm.trans hr'n.symm)
    subst this
    exact hpart

/-- `effectiveRows_safe_eq` holds in every reachable `KM.Inv` state.
Proof idea: apply `effectiveRows_safe_eq` using `KM.inv_masked_partial`. -/
theorem KM.inv_effectiveRows_safe_eq {k : KM} (h : KM.Inv k) :
    k.effectiveRows.filter Row.safe = logical k.toK.entries :=
  effectiveRows_safe_eq fun _ hr _ hm hmn => KM.inv_masked_partial h hr hm hmn

/-- In every reachable `KM.Inv` state, masking preserves all recursor rows: masked entries turn rows
into `.axiom` and only name partial rows, whereas every recursor row has `partialFlag = false`. -/
theorem KM.inv_effectiveRows_recursor_iff {k : KM} (h : KM.Inv k) {r : Row}
    (hk : ∃ np ni nm nmin rules kf ind, r.kind = .recursor np ni nm nmin rules kf ind) :
    r ∈ k.effectiveRows ↔ r ∈ allRows k.toK.entries := by
  constructor
  · intro hr
    obtain ⟨r0, hr0, hmr⟩ := List.mem_map.mp hr
    unfold maskRow at hmr
    split at hmr
    · obtain ⟨_, _, _, _, _, _, _, hkind⟩ := hk
      rw [← hmr] at hkind
      cases hkind
    · subst hmr; exact hr0
  · intro hr
    refine List.mem_map.mpr ⟨r, hr, ?_⟩
    unfold maskRow
    split
    · rename_i hany
      obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp hany
      have hmn : m.actualName = r.name := beq_iff_eq.mp heq
      have hpartT := KM.inv_masked_partial h hr hm hmn
      have hpartF := h.base.recursor_not_partial hr hk
      rw [hpartF] at hpartT
      cases hpartT
    · rfl

/-- Suffixes of an `ArtifactsClosed` list remain `ArtifactsClosed`.
Proof idea: if timestamps are non-increasing (`Pairwise (· ≥ ·)`), `filter (·.2.1 ≤ m)` drops a
prefix and returns a suffix; induct on `ArtifactsClosed`. -/
theorem ArtifactsClosed.filter_le {arts : List (ModIdx × Nat × Installed)} {m : Nat}
    (hmono : (arts.map fun p => p.2.1).Pairwise (· ≥ ·))
    (hcl : ArtifactsClosed arts) :
    ArtifactsClosed (arts.filter fun p => p.2.1 ≤ m) := by
  induction hcl with
  | nil => exact .nil
  | @cons idx ts art rest hdir hrest ih =>
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hmono
    by_cases hts : ts ≤ m
    · have hall : rest.filter (fun p => p.2.1 ≤ m) = rest := by
        refine List.filter_eq_self.mpr fun p hp => ?_
        have := hmono.1 p.2.1 ⟨p, hp, rfl⟩
        simp only [decide_eq_true_eq]
        omega
      rw [List.filter_cons_of_pos (by simpa using hts), hall]
      exact .cons hdir hrest
    · rw [List.filter_cons_of_neg (by simpa using hts)]
      exact ih hmono.2

/-- `KM.Inv` is preserved by flushing checked flags.
Proof idea: `inv_flushed` from 1a gives `base`; all other fields are unchanged or commute with
`flushed` via `KM.ownerOf_flushed`, `KM.artifactOf_flushed`, `KM.VisibleAt_flushed`. -/
theorem KM.inv_flushed {k : KM} (h : KM.Inv k) (hf : k.toK.FlushOK) :
    KM.Inv k.flushed := by
  have hb : Model.Inv k.flushed.toK := by
    rw [KM.toK_flushed]
    have h0 : Model.Inv { k.toK with failed := false } :=
      ⟨h.base.rows, h.base.checks, h.base.spelled, h.base.refsInCone, h.base.marks⟩
    have := Model.inv_step h0 (Model.Step.flush rfl hf)
    exact ⟨this.rows, this.checks, this.spelled, this.refsInCone, this.marks⟩
  have hent : ∀ (i : Nat) (e : MEntry), k.flushed.entries[i]? = some e →
      ∃ e₀ : MEntry, k.entries[i]? = some e₀ ∧ e = { e₀ with checked := true } := by
    intro i e hi
    simp only [KM.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    exact ⟨e₀, he₀, rfl⟩
  have hmem : ∀ e ∈ k.flushed.entries, ∃ e₀ ∈ k.entries, e = { e₀ with checked := true } := by
    intro e he
    simp only [KM.flushed, List.mem_map] at he
    obtain ⟨e₀, h₀, rfl⟩ := he
    exact ⟨e₀, h₀, rfl⟩
  have hmemTake : ∀ b, ∀ e ∈ k.flushed.entries.take b,
      ∃ e₀ ∈ k.entries.take b, e = { e₀ with checked := true } := by
    intro b e he
    simp only [KM.flushed, ← List.map_take, List.mem_map] at he
    obtain ⟨e₀, h₀, rfl⟩ := he
    exact ⟨e₀, h₀, rfl⟩
  have hlen : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hallTake : ∀ b, allRows ((k.flushed.entries.take b).map (·.toEntry)) =
      allRows ((k.entries.take b).map (·.toEntry)) := by
    intro b
    simp [KM.flushed, allRows, ← List.map_take, List.flatMap_map]
  have htoKtake : ∀ i, allRows (k.flushed.toK.entries.take i) = allRows (k.toK.entries.take i) :=
    fun i => by simpa [KM.toK_entries, List.map_take] using hallTake i
  have hview : ∀ b a v m, ViewOK k.flushed b a v m ↔ ViewOK k b a v m := by
    intro b a v m
    cases v with
    | none => exact Iff.rfl
    | some v =>
      simp only [ViewOK, findRow, hallTake, KM.artifactsAt]
      exact Iff.rfl
  have hrn : ∀ ts o, rowNamesOf ((k.flushed.entries.take ts).filter (·.owner == some o)) =
      rowNamesOf ((k.entries.take ts).filter (·.owner == some o)) := by
    intro ts o
    simp [KM.flushed, rowNamesOf, MEntry.wireRows, ← List.map_take, List.filter_map, Function.comp_def,
      List.flatMap_map]
  exact {
    base := hb
    marksPaired := h.marksPaired
    rootNoModMarks := h.rootNoModMarks
    nativesNodup := h.nativesNodup
    artifactsMono := ⟨h.artifactsMono.1, fun p hp => by rw [hlen]; exact h.artifactsMono.2 p hp⟩
    artifactsNodup := h.artifactsNodup
    artifactsClosed := h.artifactsClosed
    artifactRows := fun p hp => ⟨by rw [hrn]; exact (h.artifactRows p hp).1,
      fun i e hle hi => by
        obtain ⟨e₀, he₀, rfl⟩ := hent i e hi
        exact (h.artifactRows p hp).2 i e₀ hle he₀⟩
    ownersClosed := fun e he o ho => by
      obtain ⟨e₀, h₀, rfl⟩ := hmem e he
      exact h.ownersClosed e₀ h₀ o ho
    viewOK := by rw [hlen]; exact (hview _ _ _ _).mpr h.viewOK
    marksArtLen := h.marksArtLen
    viewNeedsMark := h.viewNeedsMark
    marksView := h.marksView
    rootOwned := fun hr e he => by
      obtain ⟨e₀, h₀, rfl⟩ := hmem e he
      exact h.rootOwned hr e₀ h₀
    viewOwned := fun hv e he => by
      obtain ⟨e₀, h₀, rfl⟩ := hmem e he
      exact h.viewOwned hv e₀ h₀
    ownedPrefix := fun i e hi ho j hj e' hj' => by
      obtain ⟨e₀, he₀, rfl⟩ := hent i e hi
      obtain ⟨e₁, he₁, rfl⟩ := hent j e' hj'
      exact h.ownedPrefix i e₀ he₀ ho j hj e₁ he₁
    modMarksNeedView := h.modMarksNeedView
    sessionNoneNoMod := h.sessionNoneNoMod
    nonRootViewModMark := h.nonRootViewModMark
    marksViewOK := fun mk hmk => ⟨(hview _ _ _ _).mpr (h.marksViewOK mk hmk).1,
      fun e he o ho => by
        obtain ⟨e₀, h₀, rfl⟩ := hmemTake _ e he
        exact (h.marksViewOK mk hmk).2 e₀ h₀ o ho⟩
    fixedUnrelocated := fun e he o ho hn r hr fn hfn => by
      obtain ⟨e₀, h₀, rfl⟩ := hmem e he
      exact h.fixedUnrelocated e₀ h₀ o ho hn r hr fn hfn
    quotUnique := fun i₁ e₁ h₁ r₁ hr₁ qk fam eqName hk hne => by
      obtain ⟨e₀, he₀, rfl⟩ := hent i₁ e₁ h₁
      obtain ⟨⟨eQ, heQ, rQ, hrQ, hn, hkQ, how⟩, huniq⟩ :=
        h.quotUnique i₁ e₀ he₀ r₁ hr₁ qk fam eqName hk hne
      refine ⟨⟨{ eQ with checked := true },
        List.mem_map_of_mem (f := fun e : MEntry => { e with checked := true }) heQ,
        rQ, hrQ, hn, hkQ, how⟩, ?_⟩
      intro i₂ e₂ h₂ r₂ hr₂ eq₂ hk₂
      obtain ⟨e₂', he₂', rfl⟩ := hent i₂ e₂ h₂
      exact huniq i₂ e₂' he₂' r₂ hr₂ eq₂ hk₂
    spelledVisible := fun i e hi => by
      obtain ⟨e₀, he₀, rfl⟩ := hent i e hi
      intro n hn
      obtain ⟨a, b, c, d⟩ := h.spelledVisible i e₀ he₀ n hn
      exact ⟨a, b, by rw [htoKtake]; exact c, (KM.VisibleAt_flushed k _ n).mpr d⟩
    depsVisible := fun i e hi => by
      obtain ⟨e₀, he₀, rfl⟩ := hent i e hi
      intro n hn
      obtain ⟨a, d⟩ := h.depsVisible i e₀ he₀ n hn
      exact ⟨by rw [htoKtake]; exact a, (KM.VisibleAt_flushed k _ n).mpr d⟩
    natLitSafe := fun i e hi hnat nm hnm => by
      obtain ⟨e₀, he₀, rfl⟩ := hent i e hi
      obtain ⟨a, d⟩ := h.natLitSafe i e₀ he₀ hnat nm hnm
      refine ⟨?_, (KM.VisibleAt_flushed k _ nm).mpr d⟩
      change nm ∈ ((allRows (k.flushed.toK.entries.take i)).filter _).map (·.name)
      rw [htoKtake]; exact a
    strLitSafe := fun i e hi hstr nm hnm => by
      obtain ⟨e₀, he₀, rfl⟩ := hent i e hi
      obtain ⟨a, d⟩ := h.strLitSafe i e₀ he₀ hstr nm hnm
      refine ⟨?_, (KM.VisibleAt_flushed k _ nm).mpr d⟩
      change nm ∈ ((allRows (k.flushed.toK.entries.take i)).filter _).map (·.name)
      rw [htoKtake]; exact a }

/-- `KM.Inv` is preserved by `declareNow` / `declareDeferred`.
Proof idea: lift 1a's `inv_step` for `base`; new entry has `owner := k.view.map (·.module)` so
`ownersClosed`, `artifactRows`, `viewOK`, `fixedUnrelocated`, `quotUnique`, `spelledVisible`,
`depsVisible` follow from `DeclareViewOK` and freshness of the new row names (existing entries'
mentions/spelled are already in `allRows k.toK.entries`, so their `ownerOf` is unchanged). -/
theorem KM.inv_declare {k : KM} {d : Decl} {sp : List Name} {rs : List Row} {ck : Bool}
    (h : KM.Inv k) (hrows : RowsOf k.toK.entries d rs)
    (hchk : ck = true → Checks sp k.toK.entries d rs)
    (hrefs : ∀ np types, d = .inductive np types →
      (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
      RefsInCone sp k.toK.entries d rs)
    (hview : DeclareViewOK k d sp rs) :
    KM.Inv { k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] } := by
  obtain ⟨hroot, hspv, hdeps, hquotv, hnatv, hstrv⟩ := hview
  obtain ⟨_, hfresh⟩ := rowsOf_names hrows
  have he : ({ k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] }
      : KM).entries = k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] := rfl
  have htake : ∀ i, i ≤ k.entries.length →
      (k.entries ++ [(⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩ : MEntry)]).take i =
        k.entries.take i := fun i hi => List.take_append_of_le_length hi
  have hown := fun {n : Name} (hn : n ∈ (allRows k.toK.entries).map (·.name)) =>
    KM.ownerOf_append_of_mem he hn
  have hvis : ∀ {o : Option ModIdx} {n : Name}, n ∈ (allRows k.toK.entries).map (·.name) →
      (VisibleAt { k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] }
        o n ↔ VisibleAt k o n) := fun hn => VisibleAt_congr (hown hn) rfl rfl
  have htoKtake : ∀ i, i ≤ k.entries.length →
      allRows (({ k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] }
        : KM).toK.entries.take i) = allRows (k.toK.entries.take i) := by
    intro i hi
    simp only [KM.toK_entries]
    rw [← List.map_take, ← List.map_take, htake i hi]
  have hallSub : ∀ i n, n ∈ (allRows (k.toK.entries.take i)).map (·.name) →
      n ∈ (allRows k.toK.entries).map (·.name) := by
    intro i n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, List.mem_of_mem_take he, hre⟩)
  have hartLe := h.artifactsMono.2
  have hnoMod : ∀ v, k.view = some v → ∀ p ∈ k.artifacts, p.1 ≠ v.module := by
    intro v hv p hp
    have hvok := h.viewOK
    rw [hv] at hvok
    exact hvok.2.2.1 p (by simpa [KM.artifactsAt_self] using hp)
  -- visibility of the new entry's names, from `Visible k`
  have hvisNew : ∀ n, n ∈ (allRows k.toK.entries).map (·.name) → Visible k n →
      VisibleAt { k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] }
        (k.view.map (·.module)) n := by
    intro n hn hv
    rw [hvis hn]
    cases hkv : k.view with
    | none => trivial
    | some v =>
      refine VisibleAt_some_iff.mpr fun ow how => ?_
      rw [closureOfAt_of_view_some hkv, ite_eq_left rfl]
      unfold Visible at hv
      rw [hkv, how] at hv
      exact hv
  have hvisOwnGen : ∀ (k'' : KM),
      k''.entries = k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] →
      k''.view = k.view → ∀ n, n ∈ rs.map (·.name) → VisibleAt k'' (k.view.map (·.module)) n := by
    intro k'' hke hkv'' n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    have how0 := KM.ownerOf_append_of_not_mem hke (hfresh r hr)
    have hany : (⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩ : MEntry).rows.any
        (·.name == r.name) = true := List.any_eq_true.mpr ⟨r, hr, by simp⟩
    simp only [List.find?_cons, hany, Option.bind_some] at how0
    rcases Option.eq_none_or_eq_some k.view with hkv | ⟨v, hkv⟩
    · rw [hkv]
      trivial
    · have hsome : k.view.map (·.module) = some v.module := by rw [hkv]; rfl
      rw [hsome]
      refine VisibleAt_some_iff.mpr fun ow how => ?_
      rw [how0, hsome] at how
      simp only [Option.some.injEq] at how
      subst how
      rw [closureOfAt_of_view_some (hkv''.trans hkv), ite_eq_left rfl]
      have hvok := h.viewOK
      rw [hkv] at hvok
      exact hvok.2.1
  -- quotient rows already installed are logical and uniquely owned
  exact {
    base := by
      have := inv_append_entry h.base hrows hchk (fun n hn => (hspv n hn).2.1) hrefs
      simpa [KM.toK] using this
    marksPaired := h.marksPaired
    rootNoModMarks := h.rootNoModMarks
    nativesNodup := h.nativesNodup
    artifactsMono := ⟨h.artifactsMono.1, fun p hp => by
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.le_succ_of_le (hartLe p hp)⟩
    artifactsNodup := h.artifactsNodup
    artifactsClosed := h.artifactsClosed
    artifactRows := fun p hp => ⟨by
        change p.2.2.rows = rowNamesOf (((k.entries ++ _).take p.2.1).filter _)
        rw [htake _ (hartLe p hp)]
        exact (h.artifactRows p hp).1,
      fun i e hle hi => by
        rcases getElem?_append_singleton hi with ⟨_, hi⟩ | ⟨_, rfl⟩
        · exact (h.artifactRows p hp).2 i e hle hi
        · cases hkv : k.view with
          | none => simp
          | some v =>
            simp only [Option.map_some, ne_eq, Option.some.injEq]
            exact fun heq => hnoMod v hkv p hp heq.symm⟩
    ownersClosed := fun e he' o ho => by
      rcases List.mem_append.mp he' with he' | he'
      · rcases h.ownersClosed e he' o ho with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      · simp only [List.mem_singleton] at he'
        subst he'
        exact Or.inr ho
    viewOK := by
      have hvok := h.viewOK
      cases hkv : k.view with
      | none => rw [hkv] at hvok; exact hvok
      | some v =>
        rw [hkv] at hvok
        obtain ⟨h1, h2, h3, h4, h5⟩ := hvok
        refine ⟨h1, h2, h3, h4, fun m hm => ?_⟩
        obtain ⟨r, hr, hr'⟩ := h5 m hm
        refine ⟨r, ?_, hr'⟩
        simp only [List.take_length, List.map_append] at hr ⊢
        exact findRow_append_of_some hr
    marksArtLen := h.marksArtLen
    viewNeedsMark := h.viewNeedsMark
    marksView := h.marksView
    rootOwned := fun hr e he' => by
      rcases List.mem_append.mp he' with he' | he'
      · exact h.rootOwned hr e he'
      · simp only [List.mem_singleton] at he'
        subst he'
        change (k.view.map (·.module)).isSome = true
        rw [Option.isSome_map]
        exact hroot hr
    viewOwned := fun hv e he' => by
      rcases List.mem_append.mp he' with he' | he'
      · exact h.viewOwned hv e he'
      · simp only [List.mem_singleton] at he'
        subst he'
        change (k.view.map (·.module)).isSome = true
        rw [Option.isSome_map]
        exact hv
    ownedPrefix := fun i e hi ho j hj e' hj' => by
      rcases getElem?_append_singleton hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
      · have hj'' : k.entries[j]? = some e' := by
          rwa [List.getElem?_append_left (by omega)] at hj'
        exact h.ownedPrefix i e hi ho j hj e' hj''
      · have hj'' : k.entries[j]? = some e' := by
          rwa [List.getElem?_append_left hj] at hj'
        have hv : k.view.isSome := by
          cases hkv : k.view with
          | none => simp [hkv] at ho
          | some v => rfl
        exact h.viewOwned hv e' (List.mem_of_getElem? hj'')
    modMarksNeedView := h.modMarksNeedView
    sessionNoneNoMod := h.sessionNoneNoMod
    nonRootViewModMark := h.nonRootViewModMark
    marksViewOK := fun mk hmk => by
      have hle := KM.marks_len_le h mk hmk
      obtain ⟨h1, h2⟩ := h.marksViewOK mk hmk
      have htk : ({ k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] }
          : KM).entries.take mk.len = k.entries.take mk.len := htake _ hle
      refine ⟨(ViewOK_congr htk rfl rfl).mpr h1, fun e he' o ho => ?_⟩
      rw [show (k.entries ++ _).take mk.len = _ from htake _ hle] at he'
      exact h2 e he' o ho
    fixedUnrelocated := fun e he' o ho hn r hr fn hfn => by
      rcases List.mem_append.mp he' with he' | he'
      · exact h.fixedUnrelocated e he' o ho hn r hr fn hfn
      · simp only [List.mem_singleton] at he'
        subst he'
        cases hkv : k.view with
        | none => simp [hkv] at ho
        | some v =>
          simp only [hkv, Option.map_some, Option.some.injEq] at ho
          subst ho
          exfalso
          obtain ⟨p, hp, hp1⟩ := KM.artifactOf_isSome_iff.mp hn
          exact hnoMod v hkv p hp hp1
    quotUnique := by
      intro i₁ e₁ h₁ r₁ hr₁ qk fam eqName hk hne
      -- facts about the new row, if `e₁` or `e₂` is the new entry
      have hnewQ : ∀ r ∈ rs, ∀ eq', r.kind = .quotient qk fam eq' →
          ¬ ∃ r' ∈ logical k.toK.entries, ∃ eq'', r'.kind = .quotient qk fam eq'' :=
        fun r hr eq' hk' => ((rowsOf_quot hrows hr hk').2.2.2 hne).2
      rcases getElem?_append_singleton h₁ with ⟨hlt, h₁'⟩ | ⟨rfl, rfl⟩
      · obtain ⟨⟨eQ, heQ, rQ, hrQ, hn, hkQ, how⟩, huniq⟩ :=
          h.quotUnique i₁ e₁ h₁' r₁ hr₁ qk fam eqName hk hne
        refine ⟨⟨eQ, List.mem_append_left _ heQ, rQ, hrQ, hn, hkQ, how⟩, ?_⟩
        intro i₂ e₂ h₂ r₂ hr₂ eq₂ hk₂
        rcases getElem?_append_singleton h₂ with ⟨_, h₂'⟩ | ⟨rfl, rfl⟩
        · exact huniq i₂ e₂ h₂' r₂ hr₂ eq₂ hk₂
        · exact absurd ⟨r₁, quot_row_logical h h₁' hr₁ hk, eqName, hk⟩ (hnewQ r₂ hr₂ eq₂ hk₂)
      · obtain ⟨hrs, _, _, hex⟩ := rowsOf_quot hrows hr₁ hk
        obtain ⟨⟨rQ, hrQ, hrQn, hrQk⟩, hnot⟩ := hex hne
        obtain ⟨eQ, heQ, hrQe⟩ := mem_logical_toK hrQ
        refine ⟨⟨eQ, List.mem_append_left _ heQ, rQ, hrQe, hrQn, hrQk, ?_⟩, ?_⟩
        · change k.view.map (·.module) = eQ.owner
          rw [← hquotv r₁ hr₁ qk fam eqName hk hne, ← hrQn]
          exact KM.ownerOf_of_mem h heQ hrQe
        · intro i₂ e₂ h₂ r₂ hr₂ eq₂ hk₂
          rcases getElem?_append_singleton h₂ with ⟨_, h₂'⟩ | ⟨hi₂, rfl⟩
          · exact absurd ⟨r₂, quot_row_logical h h₂' hr₂ hk₂, eq₂, hk₂⟩ hnot
          · refine ⟨hi₂.symm, ?_⟩
            rw [hrs] at hr₂
            exact (List.mem_singleton.mp hr₂).symm
    spelledVisible := fun i e hi => by
      intro n hn
      rcases getElem?_append_singleton hi with ⟨hlt, hi'⟩ | ⟨rfl, rfl⟩
      · obtain ⟨a, b, c, dv⟩ := h.spelledVisible i e hi' n hn
        refine ⟨a, b, by rw [htoKtake i (Nat.le_of_lt hlt)]; exact c, ?_⟩
        exact (hvis (hallSub i n c)).mpr dv
      · obtain ⟨a, b, c, dv⟩ := hspv n hn
        refine ⟨a, b, ?_, hvisNew n c dv⟩
        rw [htoKtake _ (Nat.le_refl _)]
        simpa [List.take_of_length_le, KM.toK] using c
    depsVisible := fun i e hi => by
      intro n hn
      rcases getElem?_append_singleton hi with ⟨hlt, hi'⟩ | ⟨rfl, rfl⟩
      · obtain ⟨a, dv⟩ := h.depsVisible i e hi' n hn
        refine ⟨by rw [htoKtake i (Nat.le_of_lt hlt)]; exact a, ?_⟩
        rcases a with a | a
        · exact (hvis (hallSub i n a)).mpr dv
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          have hmem : r.name ∈ (allRows k.toK.entries).map (·.name) := by
            rw [allRows_toK]
            exact List.mem_map_of_mem
              (List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? hi', hr⟩)
          exact (hvis hmem).mpr dv
      · rw [htoKtake _ (Nat.le_refl _)]
        rcases hdeps n hn with ⟨a, dv⟩ | a
        · exact ⟨Or.inl (by simpa [List.take_of_length_le, KM.toK] using a), hvisNew n a dv⟩
        · exact ⟨Or.inr a, hvisOwnGen
            { k with entries := k.entries ++ [⟨⟨d, rs, ck, sp⟩, k.view.map (·.module), false⟩] }
            rfl rfl n a⟩
    natLitSafe := fun i e hi hnat nm hnm => by
      rcases getElem?_append_singleton hi with ⟨hlt, hi'⟩ | ⟨rfl, rfl⟩
      · obtain ⟨a, dv⟩ := h.natLitSafe i e hi' hnat nm hnm
        have aAll : nm ∈ (allRows (k.toK.entries.take i)).map (·.name) := by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          exact List.mem_map_of_mem (List.mem_filter.mp hr).1
        refine ⟨?_, (hvis (hallSub i nm aAll)).mpr dv⟩
        change nm ∈ ((allRows _).filter _).map (·.name)
        rw [htoKtake i (Nat.le_of_lt hlt)]; exact a
      · obtain ⟨a, dv⟩ := hnatv hnat nm hnm
        have aAll : nm ∈ (allRows k.toK.entries).map (·.name) := by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          exact List.mem_map_of_mem (List.mem_filter.mp hr).1
        refine ⟨?_, hvisNew nm aAll dv⟩
        change nm ∈ ((allRows _).filter _).map (·.name)
        rw [htoKtake _ (Nat.le_refl _)]
        simpa [allRows, logical, List.take_of_length_le, KM.toK] using a
    strLitSafe := fun i e hi hstr nm hnm => by
      rcases getElem?_append_singleton hi with ⟨hlt, hi'⟩ | ⟨rfl, rfl⟩
      · obtain ⟨a, dv⟩ := h.strLitSafe i e hi' hstr nm hnm
        have aAll : nm ∈ (allRows (k.toK.entries.take i)).map (·.name) := by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          exact List.mem_map_of_mem (List.mem_filter.mp hr).1
        refine ⟨?_, (hvis (hallSub i nm aAll)).mpr dv⟩
        change nm ∈ ((allRows _).filter _).map (·.name)
        rw [htoKtake i (Nat.le_of_lt hlt)]; exact a
      · obtain ⟨a, dv⟩ := hstrv hstr nm hnm
        have aAll : nm ∈ (allRows k.toK.entries).map (·.name) := by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          exact List.mem_map_of_mem (List.mem_filter.mp hr).1
        refine ⟨?_, hvisNew nm aAll dv⟩
        change nm ∈ ((allRows _).filter _).map (·.name)
        rw [htoKtake _ (Nat.le_refl _)]
        simpa [allRows, logical, List.take_of_length_le, KM.toK] using a }

/-- `KM.Inv` is preserved by truncating to an open mark `mk` (shared by `rollback`,
`rollbackModule`, and `commitModuleRefused`).
Proof idea: `base` from 1a rollback; `ArtifactsClosed.drop` for `artifactsClosed`;
`h.marksViewOK mk` restores `viewOK` and `ownersClosed`; earlier entries' `ownerOf` and
`closureOfAt` are unchanged by truncating newer entries/artifacts. -/
theorem KM.inv_truncate {k : KM} {mk : Mark} {ms : List Mark}
    (h : KM.Inv k) (hsuf : ∃ pre, k.marks = pre ++ mk :: ms)
    (hpaired : MarksPaired ms)
    (hvm : mk.view.isSome → ∃ m' ∈ ms, m'.view = none)
    (hnone : mk.view = none → ∀ m ∈ ms, m.kind = .session)
    (hsess : ∀ (i : Nat) (m : Mark), ms[i]? = some m →
      m.kind = .session → m.view = none → ∀ m' ∈ ms.drop (i + 1), m'.kind = .session)
    (hnrm : k.isRoot = false → mk.view.isSome → ∃ m' ∈ ms, m'.kind = .modInner) :
    KM.Inv { k with
      entries := k.entries.take mk.len
      marks := ms
      artifacts := k.artifactsAt mk.artLen
      view := mk.view
      masked := mk.masked
      failed := false } := by
  obtain ⟨pre, hmarks⟩ := hsuf
  have hmk : mk ∈ k.marks := by rw [hmarks]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hms : ∀ m ∈ ms, m ∈ k.marks := fun m hm => by
    rw [hmarks]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  have hL : mk.len ≤ k.entries.length := KM.marks_len_le h mk hmk
  have hA : mk.artLen ≤ k.artifacts.length := (h.marksArtLen.2 mk hmk).1
  have hATs : ∀ p ∈ k.artifactsAt mk.artLen, p.2.1 ≤ mk.len := (h.marksArtLen.2 mk hmk).2
  have hpw := h.base.marks.1
  simp only [KM.toK, hmarks, List.map_append, List.map_cons, List.pairwise_append,
    List.pairwise_cons] at hpw
  have hmsLe : ∀ m ∈ ms, m.len ≤ mk.len := fun m hm => hpw.2.1.1 m.len (List.mem_map_of_mem hm)
  have hmsPw : (ms.map (·.len)).Pairwise (· ≥ ·) := hpw.2.1.2
  have hpwA := h.marksArtLen.1
  simp only [hmarks, List.map_append, List.map_cons, List.pairwise_append,
    List.pairwise_cons] at hpwA
  have hmsArtLe : ∀ m ∈ ms, m.artLen ≤ mk.artLen := fun m hm =>
    hpwA.2.1.1 m.artLen (List.mem_map_of_mem hm)
  have hmsArtPw : (ms.map (·.artLen)).Pairwise (· ≥ ·) := hpwA.2.1.2
  have hidxMk : k.marks[pre.length]? = some mk := by rw [hmarks]; simp
  have hidxMs : ∀ j, k.marks[pre.length + (j + 1)]? = ms[j]? := by
    intro j
    rw [hmarks, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_cons_succ]
  have htakeMs : ∀ j, k.marks.take (pre.length + (j + 1)) = pre ++ mk :: ms.take j := by
    intro j
    rw [hmarks, List.take_append, List.take_of_length_le (by omega)]
    simp
  have hmkViewEq : mk.view.isSome → mk.view = k.view := fun hs =>
    (h.marksView pre.length mk hidxMk hs).1
  have hnd : ((k.entries.flatMap (·.rows)).map (·.name)).Nodup := by
    simpa [allRows_toK] using KM.allRows_names_nodup h
  have hcl := h.artifactsClosed
  have hmono := h.artifactsMono.1
  have hkeys := h.artifactsNodup.1
  have hmkOK := h.marksViewOK mk hmk
  have hsubArt : ∀ p ∈ k.artifactsAt mk.artLen, p ∈ k.artifacts :=
    fun p hp => List.mem_of_mem_drop hp
  have hAtLen : (k.artifactsAt mk.artLen).length = mk.artLen := KM.artifactsAt_length hA
  let kT : KM := { k with
    entries := k.entries.take mk.len
    marks := ms
    artifacts := k.artifactsAt mk.artLen
    view := mk.view
    masked := mk.masked
    failed := false }
  have hAtDrop : ∀ a, a ≤ mk.artLen → kT.artifactsAt a = k.artifactsAt a :=
    fun a ha => KM.artifactsAt_drop_of_le hA ha
  have htakeE : ∀ b, b ≤ mk.len → kT.entries.take b = k.entries.take b := by
    intro b hb
    change (k.entries.take mk.len).take b = _
    rw [List.take_take, Nat.min_eq_left hb]
  have htoK : ∀ i, i ≤ mk.len → kT.toK.entries.take i = k.toK.entries.take i := by
    intro i hi
    change ((k.entries.take mk.len).map (·.toEntry)).take i = (k.entries.map (·.toEntry)).take i
    rw [← List.map_take, ← List.map_take, List.take_take, Nat.min_eq_left hi]
  -- closures of owners of surviving entries survive truncation
  have hcloT : ∀ e ∈ k.entries.take mk.len, ∀ o, e.owner = some o →
      ∀ ow, ow ∈ closureOfAt k o → ow ∈ closureOfAt kT o := by
    intro e he o ho ow hw
    rcases hmkOK.2 e he o ho with ⟨p, hp, hp1⟩ | hmo
    · have hnokv : ∀ v, k.view = some v → v.module ≠ o := fun v hv hvo => by
        have hvok := h.viewOK
        rw [hv] at hvok
        exact hvok.2.2.1 p (by simpa [KM.artifactsAt_self] using hsubArt p hp) (hp1.trans hvo.symm)
      have hnokv' : ∀ v, mk.view = some v → v.module ≠ o := fun v hv hvo => by
        have hvok := hmkOK.1
        rw [hv] at hvok
        exact hvok.2.2.1 p hp (hp1.trans hvo.symm)
      have hclk : closureOfAt k o = closureReach k.artifacts ([o]) := by
        rcases Option.eq_none_or_eq_some k.view with hkv | ⟨v, hkv⟩
        · exact closureOfAt_of_view_none hkv o
        · rw [closureOfAt_of_view_some hkv, ite_eq_right (hnokv v hkv)]
      have hclk' : closureOfAt kT o = closureReach (k.artifactsAt mk.artLen) ([o]) := by
        rcases Option.eq_none_or_eq_some mk.view with hkv | ⟨v, hkv⟩
        · exact closureOfAt_of_view_none (k := kT) hkv o
        · rw [closureOfAt_of_view_some (k := kT) hkv, ite_eq_right (hnokv' v hkv)]
      rw [hclk] at hw
      rw [hclk']
      obtain ⟨o', ts, art⟩ := p
      simp only at hp1
      subst hp1
      exact closureReach_drop_of_mem hcl hkeys hp ow hw
    · obtain ⟨v, hv⟩ : ∃ v, mk.view = some v := by
        rcases Option.eq_none_or_eq_some mk.view with hmv | hmv
        · rw [hmv] at hmo; cases hmo
        · exact hmv
      have hvo : v.module = o := by rw [hv] at hmo; simpa using hmo
      have hkv : k.view = some v := (hmkViewEq (by rw [hv]; rfl)).symm.trans hv
      rw [closureOfAt_of_view_some hkv, ite_eq_left hvo] at hw
      rw [closureOfAt_of_view_some (k := kT) hv, ite_eq_left hvo]
      exact hw
  have hvisT : ∀ (i : Nat) (e : MEntry), k.entries[i]? = some e → i < mk.len → ∀ n,
      (n ∈ (allRows (k.toK.entries.take i)).map (·.name) ∨ n ∈ e.rows.map (·.name)) →
      VisibleAt k e.owner n → VisibleAt kT e.owner n := by
    intro i e he hiL n hn hvis
    have heT : e ∈ k.entries.take mk.len :=
      List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt hiL]; exact he⟩
    have hnKone : n ∈ (allRows kT.toK.entries).map (·.name) := by
      rw [allRows_toK]
      rcases hn with hn | hn
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp hr
        obtain ⟨me, _, j, hj, hji, rfl⟩ := mem_toK_take he'
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨me,
          List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_take_of_lt (by omega)]; exact hj⟩,
          hre'⟩)
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, heT, hr⟩)
    have hown : kT.ownerOf n = k.ownerOf n :=
      (KM.ownerOf_append_of_mem (k := kT) (k' := k) (new := k.entries.drop mk.len)
        (List.take_append_drop _ _).symm hnKone).symm
    cases ho : e.owner with
    | none => trivial
    | some o =>
      rw [ho] at hvis
      refine VisibleAt_some_iff.mpr fun ow how => ?_
      rw [hown] at how
      exact hcloT e heT o ho ow (VisibleAt_some_iff.mp hvis ow how)
  exact {
    base := by
      have := inv_take_marks h.base (L := mk.len) (by simpa [KM.toK] using hL) false hmsPw
        (by simpa using hmsLe)
      simpa [KM.toK, List.map_take] using this
    marksPaired := hpaired
    rootNoModMarks := fun hr m hm => h.rootNoModMarks hr m (hms m hm)
    nativesNodup := h.nativesNodup
    artifactsMono := ⟨hmono.sublist ((KM.artifactsAt_sublist k mk.artLen).map _), fun p hp => by
      change p.2.1 ≤ (k.entries.take mk.len).length
      rw [List.length_take, Nat.min_eq_left hL]
      exact hATs p hp⟩
    artifactsNodup := ⟨((KM.artifactsAt_sublist k mk.artLen).map _).nodup h.artifactsNodup.1,
      ((KM.artifactsAt_sublist k mk.artLen).map _).nodup h.artifactsNodup.2.1,
      fun p hp => h.artifactsNodup.2.2 p (hsubArt p hp)⟩
    artifactsClosed := hcl.drop _
    artifactRows := fun p hp => by
      have hts : p.2.1 ≤ mk.len := hATs p hp
      obtain ⟨h1, h2⟩ := h.artifactRows p (hsubArt p hp)
      refine ⟨by rw [htakeE _ hts]; exact h1, fun i e hle hi => ?_⟩
      exact h2 i e hle (getElem?_take_some hi).2
    ownersClosed := fun e he o ho => by
      rcases hmkOK.2 e he o ho with ⟨p, hp, hp1⟩ | hmo
      · exact Or.inl (KM.artifactOf_isSome_iff.mpr ⟨p, hp, hp1⟩)
      · exact Or.inr hmo
    viewOK := by
      change ViewOK kT (k.entries.take mk.len).length (k.artifactsAt mk.artLen).length mk.view mk.masked
      rw [List.length_take, Nat.min_eq_left hL, hAtLen]
      exact ViewOK_sub (htakeE _ le_rfl) rfl (hAtDrop _ le_rfl) hmkOK.1
    marksArtLen := ⟨hmsArtPw, fun m hm => ⟨by rw [hAtLen]; exact hmsArtLe m hm, fun p hp => by
      rw [hAtDrop m.artLen (hmsArtLe m hm)] at hp
      exact (h.marksArtLen.2 m (hms m hm)).2 p hp⟩⟩
    viewNeedsMark := hvm
    marksView := fun i m hi hs => by
      obtain ⟨_, hall⟩ := h.marksView (pre.length + (i + 1)) m (by rw [hidxMs]; exact hi) hs
      rw [htakeMs] at hall
      refine ⟨(hall mk (List.mem_append_right _ (List.mem_cons_self ..))).2.symm,
        fun m' hm' => hall m' (List.mem_append_right _ (List.mem_cons_of_mem _ hm'))⟩
    rootOwned := fun hr e he => h.rootOwned hr e (List.mem_of_mem_take he)
    viewOwned := fun hv e he => by
      have hkv : k.view.isSome := by rw [← hmkViewEq hv]; exact hv
      exact h.viewOwned hkv e (List.mem_of_mem_take he)
    ownedPrefix := fun i e hi ho j hj e' hj' => by
      obtain ⟨_, hi'⟩ := getElem?_take_some hi
      obtain ⟨_, hj''⟩ := getElem?_take_some hj'
      exact h.ownedPrefix i e hi' ho j hj e' hj''
    modMarksNeedView := hnone
    sessionNoneNoMod := hsess
    nonRootViewModMark := hnrm
    marksViewOK := fun m hm => by
      have hle := hmsLe m hm
      have hAle := hmsArtLe m hm
      obtain ⟨h1, h2⟩ := h.marksViewOK m (hms m hm)
      refine ⟨ViewOK_sub (htakeE _ hle) rfl (hAtDrop m.artLen hAle) h1, fun e he o ho => ?_⟩
      rw [htakeE _ hle] at he
      rw [hAtDrop m.artLen hAle]
      exact h2 e he o ho
    fixedUnrelocated := fun e he o ho hn r hr fn hfn => by
      obtain ⟨p, hp, hp1⟩ := KM.artifactOf_isSome_iff.mp hn
      exact h.fixedUnrelocated e (List.mem_of_mem_take he) o ho
        (KM.artifactOf_isSome_iff.mpr ⟨p, hsubArt p hp, hp1⟩) r hr fn hfn
    quotUnique := fun i₁ e₁ h₁ r₁ hr₁ qk fam eqName hk hne => by
      obtain ⟨hlt, h₁'⟩ := getElem?_take_some (n := mk.len) (L := k.entries) h₁
      obtain ⟨⟨eQ, heQ, rQ, hrQ, hn, hkQ, how⟩, huniq⟩ :=
        h.quotUnique i₁ e₁ h₁' r₁ hr₁ qk fam eqName hk hne
      obtain ⟨_, _, _, hex⟩ := rowsOf_quot (h.base.rows i₁ _ (KM.toK_getElem? h₁')) hr₁ hk
      obtain ⟨⟨rQ', hrQ', hrQ'n, _⟩, _⟩ := hex hne
      obtain ⟨e', he', hre'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hrQ').1
      obtain ⟨me, hme, j, hj, hji, rfl⟩ := mem_toK_take he'
      have heq : me = eQ := entry_eq_of_names_nodup hnd hme heQ hre' hrQ (hrQ'n.trans hn.symm)
      subst heq
      refine ⟨⟨me, ?_, rQ, hrQ, hn, hkQ, how⟩, fun i₂ e₂ h₂ r₂ hr₂ eq₂ hk₂ => ?_⟩
      · exact List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_take_of_lt (by omega)]; exact hj⟩
      · exact huniq i₂ e₂ (getElem?_take_some (n := mk.len) (L := k.entries) h₂).2 r₂ hr₂ eq₂ hk₂
    spelledVisible := fun i e hi => by
      obtain ⟨hiL, hi'⟩ := getElem?_take_some (n := mk.len) (L := k.entries) hi
      intro n hn
      obtain ⟨a, b, c, dv⟩ := h.spelledVisible i e hi' n hn
      exact ⟨a, b, by rw [htoK i (Nat.le_of_lt hiL)]; exact c,
        hvisT i e hi' hiL n (Or.inl c) dv⟩
    depsVisible := fun i e hi => by
      obtain ⟨hiL, hi'⟩ := getElem?_take_some (n := mk.len) (L := k.entries) hi
      intro n hn
      obtain ⟨a, dv⟩ := h.depsVisible i e hi' n hn
      exact ⟨by rw [htoK i (Nat.le_of_lt hiL)]; exact a, hvisT i e hi' hiL n a dv⟩
    natLitSafe := fun i e hi hnat nm hnm => by
      obtain ⟨hiL, hi'⟩ := getElem?_take_some (n := mk.len) (L := k.entries) hi
      obtain ⟨a, dv⟩ := h.natLitSafe i e hi' hnat nm hnm
      have aAll : nm ∈ (allRows (k.toK.entries.take i)).map (·.name) := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
        exact List.mem_map_of_mem (List.mem_filter.mp hr).1
      exact ⟨by change nm ∈ (logical (kT.toK.entries.take i)).map (·.name); rw [htoK i (Nat.le_of_lt hiL)]; exact a,
        hvisT i e hi' hiL nm (Or.inl aAll) dv⟩
    strLitSafe := fun i e hi hstr nm hnm => by
      obtain ⟨hiL, hi'⟩ := getElem?_take_some (n := mk.len) (L := k.entries) hi
      obtain ⟨a, dv⟩ := h.strLitSafe i e hi' hstr nm hnm
      have aAll : nm ∈ (allRows (k.toK.entries.take i)).map (·.name) := by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
        exact List.mem_map_of_mem (List.mem_filter.mp hr).1
      exact ⟨by change nm ∈ (logical (kT.toK.entries.take i)).map (·.name); rw [htoK i (Nat.le_of_lt hiL)]; exact a,
        hvisT i e hi' hiL nm (Or.inl aAll) dv⟩ }

/-- `KM.Inv` is preserved by `beginModule`.
Proof idea: `inv_flushed` first; `MarksPaired.modPair` (all existing marks are `.session` since
`k.view = none` — wait: if an earlier mark were `modInner`, `h.viewOK` and `h.marksPaired` give
a contradiction via `k.view = none` once `h.marksViewOK` holds, or directly since `k.view = none`);
`closureOf k M` is closed by `closureReach_closed`; `maskOf` produces valid `MaskedDef` entries
by `ValidMask`. -/
theorem KM.inv_beginModule {k : KM} {M : ModuleArg}
    (h : KM.Inv k) (hroot : k.isRoot = false) (hview : k.view = none) (hno : NoUnowned k)
    (himp : ImportsInstalled k M)
    (hmask : ValidMask k.flushed (closureOf' k (M.imports.map Prod.fst)) M.partialAxioms)
    (hf : k.toK.FlushOK) :
    KM.Inv { k.flushed with
      marks := ⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩ ::
               ⟨k.entries.length, k.artifacts.length, .modOuter, k.view, k.masked⟩ :: k.marks
      view := some ⟨M.index, closureOf k M, false⟩
      masked := maskOf k.flushed M.partialAxioms } := by
  have hfl := KM.inv_flushed h hf
  have hmasked : k.masked = [] := by
    have := h.viewOK
    rw [hview] at this
    exact this
  have hallNone : ∀ m ∈ k.marks, m.view = none := by
    intro m hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rcases Option.eq_none_or_eq_some m.view with hn | ⟨v, hv⟩
    · exact hn
    · have := (h.marksView i m hi (by rw [hv]; rfl)).1
      rw [hv, hview] at this
      cases this
  have hallSess := h.modMarksNeedView hview
  have hnoIdx : ∀ p ∈ k.artifacts, p.1 ≠ M.index := fun p hp hpe => by
    have hs : (k.artifactOf M.index).isSome := KM.artifactOf_isSome_iff.mpr ⟨p, hp, hpe⟩
    rw [himp.2.1] at hs
    cases hs
  have hownArt : ∀ e ∈ k.flushed.entries, ∀ o, e.owner = some o → ∃ p ∈ k.artifacts, p.1 = o := by
    intro e he o ho
    rcases hfl.ownersClosed e he o ho with h1 | h1
    · exact KM.artifactOf_isSome_iff.mp h1
    · change k.view.map (·.module) = some o at h1
      rw [hview] at h1
      cases h1
  have hcloEq : ∀ o, (∃ p ∈ k.artifacts, p.1 = o) →
      ∀ ow, ow ∈ closureOfAt k.flushed o → ow ∈ closureOfAt ({ k.flushed with marks := ⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩ :: ⟨k.entries.length, k.artifacts.length, .modOuter, k.view, k.masked⟩ :: k.marks, view := some ⟨M.index, closureOf k M, false⟩, masked := maskOf k.flushed M.partialAxioms } : KM) o := by
    intro o ho ow hw
    have hne : M.index ≠ o := fun heq => by
      obtain ⟨p, hp, hp1⟩ := ho
      exact hnoIdx p hp (hp1.trans heq.symm)
    rw [closureOfAt_of_view_none (k := k.flushed) hview] at hw
    rw [closureOfAt_of_view_some (k := ({ k.flushed with marks := ⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩ :: ⟨k.entries.length, k.artifacts.length, .modOuter, k.view, k.masked⟩ :: k.marks, view := some ⟨M.index, closureOf k M, false⟩, masked := maskOf k.flushed M.partialAxioms } : KM)) rfl, ite_eq_right hne]
    exact hw
  have hvis : ∀ e ∈ k.flushed.entries, ∀ n,
      VisibleAt k.flushed e.owner n → VisibleAt ({ k.flushed with marks := ⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩ :: ⟨k.entries.length, k.artifacts.length, .modOuter, k.view, k.masked⟩ :: k.marks, view := some ⟨M.index, closureOf k M, false⟩, masked := maskOf k.flushed M.partialAxioms } : KM) e.owner n := fun e he n =>
    VisibleAt_mono rfl (fun o ow ho hw => hcloEq o (hownArt e he o ho) ow hw)
  have hlenF : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hmarksLe : ∀ a ∈ k.marks.map (·.len), k.entries.length ≥ a := fun a ha => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    exact KM.marks_len_le h m hm
  have hmarksArtLe : ∀ a ∈ k.marks.map (·.artLen), k.artifacts.length ≥ a := fun a ha => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    exact (h.marksArtLen.2 m hm).1
  exact {
    base := by
      refine ⟨hfl.base.rows, hfl.base.checks, hfl.base.spelled, hfl.base.refsInCone, ?_, ?_⟩
      · simp only [KM.toK, List.map_cons, List.pairwise_cons, List.mem_cons]
        refine ⟨?_, hmarksLe, by simpa [KM.toK] using h.base.marks.1⟩
        rintro a (rfl | ha)
        · exact le_refl _
        · exact hmarksLe a ha
      · intro a ha
        simp only [KM.toK, List.map_cons, List.mem_cons, List.length_map] at ha ⊢
        rw [hlenF]
        rcases ha with rfl | rfl | ha
        · exact le_refl _
        · exact le_refl _
        · exact hmarksLe a ha
    marksPaired := .modPair rfl rfl rfl hview hview hmasked hmasked hallSess h.marksPaired
    rootNoModMarks := fun hr => by
      change k.isRoot = true at hr
      rw [hroot] at hr
      cases hr
    nativesNodup := hfl.nativesNodup
    artifactsMono := hfl.artifactsMono
    artifactsNodup := hfl.artifactsNodup
    artifactsClosed := hfl.artifactsClosed
    artifactRows := hfl.artifactRows
    ownersClosed := fun e he o ho => Or.inl (KM.artifactOf_isSome_iff.mpr (hownArt e he o ho))
    viewOK := by
      refine ⟨hroot.symm, List.mem_cons_self .., fun p hp => hnoIdx p (by simpa [KM.artifactsAt, KM.flushed] using hp), ?_, ?_⟩
      · intro o ho hne
        have ho' : o ∈ closureReach k.artifacts (M.imports.map Prod.fst) := by
          rcases List.mem_cons.mp ho with rfl | ho
          · exact absurd rfl hne
          · exact ho
        obtain ⟨⟨o', ts, art⟩, hp, hp1⟩ : ∃ p ∈ k.artifacts, p.1 = o := by
          rcases mem_closureReach_seeds h.artifactsClosed ho' with hs | hs
          · obtain ⟨⟨i, d⟩, hi, rfl⟩ := List.mem_map.mp hs
            obtain ⟨art, hart, _⟩ := himp.2.2 (i, d) hi
            exact KM.artifactOf_isSome_iff.mp (by rw [hart]; rfl)
          · exact hs
        simp only at hp1
        subst hp1
        refine ⟨(o', ts, art), by simpa [KM.artifactsAt, KM.flushed] using hp, rfl, ?_⟩
        intro d hd
        exact List.mem_cons_of_mem _ (closureReach_closed ho' hp hd)
      · intro m hm
        obtain ⟨p, hp, hfind, hname⟩ := maskOf_mem hm
        obtain ⟨_, _, r, hr, hpart, hunsafe⟩ := hmask.2 p hp
        rw [hfind] at hr
        cases hr
        refine ⟨m.original, ?_, rfl, hpart, hunsafe⟩
        rw [hname]
        simpa [List.take_length, KM.toK] using hfind
    marksArtLen := by
      refine ⟨?_, fun mk hmk => ?_⟩
      · simp only [List.map_cons, List.pairwise_cons, List.mem_cons]
        refine ⟨?_, hmarksArtLe, h.marksArtLen.1⟩
        rintro a (rfl | ha)
        · exact le_refl _
        · exact hmarksArtLe a ha
      · simp only [List.mem_cons] at hmk
        rcases hmk with rfl | rfl | hmk
        · exact ⟨le_refl _, fun p hp => h.artifactsMono.2 p (by simpa [KM.artifactsAt, KM.flushed] using hp)⟩
        · exact ⟨le_refl _, fun p hp => h.artifactsMono.2 p (by simpa [KM.artifactsAt, KM.flushed] using hp)⟩
        · exact h.marksArtLen.2 mk hmk
    viewNeedsMark := fun _ => ⟨_, List.mem_cons_self .., hview⟩
    marksView := fun i mk hi hs => by
      exfalso
      have hmk : mk ∈ ({ k.flushed with marks := ⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩ :: ⟨k.entries.length, k.artifacts.length, .modOuter, k.view, k.masked⟩ :: k.marks, view := some ⟨M.index, closureOf k M, false⟩, masked := maskOf k.flushed M.partialAxioms } : KM).marks := List.mem_of_getElem? hi
      simp only [List.mem_cons] at hmk
      rcases hmk with rfl | rfl | hmk
      · rw [hview] at hs; cases hs
      · rw [hview] at hs; cases hs
      · rw [hallNone mk hmk] at hs; cases hs
    rootOwned := fun hr => by
      change k.isRoot = true at hr
      rw [hroot] at hr
      cases hr
    viewOwned := fun _ e he => by
      simp only [KM.flushed, List.mem_map] at he
      obtain ⟨e₀, h₀, rfl⟩ := he
      exact hno e₀ h₀
    ownedPrefix := hfl.ownedPrefix
    modMarksNeedView := fun hv => by cases hv
    sessionNoneNoMod := fun i mk hi hk hv m' hm' => by
      match i, hi with
      | 0, hi =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        cases hk
      | 1, hi =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        cases hk
      | j + 2, _ =>
        simp only [List.drop_succ_cons] at hm'
        exact hallSess m' (List.mem_of_mem_drop hm')
    nonRootViewModMark := fun _ _ => ⟨⟨k.entries.length, k.artifacts.length, .modInner, k.view, k.masked⟩, List.mem_cons_self .., rfl⟩
    marksViewOK := fun mk hmk => by
      simp only [List.mem_cons] at hmk
      rcases hmk with rfl | rfl | hmk
      · refine ⟨by simp only [hview]; exact hmasked, fun e he o ho => Or.inl ?_⟩
        obtain ⟨⟨o', ts, art⟩, hp, hp1⟩ := hownArt e (List.mem_of_mem_take he) o ho
        exact ⟨(o', ts, art), by simpa [KM.artifactsAt, KM.flushed] using hp, hp1⟩
      · refine ⟨by simp only [hview]; exact hmasked, fun e he o ho => Or.inl ?_⟩
        obtain ⟨⟨o', ts, art⟩, hp, hp1⟩ := hownArt e (List.mem_of_mem_take he) o ho
        exact ⟨(o', ts, art), by simpa [KM.artifactsAt, KM.flushed] using hp, hp1⟩
      · exact hfl.marksViewOK mk hmk
    fixedUnrelocated := hfl.fixedUnrelocated
    quotUnique := hfl.quotUnique
    spelledVisible := fun i e hi n hn => by
      obtain ⟨a, b, c, dv⟩ := hfl.spelledVisible i e hi n hn
      exact ⟨a, b, c, hvis e (List.mem_of_getElem? hi) n dv⟩
    depsVisible := fun i e hi n hn => by
      obtain ⟨a, dv⟩ := hfl.depsVisible i e hi n hn
      exact ⟨a, hvis e (List.mem_of_getElem? hi) n dv⟩
    natLitSafe := fun i e hi hnat nm hnm => by
      obtain ⟨a, dv⟩ := hfl.natLitSafe i e hi hnat nm hnm
      exact ⟨a, hvis e (List.mem_of_getElem? hi) nm dv⟩
    strLitSafe := fun i e hi hstr nm hnm => by
      obtain ⟨a, dv⟩ := hfl.strLitSafe i e hi hstr nm hnm
      exact ⟨a, hvis e (List.mem_of_getElem? hi) nm dv⟩ }

/-- `KM.Inv` is preserved by `commitModule`.
Proof idea: `inv_flushed` first; `h.marksPaired` gives `mOut.view = none`, `mOut.masked = []`, and
`MarksPaired ms`; `SectionOf` gives `RefsInstalled` so `ArtifactsClosed.cons` and `artifactsNodup`
hold; `hclos` ensures `closureOfAt k' M.index` has the same membership as `v.closure`, preserving
`spelledVisible` and `depsVisible`. -/
theorem KM.inv_commitModule {k : KM} {M : ModuleArg} {prov : Provenance} {v : View}
    {mIn mOut : Mark} {ms : List Mark} {σ : ASection} {hhash : Digest}
    (h : KM.Inv k) (hv : k.view = some v) (hvm : v.module = M.index)
    (hclos : ∀ o, o ∈ v.closure ↔ o ∈ closureOf k M) (hf : k.toK.FlushOK)
    (hm : k.marks = mIn :: mOut :: ms) (hIn : mIn.kind = .modInner)
    (hcopy : ∀ e ∈ k.entries, e.owner = some M.index →
      ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name)
    (hsec : SectionOf k.flushed M σ) :
    KM.Inv { k.flushed with
      marks := ms
      view := mOut.view
      masked := mOut.masked
      artifacts := (M.index, k.entries.length,
        ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst,
          rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } := by
  have hfl := KM.inv_flushed h hf
  have hpaired := h.marksPaired
  rw [hm] at hpaired
  obtain ⟨hOv, hOm, hmsSess, hmsP⟩ : mOut.view = none ∧ mOut.masked = [] ∧
      (∀ m ∈ ms, m.kind = .session) ∧ MarksPaired ms := by
    cases hpaired with
    | session hk _ => rw [hIn] at hk; cases hk
    | modPair _ _ _ _ h5 _ h7 h8 h9 => exact ⟨h5, h7, h8, h9⟩
  have hroot : k.isRoot = false := by
    cases hr : k.isRoot with
    | false => rfl
    | true =>
      have := h.rootNoModMarks hr mIn (by rw [hm]; exact List.mem_cons_self ..)
      rw [hIn] at this
      cases this
  have hmsMem : ∀ m ∈ ms, m ∈ k.marks := fun m hm' => by
    rw [hm]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')
  have hmsNone : ∀ m ∈ ms, m.view = none := by
    intro m hm'
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm'
    rcases Option.eq_none_or_eq_some m.view with hn | ⟨w, hw⟩
    · exact hn
    · exfalso
      have hj' : k.marks[j + 2]? = some m := by rw [hm]; simpa using hj
      have := (h.marksView (j + 2) m hj' (by rw [hw]; rfl)).2 mIn
        (by rw [hm]; simp)
      rw [hIn] at this
      cases this.1
  have hrefs := hsec.1
  have hvok := h.viewOK
  rw [hv] at hvok
  have hnoIdx : ∀ p ∈ k.artifacts, p.1 ≠ M.index := fun p hp hpe =>
    hvok.2.2.1 p (by simpa [KM.artifactsAt_self] using hp) (hpe.trans hvm.symm)
  have hlenF : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hcl3 : ∀ o ow, ow ∈ closureOfAt k.flushed o → ow ∈ closureOfAt ({ k.flushed with marks := ms, view := mOut.view, masked := mOut.masked, artifacts := (M.index, k.entries.length, ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst, rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } : KM) o := by
    intro o ow hw
    rw [closureOfAt_of_view_none (k := ({ k.flushed with marks := ms, view := mOut.view, masked := mOut.masked, artifacts := (M.index, k.entries.length, ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst, rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } : KM)) hOv]
    rw [closureOfAt_of_view_some (k := k.flushed) hv] at hw
    by_cases ho : v.module = o
    · rw [ite_eq_left ho] at hw
      rw [← ho, hvm]
      exact closureOf_sub_cons rfl ow ((hclos ow).mp hw)
    · rw [ite_eq_right ho] at hw
      exact closureReach_mono_arts (fun p hp => List.mem_cons_of_mem _ hp) ow hw
  have hvis : ∀ e ∈ k.flushed.entries, ∀ n,
      VisibleAt k.flushed e.owner n → VisibleAt ({ k.flushed with marks := ms, view := mOut.view, masked := mOut.masked, artifacts := (M.index, k.entries.length, ⟨M.name, hhash, M.toolchain, prov, M.imports.map Prod.fst, rowNamesOf (k.flushed.entries.filter (·.owner == some M.index))⟩) :: k.artifacts } : KM) e.owner n := fun e _ n =>
    VisibleAt_mono rfl (fun o ow _ hw => hcl3 o ow hw)
  have hpwM := h.base.marks.1
  simp only [KM.toK, hm, List.map_cons, List.pairwise_cons] at hpwM
  exact {
    base := by
      refine ⟨hfl.base.rows, hfl.base.checks, hfl.base.spelled, hfl.base.refsInCone, hpwM.2.2, ?_⟩
      intro a ha
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp ha
      simp only [KM.toK, List.length_map]
      rw [hlenF]
      exact KM.marks_len_le h m (hmsMem m hm')
    marksPaired := hmsP
    rootNoModMarks := fun _ m hm' => hmsSess m hm'
    nativesNodup := h.nativesNodup
    artifactsMono := ⟨List.Pairwise.cons (fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact h.artifactsMono.2 p hp) h.artifactsMono.1,
      fun p hp => by
        change p.2.1 ≤ k.flushed.entries.length
        rw [hlenF]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact le_refl _
        · exact h.artifactsMono.2 p hp⟩
    artifactsNodup := ⟨List.nodup_cons.mpr ⟨fun hmem => by
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          exact hnoIdx p hp hpe, h.artifactsNodup.1⟩,
      List.nodup_cons.mpr ⟨fun hmem => by
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          have h1 := h.artifactsNodup.2.2 p hp
          rw [hpe, ← hrefs.1] at h1
          have h2 : k.nativeNameOf M.index = some σ.name := by rw [hrefs.1]; exact hrefs.2.1
          exact hnoIdx p hp (KM.nativeNameOf_inj h.nativesNodup.2.1 h1 h2), h.artifactsNodup.2.1⟩,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hrefs.2.1
        · exact h.artifactsNodup.2.2 p hp⟩
    artifactsClosed := .cons (fun d hd => by
        obtain ⟨imp, himp, rfl⟩ := List.mem_map.mp hd
        obtain ⟨dir, art, hart, _, _, _, htc⟩ := forall₂_exists_left hrefs.2.2.2.1 imp himp
        unfold KM.artifactOf at hart
        cases hf : k.flushed.artifacts.find? (fun p => p.1 == imp.1) with
        | none => rw [hf] at hart; cases hart
        | some p =>
          rw [hf] at hart
          have hpArt : p.2.2 = art := Option.some.inj hart
          exact ⟨p, List.mem_of_find?_eq_some hf,
            beq_iff_eq.mp (by simpa using List.find?_some hf),
            (congrArg Installed.toolchain hpArt).trans htc⟩)
      h.artifactsClosed
    artifactRows := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨?_, fun i e hle hi => ?_⟩
        · change rowNamesOf (k.flushed.entries.filter _) =
            rowNamesOf ((k.flushed.entries.take k.entries.length).filter _)
          rw [List.take_of_length_le (by rw [hlenF])]
        · exfalso
          have : k.flushed.entries.length ≤ i := by rw [hlenF]; exact hle
          rw [List.getElem?_eq_none this] at hi
          cases hi
      · exact hfl.artifactRows p hp
    ownersClosed := fun e he o ho => by
      rcases hfl.ownersClosed e he o ho with h1 | h1
      · obtain ⟨p, hp, hp1⟩ := KM.artifactOf_isSome_iff.mp h1
        exact Or.inl (KM.artifactOf_isSome_iff.mpr ⟨p, List.mem_cons_of_mem _ hp, hp1⟩)
      · change k.view.map (·.module) = some o at h1
        rw [hv] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        exact Or.inl (KM.artifactOf_isSome_iff.mpr ⟨_, List.mem_cons_self .., hvm.symm.trans h1⟩)
    viewOK := by
      simp only [hOv]
      exact hOm
    marksArtLen := by
      have hpwA := h.marksArtLen.1
      simp only [hm, List.map_cons, List.pairwise_cons] at hpwA
      refine ⟨hpwA.2.2, fun m hm' => ?_⟩
      have hma := h.marksArtLen.2 m (hmsMem m hm')
      refine ⟨Nat.le_succ_of_le hma.1, fun p hp => ?_⟩
      change p ∈ KM.artifactsAt { k.flushed with artifacts := _ :: k.flushed.artifacts } m.artLen at hp
      rw [KM.artifactsAt_cons_of_le (k := k.flushed) hma.1] at hp
      exact hma.2 p hp
    viewNeedsMark := fun hs => by
      change mOut.view.isSome = true at hs
      rw [hOv] at hs
      cases hs
    marksView := fun i mk hi hs => by
      exfalso
      rw [hmsNone mk (List.mem_of_getElem? hi)] at hs
      cases hs
    rootOwned := fun hr => by
      change k.isRoot = true at hr
      rw [hroot] at hr
      cases hr
    viewOwned := fun hs => by
      change mOut.view.isSome = true at hs
      rw [hOv] at hs
      cases hs
    ownedPrefix := hfl.ownedPrefix
    modMarksNeedView := fun _ => hmsSess
    sessionNoneNoMod := fun i mk hi hk hvn m' hm' => by
      have hi' : k.marks[i + 2]? = some mk := by rw [hm]; simpa using hi
      exact h.sessionNoneNoMod (i + 2) mk hi' hk hvn m' (by rw [hm]; simpa using hm')
    nonRootViewModMark := fun _ hs => by
      change mOut.view.isSome = true at hs
      rw [hOv] at hs
      cases hs
    marksViewOK := fun m hm' => by
      obtain ⟨h1, h2⟩ := hfl.marksViewOK m (hmsMem m hm')
      have hmn := hmsNone m hm'
      have hma := (h.marksArtLen.2 m (hmsMem m hm')).1
      refine ⟨?_, fun e he o ho => ?_⟩
      · rw [hmn] at h1 ⊢
        exact h1
      · rcases h2 e he o ho with ⟨p, hp, hp1⟩ | h3
        · refine Or.inl ⟨p, ?_, hp1⟩
          change p ∈ KM.artifactsAt { k.flushed with artifacts := _ :: k.flushed.artifacts } m.artLen
          rw [KM.artifactsAt_cons_of_le (k := k.flushed) hma]
          exact hp
        · rw [hmn] at h3
          cases h3
    fixedUnrelocated := fun e he o ho hn r hr fn hfn => by
      obtain ⟨p, hp, hp1⟩ := KM.artifactOf_isSome_iff.mp hn
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [KM.flushed, List.mem_map] at he
        obtain ⟨e₀, h₀, rfl⟩ := he
        have hoM : o = M.index := hp1.symm
        exact hcopy e₀ h₀ (by rw [← hoM]; exact ho) r hr fn hfn
      · exact hfl.fixedUnrelocated e he o ho (KM.artifactOf_isSome_iff.mpr ⟨p, hp, hp1⟩) r hr fn hfn
    quotUnique := hfl.quotUnique
    spelledVisible := fun i e hi n hn => by
      obtain ⟨a, b, c, dv⟩ := hfl.spelledVisible i e hi n hn
      exact ⟨a, b, c, hvis e (List.mem_of_getElem? hi) n dv⟩
    depsVisible := fun i e hi n hn => by
      obtain ⟨a, dv⟩ := hfl.depsVisible i e hi n hn
      exact ⟨a, hvis e (List.mem_of_getElem? hi) n dv⟩
    natLitSafe := fun i e hi hnat nm hnm => by
      obtain ⟨a, dv⟩ := hfl.natLitSafe i e hi hnat nm hnm
      exact ⟨a, hvis e (List.mem_of_getElem? hi) nm dv⟩
    strLitSafe := fun i e hi hstr nm hnm => by
      obtain ⟨a, dv⟩ := hfl.strLitSafe i e hi hstr nm hnm
      exact ⟨a, hvis e (List.mem_of_getElem? hi) nm dv⟩ }

/-- `KM.Inv` is preserved by `importModule`.
Proof idea: `inv_flushed` first; induct along `new` for `base.rows`/`base.checks`; `RefsInstalled`
gives `ArtifactsClosed.cons` and `artifactsNodup`; `Realized` gives freshness, `rowNamesOf new`
for `artifactRows`, and `QuotUnique`; `closureReach_cons_of_not_mem` keeps existing entries'
`closureOfAt` unchanged. -/
theorem KM.inv_importModule {k : KM} {M : ModuleArg} {hhash : Digest} {σ : ASection}
    {ν : Nat → Name} {new : List MEntry}
    (h : KM.Inv k) (hview : k.view = none) (hno : NoUnowned k) (hf : k.toK.FlushOK)
    (hrefs : RefsInstalled k.flushed M σ) (hreal : Realized k.flushed M σ ν new)
    (hnoncopy : ∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ fixedNames, ¬ IsCopyOf fn r.name)
    (hnew : ∀ i (hi : i < new.length),
      let e := new[i]'hi
      let pre := (k.flushed.entries ++ new.take i).map (·.toEntry)
      let kExt := { k.flushed with entries := k.flushed.entries ++ new }
      RowsOf pre e.decl e.rows ∧
      Checks e.spelled pre e.decl e.rows ∧
      (∀ n ∈ e.spelled, n ∈ fixedNames ∧ n ∈ spelledNames ∧
        n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∧
      (∀ n ∈ e.decl.mentions ++ e.rows.flatMap Row.refs,
        (n ∈ (allRows pre).map (·.name) ∧ VisibleInClosure kExt M n) ∨ n ∈ e.rows.map (·.name)) ∧
      (∀ r ∈ e.rows, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
        ∃ j < i, ∃ eQ, new[j]? = some eQ ∧
          ∃ rQ ∈ eQ.rows, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName) ∧
      (∀ np types, e.decl = .inductive np types →
        (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        RefsInCone e.spelled pre e.decl e.rows) ∧
      ((∃ r ∈ e.rows, r.safe = true ∧ RowHasNatTree r) →
        ∀ nm ∈ natLitNames, nm ∈ (logical pre).map (·.name) ∧ VisibleInClosure kExt M nm) ∧
      ((∃ r ∈ e.rows, r.safe = true ∧ RowHasStrTree r) →
        ∀ nm ∈ strLitNames, nm ∈ (logical pre).map (·.name) ∧ VisibleInClosure kExt M nm)) :
    KM.Inv { k.flushed with
      entries := k.flushed.entries ++ new
      artifacts := (M.index, k.flushed.entries.length + new.length,
        ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) ::
        k.artifacts } := by
  have hfl := KM.inv_flushed h hf
  obtain ⟨_, _, _, _, _, _, _, hnewOwn, hrealQ⟩ := hreal
  have hnewOwner : ∀ e ∈ new, e.owner = some M.index := fun e he => (hnewOwn e he).2.1
  have hnewChecked : ∀ e ∈ new, e.checked = true := fun e he => (hnewOwn e he).1
  have hlenF : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hnoIdx : ∀ p ∈ k.artifacts, p.1 ≠ M.index := fun p hp hpe => by
    have hs : (k.flushed.artifactOf M.index).isSome :=
      KM.artifactOf_isSome_iff.mpr ⟨p, hp, hpe⟩
    rw [hrefs.2.2.1] at hs
    cases hs
  have hownArt : ∀ e ∈ k.flushed.entries, ∀ o, e.owner = some o → ∃ p ∈ k.artifacts, p.1 = o := by
    intro e he o ho
    rcases hfl.ownersClosed e he o ho with h1 | h1
    · exact KM.artifactOf_isSome_iff.mp h1
    · change k.view.map (·.module) = some o at h1
      rw [hview] at h1
      cases h1
  have hallNone : ∀ m ∈ k.marks, m.view = none := by
    intro m hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    rcases Option.eq_none_or_eq_some m.view with hn | ⟨v, hv⟩
    · exact hn
    · have := (h.marksView i m hi (by rw [hv]; rfl)).1
      rw [hv, hview] at this
      cases this
  -- the predecessor of the `j`-th new entry
  have hpre : ∀ j, (k.flushed.entries ++ new.take j).map (·.toEntry) =
      k.flushed.toK.entries ++ (new.map (·.toEntry)).take j := by
    intro j
    simp [KM.toK, List.map_take]
  have hnewAt : ∀ (j : Nat) (e : MEntry), new[j]? = some e → ∃ hj : j < new.length, new[j] = e :=
    fun j e he => List.getElem?_eq_some_iff.mp he
  have hNoOwnNew : ∀ (j : Nat) (e : MEntry), new[j]? = some e →
      ∀ r ∈ e.rows, r.name ∉ (allRows k.flushed.toK.entries).map (·.name) := by
    intro j e he r hr hmem
    obtain ⟨hj, rfl⟩ := hnewAt j e he
    have := (rowsOf_names (hnew j hj).1).2 r hr
    apply this
    rw [hpre]
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hmem
    refine List.mem_map.mpr ⟨x, ?_, hxn⟩
    simp only [allRows, List.flatMap_append, List.mem_append]
    exact Or.inl hx
  -- owners and closures
  have hown_old : ∀ n ∈ (allRows k.flushed.toK.entries).map (·.name), ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM).ownerOf n = k.flushed.ownerOf n :=
    fun n hn => KM.ownerOf_append_of_mem (k := k.flushed) (k' := ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM)) rfl hn
  have hcl4 : ∀ o ow, ow ∈ closureOfAt k.flushed o → ow ∈ closureOfAt ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM) o := by
    intro o ow hw
    rw [closureOfAt_of_view_none (k := k.flushed) hview] at hw
    rw [closureOfAt_of_view_none (k := ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM)) hview]
    exact closureReach_mono_arts (fun p hp => List.mem_cons_of_mem _ hp) ow hw
  have hvisOld : ∀ (o : Option ModIdx) n, n ∈ (allRows k.flushed.toK.entries).map (·.name) →
      VisibleAt k.flushed o n → VisibleAt ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM) o n := fun o n hn =>
    VisibleAt_mono (hown_old n hn) (fun o' ow _ hw => hcl4 o' ow hw)
  have hvic : ∀ n, VisibleInClosure { k.flushed with entries := k.flushed.entries ++ new } M n →
      VisibleAt ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM) (some M.index) n := by
    intro n hv
    refine VisibleAt_some_iff.mpr fun ow how => ?_
    have how' : ({ k.flushed with entries := k.flushed.entries ++ new } : KM).ownerOf n = some ow :=
      how
    unfold VisibleInClosure at hv
    rw [how'] at hv
    rw [closureOfAt_of_view_none (k := ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM)) hview]
    exact closureOf_sub_cons rfl ow hv
  have hvisOwnNew : ∀ (j : Nat) (e : MEntry), new[j]? = some e → ∀ n ∈ e.rows.map (·.name),
      VisibleAt ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM) (some M.index) n := by
    intro j e he n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    refine VisibleAt_some_iff.mpr fun ow how => ?_
    rw [KM.ownerOf_append_of_not_mem (k := k.flushed) (k' := ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM)) rfl (hNoOwnNew j e he r hr)] at how
    cases hf' : new.find? (fun e => e.rows.any (·.name == r.name)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf' e (List.mem_of_getElem? he)
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at this
      exact this r hr rfl
    | some e' =>
      rw [hf'] at how
      simp only [Option.bind_some] at how
      rw [hnewOwner e' (List.mem_of_find?_eq_some hf')] at how
      cases how
      rw [closureOfAt_of_view_none (k := ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM)) hview]
      exact closureReach_self _ _ (List.mem_singleton_self _)
  have htoKtake : ∀ j, ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM).toK.entries.take (k.flushed.entries.length + j) =
      (k.flushed.entries ++ new.take j).map (·.toEntry) := by
    intro j
    change ((k.flushed.entries ++ new).map (·.toEntry)).take _ = _
    rw [← List.map_take, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left]
  have htoKtakeOld : ∀ i, i ≤ k.flushed.entries.length →
      ({ k.flushed with entries := k.flushed.entries ++ new, artifacts := (M.index, k.flushed.entries.length + new.length, ⟨M.name, hhash, M.toolchain, σ.provenance, M.imports.map Prod.fst, rowNamesOf new⟩) :: k.artifacts } : KM).toK.entries.take i = k.flushed.toK.entries.take i := by
    intro i hi
    change ((k.flushed.entries ++ new).map (·.toEntry)).take i = (k.flushed.entries.map _).take i
    rw [← List.map_take, ← List.map_take, List.take_append_of_le_length hi]
  have hallSubF : ∀ i n, n ∈ (allRows (k.flushed.toK.entries.take i)).map (·.name) →
      n ∈ (allRows k.flushed.toK.entries).map (·.name) := by
    intro i n hn
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, List.mem_of_mem_take he, hre⟩)
  have hnoUnAll : ∀ e ∈ k.flushed.entries ++ new, e.owner.isSome := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [KM.flushed, List.mem_map] at he
      obtain ⟨e₀, h₀, rfl⟩ := he
      exact hno e₀ h₀
    · rw [hnewOwner e he]; rfl
  -- quotient rows of new entries are logical in later predecessors
  have hnewQLog : ∀ (j : Nat) (e : MEntry), new[j]? = some e → ∀ r ∈ e.rows, ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → ∀ j', j < j' →
        r ∈ logical (k.flushed.toK.entries ++ (new.take j').map (·.toEntry)) := by
    intro j e he r hr qk fam eqName hk j' hjj
    obtain ⟨hj, rfl⟩ := hnewAt j e he
    obtain ⟨_, hu, hp, _⟩ := rowsOf_quot (hnew j hj).1 hr hk
    refine List.mem_filter.mpr ⟨?_, by simp [hu, hp]⟩
    simp only [List.flatMap_append, List.mem_append]
    exact Or.inr (List.mem_flatMap.mpr ⟨new[j].toEntry, List.mem_map_of_mem
      (List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_take_of_lt hjj]; simp [hj]⟩), hr⟩)
  have hoQLog : ∀ (i : Nat) (e : MEntry), k.flushed.entries[i]? = some e → ∀ r ∈ e.rows, ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → ∀ j',
        r ∈ logical (k.flushed.toK.entries ++ (new.take j').map (·.toEntry)) := by
    intro i e he r hr qk fam eqName hk j'
    have := quot_row_logical hfl he hr hk
    rw [logical_append]
    exact List.mem_append_left _ this
  exact {
    base := by
      have := inv_append_entries hfl.base (new.map (·.toEntry)) (by
        intro j e he
        simp only [List.getElem?_map, Option.map_eq_some_iff] at he
        obtain ⟨me, hme, rfl⟩ := he
        obtain ⟨hj, rfl⟩ := hnewAt j me hme
        obtain ⟨h1, h2, h3, _, _, h6, _, _⟩ := hnew j hj
        rw [hpre] at h1 h2 h3 h6
        exact ⟨h1, fun _ => h2, fun n hn => (h3 n hn).2.1, h6⟩)
      simpa [KM.toK] using this
    marksPaired := h.marksPaired
    rootNoModMarks := h.rootNoModMarks
    nativesNodup := h.nativesNodup
    artifactsMono := ⟨List.Pairwise.cons (fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        have := h.artifactsMono.2 p hp
        change k.flushed.entries.length + new.length ≥ p.2.1
        rw [hlenF]
        omega) h.artifactsMono.1,
      fun p hp => by
        change p.2.1 ≤ (k.flushed.entries ++ new).length
        rw [List.length_append]
        rcases List.mem_cons.mp hp with rfl | hp
        · exact le_refl _
        · have := h.artifactsMono.2 p hp
          rw [hlenF]
          omega⟩
    artifactsNodup := ⟨List.nodup_cons.mpr ⟨fun hmem => by
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          exact hnoIdx p hp hpe, h.artifactsNodup.1⟩,
      List.nodup_cons.mpr ⟨fun hmem => by
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem
          have h1 := h.artifactsNodup.2.2 p hp
          rw [hpe] at h1
          exact hnoIdx p hp (KM.nativeNameOf_inj h.nativesNodup.2.1 h1 hrefs.2.1),
        h.artifactsNodup.2.1⟩,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hrefs.2.1
        · exact h.artifactsNodup.2.2 p hp⟩
    artifactsClosed := .cons (fun d hd => by
        obtain ⟨imp, himp, rfl⟩ := List.mem_map.mp hd
        obtain ⟨dir, art, hart, _, _, _, htc⟩ := forall₂_exists_left hrefs.2.2.2.1 imp himp
        unfold KM.artifactOf at hart
        cases hf : k.flushed.artifacts.find? (fun p => p.1 == imp.1) with
        | none => rw [hf] at hart; cases hart
        | some p =>
          rw [hf] at hart
          have hpArt : p.2.2 = art := Option.some.inj hart
          exact ⟨p, List.mem_of_find?_eq_some hf,
            beq_iff_eq.mp (by simpa using List.find?_some hf),
            (congrArg Installed.toolchain hpArt).trans htc⟩)
      h.artifactsClosed
    artifactRows := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨?_, fun i e hle hi => ?_⟩
        · change rowNamesOf new = rowNamesOf (((k.flushed.entries ++ new).take
            (k.flushed.entries.length + new.length)).filter _)
          rw [List.take_of_length_le (by simp), List.filter_append]
          have h1 : k.flushed.entries.filter (·.owner == some M.index) = [] := by
            refine List.filter_eq_nil_iff.mpr fun e he heq => ?_
            cases ho : e.owner with
            | none => rw [ho] at heq; cases heq
            | some o =>
              rw [ho] at heq
              simp only [beq_iff_eq, Option.some.injEq] at heq
              obtain ⟨p, hp, hp1⟩ := hownArt e he o ho
              exact hnoIdx p hp (hp1.trans heq)
          have h2 : new.filter (·.owner == some M.index) = new :=
            List.filter_eq_self.mpr fun e he => by rw [hnewOwner e he]; simp
          rw [h1, h2, List.nil_append]
        · exfalso
          rw [List.getElem?_eq_none (by simp; omega)] at hi
          cases hi
      · obtain ⟨h1, h2⟩ := hfl.artifactRows p hp
        have hle : p.2.1 ≤ k.flushed.entries.length := by
          rw [hlenF]; exact h.artifactsMono.2 p hp
        refine ⟨?_, fun i e hle' hi => ?_⟩
        · change p.2.2.rows = rowNamesOf (((k.flushed.entries ++ new).take p.2.1).filter _)
          rw [List.take_append_of_le_length hle]
          exact h1
        · rcases getElem?_append_cases hi with ⟨_, hi'⟩ | ⟨j, _, hj⟩
          · exact h2 i e hle' hi'
          · rw [hnewOwner e (List.mem_of_getElem? hj)]
            intro heq
            simp only [Option.some.injEq] at heq
            exact hnoIdx p hp heq.symm
    ownersClosed := fun e he o ho => by
      rcases List.mem_append.mp he with he | he
      · obtain ⟨p, hp, hp1⟩ := hownArt e he o ho
        exact Or.inl (KM.artifactOf_isSome_iff.mpr ⟨p, List.mem_cons_of_mem _ hp, hp1⟩)
      · rw [hnewOwner e he] at ho
        simp only [Option.some.injEq] at ho
        exact Or.inl (KM.artifactOf_isSome_iff.mpr ⟨_, List.mem_cons_self .., ho⟩)
    viewOK := by
      change ViewOK _ _ _ k.view k.masked
      have := h.viewOK
      rw [hview] at this ⊢
      exact this
    marksArtLen := ⟨h.marksArtLen.1, fun m hm => by
      have hma := h.marksArtLen.2 m hm
      refine ⟨Nat.le_succ_of_le hma.1, fun p hp => ?_⟩
      change p ∈ KM.artifactsAt { k.flushed with artifacts := _ :: k.flushed.artifacts } m.artLen at hp
      rw [KM.artifactsAt_cons_of_le (k := k.flushed) hma.1] at hp
      exact hma.2 p hp⟩
    viewNeedsMark := fun hs => by
      change k.view.isSome = true at hs
      rw [hview] at hs
      cases hs
    marksView := h.marksView
    rootOwned := fun _ => hnoUnAll
    viewOwned := fun _ => hnoUnAll
    ownedPrefix := fun _ _ _ _ j _ e' hj' => hnoUnAll e' (List.mem_of_getElem? hj')
    modMarksNeedView := h.modMarksNeedView
    sessionNoneNoMod := h.sessionNoneNoMod
    nonRootViewModMark := h.nonRootViewModMark
    marksViewOK := fun m hm => by
      obtain ⟨h1, h2⟩ := hfl.marksViewOK m hm
      have hmn := hallNone m hm
      have hle : m.len ≤ k.flushed.entries.length := by
        rw [hlenF]; exact KM.marks_len_le h m hm
      have hma := (h.marksArtLen.2 m hm).1
      refine ⟨?_, fun e he o ho => ?_⟩
      · rw [hmn] at h1 ⊢
        exact h1
      · have he' : e ∈ k.flushed.entries.take m.len := by
          have : (k.flushed.entries ++ new).take m.len = k.flushed.entries.take m.len :=
            List.take_append_of_le_length hle
          rw [← this]
          exact he
        rcases h2 e he' o ho with ⟨p, hp, hp1⟩ | h3
        · refine Or.inl ⟨p, ?_, hp1⟩
          change p ∈ KM.artifactsAt { k.flushed with artifacts := _ :: k.flushed.artifacts } m.artLen
          rw [KM.artifactsAt_cons_of_le (k := k.flushed) hma]
          exact hp
        · rw [hmn] at h3
          cases h3
    fixedUnrelocated := fun e he o ho hn r hr fn hfn => by
      rcases List.mem_append.mp he with he | he
      · exact hfl.fixedUnrelocated e he o ho
          (KM.artifactOf_isSome_iff.mpr (hownArt e he o ho)) r hr fn hfn
      · exact hnoncopy e he r hr fn hfn
    quotUnique := by
      intro i₁ e₁ h₁ r₁ hr₁ qk fam eqName hk hne
      have huniq : ∀ (i₂ : Nat) (e₂ : MEntry), (k.flushed.entries ++ new)[i₂]? = some e₂ →
          ∀ r₂ ∈ e₂.rows, ∀ eqName₂, r₂.kind = .quotient qk fam eqName₂ → i₁ = i₂ ∧ r₁ = r₂ := by
        intro i₂ e₂ h₂ r₂ hr₂ eq₂ hk₂
        rcases getElem?_append_cases h₁ with ⟨_, h₁'⟩ | ⟨j₁, rfl, hj₁⟩ <;>
          rcases getElem?_append_cases h₂ with ⟨_, h₂'⟩ | ⟨j₂, rfl, hj₂⟩
        · exact (hfl.quotUnique i₁ e₁ h₁' r₁ hr₁ qk fam eqName hk hne).2 i₂ e₂ h₂' r₂ hr₂ eq₂ hk₂
        · exact absurd ⟨r₁, hoQLog i₁ e₁ h₁' r₁ hr₁ qk fam eqName hk j₂, eqName, hk⟩
            (hrealQ j₂ e₂ hj₂ r₂ hr₂ qk fam eq₂ hk₂ hne)
        · exact absurd ⟨r₂, hoQLog i₂ e₂ h₂' r₂ hr₂ qk fam eq₂ hk₂ j₁, eq₂, hk₂⟩
            (hrealQ j₁ e₁ hj₁ r₁ hr₁ qk fam eqName hk hne)
        · rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hgt
          · exact absurd ⟨r₁, hnewQLog j₁ e₁ hj₁ r₁ hr₁ qk fam eqName hk j₂ hlt, eqName, hk⟩
              (hrealQ j₂ e₂ hj₂ r₂ hr₂ qk fam eq₂ hk₂ hne)
          · subst heq
            rw [hj₁] at hj₂
            cases hj₂
            obtain ⟨hj, hj1⟩ := hnewAt j₁ e₁ hj₁
            subst hj1
            obtain ⟨hrs, _⟩ := rowsOf_quot (hnew j₁ hj).1 hr₁ hk
            rw [hrs] at hr₂
            exact ⟨rfl, (List.mem_singleton.mp hr₂).symm⟩
          · exact absurd ⟨r₂, hnewQLog j₂ e₂ hj₂ r₂ hr₂ qk fam eq₂ hk₂ j₁ hgt, eq₂, hk₂⟩
              (hrealQ j₁ e₁ hj₁ r₁ hr₁ qk fam eqName hk hne)
      refine ⟨?_, huniq⟩
      rcases getElem?_append_cases h₁ with ⟨_, h₁'⟩ | ⟨j₁, rfl, hj₁⟩
      · obtain ⟨⟨eQ, heQ, rQ, hrQ, hn, hkQ, how⟩, _⟩ :=
          hfl.quotUnique i₁ e₁ h₁' r₁ hr₁ qk fam eqName hk hne
        exact ⟨eQ, List.mem_append_left _ heQ, rQ, hrQ, hn, hkQ, how⟩
      · obtain ⟨hj, rfl⟩ := hnewAt j₁ e₁ hj₁
        obtain ⟨_, _, _, _, h5, _⟩ := hnew j₁ hj
        obtain ⟨j', _, eQ, heQ, rQ, hrQ, hn, hkQ⟩ := h5 r₁ hr₁ qk fam eqName hk hne
        refine ⟨eQ, List.mem_append_right _ (List.mem_of_getElem? heQ), rQ, hrQ, hn, hkQ, ?_⟩
        rw [hnewOwner _ (List.getElem_mem _), hnewOwner eQ (List.mem_of_getElem? heQ)]
    spelledVisible := fun i e hi n hn => by
      rcases getElem?_append_cases hi with ⟨hlt, hi'⟩ | ⟨j, rfl, hj⟩
      · obtain ⟨a, b, c, dv⟩ := hfl.spelledVisible i e hi' n hn
        exact ⟨a, b, by rw [htoKtakeOld i (Nat.le_of_lt hlt)]; exact c,
          hvisOld _ n (hallSubF i n c) dv⟩
      · obtain ⟨hjl, rfl⟩ := hnewAt j e hj
        obtain ⟨_, _, h3, _⟩ := hnew j hjl
        obtain ⟨a, b, c, dv⟩ := h3 n hn
        refine ⟨a, b, by rw [htoKtake j]; exact c, ?_⟩
        rw [hnewOwner _ (List.getElem_mem _)]
        exact hvic n dv
    depsVisible := fun i e hi n hn => by
      rcases getElem?_append_cases hi with ⟨hlt, hi'⟩ | ⟨j, rfl, hj⟩
      · obtain ⟨a, dv⟩ := hfl.depsVisible i e hi' n hn
        refine ⟨by rw [htoKtakeOld i (Nat.le_of_lt hlt)]; exact a, ?_⟩
        rcases a with a | a
        · exact hvisOld _ n (hallSubF i n a) dv
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          refine hvisOld _ r.name ?_ dv
          rw [allRows_toK]
          exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? hi', hr⟩)
      · obtain ⟨hjl, rfl⟩ := hnewAt j e hj
        obtain ⟨_, _, _, h4, _⟩ := hnew j hjl
        rw [htoKtake j, hnewOwner _ (List.getElem_mem _)]
        rcases h4 n hn with ⟨a, dv⟩ | a
        · exact ⟨Or.inl a, hvic n dv⟩
        · exact ⟨Or.inr a, hvisOwnNew j _ hj n a⟩
    natLitSafe := fun i e hi hnat nm hnm => by
      rcases getElem?_append_cases hi with ⟨hlt, hi'⟩ | ⟨j, rfl, hj⟩
      · obtain ⟨a, dv⟩ := hfl.natLitSafe i e hi' hnat nm hnm
        have aAll : nm ∈ (allRows (k.flushed.toK.entries.take i)).map (·.name) := by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          exact List.mem_map_of_mem (List.mem_filter.mp hr).1
        exact ⟨by rw [htoKtakeOld i (Nat.le_of_lt hlt)]; exact a,
          hvisOld _ nm (hallSubF i nm aAll) dv⟩
      · obtain ⟨hjl, rfl⟩ := hnewAt j e hj
        obtain ⟨_, _, _, _, _, _, h7, _⟩ := hnew j hjl
        obtain ⟨a, dv⟩ := h7 hnat nm hnm
        rw [htoKtake j, hnewOwner _ (List.getElem_mem _)]
        exact ⟨a, hvic nm dv⟩
    strLitSafe := fun i e hi hstr nm hnm => by
      rcases getElem?_append_cases hi with ⟨hlt, hi'⟩ | ⟨j, rfl, hj⟩
      · obtain ⟨a, dv⟩ := hfl.strLitSafe i e hi' hstr nm hnm
        have aAll : nm ∈ (allRows (k.flushed.toK.entries.take i)).map (·.name) := by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp a
          exact List.mem_map_of_mem (List.mem_filter.mp hr).1
        exact ⟨by rw [htoKtakeOld i (Nat.le_of_lt hlt)]; exact a,
          hvisOld _ nm (hallSubF i nm aAll) dv⟩
      · obtain ⟨hjl, rfl⟩ := hnewAt j e hj
        obtain ⟨_, _, _, _, _, _, _, h8⟩ := hnew j hjl
        obtain ⟨a, dv⟩ := h8 hstr nm hnm
        rw [htoKtake j, hnewOwner _ (List.getElem_mem _)]
        exact ⟨a, hvic nm dv⟩ }

/-! ### Preservation for the remaining step arms -/

theorem KM.inv_setFailed {k : KM} (h : KM.Inv k) : KM.Inv { k with failed := true } :=
  { h with base := ⟨h.base.rows, h.base.checks, h.base.spelled, h.base.refsInCone, h.base.marks⟩ }

theorem KM.inv_checkpoint {k : KM} (h : KM.Inv k) (hf : k.toK.FlushOK) :
    KM.Inv { k.flushed with marks := ⟨k.entries.length, k.artifacts.length, .session, k.view, k.masked⟩ :: k.marks } := by
  have hfl := KM.inv_flushed h hf
  have hlenF : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hmarksLe : ∀ a ∈ k.marks.map (·.len), k.entries.length ≥ a := fun a ha => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    exact KM.marks_len_le h m hm
  have hmarksArtLe : ∀ a ∈ k.marks.map (·.artLen), k.artifacts.length ≥ a := fun a ha => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    exact (h.marksArtLen.2 m hm).1
  exact {
    base := by
      refine ⟨hfl.base.rows, hfl.base.checks, hfl.base.spelled, hfl.base.refsInCone, ?_, ?_⟩
      · simp only [KM.toK, List.map_cons, List.pairwise_cons]
        exact ⟨hmarksLe, by simpa [KM.toK] using h.base.marks.1⟩
      · intro a ha
        simp only [KM.toK, List.map_cons, List.mem_cons, List.length_map] at ha ⊢
        rw [hlenF]
        rcases ha with rfl | ha
        · exact le_refl _
        · exact hmarksLe a ha
    marksPaired := .session rfl h.marksPaired
    rootNoModMarks := fun hr m hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact h.rootNoModMarks hr m hm
    nativesNodup := hfl.nativesNodup
    artifactsMono := hfl.artifactsMono
    artifactsNodup := hfl.artifactsNodup
    artifactsClosed := hfl.artifactsClosed
    artifactRows := hfl.artifactRows
    ownersClosed := hfl.ownersClosed
    viewOK := hfl.viewOK
    marksArtLen := ⟨List.Pairwise.cons hmarksArtLe h.marksArtLen.1, fun mk hmk => by
      rcases List.mem_cons.mp hmk with rfl | hmk
      · exact ⟨le_refl _, fun p hp => h.artifactsMono.2 p (by simpa [KM.artifactsAt, KM.flushed] using hp)⟩
      · exact h.marksArtLen.2 mk hmk⟩
    viewNeedsMark := fun hs => by
      obtain ⟨mk, hmk, hv⟩ := h.viewNeedsMark hs
      exact ⟨mk, List.mem_cons_of_mem _ hmk, hv⟩
    marksView := fun i mk hi hs => by
      match i, hi with
      | 0, hi =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨rfl, by simp⟩
      | j + 1, hi =>
        simp only [List.getElem?_cons_succ] at hi
        obtain ⟨h1, h2⟩ := h.marksView j mk hi hs
        refine ⟨h1, fun m' hm' => ?_⟩
        simp only [List.take_succ_cons, List.mem_cons] at hm'
        rcases hm' with rfl | hm'
        · exact ⟨rfl, h1.symm⟩
        · exact h2 m' hm'
    rootOwned := hfl.rootOwned
    viewOwned := hfl.viewOwned
    ownedPrefix := hfl.ownedPrefix
    modMarksNeedView := fun hv m hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact h.modMarksNeedView hv m hm
    sessionNoneNoMod := fun i mk hi hk hv m' hm' => by
      match i, hi with
      | 0, hi =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp only [List.drop_succ_cons, List.drop_zero] at hm'
        exact h.modMarksNeedView hv m' hm'
      | j + 1, hi =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [List.drop_succ_cons] at hm'
        exact h.sessionNoneNoMod j mk hi hk hv m' hm'
    nonRootViewModMark := fun hr hv => by
      obtain ⟨mk, hmk, hkind⟩ := h.nonRootViewModMark hr hv
      exact ⟨mk, List.mem_cons_of_mem _ hmk, hkind⟩
    marksViewOK := fun mk hmk => by
      rcases List.mem_cons.mp hmk with rfl | hmk
      · refine ⟨?_, fun e he o ho => ?_⟩
        · have := hfl.viewOK
          rw [hlenF] at this
          exact this
        · rcases hfl.ownersClosed e (List.mem_of_mem_take he) o ho with h1 | h1
          · obtain ⟨p, hp, hp1⟩ := KM.artifactOf_isSome_iff.mp h1
            exact Or.inl ⟨p, by simpa [KM.artifactsAt, KM.flushed] using hp, hp1⟩
          · exact Or.inr h1
      · exact hfl.marksViewOK mk hmk
    fixedUnrelocated := hfl.fixedUnrelocated
    quotUnique := hfl.quotUnique
    spelledVisible := hfl.spelledVisible
    depsVisible := hfl.depsVisible
    natLitSafe := hfl.natLitSafe
    strLitSafe := hfl.strLitSafe }

theorem KM.inv_commitSession {k : KM} {m : Mark} {ms : List Mark} (h : KM.Inv k)
    (hf : k.toK.FlushOK) (hm : k.marks = m :: ms) (hk : m.kind = .session)
    (hmv : m.view = none → k.view = none) :
    KM.Inv { k.flushed with marks := ms } := by
  have hfl := KM.inv_flushed h hf
  have hlenF : k.flushed.entries.length = k.entries.length := by simp [KM.flushed]
  have hmsMem : ∀ m' ∈ ms, m' ∈ k.marks := fun m' hm' => by rw [hm]; exact List.mem_cons_of_mem _ hm'
  have hpaired := h.marksPaired
  rw [hm] at hpaired
  have hmsP : MarksPaired ms := by
    cases hpaired with
    | session _ hp => exact hp
    | modPair h1 _ _ _ _ _ _ _ _ => rw [hk] at h1; cases h1
  have hpw := h.base.marks.1
  simp only [KM.toK, hm, List.map_cons, List.pairwise_cons] at hpw
  exact {
    base := by
      refine ⟨hfl.base.rows, hfl.base.checks, hfl.base.spelled, hfl.base.refsInCone, hpw.2, ?_⟩
      intro a ha
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp ha
      simp only [KM.toK, List.length_map]
      rw [hlenF]
      exact KM.marks_len_le h m' (hmsMem m' hm')
    marksPaired := hmsP
    rootNoModMarks := fun hr m' hm' => h.rootNoModMarks hr m' (hmsMem m' hm')
    nativesNodup := hfl.nativesNodup
    artifactsMono := hfl.artifactsMono
    artifactsNodup := hfl.artifactsNodup
    artifactsClosed := hfl.artifactsClosed
    artifactRows := hfl.artifactRows
    ownersClosed := hfl.ownersClosed
    viewOK := hfl.viewOK
    marksArtLen := by
      have hpwA := h.marksArtLen.1
      simp only [hm, List.map_cons, List.pairwise_cons] at hpwA
      exact ⟨hpwA.2, fun m' hm' => h.marksArtLen.2 m' (hmsMem m' hm')⟩
    viewNeedsMark := fun hs => by
      obtain ⟨mk, hmk, hv⟩ := h.viewNeedsMark hs
      rw [hm] at hmk
      rcases List.mem_cons.mp hmk with rfl | hmk
      · have := hmv hv
        change k.view.isSome = true at hs
        rw [this] at hs
        cases hs
      · exact ⟨mk, hmk, hv⟩
    marksView := fun i mk hi hs => by
      have hi' : k.marks[i + 1]? = some mk := by rw [hm]; simpa using hi
      obtain ⟨h1, h2⟩ := h.marksView (i + 1) mk hi' hs
      refine ⟨h1, fun m' hm' => h2 m' ?_⟩
      rw [hm]
      simp only [List.take_succ_cons, List.mem_cons]
      exact Or.inr hm'
    rootOwned := hfl.rootOwned
    viewOwned := hfl.viewOwned
    ownedPrefix := hfl.ownedPrefix
    modMarksNeedView := fun hv m' hm' => h.modMarksNeedView hv m' (hmsMem m' hm')
    sessionNoneNoMod := fun i mk hi hk' hv m' hm' => by
      have hi' : k.marks[i + 1]? = some mk := by rw [hm]; simpa using hi
      exact h.sessionNoneNoMod (i + 1) mk hi' hk' hv m' (by rw [hm]; simpa using hm')
    nonRootViewModMark := fun hr hv => by
      obtain ⟨mk, hmk, hkind⟩ := h.nonRootViewModMark hr hv
      rw [hm] at hmk
      rcases List.mem_cons.mp hmk with rfl | hmk
      · rw [hk] at hkind; cases hkind
      · exact ⟨mk, hmk, hkind⟩
    marksViewOK := fun mk hmk => hfl.marksViewOK mk (hmsMem mk hmk)
    fixedUnrelocated := hfl.fixedUnrelocated
    quotUnique := hfl.quotUnique
    spelledVisible := hfl.spelledVisible
    depsVisible := hfl.depsVisible
    natLitSafe := hfl.natLitSafe
    strLitSafe := hfl.strLitSafe }

theorem KM.nativeNameOf_cons_ne {k : KM} {i j : ModIdx} {s : String} (hne : j ≠ i) :
    ({ k with natives := (i, s) :: k.natives } : KM).nativeNameOf j = k.nativeNameOf j := by
  unfold KM.nativeNameOf
  simp only [List.find?_cons]
  have : ((i, s).1 == j) = false := by simpa using fun h => hne h.symm
  rw [this]

theorem KM.inv_nameNative {k : KM} {i : ModIdx} {s : String} (h : KM.Inv k)
    (hfresh : freshNative i s k) :
    KM.Inv { k with natives := (i, s) :: k.natives } := by
  obtain ⟨hs, hnat, hart, hview⟩ := hfresh
  exact { h with
    nativesNodup := ⟨List.nodup_cons.mpr ⟨fun hm => by
          obtain ⟨p, hp, hpi⟩ := List.mem_map.mp hm
          exact (hnat p hp).1 hpi, h.nativesNodup.1⟩,
      List.nodup_cons.mpr ⟨fun hm => by
          obtain ⟨p, hp, hps⟩ := List.mem_map.mp hm
          exact (hnat p hp).2 hps, h.nativesNodup.2.1⟩,
      fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hs
        · exact h.nativesNodup.2.2 p hp⟩
    artifactsNodup := ⟨h.artifactsNodup.1, h.artifactsNodup.2.1, fun p hp => by
      rw [KM.nativeNameOf_cons_ne (hart p hp).1]
      exact h.artifactsNodup.2.2 p hp⟩ }

theorem KM.inv_enterRootView {k : KM} {i : ModIdx} {s : String} {imports : List ModIdx}
    {axioms : List (ModIdx × Name)} (h : KM.Inv k) (hroot : k.isRoot = true)
    (hmarks : k.marks ≠ []) (hview : k.view = none) (hent : ImportsEntered k i s imports)
    (hmask : ValidMask k (closureOf' k imports) axioms) :
    KM.Inv { k with view := some ⟨i, i :: closureOf' k imports, true⟩, masked := maskOf k axioms } := by
  have hallNone : ∀ m ∈ k.marks, m.view = none := by
    intro m hm
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    rcases Option.eq_none_or_eq_some m.view with hn | ⟨v, hv⟩
    · exact hn
    · have := (h.marksView j m hj (by rw [hv]; rfl)).1
      rw [hv, hview] at this
      cases this
  have hnoIdx : ∀ p ∈ k.artifacts, p.1 ≠ i := fun p hp hpe => by
    have hs : (k.artifactOf i).isSome := KM.artifactOf_isSome_iff.mpr ⟨p, hp, hpe⟩
    rw [hent.2.1] at hs
    cases hs
  have hownArt : ∀ e ∈ k.entries, ∀ o, e.owner = some o → ∃ p ∈ k.artifacts, p.1 = o := by
    intro e he o ho
    rcases h.ownersClosed e he o ho with h1 | h1
    · exact KM.artifactOf_isSome_iff.mp h1
    · rw [hview] at h1
      cases h1
  have hcl : ∀ o, (∃ p ∈ k.artifacts, p.1 = o) → ∀ ow, ow ∈ closureOfAt k o →
      ow ∈ closureOfAt (KM.mk k.entries k.marks k.failed k.natives k.artifacts
        (some ⟨i, i :: closureOf' k imports, true⟩) k.isRoot (maskOf k axioms)) o := by
    intro o ho ow hw
    have hne : i ≠ o := fun heq => by
      obtain ⟨p, hp, hp1⟩ := ho
      exact hnoIdx p hp (hp1.trans heq.symm)
    rw [closureOfAt_of_view_none hview] at hw
    rw [closureOfAt_of_view_some (k := (KM.mk k.entries k.marks k.failed k.natives k.artifacts
        (some ⟨i, i :: closureOf' k imports, true⟩) k.isRoot (maskOf k axioms))) rfl, ite_eq_right hne]
    exact hw
  have hvis : ∀ e ∈ k.entries, ∀ n, VisibleAt k e.owner n →
      VisibleAt (KM.mk k.entries k.marks k.failed k.natives k.artifacts
        (some ⟨i, i :: closureOf' k imports, true⟩) k.isRoot (maskOf k axioms)) e.owner n := fun e he n =>
    VisibleAt_mono rfl (fun o ow ho hw => hcl o (hownArt e he o ho) ow hw)
  obtain ⟨m0, hm0⟩ := List.exists_mem_of_ne_nil _ hmarks
  exact { h with
    viewOK := by
      refine ⟨hroot.symm, List.mem_cons_self .., fun p hp => hnoIdx p (by simpa [KM.artifactsAt_self] using hp), ?_, ?_⟩
      · intro o ho hne
        have ho' : o ∈ closureReach k.artifacts imports := by
          rcases List.mem_cons.mp ho with rfl | ho
          · exact absurd rfl hne
          · exact ho
        obtain ⟨⟨o', ts, art⟩, hp, hp1⟩ : ∃ p ∈ k.artifacts, p.1 = o := by
          rcases mem_closureReach_seeds h.artifactsClosed ho' with hs | hs
          · exact KM.artifactOf_isSome_iff.mp (hent.2.2.2 o hs)
          · exact hs
        simp only at hp1
        subst hp1
        refine ⟨(o', ts, art), by simpa [KM.artifactsAt_self] using hp, rfl, ?_⟩
        intro d hd
        exact List.mem_cons_of_mem _ (closureReach_closed ho' hp hd)
      · intro m hm
        obtain ⟨p, hp, hfind, hname⟩ := maskOf_mem hm
        obtain ⟨_, _, r, hr, hpart, hunsafe⟩ := hmask.2 p hp
        rw [hfind] at hr
        cases hr
        refine ⟨m.original, ?_, rfl, hpart, hunsafe⟩
        rw [hname]
        simpa [List.take_length, KM.toK] using hfind
    viewNeedsMark := fun _ => ⟨m0, hm0, hallNone m0 hm0⟩
    marksView := fun j mk hj hs => by
      exfalso
      rw [hallNone mk (List.mem_of_getElem? hj)] at hs
      cases hs
    viewOwned := fun _ => h.rootOwned hroot
    modMarksNeedView := fun hv => by cases hv
    nonRootViewModMark := fun hr _ => by
      change k.isRoot = false at hr
      rw [hroot] at hr
      cases hr
    marksViewOK := fun mk hmk => by
      obtain ⟨h1, h2⟩ := h.marksViewOK mk hmk
      have hmn := hallNone mk hmk
      refine ⟨?_, fun e he o ho => ?_⟩
      · rw [hmn] at h1 ⊢
        exact h1
      · rcases h2 e he o ho with h3 | h3
        · exact Or.inl h3
        · rw [hmn] at h3
          cases h3
    ownersClosed := fun e he o ho => Or.inl (KM.artifactOf_isSome_iff.mpr (hownArt e he o ho))
    spelledVisible := fun j e hj n hn => by
      obtain ⟨a, b, c, dv⟩ := h.spelledVisible j e hj n hn
      exact ⟨a, b, c, hvis e (List.mem_of_getElem? hj) n dv⟩
    depsVisible := fun j e hj n hn => by
      obtain ⟨a, dv⟩ := h.depsVisible j e hj n hn
      exact ⟨a, hvis e (List.mem_of_getElem? hj) n dv⟩
    natLitSafe := fun j e hj hnat nm hnm => by
      obtain ⟨a, dv⟩ := h.natLitSafe j e hj hnat nm hnm
      exact ⟨a, hvis e (List.mem_of_getElem? hj) nm dv⟩
    strLitSafe := fun j e hj hstr nm hnm => by
      obtain ⟨a, dv⟩ := h.strLitSafe j e hj hstr nm hnm
      exact ⟨a, hvis e (List.mem_of_getElem? hj) nm dv⟩ }

/-- Truncation to the outer mark of a module pair (`rollbackModule`, refused `commitModule`). -/
theorem KM.inv_truncateModule {k : KM} {mIn mOut : Mark} {ms : List Mark} (h : KM.Inv k)
    (hm : k.marks = mIn :: mOut :: ms) (hIn : mIn.kind = .modInner) :
    KM.Inv { k with
      entries := k.entries.take mOut.len
      marks := ms
      artifacts := k.artifactsAt mOut.artLen
      view := mOut.view
      masked := mOut.masked
      failed := false } := by
  have hpaired := h.marksPaired
  rw [hm] at hpaired
  obtain ⟨hOv, hmsSess, hmsP⟩ : mOut.view = none ∧ (∀ m ∈ ms, m.kind = .session) ∧
      MarksPaired ms := by
    cases hpaired with
    | session hk _ => rw [hIn] at hk; cases hk
    | modPair _ _ _ _ h5 _ _ h8 h9 => exact ⟨h5, h8, h9⟩
  refine KM.inv_truncate h ⟨[mIn], by rw [hm]; rfl⟩ hmsP (fun hs => by rw [hOv] at hs; cases hs)
    (fun _ => hmsSess) ?_ (fun _ hs => by rw [hOv] at hs; cases hs)
  intro i m hi hk hv m' hm'
  have hi' : k.marks[i + 2]? = some m := by rw [hm]; simpa using hi
  exact h.sessionNoneNoMod (i + 2) m hi' hk hv m' (by rw [hm]; simpa using hm')

/-- Truncation to a session mark (`rollback`). -/
theorem KM.inv_truncateSession {k : KM} {m : Mark} {ms : List Mark} (h : KM.Inv k)
    (hm : k.marks = m :: ms) (hk : m.kind = .session) :
    KM.Inv { k with
      entries := k.entries.take m.len
      marks := ms
      artifacts := k.artifactsAt m.artLen
      view := m.view
      masked := m.masked
      failed := false } := by
  have hpaired := h.marksPaired
  rw [hm] at hpaired
  have hmsP : MarksPaired ms := by
    cases hpaired with
    | session _ hp => exact hp
    | modPair h1 _ _ _ _ _ _ _ _ => rw [hk] at h1; cases h1
  have hidx : k.marks[0]? = some m := by rw [hm]; rfl
  refine KM.inv_truncate h ⟨[], by rw [hm]; rfl⟩ hmsP ?_ ?_ ?_ ?_
  · intro hs
    have hkv := (h.marksView 0 m hidx hs).1
    obtain ⟨mk, hmk, hv⟩ := h.viewNeedsMark (by rw [← hkv]; exact hs)
    rw [hm] at hmk
    rcases List.mem_cons.mp hmk with rfl | hmk
    · rw [hv] at hs; cases hs
    · exact ⟨mk, hmk, hv⟩
  · intro hn m' hm'
    exact h.sessionNoneNoMod 0 m hidx hk hn m' (by rw [hm]; simpa using hm')
  · intro i m' hi hk' hv m'' hm''
    have hi' : k.marks[i + 1]? = some m' := by rw [hm]; simpa using hi
    exact h.sessionNoneNoMod (i + 1) m' hi' hk' hv m'' (by rw [hm]; simpa using hm'')
  · intro hr hs
    have hkv := (h.marksView 0 m hidx hs).1
    obtain ⟨mk, hmk, hkind⟩ := h.nonRootViewModMark hr (by rw [← hkv]; exact hs)
    rw [hm] at hmk
    rcases List.mem_cons.mp hmk with rfl | hmk
    · rw [hk] at hkind; cases hkind
    · exact ⟨mk, hmk, hkind⟩

/-- Every `KM.Step` preserves `KM.Inv`.
Proof idea: case split on `hs`, delegating each non-trivial arm to the corresponding helper above. -/
theorem KM.inv_step {blake3 : List UInt8 → Digest} {k : KM} {c : MCall} {o : MOutcome} {k' : KM}
    (h : KM.Inv k) (hs : KM.Step blake3 k c o k') : KM.Inv k' := by
  cases hs with
  | other => exact h
  | declareIdentical _ _ => exact h
  | declareNow _ _ hrows hchk hrefs hview =>
    exact KM.inv_declare h hrows (fun _ => hchk) hrefs hview
  | declareDeferred _ hni hrows hview =>
    exact KM.inv_declare h hrows (fun hc => by cases hc)
      (fun _ _ hd _ => False.elim (hni (by rw [hd]; trivial))) hview
  | declareRefused => exact KM.inv_setFailed h
  | flush _ hf => exact KM.inv_flushed h hf
  | flushRefused => exact KM.inv_setFailed h
  | query _ hf _ => exact KM.inv_flushed h hf
  | checkpoint _ hf => exact KM.inv_checkpoint h hf
  | commit _ hf hm hk hmv => exact KM.inv_commitSession h hf hm hk hmv
  | rollback hm hk => exact KM.inv_truncateSession h hm hk
  | sessionRefusedBefore _ => exact h
  | sessionRefusedInFlush _ => exact KM.inv_setFailed h
  | sessionRefusedAfter _ _ hf => exact KM.inv_flushed h hf
  | nameNative _ _ hfresh => exact KM.inv_nameNative h hfresh
  | nameNativeRefused => exact h
  | beginModule _ hroot hview hno himp hmask hf =>
    exact KM.inv_beginModule h hroot hview hno himp hmask hf
  | beginModuleRefusedBefore => exact h
  | beginModuleRefusedInFlush => exact KM.inv_setFailed h
  | beginModuleRefusedAfter _ hf => exact KM.inv_flushed h hf
  | commitModule _ hv hvm hclos hf hm hIn _ hcopy hsec _ _ =>
    exact KM.inv_commitModule h hv hvm hclos hf hm hIn hcopy hsec
  | commitModuleRefused hm hIn _ => exact KM.inv_truncateModule h hm hIn
  | commitModuleUnowned => exact h
  | importModule _ hview hno hf _ _ hrefs hreal hnoncopy hnew =>
    exact KM.inv_importModule h hview hno hf hrefs hreal hnoncopy hnew
  | importModuleRefusedBefore => exact h
  | importModuleRefusedInFlush => exact KM.inv_setFailed h
  | importModuleRefusedAfter _ hf => exact KM.inv_flushed h hf
  | rollbackModule hm hIn _ => exact KM.inv_truncateModule h hm hIn
  | rollbackModuleRefused => exact h
  | enterRootView _ hroot hmarks hview hent hmask =>
    exact KM.inv_enterRootView h hroot hmarks hview hent hmask
  | enterRootViewRefused => exact h
  | writeBootstrap _ _ _ _ _ _ _ => exact h
  | writeBootstrapRefused => exact h

/-- Loading a bootstrap snapshot from a quiescent valid writer state preserves `KM.Inv`.
Proof idea: `k_W` has `marks = []`, `view = none`, `masked = []`, so changing `isRoot` preserves
every clause of `KM.Inv`. -/
theorem KM.inv_loadBootstrap {k_W : KM} (h : KM.Inv k_W) (hq : k_W.Quiescent)
    (hno : NoUnowned k_W) (isRoot : Bool) :
    KM.Inv (k_W.loadBootstrap isRoot) := by
  obtain ⟨_, _, hm, hv, _⟩ := hq
  have hmask : k_W.masked = [] := by
    have := h.viewOK
    rw [hv] at this
    exact this
  obtain ⟨entries, marks, failed, natives, artifacts, view, root, masked⟩ := k_W
  simp only at hm hv hmask
  subst hm hv hmask
  exact { h with
    rootNoModMarks := fun _ m hm => by cases hm
    nativesNodup := ⟨(List.filter_sublist.map _).nodup h.nativesNodup.1,
      (List.filter_sublist.map _).nodup h.nativesNodup.2.1,
      fun p hp => h.nativesNodup.2.2 p (List.mem_of_mem_filter hp)⟩
    artifactsNodup := ⟨h.artifactsNodup.1, h.artifactsNodup.2.1, fun p hp => by
      have h1 := h.artifactsNodup.2.2 p hp
      unfold KM.nativeNameOf at h1 ⊢
      simp only [Option.map_eq_some_iff] at h1 ⊢
      obtain ⟨q, hq, hqn⟩ := h1
      refine ⟨q, find?_filter_of_find? hq ?_, hqn⟩
      have hq1 : q.1 = p.1 := by
        simpa using List.find?_some (p := fun q : ModIdx × String => q.1 == p.1) hq
      rw [hq1]
      exact KM.artifactOf_isSome_iff.mpr ⟨p, hp, rfl⟩⟩
    rootOwned := fun _ => hno
    viewOK := rfl
    marksArtLen := ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩
    marksViewOK := fun _ hm => by cases hm
    viewNeedsMark := fun hv => by cases hv
    marksView := fun i mk hmk => by simp [KM.loadBootstrap] at hmk
    nonRootViewModMark := fun _ hv => by cases hv }

/-- Thawing a frozen quiescent state preserves `KM.Inv`.
Proof idea: `fr.isRoot = false` already holds by `hq`, so `fr.thaw = fr`. -/
theorem KM.inv_thaw {fr : FrozenK} (h : KM.Inv fr) (hq : fr.Quiescent) :
    KM.Inv fr.thaw := by
  obtain ⟨_, hroot, _⟩ := hq
  have : fr.thaw = fr := by
    cases fr
    simp only at hroot
    simp [KM.thaw, hroot]
  rw [this]
  exact h

/-- Soundness of any reachable `KM` state: its underlying `K` satisfies 1a's `Sound`.
Proof idea: `sound_of_inv h.base`. -/
theorem KM.sound_of_inv {k : KM} (h : KM.Inv k) : Sound k.toK := by
  exact Model.sound_of_inv h.base

end Model

module

public import Model.Step

/-!
# Module-layer model state, visibility, closures, and masking

Abstract module state `KM` extending `Model.K`, accessors (`toK`, `flushed`, `ownerOf`,
`artifactOf`, `nativeNameOf`, `nativeIdxOf`, `artifactByName`), transitive import closures
(`closureReach`, `closureOf`, `closureOf'`, `closureOfAt`), visibility (`Visible`, `VisibleAt`,
`VisibleInClosure`), effective rows (`KM.effectiveRows`), and `effectiveRows_safe_eq`.
-/

@[expose] public section

namespace Model

/-! ### Module identities, installed records, views, marks, and `KM` -/

/-- How a module artifact's accepted declarations were obtained (`artifact/manifest.rs:19-23`). -/
inductive Provenance where
  | source
  | standIn
  | stockBootstrap
  deriving DecidableEq, Repr

abbrev ModIdx := UInt32
abbrev Digest := Vector UInt8 32

/-- Abstract module argument at the model level.
`partialAxioms` carries `(ownerModIdx, actualRowName)` because display-name routing (`copies`,
`local`) lives in `RepViews` rather than `KM`. -/
structure ModuleArg where
  index : ModIdx
  name : String
  toolchain : Digest
  imports : List (ModIdx × Digest)
  partialAxioms : List (ModIdx × Name)
  exposeAll : Bool
  exposePrivateOf : List ModIdx
  deriving DecidableEq

/-- An installed module artifact record (`artifact/mod.rs:58-65`). -/
structure Installed where
  name : String
  hash : Digest
  toolchain : Digest
  provenance : Provenance
  direct : List ModIdx
  rows : List Name
  deriving DecidableEq

/-- An active module or root view (`parse/views.rs`). -/
structure View where
  module : ModIdx
  closure : List ModIdx
  root : Bool
  deriving DecidableEq

/-- A masked partial definition seen as an unsafe axiom while a view is open
(`views.rs:222-257`). `original` satisfies `original.partialFlag = true ∧ original.unsafeFlag = false`. -/
structure MaskedDef where
  actualName : Name
  original : Row
  deriving DecidableEq

/-- Which call opened a checkpoint. A module's begin opens `modOuter` and then `modInner`
(`ModuleCheckpoint.publication` and `.module`, `artifact/mod.rs:213-214`). -/
inductive MarkKind where
  | session
  | modOuter
  | modInner
  deriving DecidableEq, Repr

/-- An open checkpoint: entry length, artifact count, kind, and the view and masks to restore on
rollback (`parse/transaction.rs:520`, `parse/views.rs:118-121`). -/
structure Mark where
  len : Nat
  artLen : Nat
  kind : MarkKind
  view : Option View
  masked : List MaskedDef
  deriving DecidableEq

/-- An entry in `KM`: extends `Entry` with its owning module and whether it was imported. -/
structure MEntry extends Entry where
  owner : Option ModIdx
  imported : Bool
  deriving DecidableEq

/-- Minimal abstract module-layer kernel state. -/
structure KM where
  entries : List MEntry
  marks : List Mark
  failed : Bool
  natives : List (ModIdx × String)
  artifacts : List (ModIdx × Nat × Installed)
  view : Option View
  isRoot : Bool
  masked : List MaskedDef
  deriving DecidableEq

/-- Initial state for a regular (`root = false`) or import-root (`root = true`) input. -/
def KM.init (root : Bool) : KM :=
  ⟨[], [], false, [], [], none, root, []⟩

/-- Underlying 1a `K` projection (`entries.map (·.toEntry)`). -/
def KM.toK (k : KM) : K :=
  ⟨k.entries.map (·.toEntry), k.marks.map (·.len), k.failed⟩

/-- Mark every entry checked, leaving all other module state unchanged. -/
def KM.flushed (k : KM) : KM :=
  { k with entries := k.entries.map fun e => { e with checked := true } }

/-- The oldest `artLen` installed artifacts of `k` (newest-first `k.artifacts` with newer entries
dropped, matching `ModuleViews::artifacts` journal rollback in `parse/views.rs:118-160`). -/
def KM.artifactsAt (k : KM) (artLen : Nat) : List (ModIdx × Nat × Installed) :=
  k.artifacts.drop (k.artifacts.length - artLen)

theorem KM.artifactsAt_self (k : KM) : k.artifactsAt k.artifacts.length = k.artifacts := by
  simp [KM.artifactsAt]

theorem KM.artifactsAt_cons_of_le {k : KM} {p : ModIdx × Nat × Installed} {n : Nat}
    (h : n ≤ k.artifacts.length) :
    ({ k with artifacts := p :: k.artifacts } : KM).artifactsAt n = k.artifactsAt n := by
  unfold KM.artifactsAt
  have hsub : (p :: k.artifacts).length - n = (k.artifacts.length - n) + 1 := by
    simp only [List.length_cons]; omega
  rw [hsub, List.drop_succ_cons]

theorem KM.artifactsAt_drop_of_le {k : KM} {n m : Nat}
    (hm : m ≤ k.artifacts.length) (hnm : n ≤ m) :
    ({ k with artifacts := k.artifactsAt m } : KM).artifactsAt n = k.artifactsAt n := by
  unfold KM.artifactsAt
  rw [List.drop_drop, List.length_drop]
  congr 1; omega

theorem KM.artifactsAt_sublist (k : KM) (n : Nat) : (k.artifactsAt n).Sublist k.artifacts :=
  List.drop_sublist _ _

theorem KM.artifactsAt_length {k : KM} {n : Nat} (h : n ≤ k.artifacts.length) :
    (k.artifactsAt n).length = n := by
  unfold KM.artifactsAt; rw [List.length_drop]; omega

/-- Every row with `isReservedName r.name = true` that satisfies `ReservedOK` is safe
(`unsafeFlag = false ∧ partialFlag = false`). -/
theorem ReservedOK.safe_of_isReservedName {rows : List Row} {r : Row}
    (hok : ReservedOK rows r) (hres : isReservedName r.name = true) :
    r.unsafeFlag = false ∧ r.partialFlag = false := by
  unfold isReservedName at hres
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc] at hres
  unfold ReservedOK at hok
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h] at hok;
     simp only [↓reduceIte, Lean.Name.mkStr1, Lean.Name.mkStr2, Lean.Name.str.injEq, reduceCtorEq,
       String.reduceEq, and_false, and_true, and_self] at hok;
     exact ⟨hok.1, hok.2.1⟩)

/-- Interleave `formers` with chunks of `rest` of sizes given by `counts`, appending any
unconsumed elements of `formers` and `rest` at the end. -/
def interleaveByCounts {α : Type} : List Nat → List α → List α → List α
  | [], fs, rest => fs ++ rest
  | _ :: _, [], rest => rest
  | c :: cs, f :: fs, rest =>
      f :: rest.take c ++ interleaveByCounts cs fs (rest.drop c)

theorem interleaveByCounts_perm {α : Type} :
    ∀ (cs : List Nat) (fs rest : List α), List.Perm (interleaveByCounts cs fs rest) (fs ++ rest)
  | [], _, _ => List.Perm.refl _
  | _ :: _, [], _ => List.Perm.refl _
  | c :: cs, f :: fs, rest => by
      simp only [interleaveByCounts, List.cons_append]
      refine List.Perm.cons f ?_
      have h1 : List.Perm (rest.take c ++ interleaveByCounts cs fs (rest.drop c))
          (rest.take c ++ (fs ++ rest.drop c)) :=
        (interleaveByCounts_perm cs fs (rest.drop c)).append_left (rest.take c)
      have h2 : List.Perm (rest.take c ++ (fs ++ rest.drop c))
          (fs ++ (rest.take c ++ rest.drop c)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact (List.perm_append_comm (l₁ := rest.take c) (l₂ := fs)).append_right (rest.drop c)
      simpa [List.take_append_drop] using h1.trans h2

theorem interleaveByCounts_map {α β : Type} (g : α → β) :
    ∀ (cs : List Nat) (fs rest : List α),
      interleaveByCounts cs (fs.map g) (rest.map g) = (interleaveByCounts cs fs rest).map g
  | [], _, _ => by simp [interleaveByCounts]
  | _ :: _, [], _ => by simp [interleaveByCounts]
  | c :: cs, f :: fs, rest => by
      simp only [interleaveByCounts, List.map_cons, List.map_append, List.map_take, ← List.map_drop, interleaveByCounts_map]

/-- Wire order of the rows installed by declaration `d`. The identity except on `.inductive`,
where `BlockRows` lists all formers first, then all constructors, then recursors, whereas the
kernel section wire order interleaves each former with its constructors and places recursors last
(`declaration.rs:147-155`, `views.rs:1018-1037`). -/
def wireRows : Decl → List Row → List Row
  | .inductive _ types, rs =>
      interleaveByCounts (types.map (·.ctors.length)) (rs.take types.length) (rs.drop types.length)
  | _, rs => rs

theorem wireRows_perm (d : Decl) (rs : List Row) : List.Perm (wireRows d rs) rs := by
  cases d with
  | «inductive» np types =>
      exact (interleaveByCounts_perm _ _ _).trans (by rw [List.take_append_drop])
  | _ => exact List.Perm.refl _

theorem wireRows_length (d : Decl) (rs : List Row) : (wireRows d rs).length = rs.length :=
  (wireRows_perm d rs).length_eq

theorem wireRows_mem_iff (d : Decl) (rs : List Row) (r : Row) : r ∈ wireRows d rs ↔ r ∈ rs :=
  (wireRows_perm d rs).mem_iff

theorem wireRows_rename (φ : Renaming) (d : Decl) (rs : List Row) :
    wireRows (d.rename φ) (rs.map (·.rename φ)) = (wireRows d rs).map (·.rename φ) := by
  cases d with
  | «inductive» np types =>
      simp only [Decl.rename, wireRows, List.length_map, List.map_map, Function.comp_def]
      have hct : (types.map fun x => (x.rename φ).ctors.length) = types.map (·.ctors.length) := by
        congr 1; funext x; cases x; simp [IndDecl.rename]
      rw [← List.map_take, ← List.map_drop, hct, interleaveByCounts_map]
  | _ => rfl

/-- Wire-ordered rows of one `MEntry`. -/
def MEntry.wireRows (e : MEntry) : List Row := Model.wireRows e.decl e.rows

theorem MEntry.wireRows_perm (e : MEntry) : List.Perm e.wireRows e.rows :=
  Model.wireRows_perm e.decl e.rows

theorem MEntry.wireRows_length (e : MEntry) : e.wireRows.length = e.rows.length :=
  Model.wireRows_length e.decl e.rows

theorem MEntry.wireRows_mem_iff (e : MEntry) (r : Row) : r ∈ e.wireRows ↔ r ∈ e.rows :=
  Model.wireRows_mem_iff e.decl e.rows r

/-- All row names installed by a list of `MEntry`s, in wire order. -/
def rowNamesOf (es : List MEntry) : List Name :=
  (es.flatMap (·.wireRows)).map (·.name)

/-- Owning module of an installed row name, derived directly from `k.entries`. -/
def KM.ownerOf (k : KM) (n : Name) : Option ModIdx :=
  (k.entries.find? (fun e => e.rows.any (·.name == n))).bind (·.owner)

/-- Active installed artifact for module index `idx`. -/
def KM.artifactOf (k : KM) (idx : ModIdx) : Option Installed :=
  (k.artifacts.find? (fun p => p.1 == idx)).map (·.2.2)

/-- Registered native module name for index `idx`. -/
def KM.nativeNameOf (k : KM) (idx : ModIdx) : Option String :=
  (k.natives.find? (fun p => p.1 == idx)).map (·.2)

/-- Registered native module index for logical name `name`. -/
def KM.nativeIdxOf (k : KM) (name : String) : Option ModIdx :=
  (k.natives.find? (fun p => p.2 == name)).map (·.1)

/-- Active installed artifact with logical module name `name`. -/
def KM.artifactByName (k : KM) (name : String) : Option (ModIdx × Installed) :=
  (k.artifacts.find? (fun p => p.2.2.name == name)).map fun p => (p.1, p.2.2)

/-! ### Transitive import closures -/

/-- One expansion step of a module set along direct imports in `arts`. -/
def closureStep (arts : List (ModIdx × Nat × Installed)) (cur : List ModIdx) : List ModIdx :=
  cur ++ arts.flatMap fun p => if cur.contains p.1 then p.2.2.direct else []

/-- Iterate `closureStep` `n` times. -/
def closureIter (arts : List (ModIdx × Nat × Installed)) : Nat → List ModIdx → List ModIdx
  | 0, cur => cur
  | n + 1, cur => closureIter arts n (closureStep arts cur)

/-- Transitive import closure of `seeds` through `arts`. -/
def closureReach (arts : List (ModIdx × Nat × Installed)) (seeds : List ModIdx) : List ModIdx :=
  closureIter arts arts.length seeds

/-- Transitive closure of a list of direct import module indices in `k`. -/
def closureOf' (k : KM) (imports : List ModIdx) : List ModIdx :=
  closureReach k.artifacts imports

/-- Transitive closure of `M` in `k`, including `M.index` itself. -/
def closureOf (k : KM) (M : ModuleArg) : List ModIdx :=
  M.index :: closureOf' k (M.imports.map Prod.fst)

/-- Transitive closure of module `o` in `k`: uses `v.closure` if `o` is the active view, otherwise
the transitive closure of `[o]` through `k.artifacts`. -/
def closureOfAt (k : KM) (o : ModIdx) : List ModIdx :=
  match k.view with
  | some v => if v.module == o then v.closure else closureReach k.artifacts ([o])
  | none => closureReach k.artifacts ([o])

/-! ### Visibility predicates -/

/-- A row visible to declarations in the current view (`views.rs:216-220`). -/
def Visible (k : KM) (n : Name) : Prop :=
  match k.view with
  | none => True
  | some v => match k.ownerOf n with | none => True | some o => o ∈ v.closure

/-- A row visible from module `owner` (`none` sees everything; `some o` sees unowned rows and rows
owned by modules in `closureOfAt k o`). -/
def VisibleAt (k : KM) (owner : Option ModIdx) (n : Name) : Prop :=
  match owner with
  | none => True
  | some o => match k.ownerOf n with | none => True | some ow => ow ∈ closureOfAt k o

/-- A row visible inside `M`'s closure (`M.index` and its transitive imports). -/
def VisibleInClosure (k : KM) (M : ModuleArg) (n : Name) : Prop :=
  match k.ownerOf n with
  | none => True
  | some o => o ∈ closureOf k M

/-! ### Effective rows and `effectiveRows_safe_eq` -/

/-- Whether a row is logically safe (neither unsafe nor partial). -/
def Row.safe (r : Row) : Bool :=
  !r.unsafeFlag && !r.partialFlag

/-- Apply active partial-axiom masks to one row (`views.rs:249-255`): masked rows become unsafe
axioms. -/
def maskRow (masked : List MaskedDef) (r : Row) : Row :=
  if masked.any (·.actualName == r.name) then
    { r with kind := .axiom, unsafeFlag := true, partialFlag := false }
  else
    r

/-- Rows as observed by `getDecl`: masked partial defs appear as unsafe axioms while `view` is
open. -/
def KM.effectiveRows (k : KM) : List Row :=
  (allRows k.toK.entries).map (maskRow k.masked)

/-- Entries used by the duplicate check, retaining declaration identity witnesses and applying the
active masks to their installed rows. -/
def KM.effectiveEntries (k : KM) : List Entry :=
  k.toK.entries.map fun e => { e with rows := e.rows.map (maskRow k.masked) }

theorem KM.allRows_effectiveEntries (k : KM) :
    allRows k.effectiveEntries = k.effectiveRows := by
  simp [KM.effectiveEntries, KM.effectiveRows, allRows, List.flatMap_map, List.map_flatMap]

/-! ### Basic projection and closure lemmas -/

theorem KM.toK_init (root : Bool) : (KM.init root).toK = K.init := by
  rfl

theorem KM.toK_flushed (k : KM) : k.flushed.toK = k.toK.flushed := by
  simp [KM.toK, KM.flushed, K.flushed, Function.comp_def]

theorem KM.ownerOf_flushed (k : KM) (n : Name) : k.flushed.ownerOf n = k.ownerOf n := by
  simp only [KM.ownerOf, KM.flushed, List.find?_map, Function.comp_def]
  cases List.find? _ k.entries <;> rfl

theorem KM.artifactOf_flushed (k : KM) (idx : ModIdx) :
    k.flushed.artifactOf idx = k.artifactOf idx := by
  rfl

theorem KM.Visible_flushed (k : KM) (n : Name) : Visible k.flushed n ↔ Visible k n := by
  unfold Visible
  rw [KM.ownerOf_flushed]
  exact Iff.rfl

theorem KM.VisibleAt_flushed (k : KM) (o : Option ModIdx) (n : Name) :
    VisibleAt k.flushed o n ↔ VisibleAt k o n := by
  unfold VisibleAt
  rw [KM.ownerOf_flushed]
  exact Iff.rfl

theorem KM.VisibleInClosure_flushed (k : KM) (M : ModuleArg) (n : Name) :
    VisibleInClosure k.flushed M n ↔ VisibleInClosure k M n := by
  unfold VisibleInClosure
  rw [KM.ownerOf_flushed]
  exact Iff.rfl

/-- Proof idea: unfold `maskRow` and `Row.safe`; the masked branch has `unsafeFlag = true`, so its
`Row.safe` is `false`. -/
theorem maskRow_safe_eq_of_partial {masked : List MaskedDef} {r : Row}
    (hpart : ∀ m ∈ masked, m.actualName = r.name → r.partialFlag = true) :
    (maskRow masked r).safe = r.safe := by
  unfold maskRow
  split
  · rename_i hany
    obtain ⟨m, hm, hmn⟩ := List.any_eq_true.mp hany
    have hp := hpart m hm (by simpa using hmn)
    simp [Row.safe, hp]
  · rfl

/-- Proof idea: if `r.safe = true`, then `r.partialFlag = false`, so by `hpart` no mask entry
matches `r.name` and `maskRow` takes the `else` branch. -/
theorem maskRow_eq_of_safe {masked : List MaskedDef} {r : Row}
    (hpart : ∀ m ∈ masked, m.actualName = r.name → r.partialFlag = true)
    (hsafe : r.safe = true) :
    maskRow masked r = r := by
  unfold maskRow
  split
  · rename_i hany
    obtain ⟨m, hm, hmn⟩ := List.any_eq_true.mp hany
    have hp := hpart m hm (by simpa using hmn)
    simp [Row.safe, hp] at hsafe
  · rfl

/-- Partial-axiom masking leaves safe rows and `logical k.toK.entries` invariant.
Proof idea: `List.filter_map` on `allRows k.toK.entries`, then `List.filter_congr` with
`maskRow_safe_eq_of_partial` and `List.map_congr_left` with `maskRow_eq_of_safe`. -/
theorem effectiveRows_safe_eq {k : KM}
    (hmasked : ∀ r ∈ allRows k.toK.entries, ∀ m ∈ k.masked,
      m.actualName = r.name → r.partialFlag = true) :
    k.effectiveRows.filter Row.safe = logical k.toK.entries := by
  unfold KM.effectiveRows
  rw [List.filter_map]
  have hfil : (allRows k.toK.entries).filter (Row.safe ∘ maskRow k.masked) =
      (allRows k.toK.entries).filter Row.safe :=
    List.filter_congr fun r hr => maskRow_safe_eq_of_partial (hmasked r hr)
  rw [hfil]
  have hmap : ((allRows k.toK.entries).filter Row.safe).map (maskRow k.masked) =
      (allRows k.toK.entries).filter Row.safe := by
    conv_rhs => rw [← List.map_id ((allRows k.toK.entries).filter Row.safe)]
    refine List.map_congr_left fun r hr => ?_
    have ⟨hrA, hrS⟩ := List.mem_filter.mp hr
    exact maskRow_eq_of_safe (hmasked r hrA) hrS
  rw [hmap]
  rfl

/-! #### Generic finite closure iteration (proof helper shared by `closureReach` and `cone`) -/

namespace GClosure

variable {α β : Type} [BEq α] [LawfulBEq α] (X : List β) (key : β → α) (gen : β → List α)

/-- One expansion step: add `gen x` for every generator `x ∈ X` whose key is already present. -/
def step (cur : List α) : List α :=
  cur ++ X.flatMap fun x => if cur.contains (key x) then gen x else []

/-- Iterate `step` `n` times. -/
def iter : Nat → List α → List α
  | 0, cur => cur
  | n + 1, cur => iter n (step X key gen cur)

/-- Number of generators active in `cur`. -/
def μ (cur : List α) : Nat :=
  (X.filter fun x => cur.contains (key x)).length

/-- `c` is closed under one more step. -/
def Stable (c : List α) : Prop :=
  ∀ y ∈ step X key gen c, y ∈ c

omit [LawfulBEq α] in
theorem iter_succ' (n : Nat) (cur : List α) :
    iter X key gen (n + 1) cur = step X key gen (iter X key gen n cur) := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih => exact ih (step X key gen cur)

theorem mem_step {cur : List α} {y : α} :
    y ∈ step X key gen cur ↔ y ∈ cur ∨ ∃ x ∈ X, key x ∈ cur ∧ y ∈ gen x := by
  unfold step
  simp only [List.mem_append, List.mem_flatMap]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨x, hx, hy⟩
    by_cases hk : cur.contains (key x) = true
    · rw [ite_eq_left hk] at hy
      exact ⟨x, hx, List.contains_iff_mem.mp hk, hy⟩
    · rw [ite_eq_right hk] at hy
      cases hy
  · rintro ⟨x, hx, hk, hy⟩
    exact ⟨x, hx, by rw [ite_eq_left (List.contains_iff_mem.mpr hk)]; exact hy⟩

omit [LawfulBEq α] in
theorem subset_step (cur : List α) : ∀ y ∈ cur, y ∈ step X key gen cur :=
  fun _ hy => List.mem_append_left _ hy

theorem step_mono {c₁ c₂ : List α} (h : ∀ y ∈ c₁, y ∈ c₂) :
    ∀ y ∈ step X key gen c₁, y ∈ step X key gen c₂ := by
  intro y hy
  rcases (mem_step X key gen).mp hy with hy | ⟨x, hx, hk, hy⟩
  · exact (mem_step X key gen).mpr (Or.inl (h y hy))
  · exact (mem_step X key gen).mpr (Or.inr ⟨x, hx, h _ hk, hy⟩)

theorem iter_mono (n : Nat) {c₁ c₂ : List α} (h : ∀ y ∈ c₁, y ∈ c₂) :
    ∀ y ∈ iter X key gen n c₁, y ∈ iter X key gen n c₂ := by
  induction n generalizing c₁ c₂ with
  | zero => exact h
  | succ n ih => exact ih (step_mono X key gen h)

omit [LawfulBEq α] in
theorem subset_iter (n : Nat) (cur : List α) : ∀ y ∈ cur, y ∈ iter X key gen n cur := by
  induction n generalizing cur with
  | zero => exact fun _ hy => hy
  | succ n ih => exact fun y hy => ih _ y (subset_step X key gen cur y hy)

theorem iter_ind {P : α → Prop} (n : Nat) (cur : List α) (hbase : ∀ y ∈ cur, P y)
    (hstep : ∀ x ∈ X, P (key x) → ∀ y ∈ gen x, P y) :
    ∀ y ∈ iter X key gen n cur, P y := by
  induction n generalizing cur with
  | zero => exact hbase
  | succ n ih =>
    refine ih _ fun y hy => ?_
    rcases (mem_step X key gen).mp hy with hy | ⟨x, hx, hk, hy⟩
    · exact hbase y hy
    · exact hstep x hx (hbase _ hk) y hy

theorem filter_length_le_of_imp {l : List β} {p q : β → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha := h a (List.mem_cons_self ..)
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at ha ⊢ <;> omega

theorem imp_of_filter_length_eq {l : List β} {p q : β → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true)
    (heq : (l.filter p).length = (l.filter q).length) :
    ∀ x ∈ l, q x = true → p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : ∀ x ∈ l, p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hle := filter_length_le_of_imp h'
    have ha := h a (List.mem_cons_self ..)
    intro x hx hqx
    cases hp : p a <;> cases hq : q a
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte] at heq
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hq] at hqx; cases hqx
      · exact ih h' heq x hx hqx
    · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] at heq
      omega
    · rw [hp, hq] at ha; cases ha rfl
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons] at heq
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih h' (by omega) x hx hqx

omit [LawfulBEq α] in
theorem mu_le (c : List α) : μ X key c ≤ X.length :=
  List.length_filter_le _ _

theorem mu_mono {c₁ c₂ : List α} (h : ∀ y ∈ c₁, y ∈ c₂) : μ X key c₁ ≤ μ X key c₂ :=
  filter_length_le_of_imp fun _ _ hx =>
    List.contains_iff_mem.mpr (h _ (List.contains_iff_mem.mp hx))

theorem stable_of_mu_eq {c : List α} (h : μ X key (step X key gen c) = μ X key c) :
    Stable X key gen (step X key gen c) := by
  have himp := imp_of_filter_length_eq (l := X) (p := fun x => c.contains (key x))
    (q := fun x => (step X key gen c).contains (key x))
    (fun _ _ hx => List.contains_iff_mem.mpr
      (subset_step X key gen c _ (List.contains_iff_mem.mp hx))) h.symm
  intro y hy
  rcases (mem_step X key gen).mp hy with hy | ⟨x, hx, hk, hy⟩
  · exact hy
  · have hkc : key x ∈ c := List.contains_iff_mem.mp (himp x hx (List.contains_iff_mem.mpr hk))
    exact (mem_step X key gen).mpr (Or.inr ⟨x, hx, hkc, hy⟩)

theorem stable_step {c : List α} (hs : Stable X key gen c) :
    Stable X key gen (step X key gen c) := by
  intro y hy
  rcases (mem_step X key gen).mp hy with hy | ⟨x, hx, hk, hy⟩
  · exact hy
  · exact (mem_step X key gen).mpr (Or.inr ⟨x, hx, hs _ hk, hy⟩)

theorem stable_or_mu (cur : List α) :
    ∀ n, Stable X key gen (iter X key gen n cur) ∨ n + 1 ≤ μ X key (iter X key gen n cur)
  | 0 => by
    change Stable X key gen cur ∨ 0 + 1 ≤ μ X key cur
    by_cases h0 : μ X key cur = 0
    · left
      intro y hy
      rcases (mem_step X key gen).mp hy with hy | ⟨x, hx, hk, _⟩
      · exact hy
      · exfalso
        have : 0 < μ X key cur :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, List.contains_iff_mem.mpr hk⟩)
        omega
    · right
      omega
  | n + 1 => by
    rw [iter_succ']
    rcases stable_or_mu cur n with hs | hμ
    · exact Or.inl (stable_step X key gen hs)
    · have hle := mu_mono X key (subset_step X key gen (iter X key gen n cur))
      by_cases heq : μ X key (step X key gen (iter X key gen n cur)) =
          μ X key (iter X key gen n cur)
      · exact Or.inl (stable_of_mu_eq X key gen heq)
      · right
        omega

/-- After `X.length` steps the iteration is closed under every active generator. -/
theorem closed {seeds : List α} {x : β} (hx : x ∈ X)
    (hk : key x ∈ iter X key gen X.length seeds) {y : α} (hy : y ∈ gen x) :
    y ∈ iter X key gen X.length seeds := by
  rcases stable_or_mu X key gen seeds X.length with hs | hμ
  · exact hs y ((mem_step X key gen).mpr (Or.inr ⟨x, hx, hk, hy⟩))
  · have := mu_le X key (iter X key gen X.length seeds)
    omega

end GClosure

theorem closureIter_eq (arts : List (ModIdx × Nat × Installed)) :
    ∀ n cur, closureIter arts n cur = GClosure.iter arts (·.1) (·.2.2.direct) n cur
  | 0, _ => rfl
  | n + 1, _ => closureIter_eq arts n _

/-! #### Transitive closure properties -/

/-- Proof idea: `cur ⊆ closureStep arts cur` by `List.mem_append_left`, then induct on `n`. -/
theorem closureIter_subset (arts : List (ModIdx × Nat × Installed)) (n : Nat) (cur : List ModIdx) :
    ∀ m, m ∈ cur → m ∈ closureIter arts n cur := by
  rw [closureIter_eq]
  exact GClosure.subset_iter _ _ _ n cur

theorem closureReach_self (arts : List (ModIdx × Nat × Installed)) (seeds : List ModIdx)
    {m : ModIdx} (hm : m ∈ seeds) : m ∈ closureReach arts seeds := by
  exact closureIter_subset arts _ seeds m hm

/-- Proof idea: `closureStep` is monotone in `cur`; induct on `n`. -/
theorem closureIter_mono (arts : List (ModIdx × Nat × Installed)) (n : Nat)
    {cur₁ cur₂ : List ModIdx} (hsub : ∀ m, m ∈ cur₁ → m ∈ cur₂) :
    ∀ m, m ∈ closureIter arts n cur₁ → m ∈ closureIter arts n cur₂ := by
  intro m hm
  rw [closureIter_eq] at hm ⊢
  exact GClosure.iter_mono _ _ _ n hsub m hm

theorem closureReach_mono_seeds (arts : List (ModIdx × Nat × Installed))
    {seeds₁ seeds₂ : List ModIdx} (hsub : ∀ m, m ∈ seeds₁ → m ∈ seeds₂) :
    ∀ m, m ∈ closureReach arts seeds₁ → m ∈ closureReach arts seeds₂ := by
  exact closureIter_mono arts _ hsub

/-- Every single expansion step adds `art.direct` for any `(m, ts, art) ∈ arts` with `m ∈ cur`.
Proof idea: unfold `closureStep` and use `List.mem_append_right` + `List.mem_flatMap`. -/
theorem mem_closureStep_direct {arts : List (ModIdx × Nat × Installed)} {cur : List ModIdx}
    {m d : ModIdx} {ts : Nat} {art : Installed}
    (hm : m ∈ cur) (hart : (m, ts, art) ∈ arts) (hd : d ∈ art.direct) :
    d ∈ closureStep arts cur := by
  exact (GClosure.mem_step arts (·.1) (·.2.2.direct)).mpr (Or.inr ⟨(m, ts, art), hart, hm, hd⟩)

/-- `closureIter` stabilizes on `arts` after `arts.length` steps.
Proof idea: track the count of indices in `arts.map Prod.fst` belonging to `cur`. If step `i` does
not add any new element of `arts.map Prod.fst` to `cur`, then every subsequent `closureStep` leaves
membership unchanged (`closureIter_fixpoint`); otherwise the count strictly increases, which can
happen at most `arts.length` times. -/
theorem closureReach_closed {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    {m d : ModIdx} {ts : Nat} {art : Installed}
    (hm : m ∈ closureReach arts seeds) (hart : (m, ts, art) ∈ arts) (hd : d ∈ art.direct) :
    d ∈ closureReach arts seeds := by
  unfold closureReach at hm ⊢
  rw [closureIter_eq] at hm ⊢
  exact GClosure.closed arts (·.1) (·.2.2.direct) (x := (m, ts, art)) hart hm hd

/-- Every element of `closureReach arts seeds` either belongs to `seeds` or is reachable via a chain
of direct imports in `arts`. Equivalently, any `S` containing `seeds` and closed under `art.direct`
for `arts` contains `closureReach arts seeds`.
Proof idea: induct on `n` in `closureIter arts n seeds`. -/
theorem closureReach_ind {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    {P : ModIdx → Prop}
    (hbase : ∀ m ∈ seeds, P m)
    (hstep : ∀ m ts art d, (m, ts, art) ∈ arts → P m → d ∈ art.direct → P d) :
    ∀ m ∈ closureReach arts seeds, P m := by
  intro m hm
  unfold closureReach at hm
  rw [closureIter_eq] at hm
  exact GClosure.iter_ind arts (·.1) (·.2.2.direct) _ seeds hbase
    (fun x hx hP y hy => hstep x.1 x.2.1 x.2.2 y hx hP hy) m hm

/-- Transitivity of `closureReach`.
Proof idea: apply `closureReach_ind` to `closureReach arts ([m₁])` with `P x := x ∈ closureReach arts seeds`,
using `hm₁` for the base case and `closureReach_closed` for the step. -/
theorem closureReach_trans {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    {m₁ m₂ : ModIdx}
    (hm₁ : m₁ ∈ closureReach arts seeds) (hm₂ : m₂ ∈ closureReach arts ([m₁])) :
    m₂ ∈ closureReach arts seeds := by
  exact closureReach_ind (P := fun x => x ∈ closureReach arts seeds)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx ▸ hm₁)
    (fun _ _ _ _ hart hP hd => closureReach_closed hP hart hd) m₂ hm₂

/-- `closureReach` is preserved when prepending a fresh artifact `a` not in `closureReach arts seeds`.
Proof idea: show by `closureReach_ind` in both directions that `a.1` is never hit from `seeds` when
`a.1 ∉ closureReach arts seeds` and `(arts.map Prod.fst)` is disjoint from `{a.1}`. -/
theorem closureReach_cons_of_not_mem {a : ModIdx × Nat × Installed}
    {arts : List (ModIdx × Nat × Installed)} {seeds : List ModIdx}
    (hfresh : a.1 ∉ closureReach arts seeds) :
    ∀ m, m ∈ closureReach (a :: arts) seeds ↔ m ∈ closureReach arts seeds := by
  intro m
  constructor
  · intro hm
    refine closureReach_ind (P := fun x => x ∈ closureReach arts seeds)
      (fun x hx => closureReach_self arts seeds hx) ?_ m hm
    intro m' ts art d hart hP hd
    rcases List.mem_cons.mp hart with heq | hart
    · subst heq
      exact absurd hP hfresh
    · exact closureReach_closed hP hart hd
  · intro hm
    exact closureReach_ind (P := fun x => x ∈ closureReach (a :: arts) seeds)
      (fun x hx => closureReach_self _ seeds hx)
      (fun _ _ _ _ hart hP hd => closureReach_closed hP (List.mem_cons_of_mem _ hart) hd) m hm

/-- `closureReach` on a closed suffix `arts'` of `arts` agrees with `closureReach` on `arts`.
Proof idea: both directions follow from `closureReach_ind` and `closureReach_closed`. -/
theorem closureReach_sublist_closed {arts arts' : List (ModIdx × Nat × Installed)}
    {seeds : List ModIdx}
    (hsub : ∀ p ∈ arts', p ∈ arts)
    (hclosed : ∀ m ∈ closureReach arts' seeds, ∀ ts art, (m, ts, art) ∈ arts → (m, ts, art) ∈ arts') :
    ∀ m, m ∈ closureReach arts seeds ↔ m ∈ closureReach arts' seeds := by
  intro m
  constructor
  · intro hm
    exact closureReach_ind (P := fun x => x ∈ closureReach arts' seeds)
      (fun x hx => closureReach_self _ seeds hx)
      (fun _ _ _ _ hart hP hd => closureReach_closed hP (hclosed _ hP _ _ hart) hd) m hm
  · intro hm
    exact closureReach_ind (P := fun x => x ∈ closureReach arts seeds)
      (fun x hx => closureReach_self _ seeds hx)
      (fun _ _ _ _ hart hP hd => closureReach_closed hP (hsub _ hart) hd) m hm

end Model

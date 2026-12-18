module

public import Model.Module.Syntax
public import LeapRefinement.EndStatement.ModuleWire

/-!
# Abstract module sections, wire decoding, and realization

Section syntax (`DRef`, `STerm`, `SRule`, `SKind`, `SIdentity`, `SRow`, `ASection`), deterministic
decoding from `Leap.EndStatement.ModuleWire.SectionRecords` (`decodeASection`, `Encodes`,
`Encodes.unique`), instantiation (`ASection.inst` and renaming functoriality `ASection.inst_rename`),
and the semantic section predicates (`RefsInstalled`, `SectionOf`, `Realized`).
-/

@[expose] public section

namespace Model

open Leap.EndStatement

/-! ### Abstract section trees and rows -/

/-- A declaration reference inside an abstract section: either an own row of the section or a row
of a sparse referenced dependency slot (`artifact/wire.rs`). -/
inductive DRef where
  | self (row : Nat)
  | dep (slot : Nat) (row : Nat)
  deriving DecidableEq, Repr

/-- Section-level term tree: `Term` with declaration references `DRef` in `const` and `proj`
(and no `free`, since artifacts carry closed declarations only). -/
inductive STerm where
  | bound (i : Nat)
  | sort (l : ULevel)
  | const (r : DRef) (us : List ULevel)
  | app (f a : STerm)
  | lam (dom body : STerm)
  | pi (dom body : STerm)
  | letE (ty val body : STerm)
  | proj (owner : DRef) (idx : Nat) (subject : STerm)
  | natLit (k : Nat)
  | strLit (s : String)
  deriving DecidableEq, Repr

/-- Section-level recursor rule (`artifact/decls.rs`). -/
structure SRule where
  ctor : DRef
  nfields : Nat
  rhs : STerm
  deriving DecidableEq, Repr

/-- Section-level declaration kind (`artifact/decls.rs`, `ModuleWire.KindRec`). -/
inductive SKind where
  | axiom
  | definition (value : STerm) (hints : Hints)
  | opaque
  | former (params indices : Nat) (ctors : List DRef) (recursive reflexive : Bool) (nested : Nat)
      (all : List DRef) (result index : ULevel)
  | ctor (induct : DRef) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List SRule) (k : Bool) (induct : DRef)
  | quotient (q : QuotKind)
  deriving DecidableEq, Repr

/-- Section-level identity payload (`artifact/decls.rs`, `ModuleWire.IdentityRec`). -/
inductive SIdentity where
  | absent
  | opaqueBody (body : STerm)
  | theoremFingerprint (fingerprint : Nat)
  | former (params indices : Nat) (ctors all : List DRef) (nested : Nat)
      (recursive reflexive unsafeFlag : Bool)
  | ctor (parent : DRef) (params fields : Nat) (unsafeFlag : Bool)
  deriving DecidableEq, Repr

/-- One declaration row inside an abstract section. -/
structure SRow where
  display : Name
  parent : Option Nat
  params : List Name
  type : STerm
  kind : SKind
  unsafeFlag : Bool
  partialFlag : Bool
  identity : SIdentity
  deriving DecidableEq, Repr

/-- An abstract module section: manifest header and declaration blocks. -/
structure ASection where
  name : String
  provenance : Provenance
  direct : List (String × Digest)
  referenced : List (String × Digest)
  blocks : List (List SRow)
  deriving DecidableEq

/-- All rows of a section in flat section order. -/
def ASection.flatRows (σ : ASection) : List SRow :=
  σ.blocks.flatten

/-- Total number of declaration rows in `σ`. -/
def ASection.rowCount (σ : ASection) : Nat :=
  σ.flatRows.length

/-! ### Deterministic decoding from `ModuleWire.SectionRecords` to `ASection` -/

/-- Value of little-endian 32-bit limbs (`artifact/arena.rs`). -/
def bigUintVal (limbs : List Nat) : Nat :=
  limbs.foldr (fun l acc => l + (2 ^ 32) * acc) 0

def decodeProvenance : ModuleWire.Provenance → Provenance
  | .source => .source
  | .standIn => .standIn
  | .stockBootstrap => .stockBootstrap

def decodeHint : ModuleWire.DefHint → Hints
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular p => .regular p

def decodeQuotKind : ModuleWire.QuotKind → QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

/-- `SELF_SLOT` wire sentinel (`0xffffffff`, `artifact/wire.rs`). -/
def selfSlot : UInt32 := 0xffffffff

/-- Decode a declaration reference `WireRow` into `DRef`. -/
def decodeDRef (r : ModuleWire.WireRow) : DRef :=
  if r.slot == selfSlot then .self r.index.toNat
  else .dep r.slot.toNat r.index.toNat

/-- Look up a local (`SELF_SLOT`) table entry in `arr`. Enforces `writer_tables_self_only`
(Finding A): any non-`SELF_SLOT` reference into a name/level/term table fails decoding. -/
def lookupSelf {α : Type} (arr : Array α) (r : ModuleWire.WireRow) : Option α :=
  if r.slot == selfSlot then arr[r.index.toNat]? else none

/-- Decode the section's `names` table in order (each entry may reference only earlier `SELF_SLOT`
entries). -/
def decodeNameTable (recs : List ModuleWire.NameRec) : Option (Array Name) :=
  recs.foldlM (init := #[]) fun acc rec =>
    match rec with
    | .root => some (acc.push .anonymous)
    | .str parent comp => do
        let p ← lookupSelf acc parent
        some (acc.push (.str p comp))
    | .num parent limbs => do
        let p ← lookupSelf acc parent
        some (acc.push (.num p (bigUintVal limbs)))

/-- Decode the section's `levels` table in order (`SELF_SLOT` only). -/
def decodeLevelTable (names : Array Name) (recs : List ModuleWire.LevelRec) :
    Option (Array ULevel) :=
  recs.foldlM (init := #[]) fun acc rec =>
    match rec with
    | .zero => some (acc.push .zero)
    | .param n => do
        let nm ← lookupSelf names n
        some (acc.push (.param nm))
    | .succ u => do
        let u' ← lookupSelf acc u
        some (acc.push (.succ u'))
    | .max u v => do
        let u' ← lookupSelf acc u
        let v' ← lookupSelf acc v
        some (acc.push (.max u' v'))
    | .imax u v => do
        let u' ← lookupSelf acc u
        let v' ← lookupSelf acc v
        some (acc.push (.imax u' v'))

/-- Decode the section's `terms` table in order (`SELF_SLOT` for levels/subterms; `DRef` for
declaration references). -/
def decodeTermTable (levels : Array ULevel) (recs : List ModuleWire.TermRec) :
    Option (Array STerm) :=
  recs.foldlM (init := #[]) fun acc rec =>
    match rec with
    | .bound i => some (acc.push (.bound i))
    | .sort l => do
        let l' ← lookupSelf levels l
        some (acc.push (.sort l'))
    | .const d ls => do
        let ls' ← ls.mapM (lookupSelf levels)
        some (acc.push (.const (decodeDRef d) ls'))
    | .app f a => do
        let f' ← lookupSelf acc f
        let a' ← lookupSelf acc a
        some (acc.push (.app f' a'))
    | .lam ty body => do
        let ty' ← lookupSelf acc ty
        let body' ← lookupSelf acc body
        some (acc.push (.lam ty' body'))
    | .pi ty body => do
        let ty' ← lookupSelf acc ty
        let body' ← lookupSelf acc body
        some (acc.push (.pi ty' body'))
    | .letE ty val body => do
        let ty' ← lookupSelf acc ty
        let val' ← lookupSelf acc val
        let body' ← lookupSelf acc body
        some (acc.push (.letE ty' val' body'))
    | .proj owner field subj => do
        let subj' ← lookupSelf acc subj
        some (acc.push (.proj (decodeDRef owner) field subj'))
    | .natLit limbs => some (acc.push (.natLit (bigUintVal limbs)))
    | .strLit text => some (acc.push (.strLit text))

def decodeKind (levels : Array ULevel) (terms : Array STerm) :
    ModuleWire.KindRec → Option SKind
  | .axiom => some .axiom
  | .definition val hint => do
      let v ← lookupSelf terms val
      some (.definition v (decodeHint hint))
  | .opaque => some .opaque
  | .inductive np ni ctors rec refl nst all res idx => do
      let res' ← lookupSelf levels res
      let idx' ← lookupSelf levels idx
      some (.former np ni (ctors.map decodeDRef) rec refl nst (all.map decodeDRef) res' idx')
  | .ctor owner np nf => some (.ctor (decodeDRef owner) np nf)
  | .recursor np ni nm nmin k owner rules => do
      let rules' ← rules.mapM fun rl => do
        let rhs' ← lookupSelf terms rl.rhs
        some ⟨decodeDRef rl.ctor, rl.fields, rhs'⟩
      some (.recursor np ni nm nmin rules' k (decodeDRef owner))
  | .quotient q => some (.quotient (decodeQuotKind q))

def decodeIdentity (terms : Array STerm) : ModuleWire.IdentityRec → Option SIdentity
  | .absent => some .absent
  | .opaqueBody body => do
      let b ← lookupSelf terms body
      some (.opaqueBody b)
  | .theoremFingerprint fp => some (.theoremFingerprint fp)
  | .former np ni ctors all nst rec refl u =>
      some (.former np ni (ctors.map decodeDRef) (all.map decodeDRef) nst rec refl u)
  | .ctor parent np nf u =>
      some (.ctor (decodeDRef parent) np nf u)

def decodeRow (names : Array Name) (levels : Array ULevel) (terms : Array STerm)
    (dm : ModuleWire.DirMember) (pl : ModuleWire.PayloadRec) : Option SRow := do
  let disp ← lookupSelf names dm.display
  let ps ← pl.params.mapM (lookupSelf names)
  let ty ← lookupSelf terms pl.ty
  let kind ← decodeKind levels terms pl.kind
  let id ← decodeIdentity terms pl.identity
  some ⟨disp, dm.parent, ps, ty, kind, pl.unsafeFlag, pl.partialFlag, id⟩

/-- Split flat `payload` according to `directory` block sizes and decode each block. -/
def decodeBlocks (names : Array Name) (levels : Array ULevel) (terms : Array STerm) :
    List ModuleWire.DirBlock → List ModuleWire.PayloadRec → Option (List (List SRow))
  | [], [] => some []
  | [], _ :: _ => none
  | blk :: blks, pls =>
      if pls.length < blk.members.length then none
      else do
        let hdPls := pls.take blk.members.length
        let tlPls := pls.drop blk.members.length
        let rows ← (blk.members.zip hdPls).mapM fun (dm, pl) =>
          decodeRow names levels terms dm pl
        let rest ← decodeBlocks names levels terms blks tlPls
        some (rows :: rest)

/-- Deterministically decode a wire `SectionRecords` into an abstract `ASection`, enforcing
`SELF_SLOT` on all name, level, and term tables (Finding A). -/
def decodeASection (recs : ModuleWire.SectionRecords) : Option ASection := do
  let names ← decodeNameTable recs.names
  let levels ← decodeLevelTable names recs.levels
  let terms ← decodeTermTable levels recs.terms
  let blocks ← decodeBlocks names levels terms recs.directory recs.payload
  some {
    name := recs.manifest.name
    provenance := decodeProvenance recs.manifest.tag
    direct := recs.manifest.direct
    referenced := recs.manifest.sparse
    blocks := blocks
  }

/-- `bytes` is a wire encoding of writer-shaped abstract section `σ` via the pure decoder
`ModuleWire.decodeSection` composed with `decodeASection`. -/
def Encodes (σ : ASection) (bytes : List UInt8) : Prop :=
  (ModuleWire.decodeSection bytes).bind decodeASection = some σ

/-- A byte vector determines at most one writer-shaped `ASection`.
Proof idea: immediate from `Option.some.inj` on `h₁.symm.trans h₂`. -/
theorem Encodes.unique {σ₁ σ₂ : ASection} {bytes : List UInt8}
    (h₁ : Encodes σ₁ bytes) (h₂ : Encodes σ₂ bytes) : σ₁ = σ₂ := by
  exact Option.some.inj (h₁.symm.trans h₂)

/-! ### Instantiation of abstract sections (`ASection.inst`) -/

def DRef.inst (own : Nat → Name) (deps : Nat → Nat → Name) : DRef → Name
  | .self row => own row
  | .dep slot row => deps slot row

def STerm.inst (own : Nat → Name) (deps : Nat → Nat → Name) : STerm → Term
  | .bound i => .bound i
  | .sort l => .sort l
  | .const r us => .const (r.inst own deps) us
  | .app f a => .app (f.inst own deps) (a.inst own deps)
  | .lam d b => .lam (d.inst own deps) (b.inst own deps)
  | .pi d b => .pi (d.inst own deps) (b.inst own deps)
  | .letE t v b => .letE (t.inst own deps) (v.inst own deps) (b.inst own deps)
  | .proj owner idx s => .proj (owner.inst own deps) idx (s.inst own deps)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

def SRule.inst (own : Nat → Name) (deps : Nat → Nat → Name) (rl : SRule) : Rule :=
  ⟨rl.ctor.inst own deps, rl.nfields, rl.rhs.inst own deps⟩

/-- Instantiate a section-level `SKind` into a `Model.Kind`.
In any artifact (native module), `check_relocation` fixes `Quot` and `Eq`, so every quotient row in
a section belongs to family `(`Quot, `Eq)`. -/
def SKind.inst (own : Nat → Name) (deps : Nat → Nat → Name) : SKind → Kind
  | .axiom => .axiom
  | .definition v h => .definition (v.inst own deps) h
  | .opaque => .opaque
  | .former np ni ctors rec refl nst all res idx =>
      .former np ni (ctors.map (·.inst own deps)) rec refl nst (all.map (·.inst own deps)) res idx
  | .ctor ind np nf => .ctor (ind.inst own deps) np nf
  | .recursor np ni nm nmin rules k ind =>
      .recursor np ni nm nmin (rules.map (·.inst own deps)) k (ind.inst own deps)
  | .quotient q => .quotient q `Quot `Eq

def SRow.inst (own : Nat → Name) (deps : Nat → Nat → Name) (idx : Nat) (r : SRow) : Row :=
  ⟨own idx, r.params, r.type.inst own deps, r.kind.inst own deps, r.unsafeFlag, r.partialFlag⟩

/-- Instantiate all rows of `σ` in flat section order. -/
def ASection.inst (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name) : List Row :=
  (List.finRange σ.rowCount).map fun i => (σ.flatRows[i.val]).inst own deps i.val

/-! ### Declaration references occurring inside a section -/

def STerm.refs : STerm → List DRef
  | .const r _ => [r]
  | .proj o _ s => o :: s.refs
  | .app f a => f.refs ++ a.refs
  | .lam d b | .pi d b => d.refs ++ b.refs
  | .letE t v b => t.refs ++ v.refs ++ b.refs
  | .bound _ | .sort _ | .natLit _ | .strLit _ => []

def SKind.refs : SKind → List DRef
  | .axiom | .opaque | .quotient _ => []
  | .definition v _ => v.refs
  | .former _ _ ctors _ _ _ all _ _ => ctors ++ all
  | .ctor ind _ _ => [ind]
  | .recursor _ _ _ _ rules _ ind => ind :: rules.flatMap (fun rl => rl.ctor :: rl.rhs.refs)

/-- Declaration references that appear only in the duplicate-check identity. -/
def SIdentity.refs : SIdentity → List DRef
  | .absent | .theoremFingerprint _ => []
  | .opaqueBody value => value.refs
  | .former _ _ ctors all _ _ _ _ => ctors ++ all
  | .ctor parent _ _ _ => [parent]

def SRow.refs (r : SRow) : List DRef :=
  (r.type.refs ++ r.kind.refs) ++ r.identity.refs

def ASection.refs (σ : ASection) : List DRef :=
  σ.flatRows.flatMap SRow.refs

/-! ### Instantiation functoriality and congruence lemmas -/

theorem DRef.inst_rename (φ : Renaming) (own : Nat → Name) (deps : Nat → Nat → Name) (r : DRef) :
    φ.f (r.inst own deps) = r.inst (φ.f ∘ own) (fun s i => φ.f (deps s i)) := by
  cases r <;> rfl

/-- Proof idea: structural induction on `t`, using `DRef.inst_rename` on `.const` and `.proj`. -/
theorem STerm.inst_rename (φ : Renaming) (own : Nat → Name) (deps : Nat → Nat → Name) (t : STerm) :
    (t.inst own deps).rename φ = t.inst (φ.f ∘ own) (fun s i => φ.f (deps s i)) := by
  induction t with
  | const r us => simp only [STerm.inst, Term.rename, DRef.inst_rename]
  | proj o idx s ih => simp only [STerm.inst, Term.rename, DRef.inst_rename, ih]
  | _ => simp_all [STerm.inst, Term.rename]

theorem SRule.inst_rename (φ : Renaming) (own : Nat → Name) (deps : Nat → Nat → Name) (rl : SRule) :
    (rl.inst own deps).rename φ = rl.inst (φ.f ∘ own) (fun s i => φ.f (deps s i)) := by
  simp [SRule.inst, Rule.rename, STerm.inst_rename, DRef.inst_rename]

/-- Proof idea: cases on `kd`; for `.quotient q`, `φ.fixed` fixes `` `Quot `` and `` `Eq `` since
both belong to `fixedNames`. -/
theorem SKind.inst_rename (φ : Renaming) (own : Nat → Name) (deps : Nat → Nat → Name) (kd : SKind) :
    (kd.inst own deps).rename φ = kd.inst (φ.f ∘ own) (fun s i => φ.f (deps s i)) := by
  cases kd with
  | quotient q =>
    simp only [SKind.inst, Kind.rename]
    rw [φ.fixed _ (by simp [fixedNames]), φ.fixed _ (by simp [fixedNames])]
  | _ =>
    simp [SKind.inst, Kind.rename, STerm.inst_rename, SRule.inst_rename, DRef.inst_rename,
      List.map_map, Function.comp_def]

theorem SRow.inst_rename (φ : Renaming) (own : Nat → Name) (deps : Nat → Nat → Name)
    (idx : Nat) (r : SRow) :
    (r.inst own deps idx).rename φ = r.inst (φ.f ∘ own) (fun s i => φ.f (deps s i)) idx := by
  simp [SRow.inst, Row.rename, STerm.inst_rename, SKind.inst_rename]

/-- Renaming an instantiated section is instantiating it with the renamed own/dep maps.
Proof idea: `List.map_map` + `SRow.inst_rename`. -/
theorem ASection.inst_rename (φ : Renaming) (own : Nat → Name) (deps : Nat → Nat → Name)
    (σ : ASection) :
    (σ.inst own deps).map (·.rename φ) = σ.inst (φ.f ∘ own) (fun s i => φ.f (deps s i)) := by
  simp [ASection.inst, List.map_map, Function.comp_def, SRow.inst_rename]

private theorem DRef.inst_congr_aux {own₁ own₂ : Nat → Name} {deps₁ deps₂ : Nat → Nat → Name}
    {L : List DRef}
    (hown : ∀ i, DRef.self i ∈ L → own₁ i = own₂ i)
    (hdep : ∀ s i, DRef.dep s i ∈ L → deps₁ s i = deps₂ s i)
    {r : DRef} (hr : r ∈ L) : r.inst own₁ deps₁ = r.inst own₂ deps₂ := by
  cases r with
  | self i => exact hown i hr
  | dep s i => exact hdep s i hr

private theorem STerm.inst_congr_aux {own₁ own₂ : Nat → Name} {deps₁ deps₂ : Nat → Nat → Name}
    {L : List DRef}
    (hown : ∀ i, DRef.self i ∈ L → own₁ i = own₂ i)
    (hdep : ∀ s i, DRef.dep s i ∈ L → deps₁ s i = deps₂ s i) :
    ∀ t : STerm, (∀ r ∈ t.refs, r ∈ L) → t.inst own₁ deps₁ = t.inst own₂ deps₂
  | .bound _, _ | .sort _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .const r us, h => by
      simp only [STerm.inst]
      rw [DRef.inst_congr_aux hown hdep (h r (by simp [STerm.refs]))]
  | .app f a, h => by
      simp only [STerm.inst]
      rw [STerm.inst_congr_aux hown hdep f (fun r hr => h r (by simp [STerm.refs, hr])),
        STerm.inst_congr_aux hown hdep a (fun r hr => h r (by simp [STerm.refs, hr]))]
  | .lam d b, h => by
      simp only [STerm.inst]
      rw [STerm.inst_congr_aux hown hdep d (fun r hr => h r (by simp [STerm.refs, hr])),
        STerm.inst_congr_aux hown hdep b (fun r hr => h r (by simp [STerm.refs, hr]))]
  | .pi d b, h => by
      simp only [STerm.inst]
      rw [STerm.inst_congr_aux hown hdep d (fun r hr => h r (by simp [STerm.refs, hr])),
        STerm.inst_congr_aux hown hdep b (fun r hr => h r (by simp [STerm.refs, hr]))]
  | .letE t v b, h => by
      simp only [STerm.inst]
      rw [STerm.inst_congr_aux hown hdep t (fun r hr => h r (by simp [STerm.refs, hr])),
        STerm.inst_congr_aux hown hdep v (fun r hr => h r (by simp [STerm.refs, hr])),
        STerm.inst_congr_aux hown hdep b (fun r hr => h r (by simp [STerm.refs, hr]))]
  | .proj o idx s, h => by
      simp only [STerm.inst]
      rw [DRef.inst_congr_aux hown hdep (h o (by simp [STerm.refs])),
        STerm.inst_congr_aux hown hdep s (fun r hr => h r (by simp [STerm.refs, hr]))]

private theorem SKind.inst_congr_aux {own₁ own₂ : Nat → Name} {deps₁ deps₂ : Nat → Nat → Name}
    {L : List DRef}
    (hown : ∀ i, DRef.self i ∈ L → own₁ i = own₂ i)
    (hdep : ∀ s i, DRef.dep s i ∈ L → deps₁ s i = deps₂ s i) :
    ∀ kd : SKind, (∀ r ∈ kd.refs, r ∈ L) → kd.inst own₁ deps₁ = kd.inst own₂ deps₂
  | .axiom, _ | .opaque, _ | .quotient _, _ => rfl
  | .definition v hs, h => by
      simp only [SKind.inst]
      rw [STerm.inst_congr_aux hown hdep v (fun r hr => h r (by simpa [SKind.refs] using hr))]
  | .former np ni ctors rec refl nst all res idx, h => by
      simp only [SKind.inst]
      rw [List.map_congr_left (fun r hr => DRef.inst_congr_aux hown hdep
            (h r (by simp [SKind.refs, hr]))),
        List.map_congr_left (l := all) (fun r hr => DRef.inst_congr_aux hown hdep
            (h r (by simp [SKind.refs, hr])))]
  | .ctor ind np nf, h => by
      simp only [SKind.inst]
      rw [DRef.inst_congr_aux hown hdep (h ind (by simp [SKind.refs]))]
  | .recursor np ni nm nmin rules kf ind, h => by
      simp only [SKind.inst]
      rw [DRef.inst_congr_aux hown hdep (h ind (by simp [SKind.refs]))]
      congr 1
      refine List.map_congr_left fun rl hrl => ?_
      simp only [SRule.inst]
      rw [DRef.inst_congr_aux hown hdep (h rl.ctor (by
            simp only [SKind.refs, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨rl, hrl, Or.inl rfl⟩)),
        STerm.inst_congr_aux hown hdep rl.rhs (fun r hr => h r (by
            simp only [SKind.refs, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨rl, hrl, Or.inr hr⟩))]

/-- Proof idea: structural induction on `t` tracking membership in `t.refs`. -/
theorem STerm.inst_congr {own₁ own₂ : Nat → Name} {deps₁ deps₂ : Nat → Nat → Name} {t : STerm}
    (hown : ∀ i, DRef.self i ∈ t.refs → own₁ i = own₂ i)
    (hdep : ∀ s i, DRef.dep s i ∈ t.refs → deps₁ s i = deps₂ s i) :
    t.inst own₁ deps₁ = t.inst own₂ deps₂ := by
  exact STerm.inst_congr_aux hown hdep t fun _ hr => hr

/-- Proof idea: cases on `kd`, using `STerm.inst_congr` and `List.map_congr_left`. -/
theorem SKind.inst_congr {own₁ own₂ : Nat → Name} {deps₁ deps₂ : Nat → Nat → Name} {kd : SKind}
    (hown : ∀ i, DRef.self i ∈ kd.refs → own₁ i = own₂ i)
    (hdep : ∀ s i, DRef.dep s i ∈ kd.refs → deps₁ s i = deps₂ s i) :
    kd.inst own₁ deps₁ = kd.inst own₂ deps₂ := by
  exact SKind.inst_congr_aux hown hdep kd fun _ hr => hr

/-- Congruence of `ASection.inst`: depends only on `own` at `< σ.rowCount` and `deps` at
referenced `(slot, row)` pairs.
Proof idea: `List.map_congr_left` on `finRange`, applying `STerm.inst_congr` and `SKind.inst_congr`. -/
theorem ASection.inst_congr {σ : ASection} {own₁ own₂ : Nat → Name}
    {deps₁ deps₂ : Nat → Nat → Name}
    (hown : ∀ i, i < σ.rowCount → own₁ i = own₂ i)
    (hself : ∀ i, DRef.self i ∈ σ.refs → own₁ i = own₂ i)
    (hdep : ∀ s i, DRef.dep s i ∈ σ.refs → deps₁ s i = deps₂ s i) :
    σ.inst own₁ deps₁ = σ.inst own₂ deps₂ := by
  unfold ASection.inst
  refine List.map_congr_left fun i _ => ?_
  have hmem : σ.flatRows[i.val] ∈ σ.flatRows := List.getElem_mem _
  have hsub : ∀ r ∈ (σ.flatRows[i.val]).refs, r ∈ σ.refs := fun r hr =>
    List.mem_flatMap.mpr ⟨_, hmem, hr⟩
  simp only [SRow.inst]
  rw [hown i.val i.isLt,
    STerm.inst_congr_aux hself hdep _ (fun r hr =>
      hsub r (List.mem_append_left _ (List.mem_append_left _ hr))),
    SKind.inst_congr_aux hself hdep _ (fun r hr =>
      hsub r (List.mem_append_left _ (List.mem_append_right _ hr)))]

theorem ASection.inst_length (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name) :
    (σ.inst own deps).length = σ.rowCount := by
  simp [ASection.inst]

theorem ASection.inst_map_name (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name) :
    (σ.inst own deps).map (·.name) = (List.finRange σ.rowCount).map fun i => own i.val := by
  simp [ASection.inst, List.map_map, Function.comp_def, SRow.inst]

theorem ASection.inst_getElem? (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name)
    (i : Nat) (hi : i < σ.rowCount) :
    (σ.inst own deps)[i]? = some ((σ.flatRows[i]'hi).inst own deps i) := by
  simp [ASection.inst, hi]
  rfl

/-! ### Dependency lookup, relocation laws, `RefsInstalled`, `SectionOf`, and `Realized` -/

/-- Row name of sparse dependency slot `slot`, row `row`, resolved in `k` via `σ.referenced`. -/
def depRowOf (k : KM) (σ : ASection) (slot row : Nat) : Name :=
  match σ.referenced[slot]? with
  | none => .anonymous
  | some (refName, _) =>
      match k.artifactByName refName with
      | none => .anonymous
      | some (_, art) => (art.rows[row]?).getD .anonymous

/-- Every `DRef` occurring in `σ` is in bounds for `σ` and the artifacts installed in `k`. -/
def RefsInBounds (k : KM) (σ : ASection) : Prop :=
  (∀ i, DRef.self i ∈ σ.refs → i < σ.rowCount) ∧
  (∀ s i, DRef.dep s i ∈ σ.refs →
    ∃ refName refHash idx art,
      σ.referenced[s]? = some (refName, refHash) ∧
      k.artifactByName refName = some (idx, art) ∧
      i < art.rows.length)

/-- Row naming `ν` fixes every fixed display name and maps no non-fixed display name into
`fixedNames` (`check_relocation`, `decls.rs:365-375` + `_leap_copy` component). -/
def FixedPreserving (σ : ASection) (ν : Nat → Name) : Prop :=
  ∀ i (hi : i < σ.rowCount),
    let disp := (σ.flatRows[i]'hi).display
    (disp ∈ fixedNames → ν i = disp) ∧
    (disp ∉ fixedNames → ν i ∉ fixedNames)

/-- Starting flat row offset of block `bIdx` in `σ.blocks`. -/
def ASection.blockOffset (σ : ASection) (bIdx : Nat) : Nat :=
  ((σ.blocks.take bIdx).map (·.length)).sum

/-- Generated child names (`parent = some p`) keep their last string component over the actual
name of their block-local parent (`decls.rs:330-345`). -/
def RecSuffixPreserving (σ : ASection) (ν : Nat → Name) : Prop :=
  ∀ (bIdx : Nat) (blk : List SRow), σ.blocks[bIdx]? = some blk →
    let off := σ.blockOffset bIdx
    ∀ (j : Nat) (r : SRow), blk[j]? = some r →
      ∀ p, r.parent = some p →
        p < j ∧
        ∃ (pr : SRow) (suffix : String),
          blk[p]? = some pr ∧
          r.display = .str pr.display suffix ∧
          ν (off + j) = .str (ν (off + p)) suffix

/-- Every recursor row in `σ` carries a `parent = some p` pointing to its generating type inside the
same block (`decls.rs:70-78`), so its name is `.str (ν (off + p)) suffix`. -/
def RecParentsRecorded (σ : ASection) (ν : Nat → Name) : Prop :=
  ∀ (bIdx : Nat) (blk : List SRow), σ.blocks[bIdx]? = some blk →
    let off := σ.blockOffset bIdx
    ∀ (j : Nat) (r : SRow), blk[j]? = some r →
      (∃ np ni nm nmin rules kf ind, r.kind = .recursor np ni nm nmin rules kf ind) →
      ∀ base suffix, ν (off + j) = .str base suffix →
        ∃ p, r.parent = some p ∧ p < j ∧ ν (off + p) = base

/-- Manifest and sparse-reference check in state `k` for importing or committing `M` with section
`σ` (`manifest.rs:58-123`, `artifact/mod.rs:40-42`). -/
def RefsInstalled (k : KM) (M : ModuleArg) (σ : ASection) : Prop :=
  σ.name = M.name ∧
  k.nativeNameOf M.index = some M.name ∧
  k.artifactOf M.index = none ∧
  List.Forall₂
    (fun (imp : ModIdx × Digest) (dir : String × Digest) =>
      ∃ art, k.artifactOf imp.1 = some art ∧
        art.name = dir.1 ∧ art.hash = imp.2 ∧ imp.2 = dir.2 ∧ art.toolchain = M.toolchain)
    M.imports σ.direct ∧
  (σ.referenced.map Prod.fst).Nodup ∧
  ∀ p ∈ σ.referenced,
    ∃ idx art, idx ∈ closureOf' k (M.imports.map Prod.fst) ∧
      k.artifactOf idx = some art ∧
      art.name = p.1 ∧ art.hash = p.2 ∧ art.toolchain = M.toolchain

private theorem flatten_getElem?_of_block {α : Type} {blocks : List (List α)} {b j : Nat}
    {block : List α} {row : α} (atBlock : blocks[b]? = some block)
    (atRow : block[j]? = some row) :
    blocks.flatten[((blocks.take b).map List.length).sum + j]? = some row := by
  induction blocks generalizing b with
  | nil => simp at atBlock
  | cons first blocks ih =>
    cases b with
    | zero =>
      have same : first = block := Option.some.inj atBlock
      subst block
      have inside := (List.getElem?_eq_some_iff.mp atRow).1
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatten_cons]
      rw [List.getElem?_append_left inside]
      exact atRow
    | succ b =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc, List.flatten_cons]
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih atBlock

/-- Semantic agreement of a row's wire identity with its installed row and originating declaration.
A theorem fingerprint retains the declaration class but carries no proof term. -/
def SRow.IdentityAgrees (r : SRow) (own : Nat → Name) (deps : Nat → Nat → Name)
    (idx : Nat) (d : Decl) : Prop :=
  let row := r.inst own deps idx
  let sig : Signature := ⟨row.name, row.params, row.type⟩
  match r.identity with
  | .absent => True
  | .opaqueBody value => d = .opaque sig (value.inst own deps) row.unsafeFlag
  | .theoremFingerprint _ => ∃ body, d = .theorem sig body
  | .former np ni ctors all _ _ _ unsafeFlag =>
      row.unsafeFlag = unsafeFlag ∧ ∃ rec refl nested res index,
        row.kind = .former np ni (ctors.map (·.inst own deps)) rec refl nested
          (all.map (·.inst own deps)) res index
  | .ctor parent np nf unsafeFlag =>
      row.unsafeFlag = unsafeFlag ∧ row.kind = .ctor (parent.inst own deps) np nf

/-- Each block's identity payload agrees with the declaration that produced the block. -/
def ASection.IdentitiesAgree (σ : ASection) (own : Nat → Name) (deps : Nat → Nat → Name)
    (entries : List MEntry) : Prop :=
  ∀ (b : Nat) (block : List SRow) (entry : MEntry), σ.blocks[b]? = some block →
    entries[b]? = some entry → ∀ (j : Nat) (row : SRow), block[j]? = some row →
      row.IdentityAgrees own deps (σ.blockOffset b + j) entry.decl

theorem SRow.IdentityAgrees.rename {r : SRow} {own : Nat → Name} {deps : Nat → Nat → Name}
    {idx : Nat} {d : Decl} (h : r.IdentityAgrees own deps idx d) (φ : Renaming) :
    r.IdentityAgrees (φ.f ∘ own) (fun s i => φ.f (deps s i)) idx (d.rename φ) := by
  have renamed := r.inst_rename φ own deps idx
  unfold IdentityAgrees at h ⊢
  rw [← renamed]
  cases identity : r.identity <;> simp only [identity] at h ⊢
  case opaqueBody body =>
    rw [← STerm.inst_rename]
    exact congrArg (Decl.rename φ) h
  case theoremFingerprint =>
    obtain ⟨body, shape⟩ := h
    exact ⟨body.rename φ, congrArg (Decl.rename φ) shape⟩
  case former =>
    obtain ⟨safety, rec, refl, nested, res, index, shape⟩ := h
    exact ⟨safety, rec, refl, nested, res, index, by
      simp only [Row.rename, shape, Kind.rename, List.map_map, Function.comp_def,
        DRef.inst_rename]⟩
  case ctor =>
    obtain ⟨safety, shape⟩ := h
    exact ⟨safety, by simp only [Row.rename, shape, Kind.rename, DRef.inst_rename]⟩

theorem SRow.IdentityAgrees.congr {r : SRow} {own₁ own₂ deps₁ deps₂} {idx : Nat} {d : Decl}
    (h : r.IdentityAgrees own₁ deps₁ idx d)
    (row : r.inst own₁ deps₁ idx = r.inst own₂ deps₂ idx)
    (refs : ∀ ref ∈ r.identity.refs, ref.inst own₁ deps₁ = ref.inst own₂ deps₂) :
    r.IdentityAgrees own₂ deps₂ idx d := by
  unfold IdentityAgrees at h ⊢
  rw [← row]
  cases identity : r.identity <;> simp only [identity, SIdentity.refs] at h refs ⊢
  case opaqueBody body =>
    rw [← STerm.inst_congr (own₁ := own₁) (own₂ := own₂)
      (deps₁ := deps₁) (deps₂ := deps₂) (t := body) (fun i hi => refs (.self i) hi)
      (fun slot i hi => refs (.dep slot i) hi)]
    exact h
  case theoremFingerprint => exact h
  case former _ _ ctors all _ _ _ _ =>
    rw [← List.map_congr_left (l := ctors) (fun r hr => refs r (List.mem_append_left _ hr)),
      ← List.map_congr_left (l := all) (fun r hr => refs r (List.mem_append_right _ hr))]
    exact h
  case ctor parent _ _ _ =>
    rw [← refs parent (List.mem_singleton_self _)]
    exact h

theorem ASection.IdentitiesAgree.rename {σ : ASection} {own₁ own₂ deps₁ deps₂}
    {entries : List MEntry} {mapEntry : MEntry → MEntry}
    (h : σ.IdentitiesAgree own₁ deps₁ entries) (φ : Renaming)
    (decl : ∀ e, (mapEntry e).decl = e.decl.rename φ)
    (own : ∀ i, i < σ.rowCount → φ.f (own₁ i) = own₂ i)
    (selfRef : ∀ i, DRef.self i ∈ σ.refs → φ.f (own₁ i) = own₂ i)
    (depRef : ∀ slot i, DRef.dep slot i ∈ σ.refs → φ.f (deps₁ slot i) = deps₂ slot i) :
    σ.IdentitiesAgree own₂ deps₂ (entries.map mapEntry) := by
  intro b block entry atBlock atEntry j row atRow
  rw [List.getElem?_map] at atEntry
  obtain ⟨original, atOriginal, rfl⟩ := Option.map_eq_some_iff.mp atEntry
  rw [decl]
  have atFlat : σ.flatRows[σ.blockOffset b + j]? = some row :=
    flatten_getElem?_of_block atBlock atRow
  have inside : σ.blockOffset b + j < σ.rowCount := (List.getElem?_eq_some_iff.mp atFlat).1
  have inSection : row ∈ σ.flatRows := List.mem_of_getElem? atFlat
  have inRefs (ref : DRef) (mem : ref ∈ row.refs) : ref ∈ σ.refs :=
    List.mem_flatMap.mpr ⟨_, inSection, mem⟩
  have rowEq : row.inst (φ.f ∘ own₁) (fun slot i => φ.f (deps₁ slot i)) (σ.blockOffset b + j) =
      row.inst own₂ deps₂ (σ.blockOffset b + j) := by
    simp only [SRow.inst, Function.comp_apply]
    rw [own _ inside,
      STerm.inst_congr_aux (own₁ := φ.f ∘ own₁) selfRef depRef _ (fun r hr =>
        inRefs r (List.mem_append_left _ (List.mem_append_left _ hr))),
      SKind.inst_congr_aux (own₁ := φ.f ∘ own₁) selfRef depRef _ (fun r hr =>
        inRefs r (List.mem_append_left _ (List.mem_append_right _ hr)))]
  apply (h b block original atBlock atOriginal j row atRow).rename φ |>.congr rowEq
  intro ref mem
  apply DRef.inst_congr_aux (own₁ := φ.f ∘ own₁) selfRef depRef
  exact inRefs ref (List.mem_append_right _ mem)

/-- Writer-side section relation (`artifact/mod.rs:256-294, 353-450`): the flushed entries owned by
`M.index` in `k` instantiate `σ` with their own names and `depRowOf k σ`. -/
def SectionOf (k : KM) (M : ModuleArg) (σ : ASection) : Prop :=
  let ownEntries := k.entries.filter (·.owner == some M.index)
  let ownRows := ownEntries.flatMap (·.wireRows)
  let ownFn : Nat → Name := fun i => (ownRows[i]?.map (·.name)).getD .anonymous
  RefsInstalled k M σ ∧
  RefsInBounds k σ ∧
  ownRows = σ.inst ownFn (depRowOf k σ) ∧
  σ.blocks.map (·.length) = ownEntries.map (·.rows.length) ∧
  (ownRows.map (·.name)).Nodup ∧
  FixedPreserving σ ownFn ∧
  RecSuffixPreserving σ ownFn ∧
  RecParentsRecorded σ ownFn ∧
  σ.IdentitiesAgree ownFn (depRowOf k σ) ownEntries

theorem SectionOf.identities_agree {k : KM} {M : ModuleArg} {σ : ASection}
    (h : SectionOf k M σ) :
    let ownEntries := k.entries.filter (·.owner == some M.index)
    let ownFn := fun i => ((ownEntries.flatMap (·.wireRows))[i]?.map (·.name)).getD .anonymous
    σ.IdentitiesAgree ownFn (depRowOf k σ) ownEntries :=
  h.2.2.2.2.2.2.2.2

/-- Reader-side realization relation (`artifact/mod.rs:494-528`, `decls.rs:298-363, 687-745`):
replaying `σ` in `k` installs `new` with fresh, injective, fixed-preserving, recursor-suffix-
preserving row naming `ν`. -/
def Realized (k : KM) (M : ModuleArg) (σ : ASection) (ν : Nat → Name) (new : List MEntry) : Prop :=
  RefsInBounds k σ ∧
  (∀ i j, i < σ.rowCount → j < σ.rowCount → ν i = ν j → i = j) ∧
  (∀ i, i < σ.rowCount → FreshName k.toK.entries (ν i)) ∧
  FixedPreserving σ ν ∧
  RecSuffixPreserving σ ν ∧
  new.flatMap (·.wireRows) = σ.inst ν (depRowOf k σ) ∧
  σ.blocks.map (·.length) = new.map (·.rows.length) ∧
  (∀ e ∈ new, e.checked = true ∧ e.owner = some M.index ∧ e.imported = true) ∧
  (∀ i e, new[i]? = some e → ∀ r ∈ e.rows, ∀ qk fam eqName,
    r.kind = .quotient qk fam eqName → qk ≠ .type →
    ¬ ∃ r' ∈ logical (k.toK.entries ++ (new.take i).map (·.toEntry)),
        ∃ eq', r'.kind = .quotient qk fam eq')

end Model

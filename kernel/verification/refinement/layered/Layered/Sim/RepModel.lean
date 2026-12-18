import Model.Step
import Layered.Check.InputPrefix
import Layered.Check.NameTables
import LeapRefinement.Terms.Store

/-!
# Milestone 2 model-coupling clauses: `Denotes*`, `RepRows`, `RepMarksModel`, `RepJobsModel`

Defines the handle-denotation relations into `Model` (`DenotesName`, `DenotesLevel`, `DenotesTerm`,
`DenotesRule`, `DenotesKind`, `DenotesSig`, `DenotesRow`), arena monotonicity (`ArenasExtend`),
ghost checkpoint state (`SavedMark`, `RepGhost`), and the three model-coupling clauses of `Rep`:
- `RepRows` (including `DeclIdentityOK` for `identical_redeclaration` and `SafeBlockRefs` for
  container catalogues in inductive checking);
- `RepMarksModel` (carrying full `RepRows` at each saved checkpoint);
- `RepJobsModel` (relating `s.jobs` to the unchecked deferred entries of `k`).
-/

namespace Layered.Sim

open Aeneas Aeneas.Std Kernel Leap.EndStatement Layered.Check
open Model (Name ULevel Term Hints Rule QuotKind Kind Row Signature Safety CtorDecl IndDecl
  MutualDef Decl Entry K allRows logical)

/-! ### Handle denotation into `Model` trees -/

/-- Handle `n` denotes `nm : Model.Name` in `s.env.name_keys`. -/
def DenotesName (s : parse.Input) (n : U32) (nm : Name) : Prop :=
  NameKeyDenotes (arenaCell s.env.name_keys) n nm

/-- Handle `l` denotes `u : Model.ULevel` in `s.t.u.levels` and `s.env.name_keys`. -/
inductive DenotesLevel (s : parse.Input) : U32 → ULevel → Prop where
  | zero {l} :
      arenaCell s.t.u.levels l.val = some .Zero → DenotesLevel s l .zero
  | param {l p nm} :
      arenaCell s.t.u.levels l.val = some (.Param p) → DenotesName s p nm →
      DenotesLevel s l (.param nm)
  | succ {l a u} :
      arenaCell s.t.u.levels l.val = some (.Succ a) → DenotesLevel s a u →
      DenotesLevel s l (.succ u)
  | max {l a b u v} :
      arenaCell s.t.u.levels l.val = some (.Max a b) →
      DenotesLevel s a u → DenotesLevel s b v →
      DenotesLevel s l (.max u v)
  | imax {l a b u v} :
      arenaCell s.t.u.levels l.val = some (.IMax a b) →
      DenotesLevel s a u → DenotesLevel s b v →
      DenotesLevel s l (.imax u v)

/-- Handle `e` denotes `tm : Model.Term` in `s.t.scope`, `s.t.u.levels`, and
`s.env.name_keys`. -/
inductive DenotesTerm (s : parse.Input) : U32 → Term → Prop where
  | bound {e i} :
      termCell s.t.scope e.val = some (.Bound i) → DenotesTerm s e (.bound i.val)
  | free {e v} :
      termCell s.t.scope e.val = some (.Free v) → DenotesTerm s e (.free v.val)
  | sort {e l u} :
      termCell s.t.scope e.val = some (.«Sort» l) → DenotesLevel s l u →
      DenotesTerm s e (.sort u)
  | const {e n us nm ls} :
      termCell s.t.scope e.val = some (.Const n us) →
      DenotesName s n nm → List.Forall₂ (DenotesLevel s) (UniverseArgs.toList us) ls →
      DenotesTerm s e (.const nm ls)
  | app {e f a tf ta} :
      termCell s.t.scope e.val = some (.App f a) →
      DenotesTerm s f tf → DenotesTerm s a ta →
      DenotesTerm s e (.app tf ta)
  | lam {e t b tt tb} :
      termCell s.t.scope e.val = some (.Lam t b) →
      DenotesTerm s t tt → DenotesTerm s b tb →
      DenotesTerm s e (.lam tt tb)
  | pi {e t b tt tb} :
      termCell s.t.scope e.val = some (.Pi t b) →
      DenotesTerm s t tt → DenotesTerm s b tb →
      DenotesTerm s e (.pi tt tb)
  | letE {e t v b tt tv tb} :
      termCell s.t.scope e.val = some (.Let t v b) →
      DenotesTerm s t tt → DenotesTerm s v tv → DenotesTerm s b tb →
      DenotesTerm s e (.letE tt tv tb)
  | proj {e n i a nm ta} :
      termCell s.t.scope e.val = some (.Proj n i a) →
      DenotesName s n nm → DenotesTerm s a ta →
      DenotesTerm s e (.proj nm i.val ta)
  | natLit {e n} :
      termCell s.t.scope e.val = some (.Nat n) → DenotesTerm s e (.natLit n.val)
  | strLit {e str} :
      termCell s.t.scope e.val = some (.Str str) → DenotesTerm s e (.strLit str)

def hintsOfRaw : env.Hints → Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

def quotKindOfStr? : String → Option QuotKind
  | "type" => some .type
  | "ctor" => some .ctor
  | "lift" => some .lift
  | "ind" => some .ind
  | _ => none

/-- Raw `env.Rule` denotes `Model.Rule` in `s`. -/
def DenotesRule (s : parse.Input) (raw : env.Rule) (rl : Rule) : Prop :=
  DenotesName s raw.ctor rl.ctor ∧ raw.nfields.val = rl.nfields ∧ DenotesTerm s raw.rhs rl.rhs

/-- Raw `env.Kind` denotes `Model.Kind` in `s`.
For `.Quot str`, only `qk` is stored physically on `env.Kind`; `family` and `eqName` are ghost
metadata tracked by `Model.Row`. -/
def DenotesKind (s : parse.Input) : env.Kind → Kind → Prop
  | .Axiom, .axiom => True
  | .Definition vh h, .definition v h' => DenotesTerm s vh v ∧ hintsOfRaw h = h'
  | .Opaque, .opaque => True
  | .Inductive np ni ctors rec refl nst all res idx,
    .former np' ni' ctors' rec' refl' nst' all' res' idx' =>
      np.val = np' ∧ ni.val = ni' ∧
      List.Forall₂ (DenotesName s) ctors.val ctors' ∧
      rec = rec' ∧ refl = refl' ∧ nst.val = nst' ∧
      List.Forall₂ (DenotesName s) all.val all' ∧
      DenotesLevel s res res' ∧ DenotesLevel s idx idx'
  | .Constructor ind np nf, .ctor ind' np' nf' =>
      DenotesName s ind ind' ∧ np.val = np' ∧ nf.val = nf'
  | .Recursor np ni nm nmin rules kf ind, .recursor np' ni' nm' nmin' rules' kf' ind' =>
      np.val = np' ∧ ni.val = ni' ∧ nm.val = nm' ∧ nmin.val = nmin' ∧
      List.Forall₂ (DenotesRule s) rules.val rules' ∧ kf = kf' ∧ DenotesName s ind ind'
  | .Quot str, .quotient qk _ _ => quotKindOfStr? str = some qk
  | _, _ => False

/-- Raw `env.Decl`'s signature (`name`, `params`, `ty`) denotes `Model.Signature`. -/
def DenotesSig (s : parse.Input) (raw : env.Decl) (sig : Signature) : Prop :=
  DenotesName s raw.«name» sig.name ∧
  List.Forall₂ (DenotesName s) raw.params.val sig.params ∧
  DenotesTerm s raw.ty sig.type

/-- Raw `env.Decl` denotes `Model.Row` in `s`. -/
structure DenotesRow (s : parse.Input) (raw : env.Decl) (r : Row) : Prop where
  «name» : DenotesName s raw.«name» r.name
  params : List.Forall₂ (DenotesName s) raw.params.val r.params
  type : DenotesTerm s raw.ty r.type
  kind : DenotesKind s raw.kind r.kind
  unsafeEq : raw.unsafe_ = r.unsafeFlag
  partialEq : raw.«partial» = r.partialFlag

/-- Every occupied cell of the seven term arenas of `t₀` keeps its value in `t`. -/
def TermCellsExtend (t₀ t : term.Terms) : Prop :=
  Leap.Refinement.Terms.TermArenasExtend t₀.scope t.scope

theorem TermCellsExtend.node {t₀ t : term.Terms} (h : TermCellsExtend t₀ t) {i : Nat}
    {x : expr_ast.Node} (hx : termCell t₀.scope i = some x) :
    termCell t.scope i = some x :=
  h.cells i x hx

/-- Term and name arenas of `s₀` are prefixes of `s`'s, and every occupied cell of those arenas in
`s₀` keeps its value in `s`. -/
def ArenasExtend (s₀ s : parse.Input) : Prop :=
  TermsPrefix s₀.t s.t ∧ NamesPrefix s₀.env s.env ∧ TermCellsExtend s₀.t s.t ∧
    Leap.Refinement.Terms.ArenaExtends s₀.t.u.levels s.t.u.levels ∧
    Leap.Refinement.Terms.ArenaExtends s₀.env.names s.env.names ∧
    Leap.Refinement.Terms.ArenaExtends s₀.env.name_keys s.env.name_keys

/-! ### Identity and safe-block-reference clauses -/

/-- `Decl.identity` matches `Decl.kind`/`Decl.unsafe_` and earlier `.theorem`/`.opaque` entries. -/
def DeclIdentityOK (s : parse.Input) (es : List Entry) (rows : U32 → Option env.Decl) : Prop :=
  ∀ h d, rows h = some d →
    match d.identity with
    | none => True
    | some (.Inductive params indices ctors all _ _ _ unsafe_) =>
        ∃ rec refl nst res idx,
          d.kind = .Inductive params indices ctors rec refl nst all res idx ∧
          d.unsafe_ = unsafe_
    | some (.Constructor induct params fields unsafe_) =>
        d.kind = .Constructor induct params fields ∧ d.unsafe_ = unsafe_
    | some (.Body val true) =>
        ∃ e ∈ es, ∃ sig v, e.decl = .theorem sig v ∧ DenotesSig s d sig ∧ DenotesTerm s val v
    | some (.Theorem _) =>
        ∃ e ∈ es, ∃ sig v, e.decl = .theorem sig v ∧ DenotesSig s d sig
    | some (.Body val false) =>
        ∃ e ∈ es, ∃ sig v u, e.decl = .opaque sig v u ∧
          DenotesSig s d sig ∧ DenotesTerm s val v ∧ d.unsafe_ = u

def isInductiveKind : env.Kind → Prop
  | .Inductive .. => True
  | _ => False

def isConstructorKind : env.Kind → Prop
  | .Constructor .. => True
  | _ => False

/-- Name handle `m` occurs as a `Const` head or `Proj` owner in the term tree at `e` in `t`. -/
inductive MentionsName (t : term.Terms) : U32 → U32 → Prop where
  | const {e n us} :
      termCell t.scope e.val = some (.Const n us) → MentionsName t e n
  | appL {e f a m} :
      termCell t.scope e.val = some (.App f a) → MentionsName t f m → MentionsName t e m
  | appR {e f a m} :
      termCell t.scope e.val = some (.App f a) → MentionsName t a m → MentionsName t e m
  | lamT {e ty b m} :
      termCell t.scope e.val = some (.Lam ty b) → MentionsName t ty m → MentionsName t e m
  | lamB {e ty b m} :
      termCell t.scope e.val = some (.Lam ty b) → MentionsName t b m → MentionsName t e m
  | piT {e ty b m} :
      termCell t.scope e.val = some (.Pi ty b) → MentionsName t ty m → MentionsName t e m
  | piB {e ty b m} :
      termCell t.scope e.val = some (.Pi ty b) → MentionsName t b m → MentionsName t e m
  | letT {e ty v b m} :
      termCell t.scope e.val = some (.Let ty v b) → MentionsName t ty m → MentionsName t e m
  | letV {e ty v b m} :
      termCell t.scope e.val = some (.Let ty v b) → MentionsName t v m → MentionsName t e m
  | letB {e ty v b m} :
      termCell t.scope e.val = some (.Let ty v b) → MentionsName t b m → MentionsName t e m
  | projOwner {e n i a} :
      termCell t.scope e.val = some (.Proj n i a) → MentionsName t e n
  | projArg {e n i a m} :
      termCell t.scope e.val = some (.Proj n i a) → MentionsName t a m → MentionsName t e m

/-- The types of installed safe formers and constructors mention only installed safe rows. -/
def SafeBlockRefs (s : parse.Input) (rows : U32 → Option env.Decl) : Prop :=
  ∀ n d, rows n = some d → d.unsafe_ = false →
    (isInductiveKind d.kind ∨ isConstructorKind d.kind) →
    ∀ m, MentionsName s.t d.ty m →
      ∃ d', rows m = some d' ∧ d'.unsafe_ = false ∧ d'.«partial» = false

/-! ### Ghost state (`SavedMark`, `RepGhost`) -/

/-- Ghost data remembered for one open checkpoint. -/
structure SavedMark where
  inpC : parse.Input
  cp : parse.transaction.Checkpoint
  tokenId : Leap.Statement.TokenId
  e0 : env.Environment
  rowsC : U32 → Option env.Decl

/-- Ghost data of the simulation relation `Rep` / `RepFailed`. -/
structure RepGhost where
  rows : U32 → Option env.Decl
  marks : List SavedMark

/-! ### The three model-coupling clauses -/

/-- `g.rows` is the row function of `s.env`, the rows of `s.env` denote the rows of `k.entries`
(checked or unchecked, safe and flagged) with none missing and none extra, `Decl.identity` matches
`Decl.kind` and earlier `.theorem`/`.opaque` entries, and safe formers/constructors mention only
installed safe rows. -/
structure RepRows (s : parse.Input) (k : K) (g : RepGhost) : Prop where
  envRows : EnvRows s.env g.rows
  complete : ∀ r ∈ allRows k.entries, ∃ h raw, g.rows h = some raw ∧ DenotesRow s raw r
  sound : ∀ h raw, g.rows h = some raw → ∃ r ∈ allRows k.entries, DenotesRow s raw r
  identityOK : DeclIdentityOK s k.entries g.rows
  safeBlockRefs : SafeBlockRefs s g.rows
  strLitSafe : ∀ r ∈ logical k.entries, Model.RowHasStrTree r →
    ∀ nm ∈ Model.strLitNames, nm ∈ (logical k.entries).map (·.name)

/-- `g.marks` and `k.marks` have the same length, each saved cut is bounded by `k.entries.length`,
cuts are non-increasing (`k.marks.Pairwise (· ≥ ·)`), the `i`-th saved checkpoint carries `RepRows`
for `k.entries.take (k.marks[i])` (including `DeclIdentityOK` and `SafeBlockRefs`), and every entry
in `k.entries.take (k.marks[i])` is already checked (`e.checked = true`, since `checkpoint` flushes
before recording a mark). -/
structure RepMarksModel (k : K) (g : RepGhost) : Prop where
  lenEq : g.marks.length = k.marks.length
  markBounds : ∀ c ∈ k.marks, c ≤ k.entries.length
  markDesc : k.marks.Pairwise (· ≥ ·)
  markRows : ∀ (i : Nat) (hi : i < g.marks.length),
    let m := g.marks[i]'hi
    let cut := k.marks[i]'(lenEq ▸ hi)
    RepRows m.inpC ⟨k.entries.take cut, [], false⟩ ⟨m.rowsC, []⟩
  markChecked : ∀ (i : Nat) (hi : i < g.marks.length),
    let cut := k.marks[i]'(lenEq ▸ hi)
    ∀ e ∈ k.entries.take cut, e.checked = true

/-- Indices of unchecked (deferred) entries in `k.entries`, in order. -/
def deferredIndices (es : List Entry) : List Nat :=
  (List.finRange es.length).filterMap fun i =>
    if (es[i]).checked then none else some i.val

/-- Whether a queued `parse.Job`'s `value` and `theorem` flag match its safe deferred `Decl`. -/
def JobBodyMatches (s : parse.Input) (job : parse.Job) : Decl → Prop
  | .axiom _ false => job.value = none ∧ job.«theorem» = false
  | .definition _ v _ .safe =>
      ∃ vh, job.value = some vh ∧ DenotesTerm s vh v ∧ job.«theorem» = false
  | .theorem _ v =>
      ∃ vh, job.value = some vh ∧ DenotesTerm s vh v ∧ job.«theorem» = true
  | .opaque _ v false =>
      ∃ vh, job.value = some vh ∧ DenotesTerm s vh v ∧ job.«theorem» = false
  | _ => False

/-- `s.jobs`, in order, are the unchecked deferred entries of `k`; each job's row, value, and
theorem flag match its entry's declaration; every constant mentioned by its declaration is
installed in `k.entries.take idx`; every captured spelling in `job.context` denotes an installed
prior row at its exact spelling text; `e.spelled` agrees with `job.context` on `Model.fixedNames`;
and demanded fixed literal/constructor support for `Nat`/`Bool` parents and cone or declaration
literals is present in `e.spelled` and `logical (k.entries.take idx)`. -/
structure RepJobsModel (s : parse.Input) (k : K) (g : RepGhost) : Prop where
  lenEq : s.jobs.val.length = (deferredIndices k.entries).length
  entries : ∀ (j : Nat) (hj : j < s.jobs.val.length),
    let job := s.jobs.val[j]'hj
    let idx := (deferredIndices k.entries)[j]'(lenEq ▸ hj)
    ∃ e, k.entries[idx]? = some e ∧
      e.checked = false ∧
      (∃ r, e.rows = [r] ∧ g.rows job.decl.«name» = some job.decl ∧ DenotesRow s job.decl r) ∧
      JobBodyMatches s job e.decl ∧
      (∀ n ∈ e.decl.mentions, n ∈ (allRows (k.entries.take idx)).map (·.name)) ∧
      (∀ text, SpellingText text → ∀ h,
        synthetic.resolve s.env job.context text = Result.ok (some h) →
          ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text ∧
            nm ∈ (allRows (k.entries.take idx)).map (·.name)) ∧
      (∀ nm, nm ∈ Model.fixedNames → (nm ∈ e.spelled ↔
        ∃ text h, SpellingText text ∧
          synthetic.resolve s.env job.context text = Result.ok (some h) ∧
          DenotesName s h nm)) ∧
      let before := k.entries.take idx
      let C := Model.cone e.spelled before e.decl e.rows
      let Ready (sp : Name) : Prop := sp ∈ e.spelled ∧ ∃ r ∈ logical before, r.name = sp
      (Ready `Nat → Ready `Nat.zero ∧ Ready `Nat.succ) ∧
      (Ready `Bool → Ready `Bool.true ∧ Ready `Bool.false) ∧
      (((∃ r ∈ C, Model.RowHasNatTree r) ∨ Model.DeclHasNatTree e.decl) →
        ∀ sp ∈ Model.natLitNames, Ready sp) ∧
      (((∃ r ∈ C, Model.RowHasStrTree r) ∨ Model.DeclHasStrTree e.decl) →
        ∀ sp ∈ Model.strLitNames, Ready sp)

/-! ### Core denotation and model-coupling lemmas -/

theorem strToUTF8?_inj {s₁ s₂ : Str} {str : String} (h₁ : strToUTF8? s₁ = some str)
    (h₂ : strToUTF8? s₂ = some str) : s₁ = s₂ := by
  unfold strToUTF8? String.fromUTF8? at h₁ h₂
  split at h₁ <;> split at h₂ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁ h₂
  have hb := congrArg String.toByteArray (h₁.trans h₂.symm)
  have hb' : (s₁.val.toArray.map fun b => b.val.toUInt8) = (s₂.val.toArray.map fun b => b.val.toUInt8) := by
    simpa [String.fromUTF8] using congrArg ByteArray.data hb
  have hl : s₁.val.map (fun b : U8 => b.val.toUInt8) = s₂.val.map (fun b : U8 => b.val.toUInt8) := by
    simpa using congrArg Array.toList hb'
  have hinj : Function.Injective (fun b : U8 => b.val.toUInt8) := by
    intro x y hxy
    simp only at hxy
    have hx := x.hmax; have hy := y.hmax
    apply UScalar.eq_of_val_eq
    have := congrArg UInt8.toNat hxy
    simp [Nat.toUInt8] at this
    omega
  exact Slice.ext _ _ (List.map_injective_iff.mpr hinj hl)

theorem forall₂_functional {α β : Type} {R : α → β → Prop}
    (hR : ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂) :
    ∀ {l : List α} {x y : List β}, List.Forall₂ R l x → List.Forall₂ R l y → x = y
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by rw [hR _ _ _ h₁ h₂, forall₂_functional hR t₁ t₂]

theorem nameKeyDenotes_inv_str {keys : Nat → Option env.NameKey} {n : U32} {m : Name} {str : String}
    (h : NameKeyDenotes keys n (.str m str)) :
    ∃ p s, keys n.val = some (.Str p s) ∧ strToUTF8? s = some str ∧ NameKeyDenotes keys p m := by
  cases h with
  | str hk hs hp => exact ⟨_, _, hk, hs, hp⟩

theorem nameKeyDenotes_inv_num {keys : Nat → Option env.NameKey} {n : U32} {m : Name} {j : Nat}
    (h : NameKeyDenotes keys n (.num m j)) :
    ∃ p k, keys n.val = some (.Num p k) ∧ k.val = j ∧ NameKeyDenotes keys p m := by
  cases h with
  | num hk hp => exact ⟨_, _, hk, rfl, hp⟩

theorem nameKeyDenotes_inv_root {keys : Nat → Option env.NameKey} {n : U32}
    (h : NameKeyDenotes keys n .anonymous) : keys n.val = some .Root := by
  cases h with
  | root hk => exact hk

theorem ArenasExtend.refl (s : parse.Input) : ArenasExtend s s :=
  ⟨TermsPrefix.refl _, ⟨List.prefix_refl _, List.prefix_refl _⟩,
    Leap.Refinement.Terms.TermArenasExtend.refl _, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem ArenasExtend.trans {s₀ s₁ s₂ : parse.Input}
    (h₀₁ : ArenasExtend s₀ s₁) (h₁₂ : ArenasExtend s₁ s₂) : ArenasExtend s₀ s₂ :=
  ⟨h₀₁.1.trans h₁₂.1, ⟨h₀₁.2.1.1.trans h₁₂.2.1.1, h₀₁.2.1.2.trans h₁₂.2.1.2⟩,
    h₀₁.2.2.1.trans h₁₂.2.2.1,
    fun i x h => h₁₂.2.2.2.1 i x (h₀₁.2.2.2.1 i x h),
    fun i x h => h₁₂.2.2.2.2.1 i x (h₀₁.2.2.2.2.1 i x h),
    fun i x h => h₁₂.2.2.2.2.2 i x (h₀₁.2.2.2.2.2 i x h)⟩

/-- Proof idea: structural induction on `h₁`, matching cells in `s.env.name_keys`. -/
theorem DenotesName.functional {s : parse.Input} {n : U32} {nm₁ nm₂ : Name}
    (h₁ : DenotesName s n nm₁) (h₂ : DenotesName s n nm₂) : nm₁ = nm₂ := by
  unfold DenotesName at h₁ h₂
  induction h₁ generalizing nm₂ with
  | root hk =>
    cases h₂ with
    | root _ => rfl
    | str hk' _ _ => rw [hk] at hk'; cases hk'
    | num hk' _ => rw [hk] at hk'; cases hk'
  | str hk hs _ ih =>
    cases h₂ with
    | root hk' => rw [hk] at hk'; cases hk'
    | str hk' hs' hp' =>
      rw [hk] at hk'; cases hk'
      rw [hs] at hs'; cases hs'
      rw [ih hp']
    | num hk' _ => rw [hk] at hk'; cases hk'
  | num hk _ ih =>
    cases h₂ with
    | root hk' => rw [hk] at hk'; cases hk'
    | str hk' _ _ => rw [hk] at hk'; cases hk'
    | num hk' hp' =>
      rw [hk] at hk'; cases hk'
      rw [ih hp']

/-- Proof idea: structural induction on `h₁`, using `DenotesName.functional` on `.param`. -/
theorem DenotesLevel.functional {s : parse.Input} {l : U32} {u₁ u₂ : ULevel}
    (h₁ : DenotesLevel s l u₁) (h₂ : DenotesLevel s l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero hc =>
    cases h₂ with
    | zero _ => rfl
    | _ => simp_all
  | param hc hn =>
    cases h₂ with
    | param hc' hn' =>
      rw [hc] at hc'; cases hc'
      rw [DenotesName.functional hn hn']
    | _ => simp_all
  | succ hc _ ih =>
    cases h₂ with
    | succ hc' ha' =>
      rw [hc] at hc'; cases hc'
      rw [ih ha']
    | _ => simp_all
  | max hc _ _ iha ihb =>
    cases h₂ with
    | max hc' ha' hb' =>
      rw [hc] at hc'; cases hc'
      rw [iha ha', ihb hb']
    | _ => simp_all
  | imax hc _ _ iha ihb =>
    cases h₂ with
    | imax hc' ha' hb' =>
      rw [hc] at hc'; cases hc'
      rw [iha ha', ihb hb']
    | _ => simp_all

/-- Proof idea: structural induction on `h₁`, using `DenotesName.functional` and
`DenotesLevel.functional`. -/
theorem DenotesTerm.functional {s : parse.Input} {e : U32} {t₁ t₂ : Term}
    (h₁ : DenotesTerm s e t₁) (h₂ : DenotesTerm s e t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | bound hc =>
    cases h₂ with
    | bound hc' => rw [hc] at hc'; cases hc'; rfl
    | _ => simp_all
  | free hc =>
    cases h₂ with
    | free hc' => rw [hc] at hc'; cases hc'; rfl
    | _ => simp_all
  | sort hc hl =>
    cases h₂ with
    | sort hc' hl' =>
      rw [hc] at hc'; cases hc'
      rw [DenotesLevel.functional hl hl']
    | _ => simp_all
  | const hc hn hls =>
    cases h₂ with
    | const hc' hn' hls' =>
      rw [hc] at hc'; cases hc'
      rw [DenotesName.functional hn hn',
        forall₂_functional (R := DenotesLevel s) (fun _ _ _ h h' => DenotesLevel.functional h h')
          hls hls']
    | _ => simp_all
  | app hc _ _ ihf iha =>
    cases h₂ with
    | app hc' hf' ha' =>
      rw [hc] at hc'; cases hc'
      rw [ihf hf', iha ha']
    | _ => simp_all
  | lam hc _ _ iht ihb =>
    cases h₂ with
    | lam hc' ht' hb' =>
      rw [hc] at hc'; cases hc'
      rw [iht ht', ihb hb']
    | _ => simp_all
  | pi hc _ _ iht ihb =>
    cases h₂ with
    | pi hc' ht' hb' =>
      rw [hc] at hc'; cases hc'
      rw [iht ht', ihb hb']
    | _ => simp_all
  | letE hc _ _ _ iht ihv ihb =>
    cases h₂ with
    | letE hc' ht' hv' hb' =>
      rw [hc] at hc'; cases hc'
      rw [iht ht', ihv hv', ihb hb']
    | _ => simp_all
  | proj hc hn _ iha =>
    cases h₂ with
    | proj hc' hn' ha' =>
      rw [hc] at hc'; cases hc'
      rw [DenotesName.functional hn hn', iha ha']
    | _ => simp_all
  | natLit hc =>
    cases h₂ with
    | natLit hc' => rw [hc] at hc'; cases hc'; rfl
    | _ => simp_all
  | strLit hc =>
    cases h₂ with
    | strLit hc' => rw [hc] at hc'; cases hc'; rfl
    | _ => simp_all

/-- Injectivity of `DenotesName` under `NameKeysOK s.env`.
Proof idea: structural induction on `nm`, using `NameTablesOK` (`name_intern` inverse of
`name_keys` and unique root `0`). -/
theorem DenotesName.inj {s : parse.Input} (hnk : NameKeysOK s.env)
    {n₁ n₂ : U32} {nm : Name}
    (h₁ : DenotesName s n₁ nm) (h₂ : DenotesName s n₂ nm) : n₁ = n₂ := by
  obtain ⟨-, -, -, -, -, -, -, hkey, -⟩ := hnk.tables
  have hsame : ∀ (a b : U32) k, arenaCell s.env.name_keys a.val = some k →
      arenaCell s.env.name_keys b.val = some k → a = b := by
    intro a b k ha hb
    obtain ⟨m₁, hm₁, hq₁⟩ := hkey _ _ ha
    obtain ⟨m₂, hm₂, hq₂⟩ := hkey _ _ hb
    rw [hq₁] at hq₂
    apply UScalar.eq_of_val_eq
    rw [← hm₁, ← hm₂, Option.some.inj (Result.ok_injective hq₂)]
  unfold DenotesName at h₁ h₂
  induction h₁ generalizing n₂ with
  | root hk => exact hsame _ _ _ hk (nameKeyDenotes_inv_root h₂)
  | str hk hs _ ih =>
    obtain ⟨p', s', hk', hs', hp'⟩ := nameKeyDenotes_inv_str h₂
    cases ih hp'
    cases strToUTF8?_inj hs hs'
    exact hsame _ _ _ hk hk'
  | num hk _ ih =>
    obtain ⟨p', k', hk', hkv, hp'⟩ := nameKeyDenotes_inv_num h₂
    cases ih hp'
    cases num_bigint.biguint.BigUint.ext hkv
    exact hsame _ _ _ hk hk'

/-- `DenotesName` carries `List.Nodup` from interned name handles to model names under
`NameKeysOK s.env`. -/
theorem DenotesName.nodup {s : parse.Input} (hnk : NameKeysOK s.env)
    {xs : List U32} {ys : List Name}
    (h : List.Forall₂ (DenotesName s) xs ys) (hnd : xs.Nodup) : ys.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons a nm as_ ns ha tail ih =>
    obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    obtain ⟨w, hw, hnm⟩ := List.Forall₂.mem_right tail nm hmem
    exact hnot (DenotesName.inj hnk ha hnm ▸ hw)

/-- Proof idea: structural induction on `h`, using `NamesPrefix` cell preservation. -/
theorem DenotesName.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {n : U32} {nm : Name} (h : DenotesName s₀ n nm) : DenotesName s n nm := by
  have hc := hext.2.2.2.2.2
  unfold DenotesName at h ⊢
  induction h with
  | root hk => exact .root (hc _ _ hk)
  | str hk hs _ ih => exact .str (hc _ _ hk) hs ih
  | num hk _ ih => exact .num (hc _ _ hk) ih

/-- Proof idea: structural induction on `h`, using `TermsPrefix` and `DenotesName.mono`. -/
theorem DenotesLevel.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {l : U32} {u : ULevel} (h : DenotesLevel s₀ l u) : DenotesLevel s l u := by
  have hc := hext.2.2.2.1
  induction h with
  | zero hl => exact .zero (hc _ _ hl)
  | param hl hn => exact .param (hc _ _ hl) (DenotesName.mono hext hn)
  | succ hl _ ih => exact .succ (hc _ _ hl) ih
  | max hl _ _ iha ihb => exact .max (hc _ _ hl) iha ihb
  | imax hl _ _ iha ihb => exact .imax (hc _ _ hl) iha ihb

/-- Proof idea: structural induction on `h`, using `TermsPrefix`, `DenotesName.mono`, and
`DenotesLevel.mono`. -/
theorem DenotesTerm.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {e : U32} {t : Term} (h : DenotesTerm s₀ e t) : DenotesTerm s e t := by
  have hc := fun i x (h : termCell s₀.t.scope i = some x) => hext.2.2.1.node h
  induction h with
  | bound he => exact .bound (hc _ _ he)
  | free he => exact .free (hc _ _ he)
  | sort he hl => exact .sort (hc _ _ he) (DenotesLevel.mono hext hl)
  | const he hn hls =>
    exact .const (hc _ _ he) (DenotesName.mono hext hn)
      (hls.imp fun _ _ x => DenotesLevel.mono hext x)
  | app he _ _ ihf iha => exact .app (hc _ _ he) ihf iha
  | lam he _ _ iht ihb => exact .lam (hc _ _ he) iht ihb
  | pi he _ _ iht ihb => exact .pi (hc _ _ he) iht ihb
  | letE he _ _ _ iht ihv ihb => exact .letE (hc _ _ he) iht ihv ihb
  | proj he hn _ iha => exact .proj (hc _ _ he) (DenotesName.mono hext hn) iha
  | natLit he => exact .natLit (hc _ _ he)
  | strLit he => exact .strLit (hc _ _ he)

/-- Proof idea: apply `DenotesName.mono` and `DenotesTerm.mono`. -/
theorem DenotesSig.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : env.Decl} {sig : Signature} (h : DenotesSig s₀ raw sig) : DenotesSig s raw sig :=
  ⟨DenotesName.mono hext h.1, h.2.1.imp fun _ _ x => DenotesName.mono hext x,
    DenotesTerm.mono hext h.2.2⟩

theorem DenotesRule.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : env.Rule} {rl : Rule} (h : DenotesRule s₀ raw rl) : DenotesRule s raw rl :=
  ⟨DenotesName.mono hext h.1, h.2.1, DenotesTerm.mono hext h.2.2⟩

theorem DenotesKind.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {rk : env.Kind} {k : Kind} (h : DenotesKind s₀ rk k) : DenotesKind s rk k := by
  cases rk <;> cases k <;> simp only [DenotesKind] at h ⊢
  all_goals first
    | exact h
    | exact ⟨DenotesTerm.mono hext h.1, h.2⟩
    | exact ⟨DenotesName.mono hext h.1, h.2⟩
    | (obtain ⟨a, b, c, d, e, f, g, hr, hi⟩ := h
       exact ⟨a, b, c.imp fun _ _ x => DenotesName.mono hext x, d, e, f,
         g.imp fun _ _ x => DenotesName.mono hext x, DenotesLevel.mono hext hr,
         DenotesLevel.mono hext hi⟩)
    | (obtain ⟨a, b, c, d, hr, e, hn⟩ := h
       exact ⟨a, b, c, d, hr.imp fun _ _ x => DenotesRule.mono hext x, e,
         DenotesName.mono hext hn⟩)

/-- Proof idea: apply `DenotesName.mono`, `DenotesLevel.mono`, and `DenotesTerm.mono` fieldwise. -/
theorem DenotesRow.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : env.Decl} {r : Row} (h : DenotesRow s₀ raw r) : DenotesRow s raw r :=
  ⟨DenotesName.mono hext h.name, h.params.imp fun _ _ x => DenotesName.mono hext x,
    DenotesTerm.mono hext h.type, DenotesKind.mono hext h.kind, h.unsafeEq, h.partialEq⟩

/-- For any handle `e` that already denotes a `Term` in `s₀`, `MentionsName` is unchanged by
arena extension `ArenasExtend s₀ s`.
Proof idea: structural induction on `hden : DenotesTerm s₀ e tm`, using `TermsPrefix` to equate
every cell lookup in `s.t.scope` with `s₀.t.scope`. -/
theorem MentionsName.iff_of_denotes_mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {e m : U32} {tm : Term} (hden : DenotesTerm s₀ e tm) :
    MentionsName s.t e m ↔ MentionsName s₀.t e m := by
  have hc := fun i x (h : termCell s₀.t.scope i = some x) => hext.2.2.1.node h
  constructor
  · intro hm
    induction hden generalizing m with
    | sort he _ => have he' := hc _ _ he; cases hm <;> simp_all
    | bound he => have he' := hc _ _ he; cases hm <;> simp_all
    | free he => have he' := hc _ _ he; cases hm <;> simp_all
    | natLit he => have he' := hc _ _ he; cases hm <;> simp_all
    | strLit he => have he' := hc _ _ he; cases hm <;> simp_all
    | const he _ _ =>
      have he' := hc _ _ he
      cases hm with
      | const hc' => rw [he'] at hc'; cases hc'; exact .const he
      | _ => simp_all
    | app he _ _ ihf iha =>
      have he' := hc _ _ he
      cases hm with
      | appL hc' h' => rw [he'] at hc'; cases hc'; exact .appL he (ihf h')
      | appR hc' h' => rw [he'] at hc'; cases hc'; exact .appR he (iha h')
      | _ => simp_all
    | lam he _ _ iht ihb =>
      have he' := hc _ _ he
      cases hm with
      | lamT hc' h' => rw [he'] at hc'; cases hc'; exact .lamT he (iht h')
      | lamB hc' h' => rw [he'] at hc'; cases hc'; exact .lamB he (ihb h')
      | _ => simp_all
    | pi he _ _ iht ihb =>
      have he' := hc _ _ he
      cases hm with
      | piT hc' h' => rw [he'] at hc'; cases hc'; exact .piT he (iht h')
      | piB hc' h' => rw [he'] at hc'; cases hc'; exact .piB he (ihb h')
      | _ => simp_all
    | letE he _ _ _ iht ihv ihb =>
      have he' := hc _ _ he
      cases hm with
      | letT hc' h' => rw [he'] at hc'; cases hc'; exact .letT he (iht h')
      | letV hc' h' => rw [he'] at hc'; cases hc'; exact .letV he (ihv h')
      | letB hc' h' => rw [he'] at hc'; cases hc'; exact .letB he (ihb h')
      | _ => simp_all
    | proj he _ _ iha =>
      have he' := hc _ _ he
      cases hm with
      | projOwner hc' => rw [he'] at hc'; cases hc'; exact .projOwner he
      | projArg hc' h' => rw [he'] at hc'; cases hc'; exact .projArg he (iha h')
      | _ => simp_all
  · intro hm
    clear hden
    induction hm with
    | const h => exact .const (hc _ _ h)
    | appL h _ ih => exact .appL (hc _ _ h) ih
    | appR h _ ih => exact .appR (hc _ _ h) ih
    | lamT h _ ih => exact .lamT (hc _ _ h) ih
    | lamB h _ ih => exact .lamB (hc _ _ h) ih
    | piT h _ ih => exact .piT (hc _ _ h) ih
    | piB h _ ih => exact .piB (hc _ _ h) ih
    | letT h _ ih => exact .letT (hc _ _ h) ih
    | letV h _ ih => exact .letV (hc _ _ h) ih
    | letB h _ ih => exact .letB (hc _ _ h) ih
    | projOwner h => exact .projOwner (hc _ _ h)
    | projArg h _ ih => exact .projArg (hc _ _ h) ih

/-- `DeclIdentityOK` is preserved by arena extension.
Proof idea: apply `DenotesSig.mono` and `DenotesTerm.mono` on the `.Body`/`.Theorem` arms. -/
theorem DeclIdentityOK.of_arenasExtend {s₀ s : parse.Input} {es : List Entry}
    {rows : U32 → Option env.Decl} (hext : ArenasExtend s₀ s)
    (h : DeclIdentityOK s₀ es rows) : DeclIdentityOK s es rows := by
  intro n d hd
  have hid := h n d hd
  revert hid
  split <;> intro hid
  all_goals first
    | exact hid
    | (obtain ⟨e, he, sig, v, hde, hsig, hv⟩ := hid
       exact ⟨e, he, sig, v, hde, DenotesSig.mono hext hsig, DenotesTerm.mono hext hv⟩)
    | (obtain ⟨e, he, sig, v, hde, hsig⟩ := hid
       exact ⟨e, he, sig, v, hde, DenotesSig.mono hext hsig⟩)
    | (obtain ⟨e, he, sig, v, u, hde, hsig, hv, hu⟩ := hid
       exact ⟨e, he, sig, v, u, hde, DenotesSig.mono hext hsig, DenotesTerm.mono hext hv, hu⟩)

/-- `SafeBlockRefs` is preserved by arena extension when every row's type denotes in `s₀`.
Proof idea: rewrite `MentionsName s.t d.ty m` via `MentionsName.iff_of_denotes_mono`. -/
theorem SafeBlockRefs.of_arenasExtend {s₀ s : parse.Input} {rows : U32 → Option env.Decl}
    (hext : ArenasExtend s₀ s)
    (hden : ∀ h d, rows h = some d → ∃ tm, DenotesTerm s₀ d.ty tm)
    (h : SafeBlockRefs s₀ rows) : SafeBlockRefs s rows := by
  intro n d hd hu hk m hm
  obtain ⟨tm, htm⟩ := hden n d hd
  exact h n d hd hu hk m ((MentionsName.iff_of_denotes_mono hext htm).1 hm)

/-- `RepRows` is preserved by arena growth that keeps `g.rows`.
Proof idea: apply `DenotesRow.mono`, `DeclIdentityOK.of_arenasExtend`, and
`SafeBlockRefs.of_arenasExtend` (getting `hden` from `h.sound`). -/
theorem RepRows.of_arenasExtend {s₀ s : parse.Input} {k : K} {g : RepGhost}
    (hext : ArenasExtend s₀ s) (hEnv : EnvRows s.env g.rows) (h : RepRows s₀ k g) :
    RepRows s k g := by
  refine ⟨hEnv, ?_, ?_, h.identityOK.of_arenasExtend hext,
    h.safeBlockRefs.of_arenasExtend hext ?_, h.strLitSafe⟩
  · intro r hr
    obtain ⟨n, raw, hn, hd⟩ := h.complete r hr
    exact ⟨n, raw, hn, DenotesRow.mono hext hd⟩
  · intro n raw hn
    obtain ⟨r, hr, hd⟩ := h.sound n raw hn
    exact ⟨r, hr, DenotesRow.mono hext hd⟩
  · intro n d hd
    obtain ⟨r, -, hr⟩ := h.sound n d hd
    exact ⟨_, hr.type⟩

/-- `RepRows` is invariant under `k.flushed`.
Proof idea: `allRows k.flushed.entries = allRows k.entries`, and `e ∈ k.flushed.entries` preserves
`e.decl`. -/
theorem RepRows.of_flushed {s : parse.Input} {k : K} {g : RepGhost}
    (h : RepRows s k g) : RepRows s k.flushed g := by
  have hall : allRows k.flushed.entries = allRows k.entries := by
    simp only [K.flushed, allRows, List.flatMap_map]
  have hmem : ∀ e ∈ k.entries, ∃ e' ∈ k.flushed.entries, e'.decl = e.decl :=
    fun e he => ⟨{ e with checked := true }, List.mem_map_of_mem he, rfl⟩
  have hlog : logical k.flushed.entries = logical k.entries := by
    simp only [logical, K.flushed, List.flatMap_map]
  refine ⟨h.envRows, hall ▸ h.complete, hall ▸ h.sound, ?_, h.safeBlockRefs, hlog ▸ h.strLitSafe⟩
  intro n d hd
  have hid := h.identityOK n d hd
  revert hid
  split <;> intro hid
  all_goals first
    | exact hid
    | (obtain ⟨e, he, rest⟩ := hid
       obtain ⟨e', he', hde⟩ := hmem e he
       exact ⟨e', he', by rw [hde]; exact rest⟩)

/-- `deferredIndices es` is empty iff every entry in `es` is already checked. -/
theorem deferredIndices_eq_nil_iff {es : List Entry} :
    deferredIndices es = [] ↔ ∀ e ∈ es, e.checked = true := by
  simp only [deferredIndices, List.filterMap_eq_nil_iff, List.mem_finRange, true_implies]
  constructor
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hfi := h ⟨i, hi⟩
    cases hc : es[i].checked <;> simp_all
  · intro h i
    have hc : es[i.val].checked = true := h es[i.val] (List.getElem_mem i.isLt)
    simp [hc]

/-- When `s.jobs` is empty, `RepJobsModel` implies every entry in `k.entries` is already checked. -/
theorem RepJobsModel.all_checked_of_empty {s : parse.Input} {k : K} {g : RepGhost}
    (hjobs : RepJobsModel s k g) (hempty : s.jobs.val = []) :
    ∀ e ∈ k.entries, e.checked = true := by
  have hlen : (deferredIndices k.entries).length = 0 := by
    rw [← hjobs.lenEq, hempty]; rfl
  exact deferredIndices_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen)

/-- When `s.jobs` is empty and every entry in `k.entries` is checked, `RepJobsModel` holds. -/
theorem RepJobsModel.of_all_checked {s : parse.Input} {k : K} {g : RepGhost}
    (hempty : s.jobs.val = []) (hchk : ∀ e ∈ k.entries, e.checked = true) :
    RepJobsModel s k g := by
  have hd : deferredIndices k.entries = [] := deferredIndices_eq_nil_iff.mpr hchk
  refine ⟨by rw [hempty, hd]; rfl, ?_⟩
  intro j hj
  simp [hempty] at hj

/-- `RepMarksModel` pushes a new mark whose `rowsC` satisfies `RepRows` at `k.entries.length`,
given that every entry currently in `k.entries` is already checked.
Proof idea: `k.entries.take k.entries.length = k.entries`; split index `0` vs `i + 1`. -/
theorem RepMarksModel.cons {k : K} {g : RepGhost} {m : SavedMark}
    (hmarks : RepMarksModel k g) (hrows : RepRows m.inpC k ⟨m.rowsC, []⟩)
    (hchk : ∀ e ∈ k.entries, e.checked = true) :
    RepMarksModel { k with marks := k.entries.length :: k.marks }
      { g with marks := m :: g.marks } := by
  refine ⟨by simp [hmarks.lenEq], ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_refl _
    · exact hmarks.markBounds c hc
  · exact List.pairwise_cons.mpr ⟨fun c hc => hmarks.markBounds c hc, hmarks.markDesc⟩
  · intro i hi
    cases i with
    | zero =>
      obtain ⟨a, b, c, d, e, f⟩ := hrows
      simp only [List.getElem_cons_zero, List.take_length]
      exact ⟨a, b, c, d, e, f⟩
    | succ i => exact hmarks.markRows i (by simpa using hi)
  · intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.take_length]
      exact hchk
    | succ i => exact hmarks.markChecked i (by simpa using hi)

/-- `RepMarksModel` is preserved when appending new entries to `k.entries` (e.g., `declare` or
`import_module`), because every saved mark cut is bounded by `k.entries.length`. -/
theorem RepMarksModel.append {k : K} {g : RepGhost} (extra : List Entry)
    (hmarks : RepMarksModel k g) :
    RepMarksModel { k with entries := k.entries ++ extra } g := by
  have htake : ∀ (i : Nat) (hi : i < g.marks.length),
      (k.entries ++ extra).take (k.marks[i]'(hmarks.lenEq ▸ hi)) =
        k.entries.take (k.marks[i]'(hmarks.lenEq ▸ hi)) := fun i hi =>
    List.take_append_of_le_length (hmarks.markBounds _ (List.getElem_mem (hmarks.lenEq ▸ hi)))
  refine ⟨hmarks.lenEq, ?_, hmarks.markDesc, ?_, ?_⟩
  · intro c hc
    exact Nat.le_trans (hmarks.markBounds c hc) (by simp)
  · intro i hi
    simpa only [htake i hi] using hmarks.markRows i hi
  · intro i hi
    simpa only [htake i hi] using hmarks.markChecked i hi

/-- `RepMarksModel` is preserved by `k.flushed`. -/
theorem RepMarksModel.of_flushed {k : K} {g : RepGhost}
    (hmarks : RepMarksModel k g) :
    RepMarksModel k.flushed g := by
  refine ⟨hmarks.lenEq, ?_, hmarks.markDesc, ?_, ?_⟩
  · intro c hc
    simpa [K.flushed] using hmarks.markBounds c hc
  · intro i hi
    have hfl := RepRows.of_flushed (hmarks.markRows i hi)
    simpa only [K.flushed, List.map_take] using hfl
  · intro i hi
    dsimp only
    intro e he
    have he' := List.mem_of_mem_take he
    simp only [K.flushed, List.mem_map] at he'
    obtain ⟨e₀, _, rfl⟩ := he'
    rfl

/-- `RepMarksModel` pops the innermost mark on `commit_checkpoint`. -/
theorem RepMarksModel.tail {k : K} {m : SavedMark} {ms : List SavedMark}
    {cut : Nat} {cuts : List Nat} {g : RepGhost}
    (hmk : g.marks = m :: ms) (hk : k.marks = cut :: cuts)
    (hmarks : RepMarksModel k g) :
    RepMarksModel { k with marks := cuts } { g with marks := ms } := by
  obtain ⟨grows, gmarks⟩ := g
  obtain ⟨es, kms, kf⟩ := k
  simp only at hmk hk
  subst hmk hk
  have hlen : ms.length = cuts.length := by simpa using hmarks.lenEq
  refine ⟨hlen, ?_, (List.pairwise_cons.mp hmarks.markDesc).2, ?_, ?_⟩
  · intro c hc
    exact hmarks.markBounds c (List.mem_cons_of_mem cut hc)
  · intro i hi
    exact hmarks.markRows (i + 1) (by simpa using hi)
  · intro i hi
    exact hmarks.markChecked (i + 1) (by simpa using hi)

/-- `RepMarksModel` restores `RepRows` (including `DeclIdentityOK` and `SafeBlockRefs`) on
rollback to the top saved mark `m`, transported across arena growth from `m.inpC` to `s'`.
Proof idea: project `hmarks.markRows 0` and apply `RepRows.of_arenasExtend`. -/
theorem RepMarksModel.rollback_rows {s' : parse.Input} {k : K} {m : SavedMark}
    {ms : List SavedMark} {cut : Nat} {cuts : List Nat} {g : RepGhost}
    (hmk : g.marks = m :: ms) (hk : k.marks = cut :: cuts)
    (hmarks : RepMarksModel k g)
    (hext : ArenasExtend m.inpC s') (hEnv : EnvRows s'.env m.rowsC) :
    RepRows s' ⟨k.entries.take cut, cuts, false⟩ ⟨m.rowsC, ms⟩ := by
  obtain ⟨grows, gmarks⟩ := g
  obtain ⟨es, kms, kf⟩ := k
  simp only at hmk hk
  subst hmk hk
  have h0 : RepRows m.inpC ⟨es.take cut, [], false⟩ ⟨m.rowsC, []⟩ :=
    hmarks.markRows 0 (by simp)
  obtain ⟨a, b, c, d, e, f⟩ := RepRows.of_arenasExtend hext hEnv h0
  exact ⟨a, b, c, d, e, f⟩

/-- `RepMarksModel` is restored for all outer marks `ms`/`cuts` on rollback to the top saved
mark `m`, because `markDesc` gives `c ≤ cut` for every `c ∈ cuts` so
`(k.entries.take cut).take c = k.entries.take c`. -/
theorem RepMarksModel.rollback_marks {k : K} {m : SavedMark} {ms : List SavedMark}
    {cut : Nat} {cuts : List Nat} {g : RepGhost}
    (hmk : g.marks = m :: ms) (hk : k.marks = cut :: cuts)
    (hmarks : RepMarksModel k g) :
    RepMarksModel ⟨k.entries.take cut, cuts, false⟩ ⟨m.rowsC, ms⟩ := by
  obtain ⟨grows, gmarks⟩ := g
  obtain ⟨es, kms, kf⟩ := k
  simp only at hmk hk
  subst hmk hk
  have hlen : ms.length = cuts.length := by simpa using hmarks.lenEq
  have hcut_le : cut ≤ es.length := hmarks.markBounds cut (by simp)
  obtain ⟨hge, hpw⟩ := List.pairwise_cons.mp hmarks.markDesc
  have htake : ∀ (i : Nat) (hi : i < ms.length),
      (es.take cut).take (cuts[i]'(hlen ▸ hi)) = es.take (cuts[i]'(hlen ▸ hi)) := by
    intro i hi
    have hci : cuts[i]'(hlen ▸ hi) ≤ cut := hge _ (List.getElem_mem (hlen ▸ hi))
    rw [List.take_take, Nat.min_eq_left hci]
  refine ⟨hlen, ?_, hpw, ?_, ?_⟩
  · intro c hc
    rw [List.length_take, Nat.min_eq_left hcut_le]
    exact hge c hc
  · intro i hi
    have h := hmarks.markRows (i + 1) (by simpa using hi)
    dsimp only at h ⊢
    rw [htake i hi]
    exact h
  · intro i hi
    simpa only [htake i hi, List.getElem_cons_succ] using hmarks.markChecked (i + 1) (by simpa using hi)

/-- On rollback to the top saved mark `m` (which clears `s'.jobs`), `RepJobsModel` holds for
`k.entries.take cut`, because `markChecked 0` ensures every entry below `cut` is already checked. -/
theorem RepMarksModel.rollback_jobs {s' : parse.Input} {k : K} {m : SavedMark}
    {ms : List SavedMark} {cut : Nat} {cuts : List Nat} {g : RepGhost}
    (hmk : g.marks = m :: ms) (hk : k.marks = cut :: cuts)
    (hmarks : RepMarksModel k g) (hempty : s'.jobs.val = []) :
    RepJobsModel s' ⟨k.entries.take cut, cuts, false⟩ ⟨m.rowsC, ms⟩ := by
  obtain ⟨grows, gmarks⟩ := g
  obtain ⟨es, kms, kf⟩ := k
  simp only at hmk hk
  subst hmk hk
  exact RepJobsModel.of_all_checked hempty (hmarks.markChecked 0 (by simp))

/-- After flushing (`s.jobs.val = []`), `RepJobsModel` holds for `k.flushed`.
Proof idea: `deferredIndices k.flushed.entries = []` because every entry has `checked = true`. -/
theorem RepJobsModel.of_flushed {s : parse.Input} {k : K} {g : RepGhost}
    (hempty : s.jobs.val = []) : RepJobsModel s k.flushed g :=
  RepJobsModel.of_all_checked hempty (by simp [K.flushed])

end Layered.Sim

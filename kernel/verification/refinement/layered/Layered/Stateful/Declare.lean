import Model.ProofParts
import SessionTheory.ListLemmas
import Layered.Stateful.PackedTermFrames
import LeapRefinement.Transfer.Twin.EnvInstallM4
import LeapRefinement.Transfer.Twin.ParseInstallM4
import Layered.Check.EnvGrow
import Layered.Check.EnvInsert
import Layered.Check.Fingerprints
import Layered.Check.InputShape
import Layered.Check.InstallDecls
import Layered.Check.InstallUninterpreted
import Layered.Check.RecordedStore
import Layered.Check.SpellTrack
import Layered.Check.StageTrack
import Layered.Check.Unwind
import Layered.Check.ValidateAll
import Layered.Check.ValidateShape
import Layered.Check.QuotientSteps
import Layered.Check.CheckEq
import Layered.Check.BuiltinsValidateFrame
import Layered.Session.Spelling
import Layered.Stateful.Rep
import Model.Reserved
import Model.Restrict
import Layered.Stateful.Query
import Layered.Check.AddTypedFlat
import Layered.Check.IntoDecl
import Layered.Stateful.RepStep
import Layered.Stateful.EqualSound
import Layered.Check.QuotientDeclareSound
import Layered.Check.ModuleScope
import Layered.Check.FreshUniverse
import Layered.Check.MutualDecls
import Layered.Check.QuotientDecls
import Model.Module.Rename
import Model.Inductive.Hosts
import LeapRefinement.Statement.ConsistencyBridge

/-!
# Milestone 3 declaration building blocks (`declaration.rs`, `quotient.rs`, `parse.rs`)

Defines the shared declaration denotation predicates, `IndFailCore`, and per-component simulation
lemmas for non-inductive declarations:
- Denotation of submitted raw `declaration.Declaration` into `Model.Decl` (`DenotesDeclaration`,
  `DenotesInductiveBlock`, `DenotesDeclSig`, `DenotesMutualDef`, `DenotesInstallInput`);
- `IndFailCore` (physical failed core before `transaction_result`, shared by `Inductive`,
  `InductiveZeroRank`, and `Flush`);
- `identical_redeclaration` simulation (`Model.Identical`);
- `parse.Input.{check_closed, check_dependencies, check_universe_scope, install, finish_package}`
  for both safe deferred declarations (`install_deferred_sim`) and immediate flagged single-row
  declarations (`install_immediate_sim`);
- `declaration.Input.mutual_definition_block` (`mutual_definition_block_sim`);
- `quotient.{check_eq, check_quotient_type, check_primitive, declare}` (`quotient_declare_sim`).

The Reply functions of the body-level `save_decls` chain (`addTypedReply` → `declareInnerReply` → `declareReply`)
and their `deviceReply` pins live at the end of `Layered/Stateful/Inductive.lean` after `checkBlockReply`; the module
declare consumes them. The inductive arm on the generated run is in `Layered.Stateful.InductiveRunP`.
The pure-session flush, checkpoint, and commit simulations are in
`Layered.Stateful.FlushP` and `Layered.Stateful.PureSim`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check Layered.Session Layered.Sim Layered.Nbe Layered.Nbe.Physical

namespace Layered.Stateful

/-! ### Denotation of submitted declarations into `Model.Decl` -/

def safetyOfRaw : declaration.Safety → Model.Safety
  | .Safe => .safe
  | .Unsafe => .unsafe
  | .Partial => .partial

def quotKindOfRaw : declaration.QuotientKind → Model.QuotKind
  | .«Type» => .type
  | .Constructor => .ctor
  | .Lift => .lift
  | .Induction => .ind

/-- Raw `declaration.Signature` denotes `Model.Signature` in `s`. -/
def DenotesDeclSig (s : parse.Input) (raw : declaration.Signature) (sig : Model.Signature) : Prop :=
  DenotesName s raw.«name» sig.name ∧
  List.Forall₂ (DenotesName s) raw.params.val sig.params ∧
  DenotesTerm s raw.ty sig.type

/-- Raw `declaration.Constructor` denotes `Model.CtorDecl` in `s`. -/
def DenotesCtorDecl (s : parse.Input) (raw : declaration.Constructor) (c : Model.CtorDecl) : Prop :=
  DenotesDeclSig s raw.signature c.sig ∧
  raw.fields.val = c.fields ∧
  raw.unsafe_ = c.unsafeFlag

/-- Raw `declaration.Inductive` denotes `Model.IndDecl` in `s`. -/
def DenotesIndDecl (s : parse.Input) (raw : declaration.Inductive) (t : Model.IndDecl) : Prop :=
  DenotesDeclSig s raw.signature t.sig ∧
  raw.indices.val = t.indices ∧
  List.Forall₂ (DenotesCtorDecl s) raw.constructors.val t.ctors ∧
  raw.unsafe_ = t.unsafeFlag

/-- Raw `declaration.InductiveBlock` denotes `Model.BlockDecl` in `s`. -/
def DenotesInductiveBlock (s : parse.Input) (raw : declaration.InductiveBlock)
    (b : Model.BlockDecl) : Prop :=
  raw.params.val = b.params ∧
  List.Forall₂ (DenotesIndDecl s) raw.types.val b.types

/-- Raw `declaration.MutualDefinition` denotes `Model.MutualDef` in `s`. -/
def DenotesMutualDef (s : parse.Input) (raw : declaration.MutualDefinition)
    (md : Model.MutualDef) : Prop :=
  DenotesDeclSig s raw.signature md.sig ∧
  DenotesTerm s raw.value md.value ∧
  hintsOfRaw raw.hints = md.hints

/-- Raw `declaration.Declaration` denotes `Model.Decl` in `s`. -/
def DenotesDeclaration (s : parse.Input) : declaration.Declaration → Model.Decl → Prop
  | .Axiom sig u, .axiom sig' u' =>
      DenotesDeclSig s sig sig' ∧ u = u'
  | .Definition sig v h sf, .definition sig' v' h' sf' =>
      DenotesDeclSig s sig sig' ∧ DenotesTerm s v v' ∧ hintsOfRaw h = h' ∧ safetyOfRaw sf = sf'
  | .Theorem sig v, .theorem sig' v' =>
      DenotesDeclSig s sig sig' ∧ DenotesTerm s v v'
  | .Opaque sig v u, .opaque sig' v' u' =>
      DenotesDeclSig s sig sig' ∧ DenotesTerm s v v' ∧ u = u'
  | .Inductive block, .inductive np types =>
      DenotesInductiveBlock s block ⟨np, types⟩
  | .Quotient sig qk, .quotient sig' qk' =>
      DenotesDeclSig s sig sig' ∧ quotKindOfRaw qk = qk'
  | .MutualDefinitions defs sf, .mutualDefs defs' sf' =>
      List.Forall₂ (DenotesMutualDef s) defs.val defs' ∧ safetyOfRaw sf = sf'
  | _, _ => False

theorem DenotesDeclSig.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.Signature} {sig : Model.Signature} (h : DenotesDeclSig s₀ raw sig) :
    DenotesDeclSig s raw sig :=
  ⟨DenotesName.mono hext h.1, h.2.1.imp fun _ _ hr => DenotesName.mono hext hr,
    DenotesTerm.mono hext h.2.2⟩

theorem DenotesCtorDecl.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.Constructor} {c : Model.CtorDecl} (h : DenotesCtorDecl s₀ raw c) :
    DenotesCtorDecl s raw c :=
  ⟨DenotesDeclSig.mono hext h.1, h.2.1, h.2.2⟩

theorem DenotesIndDecl.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.Inductive} {t : Model.IndDecl} (h : DenotesIndDecl s₀ raw t) :
    DenotesIndDecl s raw t :=
  ⟨DenotesDeclSig.mono hext h.1, h.2.1, h.2.2.1.imp fun _ _ hc => DenotesCtorDecl.mono hext hc,
    h.2.2.2⟩

theorem DenotesInductiveBlock.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.InductiveBlock} {b : Model.BlockDecl} (h : DenotesInductiveBlock s₀ raw b) :
    DenotesInductiveBlock s raw b :=
  ⟨h.1, h.2.imp fun _ _ hi => DenotesIndDecl.mono hext hi⟩

theorem DenotesMutualDef.mono {s₀ s : parse.Input} (hext : ArenasExtend s₀ s)
    {raw : declaration.MutualDefinition} {md : Model.MutualDef} (h : DenotesMutualDef s₀ raw md) :
    DenotesMutualDef s raw md :=
  ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2.1, h.2.2⟩

/-- `DenotesDeclaration` is monotone across `ArenasExtend`. -/
theorem DenotesDeclaration.mono {s₀ s : parse.Input} {raw : declaration.Declaration}
    {d : Model.Decl} (hext : ArenasExtend s₀ s) (h : DenotesDeclaration s₀ raw d) :
    DenotesDeclaration s raw d := by
  cases raw <;> cases d <;> simp only [DenotesDeclaration] at h ⊢ <;>
    first
    | exact ⟨DenotesDeclSig.mono hext h.1, h.2⟩
    | exact ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2.1, h.2.2.1, h.2.2.2⟩
    | exact ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2⟩
    | exact ⟨DenotesDeclSig.mono hext h.1, DenotesTerm.mono hext h.2.1, h.2.2⟩
    | exact DenotesInductiveBlock.mono hext h
    | exact ⟨h.1.imp fun _ _ hm => DenotesMutualDef.mono hext hm, h.2⟩

/-- Exact coupling between `(rawRow, val, isThm)` passed to `parse.Input.install` (constructed via
`declaration.Signature.into_decl`) and the corresponding single-row `Model.Decl`. -/
def DenotesInstallInput (s : parse.Input) (rawRow : env.Decl) (val : Option U32)
    (isThm : Bool) : Model.Decl → Prop
  | .axiom sig u =>
      DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧ rawRow.kind = .Axiom ∧
      rawRow.unsafe_ = u ∧ rawRow.«partial» = false ∧ rawRow.identity = none ∧
      val = none ∧ isThm = false
  | .definition sig v h sf =>
      ∃ vh rh,
        DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧
        DenotesTerm s vh v ∧ hintsOfRaw rh = h ∧
        rawRow.kind = .Definition vh rh ∧
        rawRow.unsafe_ = (sf == .unsafe) ∧ rawRow.«partial» = (sf == .partial) ∧
        rawRow.identity = none ∧ val = some vh ∧ isThm = false
  | .theorem sig v =>
      ∃ vh,
        DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧
        DenotesTerm s vh v ∧ rawRow.kind = .Opaque ∧
        rawRow.unsafe_ = false ∧ rawRow.«partial» = false ∧
        rawRow.identity = none ∧ val = some vh ∧ isThm = true
  | .opaque sig v u =>
      ∃ vh,
        DenotesSig s rawRow sig ∧ rawRow.params.val.Nodup ∧
        DenotesTerm s vh v ∧ rawRow.kind = .Opaque ∧
        rawRow.unsafe_ = u ∧ rawRow.«partial» = false ∧
        rawRow.identity = none ∧ val = some vh ∧ isThm = false
  | _ => False

/-- An occupied cell of a well-formed arena sits below its length. -/
private theorem lt_arenaLen_of_cell {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a : Kernel.verified_arena.Arena α} (hw : ArenaWF a) {i : Nat} {x : α}
    (h : Leap.EndStatement.arenaCell a i = some x) : i < Leap.EndStatement.arenaLen a := by
  by_contra hc
  rw [hw.past i (by omega)] at h
  cases h

private theorem valid_name_denotes_of_keys {s : parse.Input} {nm : U32}
    (keys : NameKeysOK s.env)
    (hcall : declaration.Input.valid_name s nm = .ok (.Ok ())) :
    ∃ n, DenotesName s nm n := by
  unfold declaration.Input.valid_name at hcall
  simp only [env.Environment.impl.names, lift, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at hcall
    obtain ⟨e, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | some x =>
    have hcell : Leap.EndStatement.arenaCell s.env.names nm.val = some x := by
      rw [← arenaCell_of_try_get ho]
      simp
    have hlenN : nm.val < Leap.EndStatement.arenaLen s.env.names :=
      lt_arenaLen_of_cell keys.tables.1 hcell
    exact denotesName_total_of_wf keys (by rw [← keys.tables.2.2.1]; exact hlenN)

/-- `declaration.Input.valid_name` succeeds only on handles denoting a name in `s.env.names`. -/
theorem valid_name_denotes {s : parse.Input} {rows : U32 → Option env.Decl} {nm : U32}
    (hp : RepPhysFailed s rows)
    (hcall : declaration.Input.valid_name s nm = .ok (.Ok ())) :
    ∃ n, DenotesName s nm n :=
  valid_name_denotes_of_keys hp.keys hcall

/-- `declaration.Input.valid_expr` succeeds only on handles denoting a term in `s.t`. -/
theorem valid_expr_denotes_of_arenas {s : parse.Input} {e : U32}
    (hp : DenotationArenasOK s)
    (hcall : declaration.Input.valid_expr s e = .ok (.Ok ())) :
    ∃ tm, DenotesTerm s e tm := by
  unfold declaration.Input.valid_expr at hcall
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hcall
  obtain ⟨o, ho, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases o with
  | none =>
    simp only [core.option.Option.is_none] at hcall
    obtain ⟨err, -, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hcall
  | some v =>
    unfold scope_backend.Storage.try_view_node at ho
    simp only [lift, bind_ok] at ho
    obtain ⟨p, hp0, ho⟩ := Leap.Refinement.Fixpoint.bind_eq_ok ho
    cases p with
    | none =>
      simp only [core.option.Option.map] at ho
      cases Result.ok_injective ho
    | some pn =>
      have hcell : Leap.EndStatement.arenaCell s.t.scope.packed e.val = some pn := by
        rw [← arenaCell_of_try_get hp0]
        simp
      exact denotesTerm_total_of_arenas hp
        (lt_arenaLen_of_cell hp.terms.store.terms.store.packed hcell)

theorem valid_expr_denotes {s : parse.Input} {rows : U32 → Option env.Decl} {e : U32}
    (hp : RepPhysFailed s rows)
    (hcall : declaration.Input.valid_expr s e = .ok (.Ok ())) :
    ∃ tm, DenotesTerm s e tm :=
  valid_expr_denotes_of_arenas hp.denotationArenas hcall

/-- A list each of whose members has a `P`-related witness has a `Forall₂`-related list. -/
private theorem exists_forall₂ {α β : Type} {P : α → β → Prop} :
    ∀ (l : List α), (∀ q ∈ l, ∃ b, P q b) → ∃ l', List.Forall₂ P l l' := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], List.Forall₂.nil⟩
  | cons a tl ih =>
    intro h
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl'⟩ := ih (fun q hq => h q (by simp [hq]))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

/-- `declaration.Signature.into_decl` validates the declaration name, every universe parameter name
(requiring no duplicates), and the type expression handle, producing a `Model.Signature` denoted by
both `raw` and the resulting `env.Decl`. -/
theorem into_decl_denotes_of_arenas {s : parse.Input}
    {raw : declaration.Signature} {kind : env.Kind} {u p : Bool} {d : env.Decl}
    (hp : DenotationArenasOK s)
    (hcall : declaration.Signature.into_decl raw s kind u p = .ok (.Ok d)) :
    ∃ sig,
      DenotesDeclSig s raw sig ∧ DenotesSig s d sig ∧
      d.params.val.Nodup ∧ d.kind = kind ∧ d.unsafe_ = u ∧ d.«partial» = p ∧
      d.identity = none := by
  unfold declaration.Signature.into_decl at hcall
  obtain ⟨r, hr, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases r with
  | Err _ => cases Result.ok_injective h1
  | Ok u0 =>
    cases u0
    simp only at h1
    obtain ⟨iter, hiter, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    obtain ⟨sres, hs, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
    cases sres with
    | inl r1 =>
      cases Result.ok_injective h3
      obtain ⟨e, he⟩ := Layered.Check.into_decl_loop_err raw s u p _ _ hs
      cases he
    | inr t =>
      rcases t with ⟨i, i1, b, b1⟩
      cases Result.ok_injective h3
      obtain ⟨hall, hnd, hty, rfl, rfl, rfl, rfl⟩ :=
        Layered.Check.into_decl_loop_ok raw s u p _ _ _ _ _ hs
      obtain ⟨nm, hnm⟩ := valid_name_denotes_of_keys hp.keys hr
      have hpar : ∀ q ∈ raw.params.val, ∃ n, DenotesName s q n := by
        intro q hq
        obtain ⟨x, hx⟩ := hall q (by simpa [Layered.Check.sliceRest, alloc.vec.Vec.val] using hq)
        have hlen : q.val < Leap.EndStatement.arenaLen s.env.names :=
          lt_arenaLen_of_cell hp.keys.tables.1 hx
        exact denotesName_total_of_wf hp.keys (by rw [← hp.keys.tables.2.2.1]; exact hlen)
      obtain ⟨names, hnames⟩ := exists_forall₂ raw.params.val hpar
      obtain ⟨x, hx⟩ := hty
      obtain ⟨tm, htm⟩ := denotesTerm_total_of_arenas hp
        (lt_arenaLen_of_cell hp.terms.store.terms.store.packed hx)
      exact ⟨⟨nm, names, tm⟩, ⟨hnm, hnames, htm⟩, ⟨hnm, hnames, htm⟩, hnd,
        rfl, rfl, rfl, rfl⟩

theorem into_decl_denotes {s : parse.Input} {rows : U32 → Option env.Decl}
    {raw : declaration.Signature} {kind : env.Kind} {u p : Bool} {d : env.Decl}
    (hp : RepPhysFailed s rows)
    (hcall : declaration.Signature.into_decl raw s kind u p = .ok (.Ok d)) :
    ∃ sig,
      DenotesDeclSig s raw sig ∧ DenotesSig s d sig ∧
      d.params.val.Nodup ∧ d.kind = kind ∧ d.unsafe_ = u ∧ d.«partial» = p ∧
      d.identity = none :=
  into_decl_denotes_of_arenas hp.denotationArenas hcall

/-! ### Shared failed-core invariant (`IndFailCore`) -/

/-- Physical core preserved by every mutation inside `declare_inner` / `inductive::add_typed` /
`check_queued_with_order` on `Err`, before `transaction_result` flips `transaction_failed` to
`true`. Shared across `Declare`, `Inductive`, `InductiveZeroRank`, and `Flush`. -/
def IndFailCore (s₀ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (s : parse.Input) : Prop :=
  s.transaction_failed = false ∧
  ArenasExtend s₀ s ∧
  ∃ rows',
    RepPhysFailed s rows' ∧
    RepRowsForward s k { g with rows := rows' } ∧
    RepMarks s k { g with rows := rows' } ctr ∧
    RepCachesFailed s

/-! ### Identical redeclaration (`declaration/identical.rs`) -/

private theorem redeclRow {s : parse.Input} {k : Model.K} {g : RepGhost}
    (hr : RedeclarationRows s k g) (keys : NameKeysOK s.env) {n : U32} {d : env.Decl}
    (read : lookupDeclInMap s.env.decls n = .ok (some d)) :
    g.rows n = some d ∧ ∃ r, Model.findRow k.entries r.name = some r ∧ DenotesRow s d r := by
  have actual := hr.envRows.map n
  rw [read] at actual
  have row := (Result.ok_injective actual).symm
  refine ⟨row, ?_⟩
  obtain ⟨r, mem, den⟩ := hr.sound n d row
  cases hit : Model.findRow k.entries r.name with
  | none =>
    unfold Model.findRow at hit
    have no := List.find?_eq_none.mp hit r mem
    simp at no
  | some found =>
    have foundHit := hit
    unfold Model.findRow at foundHit
    have equalNames : (found.name == r.name) = true := List.find?_some (p := fun row : Model.Row => row.name == r.name) foundHit
    have eqName := beq_iff_eq.mp equalNames
    obtain ⟨slot, raw, slotEq, dRaw⟩ := hr.complete found (List.mem_of_find?_eq_some foundHit)
    have dName : DenotesName s raw.name r.name := eqName ▸ dRaw.name
    have same := DenotesName.inj keys dName den.name
    have slotSame := (hr.envRows.names slot raw slotEq).symm.trans (same.trans (hr.envRows.names n d row))
    subst slot
    rw [row] at slotEq
    cases slotEq
    exact ⟨found, by rw [eqName]; exact hit, dRaw⟩

private theorem redeclSigFunctional {s : parse.Input} {d : env.Decl} {a b : Model.Signature}
    (wa : DenotesSig s d a) (wb : DenotesSig s d b) : a = b := by
  have params {xs : List U32} {as_ bs : List Model.Name}
      (x : List.Forall₂ (DenotesName s) xs as_) (y : List.Forall₂ (DenotesName s) xs bs) : as_ = bs := by
    induction x generalizing bs with
    | nil => cases y; rfl
    | cons h ht ih => cases y with | cons h' ht' => rw [DenotesName.functional h h', ih ht']
  cases a; cases b
  cases DenotesName.functional wa.1 wb.1
  cases params wa.2.1 wb.2.1
  cases DenotesTerm.functional wa.2.2 wb.2.2
  rfl

private theorem redeclSignature {s : parse.Input}
    (hp : DenotationArenasOK s) {raw : declaration.Signature} {d : env.Decl} {r : Model.Row}
    {eq eq' : declaration.identical.Equal} (den : DenotesRow s d r)
    (default : declaration.identical.Equal.Insts.CoreDefaultDefault.default = .ok eq)
    (run : declaration.identical.Equal.signature eq s raw d = .ok (true, eq')) :
    EqualInv s.t eq' ∧ DenotesDeclSig s raw ⟨r.name, r.params, r.type⟩ := by
  obtain ⟨valid, _, _, transfer⟩ := equal_signature_sound_of_arenas hp (equal_default_inv default) run
  exact ⟨valid, transfer _ ⟨den.name, den.params, den.type⟩⟩

private theorem redeclBody {s : parse.Input}
    (hp : DenotationArenasOK s) {eq eq' : declaration.identical.Equal} {v old : U32} {tm : Model.Term}
    (hi : EqualInv s.t eq) (den : DenotesTerm s old tm)
    (run : declaration.identical.Equal.expr eq s.t v old = .ok (true, eq')) : DenotesTerm s v tm := by
  obtain ⟨inv, _, _, pair⟩ := equal_expr_sound hp.terms.store.terms.store hi run
  exact inv.denotesTerm den _ pair

private def redeclSig (r : Model.Row) : Model.Signature := ⟨r.name, r.params, r.type⟩

private theorem redeclAxiom {s : parse.Input} {es : List Model.Entry} {old : env.Decl} {r : Model.Row}
    {raw : declaration.Signature} {flag : Bool} (den : DenotesRow s old r)
    (sig : DenotesDeclSig s raw (redeclSig r)) (found : Model.findRow es r.name = some r)
    (shape : old.kind = .Axiom) (safety : old.unsafe_ = flag) (total : old.partial = false) :
    ∃ d, DenotesDeclaration s (.Axiom raw flag) d ∧ Model.Identical es d := by
  have kind := den.kind
  rw [shape] at kind
  have rowKind : r.kind = .axiom := by cases h : r.kind <;> simp_all only [DenotesKind]
  exact ⟨.axiom (redeclSig r) flag, ⟨sig, rfl⟩, r.name, r, rfl, found,
    ⟨rfl, rfl, rfl⟩, rowKind, den.unsafeEq.symm.trans safety, den.partialEq.symm.trans total⟩

private theorem redeclDefinition {s : parse.Input} {es : List Model.Entry}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v oldV : U32}
    {hints oldHints : env.Hints} {sf : declaration.Safety} {eq eq' : declaration.identical.Equal}
    (hp : DenotationArenasOK s) (hi : EqualInv s.t eq) (den : DenotesRow s old r)
    (sig : DenotesDeclSig s raw (redeclSig r)) (found : Model.findRow es r.name = some r)
    (shape : old.kind = .Definition oldV oldHints)
    (safety : old.unsafe_ = (safetyOfRaw sf == .unsafe)) (total : old.partial = (safetyOfRaw sf == .partial))
    (hh : declaration.identical.hints_equal hints oldHints = .ok true)
    (compared : declaration.identical.Equal.expr eq s.t v oldV = .ok (true, eq')) :
    ∃ d, DenotesDeclaration s (.Definition raw v hints sf) d ∧ Model.Identical es d := by
  have kind := den.kind
  rw [shape] at kind
  cases hr : r.kind <;> simp only [hr, DenotesKind] at kind
  case definition val oldH =>
    have read := redeclBody hp hi kind.1 compared
    have hint := (hints_equal_sound hh).trans kind.2
    exact ⟨.definition (redeclSig r) val oldH (safetyOfRaw sf), ⟨sig, read, hint, rfl⟩,
      r.name, r, rfl, found, ⟨rfl, rfl, rfl⟩, hr, den.unsafeEq.symm.trans safety, den.partialEq.symm.trans total⟩

private theorem redeclOpaqueKind {s : parse.Input} {old : env.Decl} {r : Model.Row}
    (den : DenotesRow s old r) (shape : old.kind = .Opaque) : r.kind = .opaque := by
  have kind := den.kind
  rw [shape] at kind
  cases h : r.kind <;> simp_all only [DenotesKind]

private theorem redeclTheorem {s : parse.Input} {es : List Model.Entry} {old : env.Decl} {r : Model.Row}
    {raw : declaration.Signature} {v : U32} {tm : Model.Term}
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = false) (total : old.partial = false) (body : DenotesTerm s v tm)
    (member : ∃ e ∈ es, ∃ sig tm, e.decl = .theorem sig tm ∧ DenotesSig s old sig) :
    ∃ d, DenotesDeclaration s (.Theorem raw v) d ∧ Model.Identical es d := by
  obtain ⟨e, mem, sig0, tm0, ed, sigDen⟩ := member
  have eq : sig0 = redeclSig r := redeclSigFunctional sigDen ⟨den.name, den.params, den.type⟩
  exact ⟨.theorem (redeclSig r) tm, ⟨sig, body⟩, r.name, r, rfl, found,
    ⟨rfl, rfl, rfl⟩, redeclOpaqueKind den shape, den.unsafeEq.symm.trans safety,
    den.partialEq.symm.trans total, e, mem, tm0, eq ▸ ed⟩

private theorem redeclOpaque {s : parse.Input} {es : List Model.Entry}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v oldV : U32} {flag : Bool}
    {eq eq' : declaration.identical.Equal} (hp : DenotationArenasOK s) (hi : EqualInv s.t eq)
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = flag) (total : old.partial = false)
    (member : ∃ e ∈ es, ∃ sig tm u, e.decl = .opaque sig tm u ∧
      DenotesSig s old sig ∧ DenotesTerm s oldV tm ∧ old.unsafe_ = u)
    (compared : declaration.identical.Equal.expr eq s.t v oldV = .ok (true, eq')) :
    ∃ d, DenotesDeclaration s (.Opaque raw v flag) d ∧ Model.Identical es d := by
  obtain ⟨e, mem, sig0, tm, u, ed, sigDen, body, uEq⟩ := member
  have eq : sig0 = redeclSig r := redeclSigFunctional sigDen ⟨den.name, den.params, den.type⟩
  have flagEq : u = flag := uEq.symm.trans safety
  exact ⟨.opaque (redeclSig r) tm flag, ⟨sig, redeclBody hp hi body compared, rfl⟩, r.name, r, rfl, found,
    ⟨rfl, rfl, rfl⟩, redeclOpaqueKind den shape, den.unsafeEq.symm.trans safety,
    den.partialEq.symm.trans total, e, mem, eq ▸ flagEq ▸ ed⟩

private theorem redeclQuotient {s : parse.Input} {es : List Model.Entry} {old : env.Decl} {r : Model.Row}
    {raw : declaration.Signature} {k : declaration.QuotientKind} {stored : String} {text : Str}
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Quot stored)
    (safety : old.unsafe_ = false) (total : old.partial = false)
    (asStr : declaration.QuotientKind.as_str k = .ok text)
    (same : alloc.string.String.Insts.CoreCmpPartialEqStr.eq stored text = .ok true) :
    ∃ d, DenotesDeclaration s (.Quotient raw k) d ∧ Model.Identical es d := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at same
  obtain ⟨encoded, storedBytes, verdict⟩ := bind_eq_ok same
  have cmp : encoded = text := decide_eq_true_eq.mp (Result.ok_injective verdict)
  have parsed : quotKindOfStr? stored = some (quotKindOfRaw k) := by
    have parseSame {str : String} (bound : str.toByteArray.size ≤ U32.max)
        (textEq : text = toStr str) : stored = str :=
      strOfString_inj bound (by rwa [cmp, textEq] at storedBytes) (strOfString_toStr bound)
    cases k <;> have textEq := (Result.ok_injective asStr).symm <;>
      rw [parseSame (lit_fits _ (by decide)) textEq] <;> rfl
  have kind := den.kind
  rw [shape] at kind
  cases hr : r.kind <;> simp only [hr, DenotesKind] at kind
  case quotient qk fam eqName =>
    have hk : qk = quotKindOfRaw k := Option.some.inj (kind.symm.trans parsed)
    exact ⟨.quotient (redeclSig r) qk, ⟨sig, hk.symm⟩, r.name, r, rfl, found,
      ⟨rfl, rfl, rfl⟩, ⟨fam, eqName, hr⟩, den.unsafeEq.symm.trans safety, den.partialEq.symm.trans total⟩

private theorem fingerprints_accepted_value {T E F : Type} {fn : core.ops.function.FnOnce F T Bool}
    {r : core.result.Result T E} {f : F} (h : core.result.Result.is_ok_and fn r f = .ok true) :
    ∃ x, r = .Ok x := by
  cases r with
  | Ok x => exact ⟨x, rfl⟩
  | Err _ => cases Result.ok_injective h

private theorem redeclTheoremBody {s : parse.Input} {es : List Model.Entry}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v oldV : U32}
    {eq eq' : declaration.identical.Equal} (hp : DenotationArenasOK s) (hi : EqualInv s.t eq)
    (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = false) (total : old.partial = false)
    (member : ∃ e ∈ es, ∃ sig tm, e.decl = .theorem sig tm ∧ DenotesSig s old sig ∧ DenotesTerm s oldV tm)
    (compared : declaration.identical.Equal.expr eq s.t v oldV = .ok (true, eq')) :
    ∃ d, DenotesDeclaration s (.Theorem raw v) d ∧ Model.Identical es d := by
  obtain ⟨entry, mem, named, tm, declared, valid, body⟩ := member
  exact redeclTheorem den sig found shape safety total (redeclBody hp hi body compared)
    ⟨entry, mem, named, tm, declared, valid⟩

private theorem redeclTheoremFingerprint {s : parse.Input} {es : List Model.Entry}
    {old : env.Decl} {r : Model.Row} {raw : declaration.Signature} {v : U32}
    {fp fp' : declaration.identical.Fingerprints} {rFP : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    {functor : Type} {fn : core.ops.function.FnOnce functor U128 Bool} {arg : functor}
    (hp : DenotationArenasOK s) (den : DenotesRow s old r) (sig : DenotesDeclSig s raw (redeclSig r))
    (found : Model.findRow es r.name = some r) (shape : old.kind = .Opaque)
    (safety : old.unsafe_ = false) (total : old.partial = false)
    (member : ∃ e ∈ es, ∃ sig tm, e.decl = .theorem sig tm ∧ DenotesSig s old sig)
    (fresh : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = .ok fp)
    (read : declaration.identical.Fingerprints.expr fp s v = .ok (rFP, fp'))
    (accept : core.result.Result.is_ok_and fn rFP arg = .ok true) :
    ∃ d, DenotesDeclaration s (.Theorem raw v) d ∧ Model.Identical es d := by
  obtain ⟨value, rfl⟩ := fingerprints_accepted_value accept
  obtain ⟨tm, body⟩ := fingerprints_expr_denotes_of_arenas hp fresh read
  exact redeclTheorem den sig found shape safety total body member

private theorem redecl_unsafe_flag {sf : declaration.Safety} {flag : Bool}
    (off : sf ≠ .Unsafe) (eq : flag = false) : flag = (safetyOfRaw sf == .unsafe) := by
  cases sf <;> first | exact eq | exact (off rfl).elim

private theorem redecl_partial_flag {sf : declaration.Safety} {flag : Bool}
    (off : sf ≠ .Partial) (eq : flag = false) : flag = (safetyOfRaw sf == .partial) := by
  cases sf <;> first | exact eq | exact (off rfl).elim

local macro "finish_redecl " hp:ident inv:ident den:ident submitted:ident found:ident identity:ident check:ident : tactic =>
  `(tactic| (
      all_goals first
      | exact redeclAxiom $den $submitted $found (by assumption) (by first | rfl | assumption)
          (by simpa using $check)
      | exact redeclDefinition $hp $inv $den $submitted $found (by assumption)
          (by first | assumption | exact redecl_unsafe_flag (by assumption) (by assumption))
          (by first | assumption | exact redecl_partial_flag (by assumption) (by assumption))
          (by assumption) (by assumption)
      | exact redeclOpaque $hp $inv $den $submitted $found (by assumption) (by first | rfl | assumption)
          (Bool.eq_false_of_not_eq_true (by assumption)) (by
            split at $identity:ident <;> (rename_i he _; cases he <;> first | assumption | contradiction))
          (by assumption)
      | exact redeclTheoremBody $hp $inv $den $submitted $found (by assumption)
          (Bool.eq_false_of_not_eq_true (by assumption)) (Bool.eq_false_of_not_eq_true (by assumption))
          $identity (by assumption)
      | exact redeclTheoremFingerprint $hp $den $submitted $found (by assumption)
          (Bool.eq_false_of_not_eq_true (by assumption)) (Bool.eq_false_of_not_eq_true (by assumption))
          $identity (by assumption) (by assumption) $check
      | exact redeclQuotient $den $submitted $found (by assumption) (Bool.eq_false_of_not_eq_true (by assumption))
          (Bool.eq_false_of_not_eq_true (by assumption)) (by assumption) (by assumption)))

local macro "redecl_single " facts:ident " from " call:ident : tactic =>
  `(tactic| (
    have hp := ($facts).arenas
    have hr := ($facts).rows
    have h := $call
    rw [declaration.identical.Input.identical_redeclaration.eq_def] at h
    simp only [env.Environment.impl.decls, lift, alloc.sync.Arc.deref, bind_ok] at h
    peel h as ⟨entry, looked⟩
    cases entry with
    | none => cases Result.ok_injective h
    | some old =>
      have data_ := redeclRow hr hp.keys looked
      obtain ⟨row, r, found, den⟩ := data_
      obtain ⟨hidden, _, h⟩ := bind_eq_ok h
      cases hidden
      case true =>
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
      rw [ite_eq_right Bool.false_ne_true] at h
      peel h as ⟨eq, created⟩
      peel h as ⟨pair, compared⟩
      obtain ⟨sameSig, eq'⟩ := pair
      have identity := hr.identityOK _ old row
      have kind := den.kind
      have flag : sameSig = true := by
        by_contra off
        simp only [Aeneas.Std.uncurry_apply_pair, off, ↓reduceIte, bind_ok, Bool.false_eq_true] at h
        unwind h
        cases Result.ok_injective h
      subst sameSig
      obtain ⟨inv, submitted⟩ := redeclSignature hp den created compared
      try simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte, core.option.Option.as_deref, bind_ok] at h
      obtain ⟨step, check, h⟩ := bind_eq_ok h
      first
      | have accepted : step = true := by
          by_contra off
          simp only [off, ↓reduceIte] at h
          unwind h
          cases Result.ok_injective h
      | obtain ⟨_, same⟩ := step
        have accepted : same = true := by
          by_contra off
          simp only [Aeneas.Std.uncurry_apply_pair, off, ↓reduceIte] at h
          unwind h
          cases Result.ok_injective h
      rw [accepted] at check
      clear h
      clear $call
      unwind check
      all_goals try simp only [alloc.sync.Arc.deref, *] at identity
      all_goals try contradiction
      all_goals try simp only [alloc.sync.Arc.deref, Result.ok.injEq, Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq,
        decide_eq_true_eq, not_false_eq_true, and_false] at check
      all_goals try (obtain ⟨sigEq, verdict⟩ := check; cases sigEq; cases verdict)
      all_goals try subst_vars
      finish_redecl hp inv den submitted found identity check))

private theorem identical_axiom_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {sig : declaration.Signature} {u : Bool} (rep : RedeclarationFacts s k g)
    (call : declaration.identical.Input.identical_redeclaration s (.Axiom sig u) = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s (.Axiom sig u) d ∧ Model.Identical k.entries d := by
  redecl_single rep from call

private theorem identical_definition_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {sig : declaration.Signature} {v : U32} {hints : env.Hints} {sf : declaration.Safety} (rep : RedeclarationFacts s k g)
    (call : declaration.identical.Input.identical_redeclaration s (.Definition sig v hints sf) = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s (.Definition sig v hints sf) d ∧ Model.Identical k.entries d := by
  redecl_single rep from call

private theorem identical_theorem_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {sig : declaration.Signature} {v : U32} (rep : RedeclarationFacts s k g)
    (call : declaration.identical.Input.identical_redeclaration s (.Theorem sig v) = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s (.Theorem sig v) d ∧ Model.Identical k.entries d := by
  redecl_single rep from call

private theorem identical_opaque_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {sig : declaration.Signature} {v : U32} {u : Bool} (rep : RedeclarationFacts s k g)
    (call : declaration.identical.Input.identical_redeclaration s (.Opaque sig v u) = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s (.Opaque sig v u) d ∧ Model.Identical k.entries d := by
  redecl_single rep from call

private theorem identical_quotient_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {sig : declaration.Signature} {qk : declaration.QuotientKind} (rep : RedeclarationFacts s k g)
    (call : declaration.identical.Input.identical_redeclaration s (.Quotient sig qk) = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s (.Quotient sig qk) d ∧ Model.Identical k.entries d := by
  redecl_single rep from call

-- The dispatch normalizes the extracted guards for five single-row kinds.
/-- `identical_redeclaration` reads `s` without mutating it; returning `.Ok true` establishes both
that `raw` denotes a `Model.Decl` (every compared handle is verified in `s.t` / `s.env` by
`Equal::expr` or `Fingerprints::expr`) and `Model.Identical k.entries d` via `RepRows` +
`DeclIdentityOK` + `FingerprintsValidFor`. -/
theorem identical_redeclaration_sound_of_facts {s : parse.Input} {k : Model.K} {g : RepGhost}
    {raw : declaration.Declaration}
    (hrep : RedeclarationFacts s k g)
    (hcall : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s raw d ∧ Model.Identical k.entries d := by
  have h := hcall
  have rep := hrep
  rw [declaration.identical.Input.identical_redeclaration.eq_def] at h
  cases raw
  case Inductive block =>
    obtain ⟨types, den, identical⟩ := identical_block_sound_of_facts rep h
    refine ⟨.inductive block.params.val types, ⟨rfl, ?_⟩, identical⟩
    apply den.imp
    intro raw model den
    refine ⟨⟨den.1, den.2.1, den.2.2.1⟩, den.2.2.2.1, ?_, den.2.2.2.2.2⟩
    exact den.2.2.2.2.1.imp fun _ _ c => ⟨⟨c.1, c.2.1, c.2.2.1⟩, c.2.2.2⟩
  case MutualDefinitions defs sf =>
    obtain ⟨model, den, identical⟩ := identical_mutual_definitions_sound_of_facts rep h
    cases sf <;> refine ⟨.mutualDefs model (safetyOfRaw _), ⟨?_, rfl⟩, identical⟩
    all_goals
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using
        (den.imp (fun _ _ m => (show DenotesMutualDef s _ _ from ⟨⟨m.1, m.2.1, m.2.2.1⟩, m.2.2.2⟩)))
  case Axiom => exact identical_axiom_of_facts rep hcall
  case Definition => exact identical_definition_of_facts rep hcall
  case Theorem => exact identical_theorem_of_facts rep hcall
  case Opaque => exact identical_opaque_of_facts rep hcall
  case Quotient => exact identical_quotient_of_facts rep hcall

theorem identical_redeclaration_sound {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    (hrep : Rep s k g ctr)
    (hcall : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok true)) :
    ∃ d, DenotesDeclaration s raw d ∧ Model.Identical k.entries d :=
  identical_redeclaration_sound_of_facts (RedeclarationFacts.of_rep hrep) hcall

/-! ### Constant, flagged, and mutual declarations (`parse.Input.install`, `mutual_definition_block`) -/

/-- `parse.Input.check_closed` is read-only and verifies `s.t`'s free-variable mask at `root` is 0
(`TermClosed s.t root`, no free variables in `root`). -/
theorem check_closed_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {nm root : U32}
    (hp : RepPhysFailed s rows)
    (hcall : parse.Input.check_closed s nm root = .ok (.Ok ())) :
    TermClosed s.t root ∧ root.val < termLen s.t.scope := by
  have hclosed := (check_closed_ok hp.terms.store hcall).toTermClosed
  exact ⟨hclosed, TermClosed.lt hclosed (TermArenasExtend.refl s.t.scope) hp.terms.store.terms.store⟩

theorem denotes_mentions_reach {s : parse.Input} {root : U32} {tm : Model.Term}
    (den : DenotesTerm s root tm) {nm : Model.Name} (member : nm ∈ tm.mentions) :
    ∃ n, DenotesName s n nm ∧ ConstReach (termCell s.t.scope) root n := by
  have below {u r : U32} {nd : expr_ast.Node}
      (cell : termCell s.t.scope u.val = some nd) (child : r ∈ nodeChildren nd)
      (h : ∃ n, DenotesName s n nm ∧ ConstReach (termCell s.t.scope) r n) :
      ∃ n, DenotesName s n nm ∧ ConstReach (termCell s.t.scope) u n := by
    obtain ⟨n, den, reach⟩ := h
    exact ⟨n, den, .child cell child reach⟩
  induction den with
  | bound _ | free _ | sort _ _ | natLit _ | strLit _ => simp [Model.Term.mentions] at member
  | const cell named _ =>
    simp only [Model.Term.mentions, List.mem_singleton] at member
    subst nm
    exact ⟨_, named, .here cell (by simp [nodeConsts])⟩
  | app cell _ _ ihL ihR | lam cell _ _ ihL ihR | pi cell _ _ ihL ihR =>
    rcases List.mem_append.mp member with left | right
    · exact below cell (by simp [nodeChildren]) (ihL left)
    · exact below cell (by simp [nodeChildren]) (ihR right)
  | letE cell _ _ _ ihT ihV ihB =>
    simp only [Model.Term.mentions, List.mem_append] at member
    rcases member with (left | mid) | right
    · exact below cell (by simp [nodeChildren]) (ihT left)
    · exact below cell (by simp [nodeChildren]) (ihV mid)
    · exact below cell (by simp [nodeChildren]) (ihB right)
  | proj cell named _ ih =>
    rcases List.mem_cons.mp member with rfl | child
    · exact ⟨_, named, .here cell (by simp [nodeConsts])⟩
    · exact below cell (by simp [nodeChildren]) (ih child)

private theorem fields_reverse {s s' : parse.Input} (h : RepFieldsEq s s') : RepFieldsEq s' s :=
  ⟨h.t.symm, h.env.symm, h.names.symm, h.levels.symm, h.exprs.symm, h.threads.symm, h.jobs.symm,
    h.recording_deps.symm, h.stores.symm, h.package_verdicts.symm, h.base_verdicts.symm, h.context.symm,
    h.generations.symm, h.dependencies.symm, h.transaction.symm, h.dependency_undo.symm,
    h.transaction_failed.symm, h.clique.symm, h.views.symm, h.fingerprints.symm, h.root.symm⟩

/-- `parse.Input.check_dependencies` marks every constant reached by `e` in `s.dependencies`
(recording `dependency_undo`), verifying every mentioned constant is installed and visible in
`s.env`, while preserving `Rep` on `Ok`, `IndFailCore` on `Err`, and exact arenas
(`s'.t = s.t ∧ s'.env = s.env`). -/
private theorem nodeBelow_cons {cell : Nat → Option expr_ast.Node} {u c w : U32} {nd : expr_ast.Node}
    (hcu : cell u.val = some nd) (hmem : c ∈ nodeChildren nd) (hnb : NodeBelow cell c w) :
    NodeBelow cell u w := by
  induction hnb with
  | root => exact .child .root hcu hmem
  | child _ hc hm ih => exact .child ih hc hm

theorem denotesTerm_hasNat_nodeBelow {s : parse.Input} {e : U32} {tm : Model.Term}
    (hden : DenotesTerm s e tm) (hnat : Model.TermHasNatTree tm) :
    ∃ u k, NodeBelow (termCell s.t.scope) e u ∧ termCell s.t.scope u.val = some (.Nat k) := by
  induction hden with
  | natLit hc => exact ⟨_, _, .root, hc⟩
  | app hc hf ha ihf iha =>
    rcases hnat with h1 | h2
    · obtain ⟨u, k, hnb, hu⟩ := ihf h1
      exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, k, hnb, hu⟩ := iha h2
      exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | lam hc hf ha ihf iha | pi hc hf ha ihf iha =>
    rcases hnat with h1 | h2
    · obtain ⟨u, k, hnb, hu⟩ := ihf h1
      exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, k, hnb, hu⟩ := iha h2
      exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | letE hc ht hv hb iht ihv ihb =>
    rcases hnat with h1 | h2 | h3
    · obtain ⟨u, k, hnb, hu⟩ := iht h1
      exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, k, hnb, hu⟩ := ihv h2
      exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, k, hnb, hu⟩ := ihb h3
      exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | proj hc _ hs ihs =>
    obtain ⟨u, k, hnb, hu⟩ := ihs hnat
    exact ⟨u, k, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | bound _ | free _ | sort _ _ | const _ _ _ | strLit _ => cases hnat

theorem denotesTerm_hasStr_nodeBelow {s : parse.Input} {e : U32} {tm : Model.Term}
    (hden : DenotesTerm s e tm) (hstr : Model.TermHasStrTree tm) :
    ∃ u x, NodeBelow (termCell s.t.scope) e u ∧ termCell s.t.scope u.val = some (.Str x) := by
  induction hden with
  | strLit hc => exact ⟨_, _, .root, hc⟩
  | app hc hf ha ihf iha =>
    rcases hstr with h1 | h2
    · obtain ⟨u, x, hnb, hu⟩ := ihf h1
      exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := iha h2
      exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | lam hc hf ha ihf iha | pi hc hf ha ihf iha =>
    rcases hstr with h1 | h2
    · obtain ⟨u, x, hnb, hu⟩ := ihf h1
      exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := iha h2
      exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | letE hc ht hv hb iht ihv ihb =>
    rcases hstr with h1 | h2 | h3
    · obtain ⟨u, x, hnb, hu⟩ := iht h1
      exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := ihv h2
      exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
    · obtain ⟨u, x, hnb, hu⟩ := ihb h3
      exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | proj hc _ hs ihs =>
    obtain ⟨u, x, hnb, hu⟩ := ihs hstr
    exact ⟨u, x, nodeBelow_cons hc (by simp [nodeChildren]) hnb, hu⟩
  | bound _ | free _ | sort _ _ | const _ _ _ | natLit _ => cases hstr

theorem check_dependencies_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {e : U32} {tm : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hden : DenotesTerm s e tm)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧
    (r = .Ok () →
      (∀ n ∈ tm.mentions, ∃ r0 ∈ Model.allRows k.entries, r0.name = n) ∧
      Rep s' k g ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  obtain ⟨failed, kf, hp, hr, hm, hc, hj⟩ := hrep
  have plain := hc.constant.1
  obtain ⟨ht, he, hn, hl, hx, th, jobs, plain', st, pk, base, ctx, gen, tx, tf, cl, views, fp, rt, tail, undo⟩ :=
    check_dependencies_rep_fields plain hp.core.depsTail hcall
  let mid : parse.Input := { s with
    dependencies := s'.dependencies
    dependency_undo := s'.dependency_undo
    string_package := s'.string_package }
  have fields : RepFieldsEq mid s' := ⟨ht, he, hn, hl, hx, th, jobs, plain'.trans plain.symm,
    st, pk, base, ctx, gen, rfl, tx, rfl, tf, cl, views, fp, rt⟩
  have reframe : RepStep mid s' := RepStep.of_fields_string fields rfl
  have core : RepPhysFailed mid g.rows :=
    { hp.core with depsTail := tail }
  have live : RepPhys mid g.rows := ⟨core, hp.partialShape, hp.live⟩
  have grow : ArenasExtend s mid := ArenasExtend.refl s
  have rows := hr.of_arenasExtend grow hr.envRows
  have marks : RepMarks mid k g ctr := by
    refine ⟨hm.mark, hm.views.congr rfl rfl, hm.readers, hm.transaction, hm.parents, hm.owners, hm.journaled,
      hm.chain, hm.nameChain, ?_, ?_, hm.depUndoDesc, hm.outermostUndo, hm.constant, hm.model⟩
    · intro m mem
      have present : s.transaction.isSome = true := by
        rw [hm.transaction]
        cases hs : g.marks with
        | nil => simp [hs] at mem
        | cons h t => rfl
      exact depUndoAt_check_dependencies (s' := s') plain present (hm.depUndo m mem) hcall
    · intro empty
      have htx : s.transaction = none := by rw [hm.transaction, empty]; rfl
      change s'.dependency_undo.val = []
      rw [undo htx]
      exact hm.outermost empty
  refine ⟨ht, he, ?_, ?_⟩
  · intro accepted
    have success := accepted ▸ hcall
    have dep := dep_ok hp.core.terms.store.terms.store hp.core.terms.store.cellsDecode hc.entry.1.2.2 success
    have literals := (plain_dependencies_literals plain hp.core.keys.tables hp.core.terms.store.terms.store
      hp.core.terms.store.cellsDecode hc.entry.1.2.2 hc.literals success).2.1
    have midClosed : DepClosed mid := by
      have closed := dep.2.2.2.2.1
      simp only [DepClosed, plain', Bool.false_eq_true, ↓reduceIte] at closed
      simp only [DepClosed, show mid.recording_deps = false from plain, Bool.false_eq_true, ↓reduceIte]
      rw [ht] at closed
      refine ⟨fun u x hu hx => ?_, closed.present, closed.tail⟩
      rcases closed.closed u x hu hx with pending | ⟨found, child⟩
      · exact .inl pending
      · exact .inr ⟨fun n hn => (declared_congr (inp := mid) views he).mp (found n hn), child⟩
    have lit := (RepStep.of_fields_string (fields_reverse fields) rfl).lit plain' literals
    have hdepNat := check_dependencies_stringPackageOK plain hp.core.keys.tables hp.core.terms.store.terms.store
      hp.core.terms.store.cellsDecode hc.entry.1.2.2 hc.stringPackageSafe hc.natLitVisible success
    have spOK' := hdepNat.1
    have natVis' := hdepNat.2.2.1
    have midSpOK : StringPackageOK mid := by
      refine ⟨fun h => StringPackageAdmitted.of_repFields (fields_reverse fields) (spOK'.1 h),
        fun u x hm hc' => ?_⟩
      apply spOK'.2 u x _ (ht.symm ▸ hc')
      unfold DepMarked at hm ⊢
      simp only [show mid.recording_deps = false from plain, plain', Bool.false_eq_true, ↓reduceIte,
        show mid.dependencies = s'.dependencies from rfl] at hm ⊢
      exact hm
    have midNatVis : NatLiteralVisibleOK mid :=
      natVis'.of_transport (he ▸ ArenaExtends.refl _)
        (fun e hm => by
          unfold DepMarked at hm ⊢
          simpa only [show mid.recording_deps = false from plain, plain', Bool.false_eq_true, ↓reduceIte,
            show mid.dependencies = s'.dependencies from rfl] using hm)
        (fun _ _ _ hc' => ht.symm ▸ hc')
        (fun _ d hd => ⟨d, he.symm ▸ hd⟩)
        (fun _ _ _ hv => views.symm ▸ hv)
    have caches : RepCaches mid g := by
      refine ⟨hc.cached, hc.packageHolder, hc.baseHolder, ?_, hc.poolPhys,
        ⟨⟨hc.entry.1.1, plain, midClosed⟩, hc.entry.2⟩, lit, midSpOK, midNatVis, hc.declsClosed, ?_, hc.constant⟩
      · intro st mem
        rcases hc.pool st mem with pool | ⟨tag, gen, hlive, le, hold, dom, all⟩
        · exact .inl pool
        · refine .inr ⟨tag, gen, hlive, le, hold, dom, fun reader ctx eligible num => ?_⟩
          cases eligible with
          | captured => exact all _ _ .captured num
          | queued hj => exact all _ _ (.queued hj) num
      · exact hc.fingerprints.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    have j : RepJobs mid k g := by
      refine ⟨fun job mem => ?_, hj.gens, hj.gensCached, hj.model.1, ?_⟩
      · have checked := hj.jobs job mem
        exact ⟨checked.row, checked.safe, checked.params, checked.dead, checked.known, checked.env, checked.closed⟩
      · intro i bounded
        obtain ⟨ent, index, checked, ⟨row, mem, slot, den⟩, body, mentions, spec, spelled, hnatC, hboolC, hnatL, hstrL⟩ := hj.model.2 i bounded
        refine ⟨ent, index, checked, ⟨row, mem, slot, den.mono grow⟩, ?_, mentions, ?_, ?_, hnatC, hboolC, hnatL, hstrL⟩
        · cases decl : ent.decl
          all_goals rw [decl] at body
          case' «axiom» _ u => cases u
          case' definition _ _ _ safety => cases safety
          case' «opaque» _ _ u => cases u
          all_goals simp only [JobBodyMatches] at body ⊢
          all_goals
            first
            | exact body
            | obtain ⟨e, he, read, kind⟩ := body; exact ⟨e, he, read.mono grow, kind⟩
        · intro text mem has hr
          obtain ⟨nm, den, rest⟩ := spec text mem has hr
          exact ⟨nm, den.mono grow, rest⟩
        · intro nm hfix
          exact (spelled nm hfix).trans ⟨fun ⟨text, h, read, slot, den⟩ => ⟨text, h, read, slot, den.mono grow⟩,
            fun ⟨text, h, read, slot, den⟩ =>
              ⟨text, h, read, slot, den.mono (show ArenasExtend mid s from ArenasExtend.refl s)⟩⟩
    refine ⟨?_, (show Rep mid k g ctr from ⟨failed, kf, live, rows, marks, caches, j⟩).of_repStep reframe⟩
    intro nm mem
    obtain ⟨n, den, reach⟩ := denotes_mentions_reach hden mem
    obtain ⟨raw, run⟩ := dep.2.2.2.2.2.1 n reach
    have slot := (env_get_rows hp.core.envRows n raw).mp (get_dependency_fields run).2
    obtain ⟨row, mem, named⟩ := hr.sound n raw slot
    have coord := hr.envRows.names n raw slot
    exact ⟨row, mem, DenotesName.functional (coord ▸ named.name) den⟩
  · intro _ _
    have extend := grow.trans (ArenasExtend.of_repFields fields)
    exact ⟨tf.trans failed, extend,
      g.rows, RepPhysFailed.of_repFields core fields, (RepRows.of_repFields rows fields).complete,
      RepMarks.of_repFields marks fields, RepCachesFailed.of_repFields (s := mid) ⟨hc.baseHolder, hc.constant⟩ fields⟩

/-- `parse.Input.check_universe_scope` updates only universe-scope memo tables while keeping
`s'.t = s.t` and `s'.env = s.env`, preserving `Rep` on both `Ok` and `Err`.
(Object-level `TermLevelsIn` is established at the checker boundary in `check_typed`, not from
the `expr_param_ok` memo fast path.) -/
theorem check_universe_scope_rep_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {root nm : U32} {params : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.check_universe_scope s root params nm = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ Rep s' k g ctr := by
  have hs := check_universe_scope_repStep hrep.2.2.1.core.keys.tables hcall
  exact ⟨hs.fields.t, hs.fields.env, hrep.of_repStep hs⟩

private theorem insert_if_absent_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {SH : storage.StableHash K} {C : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {key : K} {value : V} {wrote : Bool}
    (call : storage.Map.insert_if_absent H E SH C P m key value = .ok (wrote, m')) :
    m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at call
  obtain ⟨step, run, call⟩ := bind_eq_ok call
  cases step with
  | inl _ =>
    peel call as ⟨present, _found⟩
    cases present with
    | true =>
      cases Result.ok_injective call
      rfl
    | false =>
      obtain ⟨_, ins, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact map_insert_flat ins
  | inr out =>
    obtain ⟨_, _⟩ := out
    cases Result.ok_injective call
    cases flat : m.flat
    · cases undo : m.undo
      · simp only [flat, undo, core.option.Option.is_none] at run
        obtain ⟨⟨entry, back⟩, _, run⟩ := bind_eq_ok run
        cases entry with
        | Occupied _ => cases Result.ok_injective run; rfl
        | Vacant _ =>
          obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
          rfl
      · simp only [flat, undo, core.option.Option.is_none] at run
        cases Result.ok_injective run
    · simp only [flat, core.option.Option.is_none] at run
      cases Result.ok_injective run

theorem env_insert_backing {a b : env.Environment} {d : env.Decl}
    (call : env.Environment.insert a d = .ok (.Ok (), b)) :
    b.decls.flat = a.decls.flat ∧ b.decls_ledger.holders = a.decls_ledger.holders ∧
      b.names_ledger = a.names_ledger ∧ b.saved_decls_undo = a.saved_decls_undo ∧
      b.compact_name_intern = a.compact_name_intern ∧ (a.written = none → b.written = none) := by
  let Keep (x : env.Environment) :=
    x.decls.flat = a.decls.flat ∧ x.decls_ledger.holders = a.decls_ledger.holders ∧
      x.names_ledger = a.names_ledger ∧ x.saved_decls_undo = a.saved_decls_undo ∧
      x.compact_name_intern = a.compact_name_intern ∧ (a.written = none → x.written = none)
  change Keep b
  have putBack {out : env.Environment}
      (put : env.Environment.put { a with checking_cache := none } d = .ok out) :
      Keep out := by
    unfold env.Environment.put at put
    cases writtenAt : a.written with
    | none =>
      simp only [writtenAt, lift, alloc.sync.Arc.deref, bind_ok] at put
      obtain ⟨⟨m, back⟩, borrow, put⟩ := bind_eq_ok put
      obtain ⟨m', ins, put⟩ := bind_eq_ok put
      cases Result.ok_injective put
      obtain ⟨before, after, -, -⟩ := decls_mut_back borrow m'
      obtain ⟨holders, ledger, undo, compact, written⟩ := decls_mut_back_fields borrow m'
      exact ⟨by rw [after, map_insert_flat ins, before], holders, ledger, undo, compact, fun _ => written⟩
    | some items =>
      simp only [writtenAt, lift, alloc.sync.Arc.deref, bind_ok] at put
      obtain ⟨updated, _, put⟩ := bind_eq_ok put
      obtain ⟨⟨m, back⟩, borrow, put⟩ := bind_eq_ok put
      obtain ⟨m', ins, put⟩ := bind_eq_ok put
      cases Result.ok_injective put
      obtain ⟨before, after, -, -⟩ := decls_mut_back borrow m'
      obtain ⟨holders, ledger, undo, compact, _⟩ := decls_mut_back_fields borrow m'
      exact ⟨by rw [after, map_insert_flat ins, before], holders, ledger, undo, compact,
        fun empty => by rw [empty] at writtenAt; cases writtenAt⟩
  unfold env.Environment.insert env.Environment.insert_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  by_cases anon : d.name = 0#u32
  · rw [ite_eq_left anon] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  rw [ite_eq_right anon] at call
  obtain ⟨held, _, call⟩ := bind_eq_ok call
  obtain ⟨step, choose, call⟩ := bind_eq_ok call
  have running : match step with
      | .inl out => out = a
      | .inr out => out.1 = .Ok () → Keep out.2 := by
    cases held with
    | true =>
      cases Result.ok_injective choose
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have keepsPath : match path with
          | .inl map => map = a.decls
          | .inr out => out.1 = .Ok () → Keep out.2 := by
        by_cases writtenAt : a.written = none
        · simp only [writtenAt, core.option.Option.is_none] at select
          obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
          rcases arcGetMutLaw a.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective select
            exact restore
          · obtain ⟨⟨added, m⟩, ins, select⟩ := bind_eq_ok select
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro _
              exact ⟨by change (back (some m)).flat = a.decls.flat
                        rw [restore, insert_if_absent_flat ins], rfl, rfl, rfl, rfl, fun _ => rfl⟩
            | false =>
              iterate 6 obtain ⟨_, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro no
              change core.result.Result.Err _ = core.result.Result.Ok () at no
              cases no
        · have tracked : core.option.Option.is_none a.written = false := by
            cases eq : a.written with
            | none => exact (writtenAt eq).elim
            | some _ => rfl
          simp only [tracked, Bool.false_eq_true, ↓reduceIte] at select
          cases Result.ok_injective select
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepsPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepsPath
  cases step with
  | inl input =>
    rw [show input = a from running] at call
    peel call as ⟨present, _lookup⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at call
      unwind call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      peel call as ⟨out, put⟩
      cases Result.ok_injective call
      exact putBack put
  | inr out =>
    cases Result.ok_injective call
    exact running rfl

/-- Installing an absent row preserves the common reads and the packed-storage frame. -/
theorem insert_decl_core_phys {s s' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (phys : RepStoreCore s rows)
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (quotValid : ∀ q, d.kind = .Quot q → (quotKindOfStr? q).isSome)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    let rows' := Function.update rows d.name (some d)
    RepStoreCore s' rows' ∧ ArenasExtend s s' ∧ BlockPackedFrame s s' ∧ rows d.name = none := by
  intro rows'
  have ins := insert_decl_env call
  obtain ⟨record, _⟩ := insert_decl_frame call
  have terms : s'.t = s.t := by rw [record]
  have deps : s'.dependencies = s.dependencies := by rw [record]
  obtain ⟨absent, table, names, nameMap, keys, intern⟩ := env_insert_rows phys.envRows ins
  obtain ⟨flat, holders, ledger, undo, compact, _⟩ := env_insert_backing ins
  have unleased : Unleased s' := by
    simpa only [Unleased, terms, names, keys, holders, ledger, undo] using phys.unleased
  obtain ⟨extend, core, frame⟩ := phys.of_decl_update table terms names nameMap keys intern flat
    compact deps unleased handlesOK namesOK quotValid
  exact ⟨core, extend, frame, absent⟩

private theorem install_phys_frame {s s' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (phys : RepPhys s rows)
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (partialShape : d.«partial» = true → plainKind d.kind)
    (quotValid : ∀ q, d.kind = .Quot q → (quotKindOfStr? q).isSome) (admissible : RowOK s.t s.env d)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    let rows' := Function.update rows d.name (some d)
    RepPhys s' rows' ∧ ArenasExtend s s' ∧ rows d.name = none := by
  intro rows'
  have ins := insert_decl_env call
  obtain ⟨record, _⟩ := insert_decl_frame call
  have terms : s'.t = s.t := by rw [record]
  obtain ⟨storage, grow, frame, absent⟩ := insert_decl_core_phys phys.core.storeCore namesOK handlesOK quotValid call
  have core := phys.core.of_core_frame storage frame
  have table := core.envRows
  have origin {n x} (hit : rows' n = some x) : x = d ∨ rows n = some x := by
    change Function.update rows d.name (some d) n = some x at hit
    by_cases atNew : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at hit
      exact .inl hit.symm
    · rw [Function.update_of_ne atNew] at hit
      exact .inr hit
  refine ⟨⟨core, ?_, terms.symm ▸ phys.live.insert ins admissible⟩, grow, absent⟩
  intro n x hit partial_
  rw [table.map] at hit
  rcases origin (Result.ok_injective hit) with rfl | old
  · exact partialShape partial_
  · exact phys.partialShape n x (by rw [phys.core.envRows.map, old]) partial_


private theorem install_marks_frame {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} (hm : RepMarks s k g ctr) (table : EnvRows s.env g.rows)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) (entry : Model.Entry) :
    RepMarks s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } ctr := by
  have ins := insert_decl_env call
  obtain ⟨record, _⟩ := insert_decl_frame call
  obtain ⟨_, _, names, _, keys, _⟩ := env_insert_rows table ins
  have hp := hm.model.append [entry]
  refine ⟨hm.mark, hm.views.congr (by rw [record]) (by rw [record]), ?_, ?_, hm.parents, hm.owners,
    env_insert_journaled hm.journaled ins, ?_, ?_, fun m mem => ?_, fun empty => ?_, hm.depUndoDesc,
    hm.outermostUndo, fun m mem => ?_, ⟨hp.lenEq, hp.markBounds, hp.markDesc, hp.markRows, hp.markChecked⟩⟩
  · rw [record]
    exact hm.readers
  · rw [record]
    exact hm.transaction
  · obtain ⟨past, tail⟩ := List.pairwise_append.mp hm.chain
    apply List.pairwise_append.mpr
    refine ⟨past, List.pairwise_singleton _ _, fun t member x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst x
    have eq : s'.t = s.t := by rw [record]
    exact eq.symm ▸ tail.2 t member s.t (List.mem_singleton_self _)
  · obtain ⟨past, tail⟩ := List.pairwise_append.mp hm.nameChain
    apply List.pairwise_append.mpr
    refine ⟨past, List.pairwise_singleton _ _, fun v member x hx => ?_⟩
    rw [List.mem_singleton] at hx
    subst x
    unfold NamesPrefix
    rw [names, keys]
    exact tail.2 v member s.env (List.mem_singleton_self _)
  · unfold DepUndoAt
    rw [record]
    exact hm.depUndo m mem
  · rw [record]
    exact hm.outermost empty
  · rw [record]
    exact hm.constant m mem

private theorem install_context_frame_of_routes {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {d : env.Decl} (table : EnvRows s.env rows) (keys : NameTablesOK s.env)
    (cache : CachedContextOK s) (route : SpellingRouteTotal s) (names : NameMapTotal s.env)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) : CachedContextOK s' := by
  have track := CacheTrack.start cache route names table keys
  have arcCall : parse.Input.insert_decl_arc s (alloc.sync.Arc.new d) = .ok (.Ok (), s') := by
    unfold parse.Input.insert_decl at call
    simpa only [lift, bind_ok] using call
  obtain ⟨_, tracked, _⟩ := track.insert_decl_arc arcCall
  exact tracked.cached

private theorem declaration_identity_insert
    {s s' : parse.Input} {rows rows' : U32 → Option env.Decl} (views : s'.views = s.views)
    (table : EnvRows s.env rows) (table' : EnvRows s'.env rows')
    (keep : ∀ n d, rows n = some d → rows' n = some d) {n : U32} {di : parse.DeclarationIdentity}
    (read : parse.views.Input.declaration_identity s n = .ok (some di)) :
    parse.views.Input.declaration_identity s' n = .ok (some di) := by
  unfold parse.views.Input.declaration_identity at read ⊢
  rw [views]
  obtain ⟨entry, ownerRead, read⟩ := bind_eq_ok read
  rw [ownerRead, bind_ok]
  cases entry with
  | some _ => exact read
  | none =>
    obtain ⟨owner, foundOwner, read⟩ := bind_eq_ok read
    simp only [foundOwner, bind_ok]
    obtain ⟨step, choose, read⟩ := bind_eq_ok read
    rw [choose, bind_ok]
    cases step with
    | inr _ => exact read
    | inl _ =>
      have contains {ev : env.Environment} {rs : U32 → Option env.Decl} (table : EnvRows ev rs) :
          storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
            U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
            PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord ev.decls n =
            .ok (rs n).isSome := by
        unfold storage.Map.contains_key
        have h := table.map n
        unfold lookupDeclInMap at h
        rw [h, bind_ok]
        cases rs n <;> rfl
      simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, contains table] at read
      cases row : rows n with
      | none => simp [row] at read
      | some d =>
        simpa only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, contains table', keep n d row] using
          (show (if (some d).isSome = true then Result.ok (some ⟨.Local 0#u32, n⟩) else Result.ok none) =
            Result.ok (some di) by simpa only [row] using read)


theorem rootOK_mono_terms {a b : parse.Input} {self root : U32}
    (hok : StoreOK a.t.u.levels a.t.scope) (hx : TermArenasExtend a.t.scope b.t.scope)
    (hlt : root.val < termLen a.t.scope) (he : b.env = a.env) (hv : b.views = a.views)
    (h : RootOK a self root) : RootOK b self root := by
  obtain ⟨raw, hraw⟩ := hok.terms.decodes root hlt
  have hbelow {e : U32} (hb : NodeBelow (termCell b.t.scope) root e) :
      NodeBelow (termCell a.t.scope) root e ∧ ∃ x, termCell a.t.scope e.val = some x :=
    nodeBelow_back hx hraw hb
  have hreach {n : U32} (hr : ConstReach (termCell b.t.scope) root n) :
      ConstReach (termCell a.t.scope) root n := by
    have nbTrans : ∀ {u v w : U32}, NodeBelow (termCell b.t.scope) u v →
        NodeBelow (termCell b.t.scope) v w → NodeBelow (termCell b.t.scope) u w := by
      intro u v w huv hvw
      induction hvw with
      | root => exact huv
      | child _ h1 h2 ih => exact .child ih h1 h2
    have path : ∃ e x, NodeBelow (termCell b.t.scope) root e ∧ termCell b.t.scope e.val = some x ∧ n ∈ nodeConsts x := by
      clear hraw hbelow hlt h
      induction hr with
      | here hcell hmem => exact ⟨_, _, .root, hcell, hmem⟩
      | child hcell hch _ ih =>
        obtain ⟨e, x, hb, hx', hm⟩ := ih
        exact ⟨e, x, nbTrans (.child .root hcell hch) hb, hx', hm⟩
    obtain ⟨e, x, hb, hcell, hmem⟩ := path
    obtain ⟨hb', x', hx'⟩ := hbelow hb
    have eq := Option.some.inj ((hx.cells _ _ hx').symm.trans hcell)
    subst x'
    have build : ∀ {u : U32}, NodeBelow (termCell a.t.scope) root u →
        ConstReach (termCell a.t.scope) u n → ConstReach (termCell a.t.scope) root n := by
      intro u hbu hru
      induction hbu with
      | root => exact hru
      | child _ hc hch ih => exact ih (.child hc hch hru)
    exact build hb' (.here hx' hmem)
  refine ⟨fun n hr => ?_, fun nm hl => ?_⟩
  · rcases h.1 n (hreach hr) with hd | eq
    · exact .inl ((declared_congr (inp := a) (inp' := b) hv he).mpr hd)
    · exact .inr eq
  · obtain ⟨e, hb, needs⟩ := hl
    obtain ⟨hb', x', hx'⟩ := hbelow hb
    have hcell : ∀ z, termCell b.t.scope e.val = some z → termCell a.t.scope e.val = some z :=
      fun z hz => by rw [hx', Option.some.inj ((hx.cells _ _ hx').symm.trans hz)]
    have needs' : ((∃ k, termCell a.t.scope e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
        ((∃ s, termCell a.t.scope e.val = some (.Str s)) ∧ nm ∈ strLitNames) := by
      rcases needs with ⟨⟨k, hc⟩, hm⟩ | ⟨⟨s, hc⟩, hm⟩
      · exact .inl ⟨⟨k, hcell _ hc⟩, hm⟩
      · exact .inr ⟨⟨s, hcell _ hc⟩, hm⟩
    exact he ▸ h.2 nm ⟨e, hb', needs'⟩

theorem declsClosed_insert_rootOK {s s' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hdc : DeclsClosed s.t s.env) (hrows : EnvRows s.env rows)
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (part : d.«partial» = true → plainKind d.kind) (hmeta : declMeta d = [])
    (hroots : ∀ root ∈ declRoots d, RootOK s d.name root) :
    DeclsClosed s'.t s'.env := by
  have ins := insert_decl_env call
  obtain ⟨record, _⟩ := insert_decl_frame call
  obtain ⟨fresh, outRows, _, nameMap, keys, _⟩ := env_insert_rows hrows ins
  have ht : s'.t = s.t := by rw [record]
  rw [ht]
  refine DeclsClosed.insert_row hdc hrows outRows fresh nameMap keys part hmeta (fun root mem n hr => ?_)
    (fun root mem nm hl => (hroots root mem).2 nm hl)
  rcases (hroots root mem).1 n hr with hd | eq
  · exact .inl (declared_rows hrows hd)
  · exact .inr eq

private structure RepCachesOpen (s : parse.Input) (g : RepGhost) : Prop where
  cached : Layered.Check.CachedContextOK s
  packageHolder : HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2
  baseHolder : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  pool : ∀ st ∈ s.stores.val, StorePoolEntryOK s g.rows st
  poolPhys : ∀ st ∈ s.stores.val, StorePhysOK st s.t.scope s.env.names
  entry : EntryPhys s
  literals : LiteralAdmission s
  stringPackageSafe : StringPackageOK s
  natLitVisible : NatLiteralVisibleOK s
  fingerprints : FingerprintsValidFor s s.fingerprints
  constant : s.recording_deps = false ∧ s.env.written = none

private theorem RepCaches.toOpen {s : parse.Input} {g : RepGhost} (h : RepCaches s g) : RepCachesOpen s g :=
  ⟨h.cached, h.packageHolder, h.baseHolder, h.pool, h.poolPhys, h.entry, h.literals, h.stringPackageSafe, h.natLitVisible, h.fingerprints, h.constant⟩

private theorem RepCachesOpen.toRepCaches {s : parse.Input} {g : RepGhost} (h : RepCachesOpen s g)
    (hdc : DeclsClosed s.t s.env) : RepCaches s g :=
  ⟨h.cached, h.packageHolder, h.baseHolder, h.pool, h.poolPhys, h.entry, h.literals, h.stringPackageSafe, h.natLitVisible, hdc, h.fingerprints, h.constant⟩

private def RepOpen (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = false ∧
  k.failed = false ∧
  RepPhys s g.rows ∧
  RepRows s k g ∧
  RepMarks s k g ctr ∧
  RepCachesOpen s g ∧
  RepJobs s k g

private theorem Rep.toOpen {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : Rep s k g ctr) : RepOpen s k g ctr :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.toOpen, h.2.2.2.2.2.2⟩

private theorem RepOpen.toRep {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : RepOpen s k g ctr) (hdc : DeclsClosed s.t s.env) : Rep s k g ctr :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.toRepCaches hdc, h.2.2.2.2.2.2⟩

private theorem install_caches_jobs_frame_open_of_routes {s s' : parse.Input} {g : RepGhost} {d : env.Decl}
    (inputRows : EnvRows s.env g.rows) (inputKeys : NameTablesOK s.env)
    (route : SpellingRouteTotal s) (nameMapTotal : NameMapTotal s.env) (hc : RepCachesOpen s g)
    (live : EnvOK s'.t s'.env synthetic.Context.LIVE (Function.update g.rows d.name (some d)))
    (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (jobs' : alloc.vec.Vec parse.Job)
    (covered : ∀ job ∈ jobs'.val, job ∈ s.jobs.val ∨ job.context = s.context) :
    RepCachesOpen { s' with jobs := jobs' } { g with rows := Function.update g.rows d.name (some d) } := by
  let rows' := Function.update g.rows d.name (some d)
  have ins := insert_decl_env call
  obtain ⟨record, progress⟩ := insert_decl_frame call
  obtain ⟨fresh, table, names, nameMap, keys, _⟩ := env_insert_rows inputRows ins
  have written := (env_insert_backing ins).2.2.2.2.2 hc.constant.2
  have terms : s'.t = s.t := by rw [record]
  have hv : s'.views = s.views := by rw [record]
  have recEq : s'.recording_deps = s.recording_deps := by rw [record]
  have stream : s'.stream_memo = s.stream_memo := by rw [record]
  have deps : s'.dependencies = s.dependencies := by rw [record]
  have keep (n : U32) (row : env.Decl) (found : g.rows n = some row) : rows' n = some row := by
    have ne : n ≠ d.name := by
      intro eq
      rw [eq, fresh] at found
      cases found
    change Function.update g.rows d.name (some d) n = some row
    rwa [Function.update_of_ne ne]
  have rowsKept : RowsKept s.env s'.env := by
    intro n old read
    have found := Result.ok_injective ((inputRows.map n).symm.trans read)
    exact ⟨old, by rw [table.map]; exact congrArg Result.ok (keep n old found), RowKept.refl _⟩
  have transportHolder {kn : nbe.Known} {native : NativeVerdicts} :
      HolderOK s.t s.env kn native → HolderOK s'.t s'.env kn native :=
    fun h => h.grow grow.2.2.1 grow.2.2.2.1 (IndexExtends.of_extends grow.2.2.2.2.2)
      (IndexExtends.of_extends grow.2.2.2.2.1) rowsKept
  have declaredKeep (n : U32) : Declared s n → Declared s' n := by
    rintro ⟨row, run⟩
    obtain ⟨visible, declared⟩ := get_dependency_fields run
    have found := (env_get_rows inputRows n row).mp declared
    have declared' := (env_get_rows table n row).mpr (keep n row found)
    refine ⟨row, ?_⟩
    unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
    rw [hv, visible, bind_ok]
    simpa only [↓reduceIte, bind_ok] using declared'
  have lits : LiteralAdmission { s' with jobs := jobs' } := by
    refine ⟨fun flag nm mem => ?_, fun root nm marked lit => ?_⟩
    · have hflag : s.string_package = true := by rw [record] at flag; exact flag
      exact spelled_insert inputRows ins (hc.literals.cached hflag nm mem)
    · apply spelled_insert inputRows ins
      rw [terms] at lit
      unfold DepMarked at marked
      rw [recEq, stream, deps] at marked
      exact hc.literals.memo root nm marked lit
  have spOK : StringPackageOK { s' with jobs := jobs' } := by
    refine ⟨fun flag nm hnm => ?_, fun e x marked cell => ?_⟩
    · have hflag : s.string_package = true := by rw [record] at flag; exact flag
      obtain ⟨text, h, d0, hsp, hcell, hspell, hdecl, hu, hp0, hden⟩ := hc.stringPackageSafe.1 hflag nm hnm
      have hrow0 : g.rows h = some d0 := Result.ok_injective ((inputRows.map h).symm.trans hdecl)
      have hrow' : lookupDeclInMap s'.env.decls h = Result.ok (some d0) :=
        (table.map h).trans (congrArg Result.ok (keep h d0 hrow0))
      refine ⟨text, h, d0, hsp, by change arenaCell s'.env.names h.val = some text; rw [names]; exact hcell,
        ?_, hrow', hu, hp0, hden.mono grow⟩
      unfold parse.views.Input.spelling at hspell ⊢
      simp only [env.Environment.impl.name_map, bind_ok] at hspell ⊢
      obtain ⟨o0, ho0, hspell1⟩ := bind_eq_ok hspell
      cases o0 with
      | none => cases Result.ok_injective hspell1
      | some m =>
        obtain ⟨vis, hvis, hspell2⟩ := bind_eq_ok hspell1
        by_cases heq : vis = m
        · simp only [heq, ↓reduceIte, env.Environment.impl.decls, bind_ok] at hspell2
          obtain ⟨b1, hb1, hspell3⟩ := bind_eq_ok hspell2
          by_cases hb1t : b1 = true
          · simp only [hb1t, ↓reduceIte] at hspell3
            obtain ⟨b2, hb2, hspell4⟩ := bind_eq_ok hspell3
            cases b2
            · simp [core.bool.Bool.then_some] at hspell4
            · simp only [core.bool.Bool.then_some, ↓reduceIte] at hspell4
              have hm : m = h := Option.some.inj (Result.ok_injective hspell4)
              subst hm
              have hnm' : nameGet s'.env text = Result.ok (some m) := by
                unfold nameGet; rw [nameMap]; exact ho0
              change (do let o1 ← nameGet s'.env text; _) = Result.ok (some m)
              rw [hnm', bind_ok]
              dsimp only
              have hvce : parse.views.Input.visible_constant { s' with jobs := jobs' } m = Result.ok vis := by
                unfold parse.views.Input.visible_constant at hvis ⊢; rw [hv]; exact hvis
              rw [hvce, bind_ok, ite_eq_left heq, env.Environment.impl.decls, bind_ok]
              have hck : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
                  PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
                  (alloc.sync.Arc.deref s'.env.decls) m = Result.ok true := by
                unfold storage.Map.contains_key
                simp only [alloc.sync.Arc.deref]
                have hrow'' : lookupDeclInMap s'.env.decls m = Result.ok (some d0) := hrow'
                unfold lookupDeclInMap at hrow''
                rw [hrow'']
                simp [bind_ok]
              rw [hck, bind_ok, ite_eq_left rfl]
              have hvis' : parse.views.ModuleViews.visible s'.views m = Result.ok true := by rw [hv]; exact hb2
              rw [hvis', bind_ok]; rfl
          · simp [hb1t, core.bool.Bool.then_some] at hspell3
        · simp [heq, core.bool.Bool.then_some] at hspell2
    · rw [show ({ s' with jobs := jobs' } : parse.Input).string_package = s.string_package by rw [record]]
      apply hc.stringPackageSafe.2 e x _ (terms ▸ cell)
      unfold DepMarked at marked ⊢
      simpa only [recEq, stream, deps] using marked
  have natVis : NatLiteralVisibleOK { s' with jobs := jobs' } :=
    hc.natLitVisible.of_transport grow.2.2.2.2.2
      (fun e marked => by unfold DepMarked at marked ⊢; simpa only [recEq, stream, deps] using marked)
      (fun _ _ _ cell => terms ▸ cell)
      (fun h d0 hdecl =>
        let hrow0 : g.rows h = some d0 := Result.ok_injective ((inputRows.map h).symm.trans hdecl)
        ⟨d0, (table.map h).trans (congrArg Result.ok (keep h d0 hrow0))⟩)
      (fun _ _ _ hvis => hv.symm ▸ hvis)
  have caches := install_context_frame_of_routes inputRows inputKeys hc.cached route nameMapTotal call
  refine ⟨caches, ?_, ?_, ?_, ?_, ?_, lits, spOK, natVis, ?_, ⟨recEq.trans hc.constant.1, written⟩⟩
  · rw [show s'.package_verdicts = s.package_verdicts by rw [record]]
    exact transportHolder hc.packageHolder
  · rw [show s'.base_verdicts = s.base_verdicts by rw [record]]
    exact transportHolder hc.baseHolder
  · intro store mem
    have mem' : store ∈ s.stores.val := by rw [record] at mem; exact mem
    rcases hc.pool store mem' with ⟨gen, hold, inv⟩ | ⟨tag, gen, dead, bound, hold, range, readers⟩
    · exact .inl ⟨gen, transportHolder hold, inv⟩
    · refine .inr ⟨tag, gen, dead, Nat.le_trans bound progress.1, transportHolder hold,
        fun n mem => by rw [names]; exact range n mem, fun reader ctx eligible matchesGen => ?_⟩
      have eligibility : PoolEligible s s.env ctx := by
        cases eligible with
        | captured =>
          rcases progress.2 with same | advanced
          · rw [same]
            exact .captured
          · have equ := congrArg (fun x : U64 => x.val) matchesGen
            change tag.generation.val = s'.context.generation.val at equ
            omega
        | queued member =>
          rcases covered _ member with old | same
          · exact .queued old
          · rw [same]
            exact .captured
      obtain ⟨same, oldRows, ghost, rowsEq, known, envOK, inv, locals⟩ :=
        readers s.env ctx eligibility matchesGen
      subst ctx
      have rowsEq := rowsEq rfl
      subst oldRows
      have readerEq : reader = s'.env := by cases eligible <;> rfl
      subst reader
      have after := EnvOK.nonlive_grow dead envOK live grow.2.2.2.2.1
      have afterSame : EnvOK s.t s'.env tag rows' := terms ▸ after
      have world := staticWorld_extends_grow (kn := tag.known) dead envOK afterSame
        (TermArenasExtend.refl _) (ArenaExtends.refl _) grow.2.2.2.2.1 grow.2.2.2.2.2 keep
      have natOpEq :
          (staticWorld s.t s'.env tag tag.known).natOp =
            (staticWorld s.t s.env tag tag.known).natOp := by
        funext n
        have read : env.Environment.impl.names s'.env = env.Environment.impl.names s.env :=
          congrArg Result.ok names
        unfold staticWorld
        rw [read]
      have inv' := (Layered.Check.StoreInv.env_grow inv envOK afterSame keep).mono_world world
        (fun n op _ h => by rwa [natOpEq] at h)
      have known' : KnownOK s'.env tag tag.known := by
        intro slot text mem
        rw [resolve_nonlive_env dead text (ev := s.env)]
        exact known slot text mem
      exact ⟨rfl, rows', ghost, fun _ => rfl, known', after, by rw [terms]; exact inv', locals⟩
  · intro store mem
    rw [record] at mem
    rw [terms, names]
    exact hc.poolPhys store mem
  · refine ⟨⟨?_, recEq.trans hc.constant.1,
      hc.entry.1.2.2.grow grow.2.2.1 declaredKeep recEq stream deps⟩, ?_⟩
    · have hIngest := hc.entry.1.1
      unfold IngestTablesOK at hIngest ⊢
      have nameOK : NameOK s'.env = NameOK s.env := by funext n; unfold NameOK; rw [keys]
      simpa only [nameOK, terms, show s'.names = s.names by rw [record],
        show s'.levels = s.levels by rw [record], show s'.exprs = s.exprs by rw [record]] using hIngest
    · rw [record]
      exact hc.entry.2
  · rw [show s'.fingerprints = s.fingerprints by rw [record]]
    exact hc.fingerprints.mono ⟨fun e node h => grow.2.2.1.cells e.val node h,
      fun l u h => by rw [terms]; exact h,
      fun n key h => by unfold env.Environment.name_key at h ⊢; rw [keys]; exact h,
      fun _ _ h => declaration_identity_insert hv inputRows table keep h⟩

private theorem install_caches_jobs_frame_open {s s' : parse.Input} {g : RepGhost} {marks : Nat} {d : env.Decl}
    (phys : RepPhys s g.rows) (views : ViewsIdle s marks) (hc : RepCachesOpen s g)
    (out : RepPhys s' (Function.update g.rows d.name (some d))) (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (jobs' : alloc.vec.Vec parse.Job)
    (covered : ∀ job ∈ jobs'.val, job ∈ s.jobs.val ∨ job.context = s.context) :
    RepCachesOpen { s' with jobs := jobs' } { g with rows := Function.update g.rows d.name (some d) } := by
  have localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.local = Result.ok 0#usize := views.localMap.1
  exact install_caches_jobs_frame_open_of_routes phys.core.envRows phys.core.keys.tables
    (SpellingRouteTotal.idle views.current localLen)
    (NameMapTotal.of_unpacked phys.core.unpacked.2.2.2.2.2.2.2.2.2.2.2.1)
    hc out.live grow call jobs' covered

/-- Inserting a row and appending jobs covered by existing or captured contexts preserves caches. -/
theorem insert_decl_caches_jobs_of_routes {s s' : parse.Input} {g : RepGhost} {d : env.Decl}
    (inputRows : EnvRows s.env g.rows) (inputKeys : NameTablesOK s.env)
    (route : SpellingRouteTotal s) (nameMapTotal : NameMapTotal s.env) (hc : RepCaches s g)
    (live : EnvOK s'.t s'.env synthetic.Context.LIVE (Function.update g.rows d.name (some d)))
    (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (jobs' : alloc.vec.Vec parse.Job)
    (covered : ∀ job ∈ jobs'.val, job ∈ s.jobs.val ∨ job.context = s.context)
    (closed : DeclsClosed s'.t s'.env) :
    RepCaches { s' with jobs := jobs' } { g with rows := Function.update g.rows d.name (some d) } :=
  (install_caches_jobs_frame_open_of_routes inputRows inputKeys route nameMapTotal
    hc.toOpen live grow call jobs' covered).toRepCaches closed

/-- Inserting a row preserves the caches using the actual name and spelling routes. -/
theorem insert_decl_caches_of_routes {s s' : parse.Input} {g : RepGhost} {d : env.Decl}
    (inputRows : EnvRows s.env g.rows) (inputKeys : NameTablesOK s.env)
    (route : SpellingRouteTotal s) (nameMapTotal : NameMapTotal s.env) (hc : RepCaches s g)
    (live : EnvOK s'.t s'.env synthetic.Context.LIVE (Function.update g.rows d.name (some d)))
    (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) (closed : DeclsClosed s'.t s'.env) :
    RepCaches s' { g with rows := Function.update g.rows d.name (some d) } := by
  have kept : s'.jobs = s.jobs := congrArg (·.jobs) (insert_decl_frame call).1
  exact insert_decl_caches_jobs_of_routes inputRows inputKeys route nameMapTotal
    hc live grow call s'.jobs (fun _ mem => .inl (kept ▸ mem)) closed

private theorem install_caches_jobs_frame {s s' : parse.Input} {g : RepGhost} {marks : Nat} {d : env.Decl}
    (phys : RepPhys s g.rows) (views : ViewsIdle s marks) (hc : RepCaches s g)
    (out : RepPhys s' (Function.update g.rows d.name (some d))) (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (jobs' : alloc.vec.Vec parse.Job)
    (covered : ∀ job ∈ jobs'.val, job ∈ s.jobs.val ∨ job.context = s.context)
    (hdc' : DeclsClosed s'.t s'.env) :
    RepCaches { s' with jobs := jobs' } { g with rows := Function.update g.rows d.name (some d) } :=
  (install_caches_jobs_frame_open phys views hc.toOpen out grow call jobs' covered).toRepCaches hdc'

private theorem install_caches_frame_open {s s' : parse.Input} {g : RepGhost} {marks : Nat} {d : env.Decl}
    (phys : RepPhys s g.rows) (views : ViewsIdle s marks) (hc : RepCachesOpen s g)
    (out : RepPhys s' (Function.update g.rows d.name (some d))) (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    RepCachesOpen s' { g with rows := Function.update g.rows d.name (some d) } := by
  have keep : s'.jobs = s.jobs := by rw [(insert_decl_frame call).1]
  exact install_caches_jobs_frame_open phys views hc out grow call s'.jobs (fun job mem => .inl (keep ▸ mem))

private theorem install_caches_frame {s s' : parse.Input} {g : RepGhost} {marks : Nat} {d : env.Decl}
    (phys : RepPhys s g.rows) (views : ViewsIdle s marks) (hc : RepCaches s g)
    (out : RepPhys s' (Function.update g.rows d.name (some d))) (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (hdc' : DeclsClosed s'.t s'.env) :
    RepCaches s' { g with rows := Function.update g.rows d.name (some d) } := by
  have keep : s'.jobs = s.jobs := by rw [(insert_decl_frame call).1]
  exact install_caches_jobs_frame phys views hc out grow call s'.jobs (fun job mem => .inl (keep ▸ mem)) hdc'

private theorem identity_grow_entries {s : parse.Input} {rows : U32 → Option env.Decl} {es more : List Model.Entry}
    (h : DeclIdentityOK s es rows) : DeclIdentityOK s (es ++ more) rows := by
  intro n d found
  have identity := h n d found
  revert identity
  split <;> intro identity
  all_goals first
    | exact identity
    | obtain ⟨entry, mem, rest⟩ := identity
      exact ⟨entry, List.mem_append_left _ mem, rest⟩

private theorem rep_rows_insert_single {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {d : env.Decl} {r : Model.Row} {entry : Model.Entry}
    (old : RepRows s k g) (grow : ArenasExtend s s')
    (table : EnvRows s'.env (Function.update g.rows d.name (some d)))
    (fresh : g.rows d.name = none) (den : DenotesRow s' d r) (single : entry.rows = [r])
    (ordinary : ¬ (isInductiveKind d.kind ∨ isConstructorKind d.kind))
    (identity : DeclIdentityOK s' (k.entries ++ [entry]) (Function.update (fun _ => none) d.name (some d)))
    (strSafe : r.safe = true → Model.RowHasStrTree r →
      ∀ nm ∈ Model.strLitNames, nm ∈ (Model.logical k.entries).map (·.name)) :
    RepRows s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } := by
  have memRows (row : Model.Row) :
      row ∈ Model.allRows (k.entries ++ [entry]) ↔ row ∈ Model.allRows k.entries ∨ row = r := by
    simp only [Model.allRows, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      single, List.mem_append, List.mem_singleton]
  have keep {n : U32} {oldD : env.Decl} (found : g.rows n = some oldD) :
      Function.update g.rows d.name (some d) n = some oldD := by
    have ne : n ≠ d.name := by
      intro eq
      rw [eq, fresh] at found
      cases found
    rwa [Function.update_of_ne ne]
  have oldIdentity := identity_grow_entries (more := [entry]) (old.identityOK.of_arenasExtend grow)
  have oldSafe := old.safeBlockRefs.of_arenasExtend grow (by
    intro n oldD present
    obtain ⟨_, _, h⟩ := old.sound n oldD present
    exact ⟨_, h.type⟩)
  refine ⟨table, ?_, ?_, ?_, ?_, ?_⟩
  · intro row member
    rcases (memRows row).mp member with back | rfl
    · obtain ⟨n, raw, found, read⟩ := old.complete row back
      exact ⟨n, raw, keep found, read.mono grow⟩
    · exact ⟨d.name, d, Function.update_self _ _ _, den⟩
  · intro n raw found
    change Function.update g.rows d.name (some d) n = some raw at found
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at found
      subst raw
      exact ⟨r, (memRows r).mpr (.inr rfl), den⟩
    · rw [Function.update_of_ne same] at found
      obtain ⟨row, member, read⟩ := old.sound n raw found
      exact ⟨row, (memRows row).mpr (.inl member), read.mono grow⟩
  · intro n raw found
    change Function.update g.rows d.name (some d) n = some raw at found
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at found
      subst raw
      exact identity _ _ (Function.update_self _ _ _)
    · rw [Function.update_of_ne same] at found
      exact oldIdentity n raw found
  · intro n raw found safe kind head reach
    change Function.update g.rows d.name (some d) n = some raw at found
    change Function.update g.rows d.name (some d) n = some raw at found
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at found
      subst raw
      exact (ordinary kind).elim
    · rw [Function.update_of_ne same] at found
      obtain ⟨prior, named, flag, partial_⟩ := oldSafe n raw found safe kind head reach
      exact ⟨prior, keep named, flag, partial_⟩
  · intro row hmem hstr nm hnm
    have hlog : Model.logical (k.entries ++ [entry]) = Model.logical k.entries ++ (if r.safe then [r] else []) := by
      cases hu : r.unsafeFlag <;> cases hp : r.partialFlag <;>
        simp [Model.logical, Model.Row.safe, single, List.filter_append, hu, hp]
    rw [hlog] at hmem ⊢
    rcases List.mem_append.mp hmem with hold | hnew
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (old.strLitSafe row hold hstr nm hnm)
      exact List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩
    · split at hnew
      · rename_i hsafe
        cases List.mem_singleton.mp hnew
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (strSafe hsafe hstr nm hnm)
        exact List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩
      · cases hnew

private theorem install_fresh_name {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {d : env.Decl} {n : Model.Name}
    (phys : RepPhysFailed s g.rows) (rows : RepRowsForward s k g) (inv : Model.Inv k)
    (den : DenotesName s d.name n) (call : env.Environment.insert s.env d = .ok (.Ok (), s'.env)) :
    Model.FreshName k.entries n := by
  have named : d.name ≠ 0#u32 := by
    intro anon
    unfold env.Environment.insert env.Environment.insert_arc at call
    simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok, anon, ↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases (Prod.mk.inj (Result.ok_injective call)).1
  have fresh := (env_insert_rows phys.envRows call).1
  have missing : n ∉ (Model.allRows k.entries).map (·.name) := by
    intro present
    obtain ⟨row, member, nameEq⟩ := List.mem_map.mp present
    obtain ⟨key, raw, found, read⟩ := rows row member
    have rowKey := phys.envRows.names key raw found
    have same := DenotesName.inj phys.keys den (nameEq ▸ (rowKey ▸ read.name))
    rw [← same, fresh] at found
    cases found
  refine ⟨?_, missing, ?_⟩
  · intro anon
    have root : DenotesName s 0#u32 .anonymous := .root phys.keys.tables.2.2.2.1
    exact named (DenotesName.inj phys.keys (anon ▸ den) root)
  · rintro ⟨former, member, np, ni, ctor, rec, refl, nst, all, res, idx, kind, generated⟩
    obtain ⟨e, inEntries, row⟩ := List.mem_flatMap.mp member
    obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp inEntries
    obtain ⟨recRow, recMem, recName⟩ := Model.rowsOf_former_recRows (inv.rows i e index) row kind generated
    exact missing (List.mem_map.mpr ⟨recRow, List.mem_flatMap.mpr ⟨e, inEntries, recMem⟩, recName⟩)

private theorem install_params_nodup {s : parse.Input} {row : env.Decl} {sig : Model.Signature}
    (keys : NameKeysOK s.env) (den : DenotesSig s row sig) (nd : row.params.val.Nodup) : sig.params.Nodup := by
  have unique : Relator.BiUnique (DenotesName s) :=
    ⟨fun _ _ _ a b => DenotesName.inj keys a b, fun _ _ _ a b => DenotesName.functional a b⟩
  exact (List.rel_nodup unique den.2.1).mp nd

theorem deferred_indices_snoc (es : List Model.Entry) (e : Model.Entry) :
    deferredIndices (es ++ [e]) =
      deferredIndices es ++ (if e.checked then [] else [es.length]) := by
  have forget (xs : List Model.Entry) :
      deferredIndices xs = (List.finRange xs.length).filterMap
        (fun i => if (xs[i.val]?).any (fun row => !row.checked) then some i.val else none) := by
    unfold deferredIndices
    congr 1
    funext i
    rw [List.getElem?_eq_getElem i.isLt]
    cases h : xs[i.val].checked <;> simp [Option.any, h]
  rw [forget, forget]
  rw [show (es ++ [e]).length = es.length + 1 by simp]
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  have prior :
      ((fun i : Fin (es.length + 1) =>
          if ((es ++ [e])[i.val]?).any (fun row => !row.checked) then some i.val else none) ∘
            Fin.castSucc) =
        (fun i : Fin es.length => if (es[i.val]?).any (fun row => !row.checked) then some i.val else none) := by
    funext i
    simp only [Function.comp_apply, Fin.val_castSucc]
    rw [List.getElem?_append_left i.isLt]
  rw [prior]
  congr 1
  simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last]
  rw [List.getElem?_append_right (Nat.le_refl es.length), Nat.sub_self]
  cases h : e.checked <;> simp [h, Option.any]

theorem insert_decl_keeps_jobs_of_rows {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {d : env.Decl} {e : Model.Entry}
    (inputRows : EnvRows s.env g.rows) (jobs : RepJobs s k g)
    (ready : e.checked = true) (admissible : RowOK s.t s.env d)
    (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    RepJobs s' { k with entries := k.entries ++ [e] }
      { g with rows := Function.update g.rows d.name (some d) } := by
  let rows' := Function.update g.rows d.name (some d)
  let k' := { k with entries := k.entries ++ [e] }
  have ins := insert_decl_env call
  obtain ⟨record, progress⟩ := insert_decl_frame call
  obtain ⟨absent, table, names, _, keys, _⟩ := env_insert_rows inputRows ins
  have th : s'.t = s.t := by rw [record]
  have jh : s'.jobs = s.jobs := by rw [record]
  have back : ArenasExtend s' s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [th]; exact Layered.Check.TermsPrefix.refl _
    · rw [NamesPrefix, names, keys]; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    · rw [th]; exact TermArenasExtend.refl _
    · rw [th]; exact ArenaExtends.refl _
    · rw [names]; exact ArenaExtends.refl _
    · rw [keys]; exact ArenaExtends.refl _
  have keep (n : U32) (row : env.Decl) (found : g.rows n = some row) : rows' n = some row := by
    have ne : n ≠ d.name := by
      intro eq
      rw [eq, absent] at found
      cases found
    change Function.update g.rows d.name (some d) n = some row
    rwa [Function.update_of_ne ne]
  have ix : deferredIndices k'.entries = deferredIndices k.entries := by
    change deferredIndices (k.entries ++ [e]) = _
    simp only [deferred_indices_snoc, ready, ↓reduceIte, List.append_nil]
  have len : s'.jobs.val.length = (deferredIndices k'.entries).length := by
    rw [jh, ix]
    exact jobs.model.lenEq
  refine ⟨?_, ?_, ?_, len, ?_⟩
  · intro j mem
    have good := jobs.jobs j (jh ▸ mem)
    refine ⟨keep _ _ good.row, good.safe, good.params, ⟨good.dead.1, good.dead.2.trans progress.1⟩,
      ?_, th.symm ▸ good.env.insert ins admissible, th.symm ▸ good.closed⟩
    intro i text o keys hknown
    rw [resolve_nonlive_env good.dead.1 text (ev := s.env)]
    exact good.known i text o keys hknown
  · rw [jh]
    exact jobs.gens
  · intro j mem same
    have oldMem : j ∈ s.jobs.val := jh ▸ mem
    rcases progress.2 with keepContext | freshContext
    · rw [keepContext] at same ⊢
      exact jobs.gensCached j oldMem same
    · have bounded := (jobs.jobs j oldMem).dead.2
      rw [same] at bounded
      exact (not_lt_of_ge bounded freshContext).elim
  · intro j hj
    have inside : j < s.jobs.val.length := by simpa only [jh] using hj
    let jOld := s.jobs.val[j]'inside
    have jEq : s'.jobs.val[j]'hj = jOld := by unfold jOld; simp [jh]
    have idxEq : (deferredIndices k'.entries)[j]'(len ▸ hj) =
        (deferredIndices k.entries)[j]'(jobs.model.lenEq ▸ inside) := by simp [ix]
    have mem : jOld ∈ s.jobs.val := List.getElem_mem inside
    have dead := (jobs.jobs jOld mem).dead.1
    obtain ⟨entry, index, checked, ⟨row, one, hit, read⟩, body, mentions, spec, spelled, hnatC, hboolC, hnatL, hstrL⟩ :=
      jobs.model.entries j inside
    rw [jEq, idxEq]
    have oldIndex : j < (deferredIndices k.entries).length := jobs.model.lenEq ▸ inside
    obtain ⟨room, _⟩ := List.getElem?_eq_some_iff.mp index
    have take : k'.entries.take (deferredIndices k.entries)[j] =
        k.entries.take (deferredIndices k.entries)[j] :=
      List.take_append_of_le_length (Nat.le_of_lt room)
    refine ⟨entry, ?_, checked, ⟨row, one, keep _ _ hit, read.mono grow⟩, ?_, ?_, ?_, ?_,
      take.symm ▸ hnatC, take.symm ▸ hboolC, take.symm ▸ hnatL, take.symm ▸ hstrL⟩
    · exact (List.getElem?_append_left room).trans index
    · cases decl : entry.decl <;> rw [decl] at body
      case' «axiom» _ flag => cases flag
      case' definition _ _ _ safety => cases safety
      case' «opaque» _ _ flag => cases flag
      all_goals
        first
        | exact body
        | obtain ⟨v, atValue, den, isThm⟩ := body; exact ⟨v, atValue, den.mono grow, isThm⟩
    · rw [take]; exact mentions
    · intro text fixed h hr
      rw [resolve_nonlive_env dead text (ev := s.env)] at hr
      obtain ⟨nm, den, rest⟩ := spec text fixed h hr
      exact ⟨nm, den.mono grow, by rw [names, take]; exact rest⟩
    · intro nm hfix
      exact (spelled nm hfix).trans ⟨fun ⟨text, h, read, slot, den⟩ =>
        ⟨text, h, read, (resolve_nonlive_env dead text).trans slot, den.mono grow⟩,
        fun ⟨text, h, read, slot, den⟩ =>
          ⟨text, h, read, (resolve_nonlive_env dead text).symm.trans slot, den.mono back⟩⟩

private theorem install_keeps_jobs {s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {d : env.Decl} {e : Model.Entry}
    (phys : RepPhys s g.rows) (jobs : RepJobs s k g)
    (ready : e.checked = true) (admissible : RowOK s.t s.env d)
    (grow : ArenasExtend s s')
    (call : parse.Input.insert_decl s d = .ok (.Ok (), s')) :
    RepJobs s' { k with entries := k.entries ++ [e] }
      { g with rows := Function.update g.rows d.name (some d) } :=
  insert_decl_keeps_jobs_of_rows phys.core.envRows jobs ready admissible grow call

def immediateRow (d : env.Decl) (val : Option U32) (isThm : Bool) : env.Decl :=
  { d with identity :=
    match d.kind, val with
    | .Opaque, some v => some (alloc.sync.Arc.new (.Body v isThm))
    | _, _ => d.identity }

abbrev ImmediateInstallPass {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (rawRow : env.Decl) (val : Option U32) (isThm : Bool) : Prop :=
  let row := immediateRow rawRow val isThm
  parse.Input.check_closed s rawRow.name rawRow.ty = .ok (.Ok ()) ∧
  (∀ v, val = some v → parse.Input.check_closed s rawRow.name v = .ok (.Ok ())) ∧
  RootOK s rawRow.name rawRow.ty ∧
  (∀ v, val = some v → RootOK s rawRow.name v) ∧
  ∃ a ctx t out,
    ArenasExtend s a ∧ Rep a k g ctr ∧ a.t = s.t ∧ a.env = s.env ∧ a.views = s.views ∧
    parse.validate_signature a.t a.env ctx row = .ok (.Ok (), t) ∧
    parse.Input.insert_decl { a with t := t } row = .ok (.Ok (), out) ∧
    s' = { out with count := s'.count }

theorem insert_decl_refused {a b : parse.Input} {row : env.Decl} {err : error_ast.Error error.Diagnostic}
    (call : parse.Input.insert_decl a row = .ok (.Err err, b)) : b = a := by
  unfold parse.Input.insert_decl parse.Input.insert_decl_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  obtain ⟨⟨r, ev⟩, ins, call⟩ := bind_eq_ok call
  cases r with
  | Err err₁ =>
    obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective call)
    have keep := env_insert_err (ev := a.env) (ev' := ev) (d := row) (e := err₁) (by
      unfold env.Environment.insert
      simp only [lift, bind_ok]
      exact ins)
    rw [← eq, keep]
  | Ok _ =>
    peel call as ⟨spelling, _run⟩
    cases spelling with
    | false => cases (Prod.mk.inj (Result.ok_injective call)).1
    | true =>
      simp only [↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective call)).1

/-- A successful row insertion preserves the failed core and only adds a row at an absent name. -/
theorem IndFailCore.insert_decl {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : IndFailCore s₀ k g ctr s)
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (notSpecial : ∀ q, d.kind ≠ .Quot q)
    (call : parse.Input.insert_decl s d = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ s'.env.names = s.env.names ∧ IndFailCore s₀ k g ctr s' := by
  cases r with
  | Err err =>
    have eq := insert_decl_refused call
    subst s'
    exact ⟨ArenasExtend.refl _, rfl, rfl, h⟩
  | Ok u =>
    cases u
    obtain ⟨unpoisoned, prior, rows, phys, forward, marks, caches⟩ := h
    obtain ⟨storage, grow, frame, absent⟩ :=
      insert_decl_core_phys phys.storeCore namesOK handlesOK (fun q h => (notSpecial q h).elim) call
    have core := phys.of_core_frame storage frame
    obtain ⟨record, _⟩ := insert_decl_frame call
    have ins := insert_decl_env call
    obtain ⟨_, map, names, _, _, _⟩ := env_insert_rows phys.envRows ins
    have written := (env_insert_backing ins).2.2.2.2.2 caches.constant.2
    have terms : s'.t = s.t := by rw [record]
    have base : s'.base_verdicts = s.base_verdicts := by rw [record]
    have keep {n row} (hit : rows n = some row) : Function.update rows d.name (some d) n = some row := by
      have ne : n ≠ d.name := by intro eq; rw [eq, absent] at hit; cases hit
      simpa only [Function.update_of_ne ne] using hit
    have kept : RowsKept s.env s'.env := by
      intro n row read
      have hit := Result.ok_injective ((phys.envRows.map n).symm.trans read)
      exact ⟨row, (map.map n).trans (congrArg Result.ok (keep hit)), .refl _⟩
    refine ⟨grow, terms, names, by rw [record]; exact unpoisoned, prior.trans grow, _, core, ?_, ?_, ?_⟩
    · intro row member
      obtain ⟨n, raw, read, denotes⟩ := forward row member
      exact ⟨n, raw, keep read, denotes.mono grow⟩
    · exact ⟨marks.mark, marks.views.congr (by rw [record]) (by rw [record]), by rw [record]; exact marks.readers,
        by rw [record]; exact marks.transaction, marks.parents, marks.owners,
        env_insert_journaled marks.journaled ins, terms.symm ▸ marks.chain,
        pairwise_snoc_extend marks.nameChain grow.2.1, by intro m hm; unfold DepUndoAt; rw [show s'.dependencies = s.dependencies by rw [record],
          show s'.dependency_undo = s.dependency_undo by rw [record]]; exact marks.depUndo m hm,
        by rw [record]; exact marks.outermost, marks.depUndoDesc, marks.outermostUndo,
        by rw [record]; exact marks.constant,
        ⟨marks.model.lenEq, marks.model.markBounds, marks.model.markDesc, marks.model.markRows,
          marks.model.markChecked⟩⟩
    · refine ⟨?_, by rw [show s'.recording_deps = s.recording_deps by rw [record]]; exact ⟨caches.constant.1, written⟩⟩
      rw [base]
      exact caches.baseHolder.grow grow.2.2.1 grow.2.2.2.1
        (IndexExtends.of_extends grow.2.2.2.2.2) (IndexExtends.of_extends grow.2.2.2.2.1) kept


theorem flagged_validation_name {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} (flag : d.unsafe_ = true ∨ d.«partial» = true)
    (call : builtins.validate t ev ctx d = .ok (.Ok (), t')) :
    ∃ text, arenaCell ev.names d.name.val = some text ∧
      builtins.quotient_name text = .ok false ∧ builtins.reserved_shape text = .ok none := by
  unfold builtins.validate at call
  simp only [env.Environment.impl.names, lift, alloc.sync.Arc.as_ref, bind_ok] at call
  obtain ⟨text, index, call⟩ := bind_eq_ok call
  obtain ⟨quotient, quotientRun, call⟩ := bind_eq_ok call
  obtain ⟨shape, shapeRun, call⟩ := bind_eq_ok call
  obtain ⟨route, routeRun, call⟩ := bind_eq_ok call
  cases route with
  | inl _ =>
    rcases flag with hu | partial_
    · simp only [hu, ↓reduceIte] at call
      iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases (Prod.mk.inj (Result.ok_injective call)).1
    · cases hu : d.unsafe_ <;>
        simp only [hu, partial_, Bool.false_eq_true, ↓reduceIte] at call <;>
        (iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
         cases (Prod.mk.inj (Result.ok_injective call)).1)
  | inr _ =>
    cases quotient with
    | true =>
      simp only [↓reduceIte] at routeRun
      cases Result.ok_injective routeRun
    | false =>
      cases shape with
      | some shape =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at routeRun
        cases Result.ok_injective routeRun
      | none =>
        have cell := arenaCell_of_index index
        rw [cast_usize_val] at cell
        exact ⟨text, cell, quotientRun, shapeRun⟩

theorem reservedShape_False :
    builtins.reserved_shape (toStr "False") = .ok (some (0#usize, builtins.Shape.Inductive 0#usize 0#usize builtins.Ctors.None)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_True :
    builtins.reserved_shape (toStr "True") = .ok (some (0#usize, builtins.Shape.Inductive 0#usize 0#usize builtins.Ctors.TrueIntro)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_True_intro :
    builtins.reserved_shape (toStr "True.intro") = .ok (some (0#usize, builtins.Shape.Constructor (toStr "True") 0#usize 0#usize)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Eq :
    builtins.reserved_shape (toStr "Eq") = .ok (some (1#usize, builtins.Shape.Inductive 2#usize 1#usize builtins.Ctors.EqRefl)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Eq_refl :
    builtins.reserved_shape (toStr "Eq.refl") = .ok (some (1#usize, builtins.Shape.Constructor (toStr "Eq") 2#usize 0#usize)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Bool :
    builtins.reserved_shape (toStr "Bool") = .ok (some (0#usize, builtins.Shape.Inductive 0#usize 0#usize builtins.Ctors.Bool)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Nonempty :
    builtins.reserved_shape (toStr "Nonempty") = .ok (some (1#usize, builtins.Shape.Inductive 1#usize 0#usize builtins.Ctors.NonemptyIntro)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Nonempty_intro :
    builtins.reserved_shape (toStr "Nonempty.intro") = .ok (some (1#usize, builtins.Shape.Constructor (toStr "Nonempty") 1#usize 1#usize)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Iff :
    builtins.reserved_shape (toStr "Iff") = .ok (some (0#usize, builtins.Shape.Inductive 2#usize 0#usize builtins.Ctors.IffIntro)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Iff_intro :
    builtins.reserved_shape (toStr "Iff.intro") = .ok (some (0#usize, builtins.Shape.Constructor (toStr "Iff") 2#usize 2#usize)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_propext :
    builtins.reserved_shape (toStr "propext") = .ok (some (0#usize, builtins.Shape.Axiom)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Classical_choice :
    builtins.reserved_shape (toStr "Classical.choice") = .ok (some (1#usize, builtins.Shape.Axiom)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Quot_sound :
    builtins.reserved_shape (toStr "Quot.sound") = .ok (some (1#usize, builtins.Shape.Axiom)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem reservedShape_Lean_trustCompiler :
    builtins.reserved_shape (toStr "Lean.trustCompiler") = .ok (some (0#usize, builtins.Shape.Axiom)) := by
  simp (disch := (rw [U32.max_eq]; decide)) [builtins.reserved_shape, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]

theorem fixed_reserved_name {nm : Model.Name} (member : Model.isReservedName nm = true) :
    ∃ text : Str, PlainName nm ∧ nm ≠ .anonymous ∧ bv text = joinBytes nm ∧
      (builtins.quotient_name text = .ok true ∨ ∃ p, builtins.reserved_shape text = .ok (some p)) := by
  simp only [Model.isReservedName, Bool.or_eq_true, beq_iff_eq, or_assoc] at member
  have named {nm : Model.Name} (text : String) (plain : plainNameB nm = true)
      (bytes : joinBytes nm = text.toList.map Char.toNat)
      (short : text.length ≤ 1000)
      (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
      (shape : builtins.quotient_name (toStr text) = .ok true ∨
        ∃ p, builtins.reserved_shape (toStr text) = .ok (some p)) :
      ∃ s : Str, PlainName nm ∧ nm ≠ .anonymous ∧ bv s = joinBytes nm ∧
        (builtins.quotient_name s = .ok true ∨ ∃ p, builtins.reserved_shape s = .ok (some p)) := by
    obtain ⟨hp, nonempty⟩ := plainName_of plain
    refine ⟨toStr text, hp, nonempty, ?_, shape⟩
    rw [bytes, bv]
    apply toStr_ascii (lit_fits text short)
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply named "Quot" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq]
  · apply named "Quot.mk" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq]
  · apply named "Quot.lift" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq]
  · apply named "Quot.ind" (by decide) (by decide) (by decide) (by decide)
    left
    simp [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq]
  · apply named "False" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_False⟩
  · apply named "True" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_True⟩
  · apply named "True.intro" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_True_intro⟩
  · apply named "Eq" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Eq⟩
  · apply named "Eq.refl" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Eq_refl⟩
  · apply named "Nat" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reserved_shape_nat⟩
  · apply named "Nat.zero" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reserved_shape_natZero⟩
  · apply named "Nat.succ" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reserved_shape_natSucc⟩
  · apply named "Bool" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Bool⟩
  · apply named "Bool.false" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reserved_shape_boolFalse⟩
  · apply named "Bool.true" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reserved_shape_boolTrue⟩
  · apply named "Nonempty" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Nonempty⟩
  · apply named "Nonempty.intro" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Nonempty_intro⟩
  · apply named "Iff" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Iff⟩
  · apply named "Iff.intro" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Iff_intro⟩
  · apply named "propext" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_propext⟩
  · apply named "Classical.choice" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Classical_choice⟩
  · apply named "Quot.sound" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Quot_sound⟩
  · apply named "Lean.trustCompiler" (by decide) (by decide) (by decide) (by decide)
    exact .inr ⟨_, reservedShape_Lean_trustCompiler⟩

theorem flagged_model_reserved {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {before : List Model.Row} {row : Model.Row}
    (namesOK : NameTablesOK ev) (den : NameKeyDenotes (arenaCell ev.name_keys) d.name row.name)
    (flagged : d.unsafe_ = true ∨ d.«partial» = true)
    (validated : builtins.validate t ev ctx d = .ok (.Ok (), t')) :
    Model.ReservedOK before row := by
  obtain ⟨shown, atName, quotient, shape⟩ := flagged_validation_name flagged validated
  have excluded : Model.isReservedName row.name = false := by
    cases decision : Model.isReservedName row.name
    · rfl
    · obtain ⟨spelling, plain, nonempty, eq, tested⟩ := fixed_reserved_name decision
      obtain ⟨other, atSame, bytes⟩ := denotes_display namesOK den plain nonempty
      have same := Option.some.inj (atName.symm.trans atSame)
      subst other
      have textEq : shown = spelling :=
        Slice.ext _ _ (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) (bytes.trans eq.symm))
      subst shown
      rcases tested with good | ⟨_, good⟩
      · cases Result.ok_injective (quotient.symm.trans good)
      · cases Result.ok_injective (shape.symm.trans good)
  simp only [Model.isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at excluded
  simp [Model.ReservedOK, excluded]

private theorem install_checked_row {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {row : Model.Row} {entry : Model.Entry}
    (hrep : Rep s k g ctr) (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (partialShape : d.«partial» = true → plainKind d.kind)
    (quotValid : ∀ q, d.kind = .Quot q → (quotKindOfStr? q).isSome)
    (noBlock : ¬ (isInductiveKind d.kind ∨ isConstructorKind d.kind))
    (admissible : RowOK s.t s.env d)
    (denotes : DenotesRow s d row) (one : entry.rows = [row]) (done : entry.checked = true)
    (identity : DeclIdentityOK s (k.entries ++ [entry])
      (Function.update (fun _ => none) d.name (some d)))
    (strSafe : row.safe = true → Model.RowHasStrTree row →
      ∀ nm ∈ Model.strLitNames, nm ∈ (Model.logical k.entries).map (·.name))
    (hdc' : DeclsClosed s'.t s'.env) :
    ArenasExtend s s' ∧ Rep s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } ctr := by
  obtain ⟨failed, ready, oldPhys, oldRows, marks, caches, jobs⟩ := hrep
  obtain ⟨newPhys, grow, fresh⟩ :=
    install_phys_frame oldPhys namesOK handlesOK partialShape quotValid admissible call
  obtain ⟨record, _⟩ := insert_decl_frame call
  have failed' : s'.transaction_failed = false := by rw [record]; exact failed
  exact ⟨grow, failed', ready, newPhys,
    rep_rows_insert_single oldRows grow newPhys.core.envRows fresh (denotes.mono grow) one noBlock
      (identity.of_arenasExtend grow) strSafe,
    install_marks_frame marks oldPhys.core.envRows call entry,
    install_caches_frame oldPhys marks.views caches newPhys grow call hdc',
    install_keeps_jobs oldPhys jobs done admissible grow call⟩

private theorem install_checked_single {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {row : Model.Row} {entry : Model.Entry}
    (hrep : Rep s k g ctr) (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (ordinary : plainKind d.kind) (admissible : RowOK s.t s.env d)
    (denotes : DenotesRow s d row) (one : entry.rows = [row]) (done : entry.checked = true)
    (identity : DeclIdentityOK s (k.entries ++ [entry])
      (Function.update (fun _ => none) d.name (some d)))
    (strSafe : row.safe = true → Model.RowHasStrTree row →
      ∀ nm ∈ Model.strLitNames, nm ∈ (Model.logical k.entries).map (·.name))
    (hdc' : DeclsClosed s'.t s'.env) :
    ArenasExtend s s' ∧ Rep s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } ctr := by
  have noBlock : ¬ (isInductiveKind d.kind ∨ isConstructorKind d.kind) := by
    cases kind : d.kind <;> simp only [kind, plainKind, isInductiveKind, isConstructorKind, or_false,
      not_false_eq_true] at ordinary ⊢

  exact install_checked_row hrep call namesOK handlesOK (fun _ => ordinary) (fun q eq => by rw [eq] at ordinary; exact ordinary.elim)
    noBlock admissible
    denotes one done identity strSafe hdc'

theorem immediate_install_model {s : parse.Input} {raw : env.Decl} {value : Option U32}
    {isThm : Bool} {d : Model.Decl} (keys : NameKeysOK s.env)
    (den : DenotesInstallInput s raw value isThm d) (immediate : Model.Immediate d) :
    raw.identity = none ∧ (raw.unsafe_ = true ∨ raw.«partial» = true) ∧ isThm = false ∧
    plainKind raw.kind ∧ (∀ v hints, raw.kind = .Definition v hints → value = some v) ∧
    (raw.kind = .Opaque → ∃ v, value = some v) ∧
    ∃ row,
      DenotesRow s (immediateRow raw value isThm) row ∧
      (∀ before, Model.FreshName before row.name → Model.ReservedOK (Model.allRows before) row →
        Model.RowsOf before d (List.singleton row)) ∧
      (∀ before, Model.Checks [] before d (List.singleton row)) ∧
      ∀ before, DeclIdentityOK s (before ++ [⟨d, [row], true, []⟩])
        (Function.update (fun _ => none) raw.name (some (immediateRow raw value isThm))) := by
  cases d with
  | «axiom» sig flagged =>
    cases flagged
    · exact immediate.elim
    · obtain ⟨sigDen, nodup, kind, u, p, id, rfl, rfl⟩ := den
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .«axiom», true, false⟩
      have den : DenotesRow s (immediateRow raw none false) row := by
        exact ⟨sigDen.1, sigDen.2.1, sigDen.2.2, by simp [immediateRow, row, kind, DenotesKind], u, p⟩
      refine ⟨id, .inl u, rfl, ?_, ?_, ?_, row, den, ?_, ?_, ?_⟩
      · rw [kind]; trivial
      · intro _ _ contradiction; rw [kind] at contradiction; cases contradiction
      · intro contradiction; rw [kind] at contradiction; cases contradiction
      · intro _ fresh reserved; exact ⟨.inl rfl, install_params_nodup keys sigDen nodup, fresh, reserved, rfl⟩
      · intro _ _ _ _ _ _; exact ⟨⟨⟩⟩
      · intro before n d' lookup
        by_cases atNew : n = raw.name
        · subst n
          rw [Function.update_self] at lookup
          cases Option.some.inj lookup
          simp [immediateRow, kind, id]
        · rw [Function.update_of_ne atNew] at lookup
          cases lookup
  | definition sig v h safety =>
    obtain ⟨root, rawHints, sigDen, nodup, body, hints, kind, u, p, id, rfl, rfl⟩ := den
    cases safety
    · exact immediate.elim
    all_goals
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .definition v h, raw.unsafe_, raw.«partial»⟩
      have flags : raw.unsafe_ = true ∨ raw.«partial» = true := by
        first | exact .inl u | exact .inr p
      have den : DenotesRow s (immediateRow raw (some root) false) row := by
        exact ⟨sigDen.1, sigDen.2.1, sigDen.2.2, by simpa [immediateRow, row, kind, DenotesKind] using And.intro body hints, rfl, rfl⟩
      refine ⟨id, flags, rfl, ?_, ?_, ?_, row, den, ?_, ?_, ?_⟩
      · rw [kind]; trivial
      · intro v0 hints0 eq
        rw [kind] at eq
        cases eq
        rfl
      · intro contradiction; rw [kind] at contradiction; cases contradiction
      · intro before fresh reserved

        first
        | have up : raw.unsafe_ = true := u
          have pp : raw.«partial» = false := p
          exact ⟨.inl rfl, install_params_nodup keys sigDen nodup, fresh,
            by simpa only [row, up, pp] using reserved, by simp only [row, up, pp]; rfl⟩
        | have up : raw.unsafe_ = false := u
          have pp : raw.«partial» = true := p
          exact ⟨.inr rfl, install_params_nodup keys sigDen nodup, fresh,
            by simpa only [row, up, pp] using reserved, by simp only [row, up, pp]; rfl⟩
      · intro _ _ _ _ _ _; exact ⟨⟨⟩⟩
      · intro before n d' lookup
        by_cases atNew : n = raw.name
        · subst n
          rw [Function.update_self] at lookup
          cases Option.some.inj lookup
          simp [immediateRow, kind, id]
        · rw [Function.update_of_ne atNew] at lookup
          cases lookup
  | «opaque» sig v flagged =>
    cases flagged
    · exact immediate.elim
    · obtain ⟨root, sigDen, nodup, body, kind, u, p, id, rfl, rfl⟩ := den
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .«opaque», true, false⟩
      have den : DenotesRow s (immediateRow raw (some root) false) row := by
        exact ⟨sigDen.1, sigDen.2.1, sigDen.2.2, by simp [immediateRow, row, kind, DenotesKind], u, p⟩
      refine ⟨id, .inl u, rfl, ?_, ?_, ?_, row, den, ?_, ?_, ?_⟩
      · rw [kind]; trivial
      · intro _ _ contradiction; rw [kind] at contradiction; cases contradiction
      · exact fun _ => ⟨root, rfl⟩
      · intro _ fresh reserved; exact ⟨.inl rfl, install_params_nodup keys sigDen nodup, fresh, reserved, rfl⟩
      · intro _ _ _ _ _ _; exact ⟨⟨⟩⟩
      · intro before n d' lookup
        by_cases atNew : n = raw.name
        · subst n
          rw [Function.update_self] at lookup
          cases Option.some.inj lookup
          simp only [immediateRow, kind]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sig, v, true, rfl, sigDen, body, u⟩
        · rw [Function.update_of_ne atNew] at lookup
          cases lookup
  | «theorem» _ _ => exact immediate.elim
  | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact den.elim

theorem plain_row_admissible_of_arenas {s : parse.Input} {d : env.Decl} {row : Model.Row}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t) (den : DenotesRow s d row) (ordinary : plainKind d.kind)
    (typeClosed : TermClosed s.t d.ty)
    (valueClosed : ∀ v hints, d.kind = .Definition v hints → ValueClosed s.t v)
    (safe : ∀ text, arenaCell s.env.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false) :
    DeclNamesIn (arenaLen s.env.names) d ∧ DeclHandlesIn s.t d ∧ RowOK s.t s.env d := by
  have nameBound {n : U32} {nm : Model.Name} (atName : DenotesName s n nm) : n.val < arenaLen s.env.names := by
    rw [keys.tables.2.2.1]
    cases atName <;> exact keys.tables.2.1.some_lt ‹_›
  have bounds {ps : List U32} {ns : List Model.Name} (read : List.Forall₂ (DenotesName s) ps ns) :
      ∀ p ∈ ps, p.val < arenaLen s.env.names := by
    induction read with
    | nil => simp
    | cons atName rest ih =>
      intro p member
      rcases List.mem_cons.mp member with rfl | old
      · exact nameBound atName
      · exact ih p old
  have params := bounds den.params
  have bound {v : U32} (closed : TermClosed s.t v) : v.val < termLen s.t.scope :=
    closed.lt (TermArenasExtend.refl _) terms.store.terms.store
  refine ⟨⟨nameBound den.name, params, ?_⟩, ⟨bound typeClosed, ?_⟩,
    typeClosed, valueClosed, ?_, ?_, ?_, safe, nameBound den.name, ?_⟩
  · cases kind : d.kind <;> simp [kind, plainKind] at ordinary ⊢
  · cases kind : d.kind <;> simp [kind, plainKind] at ordinary ⊢
    exact bound (valueClosed _ _ kind).toTermClosed
  all_goals
    cases kind : d.kind <;> simp [kind, plainKind] at ordinary ⊢

private theorem plain_row_admissible {s : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl} {row : Model.Row}
    (phys : RepPhysFailed s rows) (den : DenotesRow s d row) (ordinary : plainKind d.kind)
    (typeClosed : TermClosed s.t d.ty)
    (valueClosed : ∀ v hints, d.kind = .Definition v hints → ValueClosed s.t v)
    (safe : ∀ text, arenaCell s.env.names d.name.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false) :
    DeclNamesIn (arenaLen s.env.names) d ∧ DeclHandlesIn s.t d ∧ RowOK s.t s.env d :=
  plain_row_admissible_of_arenas phys.keys phys.terms den ordinary typeClosed valueClosed safe

/-- Fingerprinting preserves the representation while updating its fingerprint cache. -/
theorem fingerprint_of_rep {a b : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {e : U32} {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (call : declaration.identical.fingerprint_of a e = .ok (r, b))
    (hrep : Rep a k g ctr) : Rep b k g ctr := by
  obtain ⟨eq, valid⟩ := fingerprint_of_valid call
  obtain ⟨live, ready, phys, rows, marks, caches, jobs⟩ := hrep
  have hfp := (valid phys.core.terms.store.terms.store caches.fingerprints).1
  rw [eq] at hfp ⊢
  let mid : parse.Input := { a with fingerprints := b.fingerprints }
  have grow : ArenasExtend a mid := ArenasExtend.refl a
  refine ⟨live, ready, ⟨{ phys.core with }, phys.partialShape, phys.live⟩,
    rows.of_arenasExtend grow rows.envRows, ?_, ?_, ?_⟩
  · exact ⟨marks.mark, marks.views.congr rfl rfl, marks.readers, marks.transaction,
      marks.parents, marks.owners, marks.journaled, marks.chain, marks.nameChain,
      marks.depUndo, marks.outermost, marks.depUndoDesc, marks.outermostUndo, marks.constant, marks.model⟩
  · refine ⟨caches.cached, caches.packageHolder, caches.baseHolder, ?_, caches.poolPhys,
      caches.entry, ⟨caches.literals.cached, caches.literals.memo⟩, caches.stringPackageSafe,
      caches.natLitVisible, caches.declsClosed, hfp, caches.constant⟩
    intro store mem
    rcases caches.pool store mem with fresh | ⟨tag, gen, hlive, bounded, hold, names, atReader⟩
    · exact .inl fresh
    · refine .inr ⟨tag, gen, hlive, bounded, hold, names, fun reader ctx eligible num => ?_⟩
      cases eligible with
      | captured => exact atReader _ _ .captured num
      | queued hj => exact atReader _ _ (.queued hj) num
  · refine ⟨fun job mem => ?_, jobs.gens, jobs.gensCached, jobs.model.lenEq, fun i bounded => ?_⟩
    · have h := jobs.jobs job mem
      exact ⟨h.row, h.safe, h.params, h.dead, h.known, h.env, h.closed⟩
    · obtain ⟨entry, index, checked, ⟨row, one, hit, read⟩, body, mentions, spec, spelled, hnatC, hboolC, hnatL, hstrL⟩ :=
        jobs.model.entries i bounded
      refine ⟨entry, index, checked, ⟨row, one, hit, read.mono grow⟩, ?_, mentions, ?_, ?_, hnatC, hboolC, hnatL, hstrL⟩
      · cases decl : entry.decl <;> rw [decl] at body
        case' «axiom» _ flag => cases flag
        case' definition _ _ _ safety => cases safety
        case' «opaque» _ _ flag => cases flag
        all_goals
          first
            | exact body
            | obtain ⟨e, he, den, thm⟩ := body; exact ⟨e, he, den.mono grow, thm⟩
      · intro text mem has hr
        obtain ⟨nm, den, rest⟩ := spec text mem has hr
        exact ⟨nm, den.mono grow, rest⟩
      · intro nm hfix
        exact (spelled nm hfix).trans ⟨fun ⟨text, h, read, slot, den⟩ => ⟨text, h, read, slot, den.mono grow⟩,
          fun ⟨text, h, read, slot, den⟩ =>
            ⟨text, h, read, slot, den.mono (show ArenasExtend mid a from ArenasExtend.refl a)⟩⟩

abbrev DeferredInstallPass {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (rawRow : env.Decl) (val : Option U32) (isThm fp : Bool) : Prop :=
  parse.Input.check_closed s rawRow.name rawRow.ty = .ok (.Ok ()) ∧
  (∀ v, val = some v → parse.Input.check_closed s rawRow.name v = .ok (.Ok ())) ∧
  (∀ tm, DenotesTerm s rawRow.ty tm →
    (∀ nm ∈ tm.mentions, ∃ row ∈ Model.allRows k.entries, row.name = nm) ∧
    (Model.TermHasStrTree tm → StringPackageAdmitted s)) ∧
  (∀ v, val = some v → ∀ tm, DenotesTerm s v tm →
    (∀ nm ∈ tm.mentions, ∃ row ∈ Model.allRows k.entries, row.name = nm) ∧
    (Model.TermHasStrTree tm → StringPackageAdmitted s)) ∧
  RootOK s rawRow.name rawRow.ty ∧
  (∀ v, val = some v → RootOK s rawRow.name v) ∧
  ∃ a t out lim o,
    ArenasExtend s a ∧ Rep a k g ctr ∧ a.t = s.t ∧ a.env = s.env ∧ a.views = s.views ∧
    parse.validate_signature a.t a.env a.context { rawRow with identity := o } = .ok (.Ok (), t) ∧
    parse.Input.insert_decl_arc { a with t := t } (alloc.sync.Arc.new { rawRow with identity := o }) =
      .ok (.Ok (), out) ∧
    (match rawRow.kind, val with
      | .Opaque, some v => if fp then ∃ fpv, o = some (alloc.sync.Arc.new (.Theorem fpv))
          else o = some (alloc.sync.Arc.new (.Body v isThm))
      | _, _ => o = none) ∧
    s'.jobs.val = out.jobs.val ++ [⟨alloc.sync.Arc.new { rawRow with identity := o }, val, isThm, lim, a.context⟩] ∧
    s' = { out with count := s'.count, jobs := s'.jobs }

private abbrev InstallExit := core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input

/-- The declaration kind and recursion flag used by value installation. -/
def installValueKind (row : env.Decl) : Result (env.Kind × Bool) :=
  match row.kind with
  | .Axiom => .ok (.Axiom, false)
  | .Definition _ _ => .ok (row.kind, true)
  | .Opaque => .ok (.Opaque, false)
  | _ => .ok (row.kind, false)

private noncomputable def installFlaggedChecks (s : parse.Input) (d : env.Decl) (val : Option U32) :
    Result ((parse.Input × env.Kind × Option U32) ⊕ InstallExit) := do
  let (r, a) ← s.check_uninterpreted_expr d.ty d.params.deref
    (Std.Array.empty (U32 × Usize)).to_slice (!d.unsafe_)
  let ty ← core.result.Result.map_err
    parse.Input.install.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic r (a, d.name, d.ty)
  match ty with
  | .Ok _ =>
    match val with
    | none => Result.ok (.inl (a, d.kind, none))
    | some v =>
      let (kind, recursive) ← installValueKind d
      let scope ← if recursive then Result.ok (Array.make 1#usize ([(d.name, d.params.len)])).to_slice
        else Result.ok (Std.Array.empty (U32 × Usize)).to_slice
      let (rv, b) ← a.check_uninterpreted_expr v d.params.deref scope (!d.unsafe_)
      let body ← core.result.Result.map_err
        parse.Input.install.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic rv (b, d.name, v)
      match body with
      | .Ok _ => Result.ok (.inl (b, kind, val))
      | .Err _ => Result.ok (.inr (body, b))
  | .Err _ => Result.ok (.inr (ty, a))

private noncomputable def installSafeChecks (s : parse.Input) (d : env.Decl) (val : Option U32) :
    Result ((parse.Input × env.Kind × Option U32) ⊕ InstallExit) := do
  let (r, a) ← s.check_dependencies d.ty
  match r with
  | .Ok _ =>
    let (rt, b) ← a.check_universe_scope d.ty d.params.deref d.name
    match rt with
    | .Ok _ =>
      match val with
      | none => Result.ok (.inl (b, d.kind, none))
      | some v =>
        let (rv, c) ← b.check_dependencies v
        match rv with
        | .Ok _ =>
          let (kind, recursive) ← installValueKind d
          if recursive then
            let (rs, e) ← c.check_universe_scope v d.params.deref d.name
            match rs with
            | .Ok _ => Result.ok (.inl (e, kind, val))
            | .Err _ => Result.ok (.inr (rs, e))
          else Result.ok (.inl (c, kind, val))
        | .Err _ => Result.ok (.inr (rv, c))
    | .Err _ => Result.ok (.inr (rt, b))
  | .Err _ => Result.ok (.inr (r, a))

private noncomputable def installRowIdentity (s : parse.Input) (d : env.Decl) (opaqueRow : Bool)
    (val : Option U32) (isThm fp : Bool) :
    Result ((parse.Input × Option (alloc.sync.Arc env.Identity)) ⊕ InstallExit) := do
  if opaqueRow then
    if core.option.Option.is_none d.identity then
      let v ← core.option.Option.expect val (toStr "opaque body")
      let picked : (parse.Input × env.Identity) ⊕ InstallExit ←
        if fp then do
          let (r, a) ← declaration.identical.fingerprint_of s v
          match r with
          | .Ok key => Result.ok (.inl (a, .Theorem key))
          | .Err err => Result.ok (.inr (.Err err, a))
        else Result.ok (.inl (s, .Body v isThm))
      match picked with
      | .inl p =>
        let (a, i) := p
        Result.ok (.inl (a, some (alloc.sync.Arc.new i)))
      | .inr p => Result.ok (.inr p)
    else Result.ok (.inl (s, d.identity))
  else Result.ok (.inl (s, d.identity))

private noncomputable def installValidatedRow (s : parse.Input) (row : env.Decl) (val : Option U32)
    (isThm flagged : Bool) : Result InstallExit := do
  let context ← parse.views.Input.context s
  let (r, t) ← parse.validate_signature s.t s.env context.deref row
  match r with
  | .Ok _ =>
    if flagged then
      let (ir, out) ← parse.Input.insert_decl { s with t } row
      match ir with
      | .Ok _ => Result.ok (.Ok (), { out with count := Usize.wrapping_add out.count 1#usize })
      | .Err _ => Result.ok (ir, out)
    else
      let decl := alloc.sync.Arc.new row
      let (ir, out) ← parse.Input.insert_decl_arc { s with t } (alloc.sync.Arc.clone decl)
      match ir with
      | .Ok _ =>
        let lim ← limits.Limits.declaring
        let jobs ← alloc.vec.Vec.push out.jobs (⟨decl, val, isThm, lim, context⟩ : parse.Job)
        Result.ok (.Ok (), { out with count := Usize.wrapping_add out.count 1#usize, jobs })
      | .Err _ => Result.ok (ir, out)
  | .Err _ => Result.ok (r, { s with t })

private noncomputable def installPicked (a : parse.Input) (d : env.Decl) (kind : env.Kind)
    (value : Option U32) (isThm fp flagged : Bool) : Result InstallExit := do
  let opaqueRow ← match kind with
    | .Opaque => Result.ok true
    | _ => Result.ok false
  let picked ← installRowIdentity a d opaqueRow value isThm fp
  match picked with
  | .inl p =>
    let (b, ident) := p
    installValidatedRow b { d with kind, identity := ident } value isThm flagged
  | .inr p => Result.ok p

private noncomputable def installAfterClosed (s : parse.Input) (d : env.Decl) (val : Option U32)
    (isThm fp flagged : Bool) : Result InstallExit := do
  let checked ← if flagged then installFlaggedChecks s d val else installSafeChecks s d val
  match checked with
  | .inl t =>
    let (a, kind, value) := t
    installPicked a d kind value isThm fp flagged
  | .inr p => Result.ok p

private theorem install_after_closed {s out : parse.Input} {d : env.Decl} {val : Option U32}
    {isThm fp flagged : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (flag : (if d.unsafe_ = true then .ok true else .ok d.«partial» : Result Bool) = .ok flagged)
    (run : s.install d val isThm fp = .ok (r, out)) :
    (out = s ∧ ∃ err, r = .Err err) ∨
    (s.check_closed d.name d.ty = .ok (.Ok ()) ∧
     (∀ v, val = some v → s.check_closed d.name v = .ok (.Ok ())) ∧
     installAfterClosed s d val isThm fp flagged = .ok (r, out)) := by
  unfold parse.Input.install at run
  rw [flag] at run
  simp only [lift, bind_ok] at run
  peel run as ⟨reject, _rejectRun⟩
  cases reject
  case Err => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact .inl ⟨rfl, _, rfl⟩
  peel run as ⟨nested, _nestedRun⟩
  cases nested
  case true =>
    simp only [↓reduceIte] at run
    unwind run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .inl ⟨rfl, _, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  peel run as ⟨taken, _takenRun⟩
  cases taken
  case true =>
    simp only [↓reduceIte] at run
    unwind run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .inl ⟨rfl, _, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  peel run as ⟨closed, hclosed⟩
  cases closed
  case Err => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact .inl ⟨rfl, _, rfl⟩
  cases val with
  | none =>
    simp only [bind_ok] at run
    exact .inr ⟨hclosed, by simp, run⟩
  | some v =>
    peel run as ⟨verdict, checked⟩
    cases verdict <;> simp only [bind_ok] at run
    case Err => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact .inl ⟨rfl, _, rfl⟩
    exact .inr ⟨hclosed, by intro x hx; cases hx; exact checked, run⟩

private abbrev InstallState (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (a : parse.Input) :=
  ArenasExtend s a ∧ Rep a k g ctr ∧ a.t = s.t ∧ a.env = s.env ∧ a.views = s.views

private theorem installFailed {s a : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (grow : ArenasExtend s a) (rep : Rep a k g ctr) : IndFailCore s k g ctr a :=
  ⟨rep.1, grow, g.rows, rep.2.2.1.core, rep.2.2.2.1.complete, rep.2.2.2.2.1,
    ⟨rep.2.2.2.2.2.1.baseHolder, rep.2.2.2.2.2.1.constant⟩⟩

private theorem install_kind (d : env.Decl) : ∃ recFlag, installValueKind d = .ok (d.kind, recFlag) := by
  unfold installValueKind
  cases d.kind <;> exact ⟨_, rfl⟩

private theorem flagged_checks {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {val : Option U32} {checked}
    (hrep : Rep s k g ctr) (run : installFlaggedChecks s d val = .ok checked) :
    (∃ err a, checked = .inr (.Err err, a) ∧ IndFailCore s k g ctr a) ∨
    ∃ a, checked = .inl (a, d.kind, val) ∧ InstallState s k g ctr a ∧ RootOK s d.name d.ty ∧
      ∀ v, val = some v → RootOK s d.name v := by
  let Good := InstallState s k g ctr
  have here : Good s := ⟨ArenasExtend.refl s, hrep, rfl, rfl, rfl⟩
  have walk {a b : parse.Input} {e : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
      {rejects : Bool} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (call : parse.Input.check_uninterpreted_expr a e params scope rejects = .ok (r, b)) :
      Good a → Good b := by
    intro h
    have step := check_uninterpreted_expr_repStep h.2.1.2.2.1.core.keys.tables call
    exact ⟨h.1.trans (ArenasExtend.of_repFields step.fields), h.2.1.of_repStep step,
      step.fields.t.trans h.2.2.1, step.fields.env.trans h.2.2.2.1, step.fields.views.trans h.2.2.2.2⟩
  have uninterpRoot {a b : parse.Input} {e : U32} {params : Slice U32} {scope : Slice (U32 × Usize)}
      {rejects : Bool} (ha : Good a)
      (hscope : ∀ p ∈ scope.val, p.1 = d.name)
      (call : parse.Input.check_uninterpreted_expr a e params scope rejects = .ok (.Ok (), b)) :
      RootOK s d.name e := by
    have hnt := ha.2.1.2.2.1.core.keys.tables
    have hlit := ha.2.1.2.2.2.2.2.1.literals.cached
    obtain ⟨_, _, hreach, hlits⟩ := uninterp_ok hnt hlit call
    have ht := ha.2.2.1
    have he := ha.2.2.2.1
    have hv := ha.2.2.2.2
    refine ⟨fun n hr => ?_, fun nm hl => he ▸ hlits nm (ht.symm ▸ hl)⟩
    rcases hreach n (ht.symm ▸ hr) with hd | ⟨p, hp, hpn⟩
    · exact .inl ((declared_congr (inp := s) (inp' := a) hv he).mp hd)
    · exact .inr (hpn.symm.trans (hscope p hp))
  unfold installFlaggedChecks at run
  obtain ⟨⟨ty, a⟩, tyRun, run⟩ := bind_eq_ok run
  obtain ⟨mapped, mappedRun, run⟩ := bind_eq_ok run
  have ha := walk tyRun here
  cases mapped with
  | Err err => exact .inl ⟨err, a, (Result.ok_injective run).symm, installFailed ha.1 ha.2.1⟩
  | Ok u =>
    cases u
    have tyOk : ty = .Ok () := map_err_ok_inv mappedRun
    have tyRoot := uninterpRoot here (by intro p hp; simp [Std.Array.to_slice, Std.Array.empty] at hp) (tyOk ▸ tyRun)
    cases val with
    | none => exact .inr ⟨a, (Result.ok_injective run).symm, ha, tyRoot, by simp⟩
    | some v =>
      obtain ⟨recFlag, kind⟩ := install_kind d
      simp only [kind, bind_ok, Aeneas.Std.uncurry_apply_pair] at run
      obtain ⟨scope, picked, run⟩ := bind_eq_ok run
      obtain ⟨⟨rv, b⟩, bodyRun, run⟩ := bind_eq_ok run
      obtain ⟨verdict, mappedBody, run⟩ := bind_eq_ok run
      have hb := walk bodyRun ha
      cases verdict with
      | Err err => exact .inl ⟨err, b, (Result.ok_injective run).symm, installFailed hb.1 hb.2.1⟩
      | Ok u =>
        cases u
        have bodyOk : rv = .Ok () := map_err_ok_inv mappedBody
        have scopeFact : ∀ p ∈ scope.val, p.1 = d.name := by
          split at picked <;> obtain rfl := Result.ok_injective picked <;>
            simp [Std.Array.to_slice, Std.Array.empty, Array.make]
        refine .inr ⟨b, (Result.ok_injective run).symm, hb, tyRoot, ?_⟩
        intro x hx
        cases hx
        exact uninterpRoot ha scopeFact (bodyOk ▸ bodyRun)

private def installMentions (s : parse.Input) (k : Model.K) (root : U32) :=
  ∀ tm, DenotesTerm s root tm →
    (∀ nm ∈ tm.mentions, ∃ row ∈ Model.allRows k.entries, row.name = nm) ∧
    (Model.TermHasStrTree tm → StringPackageAdmitted s)

private theorem safe_checks {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {checked}
    (hrep : Rep s k g ctr) (hty : ∃ ty, DenotesTerm s rawRow.ty ty)
    (hval : ∀ v, val = some v → ∃ term, DenotesTerm s v term)
    (run : installSafeChecks s rawRow val = .ok checked) :
    (∃ err a, checked = .inr (.Err err, a) ∧ IndFailCore s k g ctr a) ∨
    ∃ a, checked = .inl (a, rawRow.kind, val) ∧ InstallState s k g ctr a ∧
      (installMentions s k rawRow.ty ∧ RootOK s rawRow.name rawRow.ty) ∧
      ∀ v, val = some v → installMentions s k v ∧ RootOK s rawRow.name v := by
  let Good := InstallState s k g ctr
  have here : Good s := ⟨ArenasExtend.refl s, hrep, rfl, rfl, rfl⟩
  have scopeCheck {a b : parse.Input} {root nm : U32} {params : Slice U32}
      {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (call : parse.Input.check_universe_scope a root params nm = .ok (r, b)) :
      Good a → Good b := by
    intro h
    have hs := check_universe_scope_repStep h.2.1.2.2.1.core.keys.tables call
    exact ⟨h.1.trans (ArenasExtend.of_repFields hs.fields), h.2.1.of_repStep hs,
      hs.fields.t.trans h.2.2.1, hs.fields.env.trans h.2.2.2.1, hs.fields.views.trans h.2.2.2.2⟩
  have depFailed {a b : parse.Input} {root : U32} {err : error_ast.Error error.Diagnostic}
      (call : parse.Input.check_dependencies a root = .ok (.Err err, b))
      (operand : ∃ tm, DenotesTerm s root tm) (pre : Good a) : IndFailCore s k g ctr b := by
    obtain ⟨tm, den⟩ := operand
    obtain ⟨_, _, _, failure⟩ := check_dependencies_rep_frame pre.2.1 (den.mono pre.1) call
    obtain ⟨live, grow, rest⟩ := failure err rfl
    exact ⟨live, pre.1.trans grow, rest⟩
  have depGood {a b : parse.Input} {root : U32}
      (call : parse.Input.check_dependencies a root = .ok (.Ok (), b))
      (operand : root = rawRow.ty ∨ val = some root) (pre : Good a) :
      Good b ∧ installMentions s k root ∧ RootOK s rawRow.name root := by
    obtain ⟨witness, den⟩ : ∃ tm, DenotesTerm s root tm := by
      rcases operand with rfl | hv
      · exact hty
      · exact hval root hv
    obtain ⟨stableT, stableE, success, _⟩ :=
      check_dependencies_rep_frame pre.2.1 (den.mono pre.1) call
    have dep := dep_ok pre.2.1.2.2.1.core.terms.store.terms.store pre.2.1.2.2.1.core.terms.store.cellsDecode
      pre.2.1.2.2.2.2.2.1.entry.1.2.2 call
    have hsp := (check_dependencies_stringPackageOK pre.2.1.2.2.2.2.2.1.constant.1
      pre.2.1.2.2.1.core.keys.tables pre.2.1.2.2.1.core.terms.store.terms.store
      pre.2.1.2.2.1.core.terms.store.cellsDecode pre.2.1.2.2.2.2.2.1.entry.1.2.2
      pre.2.1.2.2.2.2.2.1.stringPackageSafe pre.2.1.2.2.2.2.2.1.natLitVisible call).2.1
    have hlits := (plain_dependencies_literals pre.2.1.2.2.2.2.2.1.constant.1
      pre.2.1.2.2.1.core.keys.tables pre.2.1.2.2.1.core.terms.store.terms.store
      pre.2.1.2.2.1.core.terms.store.cellsDecode pre.2.1.2.2.2.2.2.1.entry.1.2.2 pre.2.1.2.2.2.2.2.1.literals call).2.2
    have grow : ArenasExtend a b :=
      ⟨stableT.symm ▸ Layered.Check.TermsPrefix.refl a.t, stableE.symm ▸ NamesPrefix.refl a.env,
        stableT.symm ▸ TermArenasExtend.refl a.t.scope,
        stableT.symm ▸ ArenaExtends.refl _, stableE.symm ▸ ArenaExtends.refl _, stableE.symm ▸ ArenaExtends.refl _⟩
    have rootOK : RootOK s rawRow.name root := by
      refine ⟨fun n hr => .inl ((declared_congr (inp := s) (inp' := a) pre.2.2.2.2 pre.2.2.2.1).mp
        (dep.2.2.2.2.2.1 n (pre.2.2.1.symm ▸ hr))),
        fun nm hl => pre.2.2.2.1 ▸ hlits nm (pre.2.2.1.symm ▸ hl)⟩
    refine ⟨⟨pre.1.trans grow, (success rfl).2,
        stableT.trans pre.2.2.1, stableE.trans pre.2.2.2.1, dep.2.2.1.trans pre.2.2.2.2⟩,
      fun tm denote => ⟨fun nm mem => (success rfl).1 nm ((DenotesTerm.functional den denote).symm ▸ mem),
        fun hstr => by
          obtain ⟨eStr, xStr, hnb, hcell⟩ := denotesTerm_hasStr_nodeBelow (denote.mono pre.1) hstr
          exact StringPackageAdmitted.congr (stableE.trans pre.2.2.2.1).symm
            (dep.2.2.1.trans pre.2.2.2.2).symm (hsp eStr xStr hnb hcell)⟩, rootOK⟩
  unfold installSafeChecks at run
  obtain ⟨⟨r, a⟩, tyRun, run⟩ := bind_eq_ok run
  cases r
  case Err err => exact .inl ⟨err, a, (Result.ok_injective run).symm, depFailed tyRun hty here⟩
  rename_i acceptedTy
  cases acceptedTy
  obtain ⟨ha, facts⟩ := depGood tyRun (.inl rfl) here
  obtain ⟨⟨rt, b⟩, scopeRun, run⟩ := bind_eq_ok run
  have hb := scopeCheck scopeRun ha
  cases rt
  case Err err => exact .inl ⟨err, b, (Result.ok_injective run).symm, installFailed hb.1 hb.2.1⟩
  cases value : val with
  | none =>
    rw [value] at run
    exact .inr ⟨b, (Result.ok_injective run).symm, hb, facts, by simp⟩
  | some v =>
    rw [value] at run
    obtain ⟨⟨rv, c⟩, bodyRun, run⟩ := bind_eq_ok run
    cases rv
    case Err err => exact .inl ⟨err, c, (Result.ok_injective run).symm, depFailed bodyRun (hval v value) hb⟩
    rename_i acceptedBody
    cases acceptedBody
    obtain ⟨hc, body⟩ := depGood bodyRun (.inr value) hb
    obtain ⟨recFlag, kind⟩ := install_kind rawRow
    simp only [kind, bind_ok, Aeneas.Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨rs, e⟩, scopeFact, run⟩ := bind_eq_ok run
      have he := scopeCheck scopeFact hc
      cases rs with
      | Err err => exact .inl ⟨err, e, (Result.ok_injective run).symm, installFailed he.1 he.2.1⟩
      | Ok _ => exact .inr ⟨e, (Result.ok_injective run).symm, he, facts, by intro x hx; cases hx; exact body⟩
    · exact .inr ⟨c, (Result.ok_injective run).symm, hc, facts, by intro x hx; cases hx; exact body⟩

private def SelectedIdentity (d : env.Decl) (val : Option U32) (isThm fp : Bool)
    (o : Option (alloc.sync.Arc env.Identity)) : Prop :=
  match d.kind, val with
  | .Opaque, some v => if fp then ∃ fpv, o = some (alloc.sync.Arc.new (.Theorem fpv))
      else o = some (alloc.sync.Arc.new (.Body v isThm))
  | _, _ => o = none

private theorem install_picked {s a out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {val : Option U32} {isThm fp flagged : Bool} {r}
    (ha : InstallState s k g ctr a) (identity : d.identity = none)
    (opaqueValue : d.kind = .Opaque → ∃ v, val = some v)
    (run : installPicked a d d.kind val isThm fp flagged = .ok (r, out)) :
    ((∃ err, r = .Err err) ∧ IndFailCore s k g ctr out) ∨
    ∃ b o, InstallState s k g ctr b ∧ SelectedIdentity d val isThm fp o ∧
      installValidatedRow b { d with identity := o } val isThm flagged = .ok (r, out) := by
  unfold installPicked at run
  by_cases kd : d.kind = .Opaque
  · obtain ⟨v, rfl⟩ := opaqueValue kd
    simp only [kd, installRowIdentity, identity, core.option.Option.is_none, Option.isNone,
      core.option.Option.expect, ofOption, bind_ok, ↓reduceIte] at run
    cases fp
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run
      simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
      exact .inr ⟨a, some (alloc.sync.Arc.new (.Body v isThm)), ha,
        by simp [SelectedIdentity, kd], by simpa only [kd] using run⟩
    · simp only [↓reduceIte, Aeneas.Std.bind_assoc] at run
      obtain ⟨⟨verdict, b⟩, fingerprint, run⟩ := bind_eq_ok run
      have eq := (fingerprint_of_valid fingerprint).1
      have grow : ArenasExtend a b := by rw [eq]; exact ArenasExtend.refl a
      have hb : InstallState s k g ctr b :=
        ⟨ha.1.trans grow, fingerprint_of_rep fingerprint ha.2.1, (by rw [eq] : b.t = a.t).trans ha.2.2.1,
         (by rw [eq] : b.env = a.env).trans ha.2.2.2.1, (by rw [eq] : b.views = a.views).trans ha.2.2.2.2⟩
      cases verdict with
      | Err err =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact .inl ⟨⟨err, rfl⟩, installFailed hb.1 hb.2.1⟩
      | Ok key =>
        simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
        exact .inr ⟨b, some (alloc.sync.Arc.new (.Theorem key)), hb,
          by simp only [SelectedIdentity, kd, ↓reduceIte]; exact ⟨_, rfl⟩, by simpa only [kd] using run⟩
  · simp only [installRowIdentity, Bool.false_eq_true, ↓reduceIte, bind_ok, identity] at run
    exact .inr ⟨a, none, ha, by unfold SelectedIdentity; split <;> first | rfl | contradiction, run⟩

private theorem install_validate_error {s a out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {row : env.Decl} {val : Option U32} {isThm flagged : Bool} {err}
    (ha : InstallState s k g ctr a)
    (run : installValidatedRow a row val isThm flagged = .ok (.Err err, out)) :
    IndFailCore s k g ctr out := by
  unfold installValidatedRow at run
  obtain ⟨ctx, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨verdict, t⟩, validated, run⟩ := bind_eq_ok run
  obtain ⟨grow, _, keep, _⟩ := validate_signature_rep_frame ha.2.1 validated
  have failed := installFailed (ha.1.trans grow) keep
  cases verdict
  case Err =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact failed
  cases flagged
  · simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, alloc.sync.Arc.clone] at run
    obtain ⟨⟨ir, b⟩, insert, run⟩ := bind_eq_ok run
    cases ir
    case Ok =>
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have eq := insert_decl_refused (a := { a with t }) (b := b) (row := row) (by
      unfold parse.Input.insert_decl
      simp only [lift, bind_ok]
      exact insert)
    exact eq.symm ▸ failed
  · simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at run
    obtain ⟨⟨ir, b⟩, insert, run⟩ := bind_eq_ok run
    cases ir
    case Ok => cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact (insert_decl_refused insert).symm ▸ failed

private theorem install_immediate_result {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {val : Option U32} {isThm : Bool} {r}
    (hrep : Rep s k g ctr) (flagged : d.unsafe_ = true ∨ d.«partial» = true)
    (identity : d.identity = none) (opaqueValue : d.kind = .Opaque → ∃ v, val = some v)
    (call : s.install d val isThm false = .ok (r, out)) :
    match r with
    | .Ok _ => ImmediateInstallPass (s := s) (s' := out) (k := k) (g := g) (ctr := ctr) d val isThm
    | .Err _ => IndFailCore s k g ctr out := by
  have flag : (if d.unsafe_ = true then .ok true else .ok d.«partial» : Result Bool) = .ok true := by
    rcases flagged with h | h <;> simp [h]
  rcases install_after_closed flag call with ⟨rfl, _, rfl⟩ | ⟨tyClosed, valClosed, run⟩
  · exact installFailed (ArenasExtend.refl _) hrep
  unfold installAfterClosed at run
  simp only [↓reduceIte] at run
  obtain ⟨checked, checks, run⟩ := bind_eq_ok run
  rcases flagged_checks hrep checks with ⟨err, a, rfl, failed⟩ | ⟨a, rfl, ha, tyRoot, valRoot⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact failed
  rcases install_picked ha identity opaqueValue (isThm := isThm) (fp := false) (flagged := true)
      (out := out) (r := r) run with ⟨⟨_, rfl⟩, failed⟩ | ⟨b, o, hb, selected, validated⟩
  · exact failed
  cases r
  case Err => exact install_validate_error hb validated
  have row : { d with identity := o } = immediateRow d val isThm := by
    unfold immediateRow
    unfold SelectedIdentity at selected
    split at selected <;> simp_all only [Bool.false_eq_true, ↓reduceIte]
  rw [row] at validated
  unfold installValidatedRow at validated
  obtain ⟨ctx, _, validated⟩ := bind_eq_ok validated
  obtain ⟨⟨verdict, t⟩, validate, validated⟩ := bind_eq_ok validated
  cases verdict
  case Err => cases (Prod.mk.inj (Result.ok_injective validated)).1
  obtain ⟨⟨ir, final⟩, insert, validated⟩ := bind_eq_ok validated
  cases ir
  case Err => cases (Prod.mk.inj (Result.ok_injective validated)).1
  have result := (Prod.mk.inj (Result.ok_injective validated)).2.symm
  exact ⟨tyClosed, valClosed, tyRoot, valRoot, b, ctx.deref, t, final,
    hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, validate, insert, by rw [result]⟩

private theorem install_deferred_result {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {val : Option U32} {isThm fp : Bool} {r}
    (hrep : Rep s k g ctr) (safe : d.unsafe_ = false ∧ d.«partial» = false)
    (identity : d.identity = none) (opaqueValue : d.kind = .Opaque → ∃ v, val = some v)
    (hty : ∃ ty, DenotesTerm s d.ty ty) (hval : ∀ v, val = some v → ∃ term, DenotesTerm s v term)
    (call : s.install d val isThm fp = .ok (r, out)) :
    match r with
    | .Ok _ => DeferredInstallPass (s := s) (s' := out) (k := k) (g := g) (ctr := ctr) d val isThm fp
    | .Err _ => IndFailCore s k g ctr out := by
  have flag : (if d.unsafe_ = true then .ok true else .ok d.«partial» : Result Bool) = .ok false := by
    rw [safe.1, safe.2, ite_eq_right Bool.false_ne_true]
  rcases install_after_closed flag call with ⟨rfl, _, rfl⟩ | ⟨tyClosed, valClosed, run⟩
  · exact installFailed (ArenasExtend.refl _) hrep
  unfold installAfterClosed at run
  simp only [Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨checked, checks, run⟩ := bind_eq_ok run
  rcases safe_checks hrep hty hval checks with ⟨err, a, rfl, failed⟩ | ⟨a, rfl, ha, ty, body⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact failed
  rcases install_picked ha identity opaqueValue (isThm := isThm) (fp := fp) (flagged := false)
      (out := out) (r := r) run with ⟨⟨_, rfl⟩, failed⟩ | ⟨b, o, hb, selected, validated⟩
  · exact failed
  cases r
  case Err => exact install_validate_error hb validated
  unfold installValidatedRow at validated
  simp only [parse.views.Input.context, alloc.sync.Arc.deref, alloc.sync.Arc.clone,
    Bool.false_eq_true, ↓reduceIte, bind_ok] at validated
  obtain ⟨⟨verdict, t⟩, validate, validated⟩ := bind_eq_ok validated
  cases verdict
  case Err => cases (Prod.mk.inj (Result.ok_injective validated)).1
  obtain ⟨⟨ir, final⟩, insert, validated⟩ := bind_eq_ok validated
  cases ir
  case Err => cases (Prod.mk.inj (Result.ok_injective validated)).1
  obtain ⟨lim, _, validated⟩ := bind_eq_ok validated
  obtain ⟨jobs, appended, validated⟩ := bind_eq_ok validated
  have result := (Prod.mk.inj (Result.ok_injective validated)).2.symm
  have jobEq : out.jobs = jobs := by rw [result]
  exact ⟨tyClosed, valClosed, ty.1, fun v h => (body v h).1, ty.2, fun v h => (body v h).2,
    b, t, final, lim, o, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, validate, insert,
    selected, jobEq.symm ▸ vec_push_eq appended, by rw [result]⟩

theorem deferred_install_inputs {s : parse.Input} {raw : env.Decl} {value : Option U32}
    {isThm : Bool} {d : Model.Decl} (den : DenotesInstallInput s raw value isThm d)
    (deferred : ¬ Model.Immediate d) :
    (raw.unsafe_ = false ∧ raw.«partial» = false) ∧ raw.identity = none ∧
    plainKind raw.kind ∧ raw.params.val.Nodup ∧
    (∀ v hints, raw.kind = .Definition v hints → value = some v) ∧
    (raw.kind = .Opaque → ∃ v, value = some v) ∧
    ∃ sig, DenotesSig s raw sig ∧
      (∀ v, value = some v → ∃ tm, DenotesTerm s v tm) := by
  cases d with
  | «axiom» sig flagged =>
    cases flagged
    · obtain ⟨ds, nd, kind, u, p, id, rfl, _⟩ := den
      refine ⟨⟨u, p⟩, id, ?_, nd, ?_, ?_, sig, ds, ?_⟩
      · rw [kind]; trivial
      · simp [kind]
      · simp [kind]
      · intro _ h; cases h
    · exact (deferred trivial).elim
  | definition sig v h sf =>
    cases sf
    · obtain ⟨root, hints, ds, nd, body, _, kind, u, p, id, rfl, _⟩ := den
      refine ⟨⟨u, p⟩, id, ?_, nd, ?_, ?_, sig, ds, ?_⟩
      · rw [kind]; trivial
      · intro x rawHints h
        rw [kind] at h
        cases h
        rfl
      · simp [kind]
      · intro x eq
        cases eq
        exact ⟨v, body⟩
    all_goals exact (deferred trivial).elim
  | «theorem» sig v =>
    obtain ⟨root, ds, nd, body, kind, u, p, id, rfl, _⟩ := den
    refine ⟨⟨u, p⟩, id, ?_, nd, ?_, fun _ => ⟨root, rfl⟩, sig, ds, ?_⟩
    · rw [kind]; trivial
    · simp [kind]
    · intro x eq
      cases eq
      exact ⟨v, body⟩
  | «opaque» sig v flagged =>
    cases flagged
    · obtain ⟨root, ds, nd, body, kind, u, p, id, rfl, _⟩ := den
      refine ⟨⟨u, p⟩, id, ?_, nd, ?_, fun _ => ⟨root, rfl⟩, sig, ds, ?_⟩
      · rw [kind]; trivial
      · simp [kind]
      · intro x eq
        cases eq
        exact ⟨v, body⟩
    · exact (deferred trivial).elim
  | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact den.elim

theorem deferred_job_body {s : parse.Input} {raw : env.Decl} {value : Option U32}
    {isThm : Bool} {d : Model.Decl} {job : parse.Job}
    (den : DenotesInstallInput s raw value isThm d) (deferred : ¬ Model.Immediate d)
    (jobValue : job.value = value) (jobThm : job.«theorem» = isThm) :
    JobBodyMatches s job d := by
  cases d with
  | «axiom» sig flagged =>
    cases flagged
    · exact ⟨jobValue.trans den.2.2.2.2.2.2.1, jobThm.trans den.2.2.2.2.2.2.2⟩
    · exact (deferred trivial).elim
  | definition sig v h sf =>
    cases sf
    · obtain ⟨root, _, _, _, body, _, _, _, _, _, vv, th⟩ := den
      exact ⟨root, jobValue.trans vv, body, jobThm.trans th⟩
    all_goals exact (deferred trivial).elim
  | «theorem» sig v =>
    obtain ⟨root, _, _, body, _, _, _, _, vv, th⟩ := den
    exact ⟨root, jobValue.trans vv, body, jobThm.trans th⟩
  | «opaque» sig v flagged =>
    cases flagged
    · obtain ⟨root, _, _, body, _, _, _, _, vv, th⟩ := den
      exact ⟨root, jobValue.trans vv, body, jobThm.trans th⟩
    · exact (deferred trivial).elim
  | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact den.elim

theorem deferred_model_row {s : parse.Input} {raw : env.Decl} {value : Option U32}
    {isThm fp : Bool} {d : Model.Decl} (keys : NameKeysOK s.env)
    (den : DenotesInstallInput s raw value isThm d) (deferred : ¬ Model.Immediate d)
    (fpThm : fp = true → isThm = true) :
    ∃ row : Model.Row,
      (∀ o, DenotesRow s { raw with identity := o } row) ∧
      (∀ before, Model.FreshName before row.name → Model.ReservedOK (Model.allRows before) row →
        Model.RowsOf before d (List.singleton row)) ∧
      (∀ o, (match raw.kind, value with
        | .Opaque, some v => if fp then ∃ fpv, o = some (alloc.sync.Arc.new (.Theorem fpv))
            else o = some (alloc.sync.Arc.new (.Body v isThm))
        | _, _ => o = none) →
        ∀ before sp, DeclIdentityOK s (before ++ [⟨d, [row], false, sp⟩])
          (Function.update (fun _ => none) raw.name (some { raw with identity := o }))) := by
  cases d with
  | «axiom» sig flagged =>
    cases flagged
    · obtain ⟨ds, nd, kind, u, p, id, rfl, _⟩ := den
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .«axiom», false, false⟩
      refine ⟨row, ?_, ?_, ?_⟩
      · intro o
        exact ⟨ds.1, ds.2.1, ds.2.2, by simp [row, kind, DenotesKind], u, p⟩
      · intro before fresh reserved
        exact ⟨install_params_nodup keys ds nd, fresh, reserved, rfl⟩
      · intro o atId before sp n d hit
        by_cases eq : n = raw.name
        · subst n
          rw [Function.update_self] at hit
          cases Option.some.inj hit
          simp [kind] at atId
          simp [atId]
        · rw [Function.update_of_ne eq] at hit
          cases hit
    · exact (deferred trivial).elim
  | definition sig v h sf =>
    cases sf
    · obtain ⟨root, hints, ds, nd, body, hHints, kind, u, p, id, rfl, _⟩ := den
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .definition v h, false, false⟩
      refine ⟨row, ?_, ?_, ?_⟩
      · intro o
        exact ⟨ds.1, ds.2.1, ds.2.2, by simpa [row, kind, DenotesKind] using And.intro body hHints, u, p⟩
      · intro before fresh reserved
        exact ⟨install_params_nodup keys ds nd, fresh, reserved, rfl⟩
      · intro o atId before sp n d hit
        by_cases eq : n = raw.name
        · subst n
          rw [Function.update_self] at hit
          cases Option.some.inj hit
          simp [kind] at atId
          simp [atId]
        · rw [Function.update_of_ne eq] at hit
          cases hit
    all_goals exact (deferred trivial).elim
  | «theorem» sig v =>
    obtain ⟨root, ds, nd, body, kind, u, p, id, rfl, rfl⟩ := den
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .«opaque», false, false⟩
    refine ⟨row, ?_, ?_, ?_⟩
    · intro o
      exact ⟨ds.1, ds.2.1, ds.2.2, by simp [row, kind, DenotesKind], u, p⟩
    · intro before fresh reserved
      exact ⟨install_params_nodup keys ds nd, fresh, reserved, rfl⟩
    · intro o atId before sp n d hit
      by_cases eq : n = raw.name
      · subst n
        rw [Function.update_self] at hit
        cases Option.some.inj hit
        cases flag : fp
        · simp only [kind, flag, Bool.false_eq_true, ↓reduceIte] at atId
          subst o
          simp only [alloc.sync.Arc.new]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sig, v, rfl, ds, body⟩
        · simp only [kind, flag, ↓reduceIte] at atId
          obtain ⟨hash, rfl⟩ := atId
          simp only [alloc.sync.Arc.new]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sig, v, rfl, ds⟩
      · rw [Function.update_of_ne eq] at hit
        cases hit
  | «opaque» sig v flagged =>
    cases flagged
    · obtain ⟨root, ds, nd, body, kind, u, p, id, rfl, rfl⟩ := den
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .«opaque», false, false⟩
      refine ⟨row, ?_, ?_, ?_⟩
      · intro o
        exact ⟨ds.1, ds.2.1, ds.2.2, by simp [row, kind, DenotesKind], u, p⟩
      · intro before fresh reserved
        exact ⟨install_params_nodup keys ds nd, fresh, reserved, rfl⟩
      · intro o atId before sp n d hit
        by_cases eq : n = raw.name
        · subst n
          rw [Function.update_self] at hit
          cases Option.some.inj hit
          have flag : fp = false := by cases fp <;> simp_all
          simp only [kind, flag, Bool.false_eq_true, ↓reduceIte] at atId
          subst o
          simp only [alloc.sync.Arc.new]
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sig, v, false, rfl, ds, body, u⟩
        · rw [Function.update_of_ne eq] at hit
          cases hit
    · exact (deferred trivial).elim
  | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact den.elim

private theorem deferred_index_bound {es : List Model.Entry} {n : Nat}
    (member : n ∈ deferredIndices es) : n < es.length := by
  unfold deferredIndices at member
  obtain ⟨idx, _, hi⟩ := List.mem_filterMap.mp member
  split at hi
  · cases hi
  · cases Option.some.inj hi
    exact idx.isLt

theorem deferred_jobs_append {out : parse.Input} {jobs : alloc.vec.Vec parse.Job}
    {k : Model.K} {g : RepGhost} {e : Model.Entry} {job : parse.Job}
    (old : RepJobs out { k with entries := k.entries ++ [{ e with checked := true }] } g)
    (unchecked : e.checked = false) (append : jobs.val = out.jobs.val ++ [job])
    (sameOld : ∀ j ∈ out.jobs.val, j.context.generation = job.context.generation → j.context = job.context)
    (sameCached : job.context.generation = out.context.generation → job.context = out.context)
    (new : JobOK out g.rows job)
    (jobRow : ∃ r, e.rows = [r] ∧ g.rows job.decl.name = some job.decl ∧ DenotesRow out job.decl r)
    (body : JobBodyMatches out job e.decl)
    (mentions : ∀ n ∈ e.decl.mentions, n ∈ (Model.allRows k.entries).map (·.name))
    (spec : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve out.env job.context text = Result.ok (some h) →
        ∃ nm, DenotesName out h nm ∧ arenaCell out.env.names h.val = some text ∧
          nm ∈ (Model.allRows k.entries).map (·.name))
    (spelled : ∀ nm, nm ∈ Model.fixedNames → (nm ∈ e.spelled ↔
      ∃ text h, SpellingText text ∧ synthetic.resolve out.env job.context text = Result.ok (some h) ∧
        DenotesName out h nm))
    (hNatC : (`Nat ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Nat) →
      (`Nat.zero ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Nat.zero) ∧
      (`Nat.succ ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Nat.succ))
    (hBoolC : (`Bool ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Bool) →
      (`Bool.true ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Bool.true) ∧
      (`Bool.false ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Bool.false))
    (hNatL : ((∃ r ∈ Model.cone e.spelled k.entries e.decl e.rows, Model.RowHasNatTree r) ∨
        Model.DeclHasNatTree e.decl) →
      ∀ sp ∈ Model.natLitNames, sp ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = sp)
    (hStrL : ((∃ r ∈ Model.cone e.spelled k.entries e.decl e.rows, Model.RowHasStrTree r) ∨
        Model.DeclHasStrTree e.decl) →
      ∀ sp ∈ Model.strLitNames, sp ∈ e.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = sp) :
    RepJobs { out with jobs := jobs } { k with entries := k.entries ++ [e] } g := by
  let prev := k.entries ++ [{ e with checked := true }]
  let next := k.entries ++ [e]
  have ixPrev : deferredIndices prev = deferredIndices k.entries := by
    simp [prev, deferred_indices_snoc]
  have ixNext : deferredIndices next = deferredIndices k.entries ++ [k.entries.length] := by
    simp [next, deferred_indices_snoc, unchecked]
  have lenOld : out.jobs.val.length = (deferredIndices k.entries).length :=
    old.model.lenEq.trans (congrArg List.length ixPrev)
  have lengthEq : jobs.val.length = (deferredIndices next).length := by simp [append, ixNext, lenOld]
  have grow : ArenasExtend out { out with jobs := jobs } := ArenasExtend.refl out
  have keepJob (j : parse.Job) (owned : JobOK out g.rows j) :
      JobOK { out with jobs := jobs } g.rows j :=
    ⟨owned.row, owned.safe, owned.params, owned.dead, owned.known, owned.env, owned.closed⟩
  have keepRow (j : parse.Job) (entry : Model.Entry)
      (read : ∃ r, entry.rows = [r] ∧ g.rows j.decl.name = some j.decl ∧ DenotesRow out j.decl r) :
      ∃ r, entry.rows = [r] ∧ g.rows j.decl.name = some j.decl ∧
        DenotesRow { out with jobs := jobs } j.decl r := by
    obtain ⟨r, hr, hit, read⟩ := read
    exact ⟨r, hr, hit, read.mono grow⟩
  have keepBody (j : parse.Job) (d : Model.Decl) (read : JobBodyMatches out j d) :
      JobBodyMatches { out with jobs := jobs } j d := by
    cases d
    case' «axiom» sig flag => cases flag
    case' definition sig v h sf => cases sf
    case' «opaque» sig v flag => cases flag
    all_goals
      first
      | exact read
      | obtain ⟨root, eq, body, flag⟩ := read
        exact ⟨root, eq, body.mono grow, flag⟩
  refine ⟨?_, ?_, ?_, lengthEq, ?_⟩
  · intro j member
    change j ∈ jobs.val at member
    rw [append, List.mem_append, List.mem_singleton] at member
    rcases member with mem | rfl
    · exact keepJob j (old.jobs j mem)
    · exact keepJob _ new
  · intro j mem j' mem' same
    change j ∈ jobs.val at mem
    change j' ∈ jobs.val at mem'
    simp only [append, List.mem_append, List.mem_singleton] at mem mem'
    rcases mem with mem | rfl <;> rcases mem' with mem' | rfl
    · exact old.gens j mem j' mem' same
    · exact sameOld j mem same
    · exact (sameOld j' mem' same.symm).symm
    · rfl
  · intro j mem same
    change j ∈ jobs.val at mem
    simp only [append, List.mem_append, List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact old.gensCached j mem same
    · exact sameCached same
  · intro i hi
    change i < jobs.val.length at hi
    by_cases h : i < out.jobs.val.length
    · have hOld : i < (deferredIndices k.entries).length := lenOld ▸ h
      let index := (deferredIndices k.entries)[i]'hOld
      have idxRoom : index < k.entries.length := deferred_index_bound (List.getElem_mem hOld)
      have jobEq : jobs.val[i]'hi = out.jobs.val[i]'h := by
        simp only [append, List.getElem_append_left h]
      have prevEq : (deferredIndices prev)[i]'(old.model.lenEq ▸ h) = index := by simp [index, ixPrev]
      have nextEq : (deferredIndices next)[i]'(lengthEq ▸ hi) = index := by simp [index, ixNext, List.getElem_append_left hOld]
      obtain ⟨entry, atEntry, checked, den, oldBody, oldMentions, oldSpec, oldSpelled,
        oldNatC, oldBoolC, oldNatL, oldStrL⟩ := old.model.entries i h
      change prev[(deferredIndices prev)[i]'(old.model.lenEq ▸ h)]? = some entry at atEntry
      rw [prevEq, List.getElem?_append_left idxRoom] at atEntry
      have prefixP : prev.take index = k.entries.take index :=
        List.take_append_of_le_length (Nat.le_of_lt idxRoom)
      have prefixN : next.take index = k.entries.take index :=
        List.take_append_of_le_length (Nat.le_of_lt idxRoom)
      have oldEq : (deferredIndices prev)[i]'(old.model.lenEq ▸ h) = index := prevEq
      change _ at oldMentions oldSpec oldNatC oldBoolC oldNatL oldStrL
      rw [oldEq, prefixP] at oldMentions oldSpec oldNatC oldBoolC oldNatL oldStrL
      change ∃ ent, next[(deferredIndices next)[i]'(lengthEq ▸ hi)]? = some ent ∧ _
      rw [nextEq, List.getElem?_append_left idxRoom]
      refine ⟨entry, atEntry, checked, ?_, ?_, ?_, ?_, ?_,
        prefixN.symm ▸ oldNatC, prefixN.symm ▸ oldBoolC, prefixN.symm ▸ oldNatL, prefixN.symm ▸ oldStrL⟩
      · rw [jobEq]
        exact keepRow _ _ den
      · rw [jobEq]
        exact keepBody _ _ oldBody
      · rw [prefixN]
        exact oldMentions
      · rw [jobEq, prefixN]
        exact oldSpec
      · rw [jobEq]
        exact oldSpelled
    · have endAt : i = out.jobs.val.length := by
        rw [append, List.length_append, List.length_singleton] at hi
        omega
      subst i
      have jobEq : jobs.val[out.jobs.val.length]'hi = job := by
        simp [append, List.getElem_append_right (Nat.le_refl _)]
      have nextEq : (deferredIndices next)[out.jobs.val.length]'(lengthEq ▸ hi) = k.entries.length := by
        simp [ixNext, lenOld, List.getElem_append_right (Nat.le_refl _)]
      change ∃ ent, next[(deferredIndices next)[out.jobs.val.length]'(lengthEq ▸ hi)]? = some ent ∧ _
      rw [nextEq]
      have takeBefore : next.take k.entries.length = k.entries :=
        (List.take_append_of_le_length (Nat.le_refl _)).trans List.take_length
      refine ⟨e, ?_, unchecked, ?_, ?_, ?_, ?_, ?_,
        takeBefore.symm ▸ hNatC, takeBefore.symm ▸ hBoolC, takeBefore.symm ▸ hNatL, takeBefore.symm ▸ hStrL⟩
      · simp [next]
      · rw [jobEq]
        exact keepRow _ _ jobRow
      · rw [jobEq]
        exact keepBody _ _ body
      · rw [takeBefore]
        exact mentions
      · rw [jobEq, takeBefore]
        exact spec
      · rw [jobEq]
        exact spelled

private theorem install_deferred_single {s out : parse.Input} {jobs : alloc.vec.Vec parse.Job}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {row : Model.Row} {entry : Model.Entry} {job : parse.Job}
    (hrep : Rep s k g ctr) (call : parse.Input.insert_decl s d = .ok (.Ok (), out))
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (ordinary : plainKind d.kind) (admissible : RowOK s.t s.env d)
    (denotes : DenotesRow s d row) (one : entry.rows = [row]) (waiting : entry.checked = false)
    (identity : DeclIdentityOK s (k.entries ++ [entry])
      (Function.update (fun _ => none) d.name (some d)))
    (strSafe : row.safe = true → Model.RowHasStrTree row →
      ∀ nm ∈ Model.strLitNames, nm ∈ (Model.logical k.entries).map (·.name))
    (append : jobs.val = out.jobs.val ++ [job])
    (isDecl : job.decl = d) (context : job.context = s.context)
    (safe : d.unsafe_ = false ∧ d.«partial» = false) (params : d.params.val.Nodup)
    (closed : TermClosed s.t d.ty ∧ ∀ e ∈ job.value.toList, TermClosed s.t e)
    (jobBody : JobBodyMatches s job entry.decl)
    (mentions : ∀ n ∈ entry.decl.mentions, n ∈ (Model.allRows k.entries).map (·.name))
    (spec : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env job.context text = Result.ok (some h) →
        ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text ∧
          nm ∈ (Model.allRows k.entries).map (·.name))
    (spelled : ∀ nm, nm ∈ Model.fixedNames → (nm ∈ entry.spelled ↔
      ∃ text h, SpellingText text ∧ synthetic.resolve s.env job.context text = Result.ok (some h) ∧
        DenotesName s h nm))
    (hNatC : (`Nat ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Nat) →
      (`Nat.zero ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Nat.zero) ∧
      (`Nat.succ ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Nat.succ))
    (hBoolC : (`Bool ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Bool) →
      (`Bool.true ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Bool.true) ∧
      (`Bool.false ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = `Bool.false))
    (hNatL : ((∃ r ∈ Model.cone entry.spelled k.entries entry.decl entry.rows, Model.RowHasNatTree r) ∨
        Model.DeclHasNatTree entry.decl) →
      ∀ sp ∈ Model.natLitNames, sp ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = sp)
    (hStrL : ((∃ r ∈ Model.cone entry.spelled k.entries entry.decl entry.rows, Model.RowHasStrTree r) ∨
        Model.DeclHasStrTree entry.decl) →
      ∀ sp ∈ Model.strLitNames, sp ∈ entry.spelled ∧ ∃ r ∈ Model.logical k.entries, r.name = sp)
    (captured : EnvOK s.t s.env job.context g.rows)
    (hdc' : DeclsClosed out.t out.env) :
    ArenasExtend s { out with jobs := jobs } ∧
      Rep { out with jobs := jobs } { k with entries := k.entries ++ [entry] }
        { g with rows := Function.update g.rows d.name (some d) } ctr := by
  obtain ⟨failed, ready, oldPhys, oldRows, marks, caches, oldJobs⟩ := hrep
  obtain ⟨newPhys, grow, fresh⟩ :=
    install_phys_frame oldPhys namesOK handlesOK (fun _ => ordinary) (fun q eq => by rw [eq] at ordinary; exact ordinary.elim) admissible call
  obtain ⟨record, progress⟩ := insert_decl_frame call
  have ins := insert_decl_env call
  obtain ⟨_, _, names, _, keys, _⟩ := env_insert_rows oldPhys.core.envRows ins
  have terms : out.t = s.t := by rw [record]
  have atJobs : out.jobs = s.jobs := by rw [record]
  have failed' : out.transaction_failed = false := by rw [record]; exact failed
  let final : parse.Input := { out with jobs := jobs }
  let rows' := { g with rows := Function.update g.rows d.name (some d) }
  let k' := { k with entries := k.entries ++ [entry] }
  have covered : ∀ j ∈ jobs.val, j ∈ s.jobs.val ∨ j.context = s.context := by
    intro j member
    rw [append, atJobs, List.mem_append, List.mem_singleton] at member
    exact member.imp id (fun (eq : j = job) => eq.symm ▸ context)
  have noBlock : ¬ (isInductiveKind d.kind ∨ isConstructorKind d.kind) := by
    cases kind : d.kind <;> simp only [kind, plainKind, isInductiveKind, isConstructorKind, or_false,
      not_false_eq_true] at ordinary ⊢
  have nextRows := rep_rows_insert_single oldRows grow newPhys.core.envRows fresh (denotes.mono grow) one
    noBlock (identity.of_arenasExtend grow) strSafe
  have nextMarks := install_marks_frame marks oldPhys.core.envRows call entry
  have nextCaches := install_caches_jobs_frame oldPhys marks.views caches newPhys grow call jobs covered hdc'
  have prefixJobs := install_keeps_jobs (e := { entry with checked := true })
    oldPhys oldJobs rfl admissible grow call
  have back : ArenasExtend out s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [terms]; exact Layered.Check.TermsPrefix.refl _
    · rw [NamesPrefix, names, keys]; exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    · rw [terms]; exact TermArenasExtend.refl _
    · rw [terms]; exact ArenaExtends.refl _
    · rw [names]; exact ArenaExtends.refl _
    · rw [keys]; exact ArenaExtends.refl _
  have dead : job.context.live = false := context.symm ▸ caches.cached.2.1
  have closed' : TermClosed out.t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed out.t e := by
    rw [terms, isDecl]
    exact closed
  have rowLookup : rows'.rows job.decl.name = some job.decl := by
    rw [isDecl]
    exact Function.update_self _ _ _
  have jobGood : JobOK out rows'.rows job := by
    refine ⟨rowLookup, isDecl.symm ▸ safe, isDecl.symm ▸ params,
      ⟨dead, Nat.le_trans (context.symm ▸ caches.cached.2.2.1) progress.1⟩,
      ?_, terms.symm ▸ captured.insert ins admissible, closed'⟩
    have oldKnown : KnownResolutions s.env job.context job.context.known := context.symm ▸ caches.cached.1
    intro i text key hs hm
    rw [resolve_nonlive_env dead text (ev := s.env)]
    exact oldKnown i text key hs hm
  have body' : JobBodyMatches out job entry.decl := by
    cases decl : entry.decl <;> rw [decl] at jobBody
    case' «axiom» sig flag => cases flag
    case' definition sig v h sf => cases sf
    case' «opaque» sig v flag => cases flag
    all_goals
      first
      | exact jobBody
      | obtain ⟨root, eq, body, flag⟩ := jobBody
        exact ⟨root, eq, body.mono grow, flag⟩
  have spec' (text : Str) (fixed : SpellingText text) (h : U32)
      (hr : synthetic.resolve out.env job.context text = Result.ok (some h)) :
      ∃ nm, DenotesName out h nm ∧ arenaCell out.env.names h.val = some text ∧
        nm ∈ (Model.allRows k.entries).map (·.name) := by
    rw [resolve_nonlive_env dead text (ev := s.env)] at hr
    obtain ⟨nm, den, atCell, mem⟩ := spec text fixed h hr
    exact ⟨nm, den.mono grow, names ▸ atCell, mem⟩
  have spelled' (nm : Model.Name) (hfix : nm ∈ Model.fixedNames) : nm ∈ entry.spelled ↔
      ∃ text h, SpellingText text ∧ synthetic.resolve out.env job.context text = Result.ok (some h) ∧
        DenotesName out h nm :=
    (spelled nm hfix).trans ⟨fun ⟨text, h, read, slot, den⟩ =>
      ⟨text, h, read, (resolve_nonlive_env dead text).trans slot, den.mono grow⟩,
      fun ⟨text, h, read, slot, den⟩ =>
        ⟨text, h, read, (resolve_nonlive_env dead text).symm.trans slot, den.mono back⟩⟩
  have jobRows : ∃ r, entry.rows = [r] ∧ rows'.rows job.decl.name = some job.decl ∧
      DenotesRow out job.decl r := ⟨row, one, rowLookup, isDecl.symm ▸ denotes.mono grow⟩
  have sameOld (j : parse.Job) (mem : j ∈ out.jobs.val)
      (same : j.context.generation = job.context.generation) : j.context = job.context := by
    rw [context] at same ⊢
    exact oldJobs.gensCached j (atJobs ▸ mem) same
  have sameCached (same : job.context.generation = out.context.generation) : job.context = out.context := by
    rcases progress.2 with keepContext | freshContext
    · exact context.trans keepContext.symm
    · have bound : job.context.generation.val ≤ s.generations.val := context.symm ▸ caches.cached.2.2.1
      rw [same] at bound
      exact (not_lt_of_ge bound freshContext).elim
  have nextJobs := deferred_jobs_append prefixJobs waiting append sameOld sameCached
    jobGood jobRows body' mentions spec' spelled' hNatC hBoolC hNatL hStrL
  have jobsGrow : ArenasExtend out final := ArenasExtend.refl out
  have finalPhys : RepPhys final rows'.rows := by
    obtain ⟨core, partialShape, live⟩ := newPhys
    obtain ⟨table, named, terms, termNm, envNm, handles, quot, unpacked, freshBase, compact, lease, tail, hints⟩ := core
    exact ⟨⟨table, named, terms, termNm, envNm, handles, quot, unpacked, freshBase, compact, lease, tail, hints⟩,
      partialShape, live⟩
  have finalMarks : RepMarks final k' rows' ctr := by
    obtain ⟨mark, views, reads, tx, parent, owners, journals, termPrefix, namePrefix, undo, outermost,
      desc, outerUndo, const, source⟩ := nextMarks
    exact ⟨mark, views.congr rfl rfl, reads, tx, parent, owners, journals, termPrefix, namePrefix,
      undo, outermost, desc, outerUndo, const, source⟩
  exact ⟨grow.trans jobsGrow, failed', ready, finalPhys, nextRows.of_arenasExtend jobsGrow nextRows.envRows,
    finalMarks, nextCaches, nextJobs⟩

theorem qs_named_const {t₀ : term.Terms} {ck ck' : check.Checker} {text : Str}
    {levels : Slice U32} {out : U32} {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))}
    (pre : QS t₀ ck.en.t ck.en.locals rs vs)
    (run : check.Checker.named_const ck text levels = .ok (.Ok out, ck')) :
    ∃ key, synthetic.resolve ck.en.env ck.en.context text = .ok (some key) ∧
      ck'.en.locals = ck.en.locals ∧ Grown ck ck' ∧ QS t₀ ck'.en.t ck'.en.locals ((out, .const key levels.val) :: rs) vs := by
  unfold check.Checker.named_const at run
  obtain ⟨r, require, run⟩ := bind_eq_ok run
  cases r with
  | Err err => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok key =>
    obtain ⟨r, _, run⟩ := bind_eq_ok run
    cases r with
    | Err err => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok row =>
      obtain ⟨⟨root, t⟩, make, run⟩ := bind_eq_ok run
      obtain ⟨answer, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      cases core.result.Result.Ok.inj answer
      refine ⟨key, ?_, rfl, (Grown.refl ck).withT t, qs_constant pre make⟩
      unfold synthetic.require at require
      obtain ⟨o, resolve, require⟩ := bind_eq_ok require
      cases o with
      | none =>
        unfold core.option.Option.ok_or_else at require
        unwind require
        cases Result.ok_injective require
      | some kept => cases core.result.Result.Ok.inj (Result.ok_injective require); exact resolve

theorem grown_resolution {ck ck' : check.Checker} (h : Grown ck ck') (text : Str) :
    synthetic.resolve ck'.en.env ck'.en.context text = synthetic.resolve ck.en.env ck.en.context text := by
  obtain ⟨_, _, _, _, rfl, _⟩ := h
  rfl

theorem succ_is_level {a b : term.Terms} {u v : U32}
    (h : term.Terms.succ a u = .ok (v, b)) : term.Terms.level a (.Succ u) = .ok (v, b) := by
  simpa only [term.Terms.succ, term.Universes.succ, term.Terms.level] using h

private def propextRaw (iff eq one : U32) : RawTerm :=
  .pi (.sort 0#u32) (.pi (.sort 0#u32)
    (.pi (.app (.app (.const iff List.nil) (.bound 1)) (.bound 0))
      (.app (.app (.app (.const eq ([one])) (.sort 0#u32)) (.bound 2)) (.bound 1))))

private def choiceRaw (nonempty u : U32) : RawTerm :=
  .pi (.sort u) (.pi (.app (.const nonempty ([u])) (.bound 0)) (.bound 1))

private def quotSoundRaw (quot mk eq u : U32) : RawTerm :=
  .pi (.sort u)
    (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort 0#u32)))
      (.pi (.bound 1) (.pi (.bound 2)
        (.pi (.app (.app (.bound 2) (.bound 1)) (.bound 0))
          (.app
            (.app
              (.app (.const eq ([u])) (.app (.app (.const quot ([u])) (.bound 4)) (.bound 3)))
              (.app (.app (.app (.const mk ([u])) (.bound 4)) (.bound 3)) (.bound 2)))
            (.app (.app (.app (.const mk ([u])) (.bound 4)) (.bound 3)) (.bound 1)))))))

theorem literal_branch {α : Type} {a b : String} (k : Bool → Result α)
    (ha : a.toByteArray.size ≤ U32.max) (hb : b.toByteArray.size ≤ U32.max) :
    (Aeneas.Std.bind (Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b)) k) = k (decide (a = b)) := by
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff ha hb, bind_ok]

private theorem expected_trust_raw {ck ck' : check.Checker} {u out : U32}
    (phys : TermsPhysOK ck.en.t)
    (run : builtins.expected_type ck (toStr "Lean.trustCompiler") u = .ok (.Ok out, ck')) :
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
    ∃ key, synthetic.resolve ck.en.env ck.en.context (toStr "True") = .ok (some key) ∧
      RawTermDenotes (termCell ck'.en.t.scope) out (.const key List.nil) := by
  unfold builtins.expected_type at run
  obtain ⟨⟨one, t⟩, hsucc, run⟩ := bind_eq_ok run
  obtain ⟨⟨prop, t1⟩, hprop, run⟩ := bind_eq_ok run
  obtain ⟨⟨type_, t2⟩, htype, run⟩ := bind_eq_ok run
  obtain ⟨⟨sort_u, t3⟩, hsort, run⟩ := bind_eq_ok run
  obtain ⟨shape, store, _, _, _, _⟩ := terms_level_ok phys.store phys.levels phys.inst (succ_is_level hsucc)
  have start : QS t t ck.en.locals List.nil List.nil :=
    ⟨store, by simp, by simp, TermArenasExtend.refl _, ScopeOnly.refl _⟩
  have q1 := qs_node start (n := .Sort 0#u32) (r := .sort 0#u32) rfl hprop
  have q2 := qs_node q1 (n := .Sort one) (r := .sort one) rfl htype
  have q3 := qs_node q2 (n := .Sort u) (r := .sort u) rfl hsort
  simp (disch := (rw [U32.max_eq]; decide)) only
    [↓literal_branch, ↓bind_ok, bind_ok, lift, decide_eq_true_eq, String.reduceEq, ↓reduceIte, massert] at run
  peel run as ⟨step, call⟩
  obtain ⟨res, finish⟩ := step
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
  obtain ⟨eqOut, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  cases eqOut
  obtain ⟨key, resolve, _, _, next⟩ := qs_named_const (ck := { ck with en := { ck.en with t := t3 } }) q3 call
  have tScope : t.scope = ck.en.t.scope := by rw [shape]
  exact ⟨next.ok, tScope ▸ next.ext, key, resolve, next.raws _ (List.Mem.head _)⟩

private theorem expected_choice_raw {ck ck' : check.Checker} {u out : U32}
    (phys : TermsPhysOK ck.en.t)
    (run : builtins.expected_type ck (toStr "Classical.choice") u = .ok (.Ok out, ck')) :
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
    ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
    ∃ key, synthetic.resolve ck.en.env ck.en.context (toStr "Nonempty") = .ok (some key) ∧
      RawTermDenotes (termCell ck'.en.t.scope) out (choiceRaw key u) := by
  unfold builtins.expected_type at run
  obtain ⟨⟨one, t⟩, hsucc, run⟩ := bind_eq_ok run
  obtain ⟨⟨prop, t1⟩, hprop, run⟩ := bind_eq_ok run
  obtain ⟨⟨type_, t2⟩, htype, run⟩ := bind_eq_ok run
  obtain ⟨⟨sort_u, t3⟩, hsort, run⟩ := bind_eq_ok run
  obtain ⟨shape, store, _, _, levels, _⟩ := terms_level_ok phys.store phys.levels phys.inst (succ_is_level hsucc)
  have tScope : t.scope = ck.en.t.scope := by rw [shape]
  have start : QS t t ck.en.locals List.nil List.nil :=
    ⟨store, by simp, by simp, TermArenasExtend.refl _, ScopeOnly.refl _⟩
  have q1 := qs_node start (n := .Sort 0#u32) (r := .sort 0#u32) rfl hprop
  have q2 := qs_node q1 (n := .Sort one) (r := .sort one) rfl htype
  have q3 := qs_node q2 (n := .Sort u) (r := .sort u) rfl hsort
  simp (disch := (rw [U32.max_eq]; decide)) only
    [↓literal_branch, ↓bind_ok, bind_ok, lift, decide_eq_true_eq, String.reduceEq, ↓reduceIte] at run
  peel run as ⟨stepA, mkA⟩
  obtain ⟨a, aCk⟩ := stepA
  obtain ⟨ar, atA, lenA, qa, ga, _⟩ := qs_local (ck := { ck with en := { ck.en with t := t3 } }) q3 (by qmem) mkA
  peel run as ⟨stepNe, mkNe⟩
  obtain ⟨neResult, neCk⟩ := stepNe
  cases neResult with
  | Err err => unwind run; cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok ne =>
    obtain ⟨nk, neResolve, neLocals, gn, qn⟩ := qs_named_const qa mkNe
    peel run as ⟨stepApp, mkApp⟩
    obtain ⟨app, appT⟩ := stepApp
    have qapp := qs_app qn (by qmem) (by qmem) mkApp
    peel run as ⟨stepH, mkH⟩
    obtain ⟨h, hCk⟩ := stepH
    obtain ⟨hr, atH, _, qh, _, _⟩ := qs_local (ck := { neCk with en := { neCk.en with t := appT } }) qapp (by qmem) mkH
    peel run as ⟨stepB, mkB⟩
    obtain ⟨ret, endCk⟩ := stepB
    obtain ⟨_, qb, _, _⟩ := qs_bind (ck := hCk) (xs := [(ar, .sort u), (hr, .app (.const nk ([u])) (.free ar))])
      qh (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil))
      (by simp) (by qmem) mkB
    simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
    obtain ⟨eqOut, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    cases core.result.Result.Ok.inj eqOut
    have atH' : hr.val = neCk.en.locals.val.length := atH
    rw [neLocals, lenA] at atH'
    refine ⟨qb.ok, tScope ▸ qb.ext, ?_, nk, (grown_resolution ga _).symm ▸ neResolve, ?_⟩
    · have eq : endCk.en.t.u = t.u := by rw [qb.scope]
      rw [eq]; exact levels
    · have read := qb.raws _ (List.Mem.head _)
      unfold choiceRaw
      simp (disch := omega) only [bindRaw, binderRaw, List.foldr, RawTerm.close,
        u32_eq_false, eq_self, ↓reduceIte, Nat.reduceAdd] at read
      exact read

private theorem expected_propext_raw {ck ck' : check.Checker} {u out : U32}
    (phys : TermsPhysOK ck.en.t)
    (run : builtins.expected_type ck (toStr "propext") u = .ok (.Ok out, ck')) :
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
    ∃ iffK eqK one,
      synthetic.resolve ck.en.env ck.en.context (toStr "Iff") = .ok (some iffK) ∧
      synthetic.resolve ck.en.env ck.en.context (toStr "Eq") = .ok (some eqK) ∧
      arenaCell ck'.en.t.u.levels one.val = some (.Succ 0#u32) ∧
      arenaCell ck'.en.t.u.levels 0 = some .Zero ∧
      RawTermDenotes (termCell ck'.en.t.scope) out (propextRaw iffK eqK one) := by
  unfold builtins.expected_type at run
  obtain ⟨⟨one, t⟩, hsucc, run⟩ := bind_eq_ok run
  obtain ⟨⟨prop, t1⟩, hprop, run⟩ := bind_eq_ok run
  obtain ⟨⟨type_, t2⟩, htype, run⟩ := bind_eq_ok run
  obtain ⟨⟨sort_u, t3⟩, hsort, run⟩ := bind_eq_ok run
  obtain ⟨shape, store, levels, _, _, atOne⟩ := terms_level_ok phys.store phys.levels phys.inst (succ_is_level hsucc)
  have tScope : t.scope = ck.en.t.scope := by rw [shape]
  have start : QS t t ck.en.locals List.nil List.nil :=
    ⟨store, by simp, by simp, TermArenasExtend.refl _, ScopeOnly.refl _⟩
  have q1 := qs_node start (n := .Sort 0#u32) rfl hprop
  have q2 := qs_node q1 (n := .Sort one) rfl htype
  have q3 := qs_node q2 (n := .Sort u) rfl hsort
  simp (disch := (rw [U32.max_eq]; decide)) only
    [↓literal_branch, ↓bind_ok, bind_ok, lift, decide_eq_true_eq, String.reduceEq, ↓reduceIte] at run
  peel run as ⟨stepA, mkA⟩
  obtain ⟨a, aCk⟩ := stepA
  obtain ⟨ar, atA, lenA, qa, ga, _⟩ := qs_local (ck := { ck with en := { ck.en with t := t3 } }) q3 (by qmem) mkA
  peel run as ⟨stepB, mkB⟩
  obtain ⟨b, bCk⟩ := stepB
  obtain ⟨br, atB, lenB, qb, gb, _⟩ := qs_local qa (by qmem) mkB
  peel run as ⟨stepIff, mkIff⟩
  obtain ⟨iffResult, iffCk⟩ := stepIff
  cases iffResult with
  | Err err => unwind run; cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok iffF =>
    obtain ⟨ik, iffRes, iffLocals, gi, qi⟩ := qs_named_const qb mkIff
    peel run as ⟨stepIffApp, mkIffApp⟩
    obtain ⟨iffApp, iffT⟩ := stepIffApp
    have qif := qs_apps qi (by qmem)
      (ras := [.free ar, .free br]) (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) mkIffApp
    peel run as ⟨stepH, mkH⟩
    obtain ⟨h, hCk⟩ := stepH
    obtain ⟨hr, atH, _, qh, gh, _⟩ := qs_local (ck := { iffCk with en := { iffCk.en with t := iffT } }) qif (by qmem) mkH
    peel run as ⟨stepEq, mkEq⟩
    obtain ⟨eqResult, eqCk⟩ := stepEq
    cases eqResult with
    | Err err => unwind run; cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok eqF =>
      obtain ⟨ek, eqRes, _, ge, qe⟩ := qs_named_const qh mkEq
      peel run as ⟨stepEqApp, mkEqApp⟩
      obtain ⟨eqApp, eqT⟩ := stepEqApp
      have qeq := qs_apps qe (by qmem) (ras := [.sort 0#u32, .free ar, .free br])
        (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) mkEqApp
      peel run as ⟨stepBind, mkBind⟩
      obtain ⟨ret, endCk⟩ := stepBind
      obtain ⟨_, qEnd, _, _⟩ := qs_bind (ck := { eqCk with en := { eqCk.en with t := eqT } })
        (xs := [(ar, .sort 0#u32), (br, .sort 0#u32),
          (hr, .app (.app (.const ik List.nil) (.free ar)) (.free br))])
        qeq (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil)))
        (by simp) (by qmem) mkBind
      simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at run
      obtain ⟨answer, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      cases core.result.Result.Ok.inj answer
      have e : endCk.en.t.u = t.u := by rw [qEnd.scope]
      have atH' : hr.val = iffCk.en.locals.val.length := atH
      rw [iffLocals, lenB, lenA] at atH'
      rw [lenA] at atB
      refine ⟨qEnd.ok, tScope ▸ qEnd.ext, ik, ek, one, ?_, ?_, e ▸ atOne, e ▸ levels.zeroAt0, ?_⟩
      · exact (grown_resolution (ga.trans gb) _).symm ▸ iffRes
      · have ge' := (((ga.trans gb).trans gi).withT iffT).trans gh
        exact (grown_resolution ge' _).symm ▸ eqRes
      · have read := qEnd.raws _ (List.Mem.head _)
        unfold propextRaw
        simp (disch := omega) only [bindRaw, binderRaw, List.foldr, List.foldl, RawTerm.close,
          u32_eq_false, eq_self, ↓reduceIte, Nat.reduceAdd, to_slice_make_val] at read
        exact read

private noncomputable def quotSoundConclusion (ck6 : check.Checker) (u a x y relation h : U32) :
    Result (term.Terms ⊕ (core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)) := do
  let us := (Array.make 1#usize ([u])).to_slice
  let (r, ck7) ← ck6.named_const (toStr "Quot") us
  match r with
  | .Ok val =>
    let (q, t5) ← ck7.en.t.apps val (Array.make 2#usize ([a, relation])).to_slice
    let (r1, ck8) ← check.Checker.named_const { ck7 with en := { ck7.en with t := t5 } } (toStr "Quot.mk") us
    match r1 with
    | .Ok mk =>
      let (qx, t6) ← ck8.en.t.apps mk (Array.make 3#usize ([a, relation, x])).to_slice
      let (qy, t7) ← t6.apps mk (Array.make 3#usize ([a, relation, y])).to_slice
      let (r2, ck9) ← check.Checker.named_const { ck8 with en := { ck8.en with t := t7 } } (toStr "Eq") us
      match r2 with
      | .Ok eq =>
        let (body, t8) ← ck9.en.t.apps eq (Array.make 3#usize ([q, qx, qy])).to_slice
        let (ret, ck10) ← check.Checker.bind { ck9 with en := { ck9.en with t := t8 } }
          (Array.make 5#usize ([a, relation, x, y, h])).to_slice body false
        Result.ok (.inr (.Ok ret, ck10))
      | .Err _ => Result.ok (.inr (r2, ck9))
    | .Err _ => Result.ok (.inr (r1, ck8))
  | .Err _ => Result.ok (.inr (r, ck7))

private noncomputable def quotSoundBody (ck : check.Checker) (prop sort_u u : U32) :
    Result (term.Terms ⊕ (core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)) := do
  let (a, ck1) ← ck.local sort_u none none
  let (x, ck2) ← ck1.local a none none
  let (y, ck3) ← ck2.local a none none
  let xy := (Array.make 2#usize ([x, y])).to_slice
  let (ty, ck4) ← ck3.bind xy prop false
  let (relation, ck5) ← ck4.local ty none none
  let (rxy, t4) ← ck5.en.t.apps relation xy
  let (h, ck6) ← check.Checker.local { ck5 with en := { ck5.en with t := t4 } } rxy none none
  quotSoundConclusion ck6 u a x y relation h

private theorem expected_quot_selected {ck ck' : check.Checker} {u out : U32}
    (run : builtins.expected_type ck (toStr "Quot.sound") u = .ok (.Ok out, ck')) :
    ∃ one t prop t1 type_ t2 sort_u t3 result,
      ck.en.t.succ 0#u32 = .ok (one, t) ∧ t.node (.Sort 0#u32) = .ok (prop, t1) ∧
      t1.node (.Sort one) = .ok (type_, t2) ∧ t2.node (.Sort u) = .ok (sort_u, t3) ∧
      quotSoundBody { ck with en := { ck.en with t := t3 } } prop sort_u u = .ok result ∧
      ∀ {p}, Result.ok (.inr p) = .ok result → p = (.Ok out, ck') := by
  unfold builtins.expected_type at run
  obtain ⟨⟨one, t⟩, hsucc, run⟩ := bind_eq_ok run
  obtain ⟨⟨prop, t1⟩, hprop, run⟩ := bind_eq_ok run
  obtain ⟨⟨type_, t2⟩, htype, run⟩ := bind_eq_ok run
  obtain ⟨⟨sort_u, t3⟩, hsort, run⟩ := bind_eq_ok run
  simp (disch := (rw [U32.max_eq]; decide)) only
    [↓literal_branch, ↓bind_ok, bind_ok, lift, decide_eq_true_eq, String.reduceEq, ↓reduceIte] at run
  obtain ⟨s0, run, z0⟩ := bind_eq_ok run
  obtain ⟨s1, run, z1⟩ := bind_eq_ok run
  obtain ⟨s2, run, z2⟩ := bind_eq_ok run
  obtain ⟨s3, run, z3⟩ := bind_eq_ok run
  have finish {p} (h : Result.ok (.inr p) = .ok s3) : p = (.Ok out, ck') := by
    obtain rfl := Result.ok_injective h
    obtain rfl := Result.ok_injective z3
    obtain rfl := Result.ok_injective z2
    obtain rfl := Result.ok_injective z1
    exact Result.ok_injective z0
  exact ⟨_, _, _, _, _, _, _, _, _, hsucc, hprop, htype, hsort, run, @finish⟩

private theorem quotSoundConclusion_raw {hCk ck' : check.Checker} {t : term.Terms}
    {u a x y relation h rxy relationType ar xr yr rr hr out : U32} {rs : List (U32 × RawTerm)} {n : Nat}
    (qh : QS t hCk.en.t hCk.en.locals
      ((h, .free hr) :: (rxy, .app (.app (.free rr) (.free xr)) (.free yr)) :: (relation, .free rr) ::
        (relationType, bindRaw false ([(xr, .free ar), (yr, .free ar)]) (.sort 0#u32)) ::
        (y, .free yr) :: (x, .free xr) :: (a, .free ar) :: rs)
      ([(h, hr, .app (.app (.free rr) (.free xr)) (.free yr)),
       (relation, rr, bindRaw false ([(xr, .free ar), (yr, .free ar)]) (.sort 0#u32)),
       (y, yr, .free ar), (x, xr, .free ar), (a, ar, .sort u)]))
    (atA : ar.val = n) (atX : xr.val = n + 1) (atY : yr.val = n + 2)
    (atR : rr.val = n + 3) (atH : hr.val = n + 4)
    {result} (run : quotSoundConclusion hCk u a x y relation h = .ok result)
    (finish : ∀ {p}, Result.ok (.inr p) = .ok result → p = (.Ok out, ck')) :
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend t.scope ck'.en.t.scope ∧
    ck'.en.t.u = t.u ∧
    ∃ quot mk eq,
      synthetic.resolve hCk.en.env hCk.en.context (toStr "Quot") = .ok (some quot) ∧
      synthetic.resolve hCk.en.env hCk.en.context (toStr "Quot.mk") = .ok (some mk) ∧
      synthetic.resolve hCk.en.env hCk.en.context (toStr "Eq") = .ok (some eq) ∧
      RawTermDenotes (termCell ck'.en.t.scope) out (quotSoundRaw quot mk eq u) := by
  unfold quotSoundConclusion at run
  peel run as ⟨stepQuot, mkQuot⟩
  obtain ⟨quotResult, quotCk⟩ := stepQuot
  cases quotResult with
  | Err err => cases (Prod.mk.inj (finish run)).1
  | Ok quot =>
    obtain ⟨qk, qRes, _, gq, qq⟩ := qs_named_const qh mkQuot
    peel run as ⟨stepQuotApp, mkQuotApp⟩
    obtain ⟨quotApp, quotT⟩ := stepQuotApp
    have qquot := qs_apps qq (by qmem) (ras := [.free ar, .free rr])
      (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) mkQuotApp
    peel run as ⟨stepMk, mkMk⟩
    obtain ⟨mkResult, mkCk⟩ := stepMk
    cases mkResult with
    | Err err => cases (Prod.mk.inj (finish run)).1
    | Ok mk =>
      obtain ⟨mkKey, mkRes, _, gm, qm⟩ := qs_named_const (ck := { quotCk with en := { quotCk.en with t := quotT } }) qquot mkMk
      peel run as ⟨stepMkX, mkMkX⟩
      obtain ⟨mkXApp, mkXT⟩ := stepMkX
      have qmkx := qs_apps qm (by qmem) (ras := [.free ar, .free rr, .free xr])
        (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) mkMkX
      peel run as ⟨stepMkY, mkMkY⟩
      obtain ⟨mkYApp, mkYT⟩ := stepMkY
      have qmky := qs_apps qmkx (by qmem) (ras := [.free ar, .free rr, .free yr])
        (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) mkMkY
      peel run as ⟨stepEq, mkEq⟩
      obtain ⟨eqResult, eqCk⟩ := stepEq
      cases eqResult with
      | Err err => cases (Prod.mk.inj (finish run)).1
      | Ok eq =>
        obtain ⟨ek, eqRes, _, ge, qe⟩ := qs_named_const (ck := { mkCk with en := { mkCk.en with t := mkYT } }) qmky mkEq
        peel run as ⟨stepEqApp, mkEqApp⟩
        obtain ⟨eqApp, eqT⟩ := stepEqApp
        have qeq := qs_apps qe (by qmem)
          (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) mkEqApp
        peel run as ⟨stepBind, mkBind⟩
        obtain ⟨ret, endCk⟩ := stepBind
        let rt := bindRaw false ([(xr, .free ar), (yr, .free ar)]) (.sort 0#u32)
        obtain ⟨_, qEnd, _, _⟩ := qs_bind (ck := { eqCk with en := { eqCk.en with t := eqT } })
          (xs := [(ar, .sort u), (rr, rt),
            (xr, .free ar), (yr, .free ar), (hr, .app (.app (.free rr) (.free xr)) (.free yr))])
          qeq (by
            simp only [to_slice_make_val]
            exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil)))))
          (by simp) (by qmem) mkBind
        simp only [Aeneas.Std.uncurry_apply_pair] at run
        obtain ⟨answer, rfl⟩ := Prod.mk.inj (finish run)
        cases core.result.Result.Ok.inj answer
        refine ⟨qEnd.ok, qEnd.ext, by rw [qEnd.scope], qk, mkKey, ek, qRes, ?_, ?_, ?_⟩
        · exact (grown_resolution (gq.withT quotT) _).symm ▸ mkRes
        · exact (grown_resolution (((gq.withT quotT).trans gm).withT mkYT) _).symm ▸ eqRes
        · have read := qEnd.raws _ (List.Mem.head _)
          unfold quotSoundRaw
          simp (disch := omega) only [rt, bindRaw, binderRaw, List.foldr, List.foldl, RawTerm.close,
            u32_eq_false, eq_self, ↓reduceIte, Nat.reduceAdd, to_slice_make_val] at read
          exact read

private theorem expected_quot_sound_raw {ck ck' : check.Checker} {u out : U32}
    (phys : TermsPhysOK ck.en.t)
    (run : builtins.expected_type ck (toStr "Quot.sound") u = .ok (.Ok out, ck')) :
    StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
    ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
    arenaCell ck'.en.t.u.levels 0 = some .Zero ∧
    ∃ quot mk eq,
      synthetic.resolve ck.en.env ck.en.context (toStr "Quot") = .ok (some quot) ∧
      synthetic.resolve ck.en.env ck.en.context (toStr "Quot.mk") = .ok (some mk) ∧
      synthetic.resolve ck.en.env ck.en.context (toStr "Eq") = .ok (some eq) ∧
      RawTermDenotes (termCell ck'.en.t.scope) out (quotSoundRaw quot mk eq u) := by
  obtain ⟨one, t, prop, t1, type_, t2, sort_u, t3, result, hsucc, hprop, htype, hsort, run, finish⟩ :=
    expected_quot_selected run
  unfold quotSoundBody at run
  obtain ⟨shape, store, levelsWF, _, levels, _⟩ := terms_level_ok phys.store phys.levels phys.inst (succ_is_level hsucc)
  have tScope : t.scope = ck.en.t.scope := by rw [shape]
  have start : QS t t ck.en.locals List.nil List.nil :=
    ⟨store, by simp, by simp, TermArenasExtend.refl _, ScopeOnly.refl _⟩
  have q1 := qs_node start (n := .Sort 0#u32) rfl hprop
  have q2 := qs_node q1 (n := .Sort one) rfl htype
  have q3 := qs_node q2 (n := .Sort u) rfl hsort
  peel run as ⟨stepA, mkA⟩
  obtain ⟨a, aCk⟩ := stepA
  obtain ⟨ar, atA, lenA, qa, ga, _⟩ := qs_local (ck := { ck with en := { ck.en with t := t3 } }) q3 (by qmem) mkA
  peel run as ⟨stepX, mkX⟩
  obtain ⟨x, xCk⟩ := stepX
  obtain ⟨xr, atX, lenX, qx, gx, _⟩ := qs_local qa (by qmem) mkX
  peel run as ⟨stepY, mkY⟩
  obtain ⟨y, yCk⟩ := stepY
  obtain ⟨yr, atY, lenY, qy, gy, _⟩ := qs_local qx (by qmem) mkY
  peel run as ⟨stepRelTy, mkRelTy⟩
  obtain ⟨relationType, relationTypeCk⟩ := stepRelTy
  obtain ⟨relTyLocals, qrty, grty, _⟩ := qs_bind (ck := yCk)
    (xs := [(xr, .free ar), (yr, .free ar)]) qy
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil))
    (by simp) (by qmem) mkRelTy
  peel run as ⟨stepRel, mkRel⟩
  obtain ⟨relation, relationCk⟩ := stepRel
  obtain ⟨rr, atR, lenR, qr, gr, _⟩ := qs_local qrty (by qmem) mkRel
  peel run as ⟨stepRxy, mkRxy⟩
  obtain ⟨rxy, rxyT⟩ := stepRxy
  have qrxy := qs_apps qr (by qmem) (ras := [.free xr, .free yr])
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil)) mkRxy
  peel run as ⟨stepH, mkH⟩
  obtain ⟨h, hCk⟩ := stepH
  obtain ⟨hr, atH, _, qh, gh, _⟩ := qs_local (ck := { relationCk with en := { relationCk.en with t := rxyT } }) qrxy (by qmem) mkH
  have atH' : hr.val = relationCk.en.locals.val.length := atH
  rw [lenR, relTyLocals, lenY, lenX, lenA] at atH'
  rw [relTyLocals, lenY, lenX, lenA] at atR
  rw [lenX, lenA] at atY
  rw [lenA] at atX
  obtain ⟨okEnd, ext, ueq, qk, mkKey, ek, qRes, mkRes, eqRes, read⟩ :=
    quotSoundConclusion_raw (hCk := hCk) qh atA atX atY atR atH' run finish
  have g := ((((ga.trans gx).trans gy).trans grty).trans gr).withT rxyT |>.trans gh
  exact ⟨okEnd, tScope ▸ ext, ueq ▸ levels, ueq ▸ levelsWF.zeroAt0, qk, mkKey, ek,
    (grown_resolution g _).symm ▸ qRes, (grown_resolution g _).symm ▸ mkRes,
    (grown_resolution g _).symm ▸ eqRes, read⟩

abbrev ReservedReads (s : parse.Input) (raw : RawTerm) (tm : Model.Term) : Prop :=
  ∀ e, RawTermDenotes (termCell s.t.scope) e raw → DenotesTerm s e tm

theorem reserved_bound {s : parse.Input} {i : Nat} :
    ReservedReads s (.bound i) (.bound i) := by
  intro e h
  cases h with | bound read => exact .bound read

theorem reserved_sort {s : parse.Input} {u : U32} {v : Model.ULevel} (h : DenotesLevel s u v) :
    ReservedReads s (.sort u) (.sort v) := by
  intro e r
  cases r with | sort read => exact .sort read h

theorem reserved_const {s : parse.Input} {u : U32} {nm : Model.Name} {raw : List U32} {lev : List Model.ULevel}
    (n : DenotesName s u nm) (levels : List.Forall₂ (DenotesLevel s) raw lev) :
    ReservedReads s (.const u raw) (.const nm lev) := by
  intro e r
  cases r with | const read => exact .const read n levels

theorem reserved_pi {s : parse.Input} {a b : RawTerm} {x y : Model.Term}
    (ha : ReservedReads s a x) (hb : ReservedReads s b y) : ReservedReads s (.pi a b) (.pi x y) := by
  intro e r
  cases r with | pi read da db => exact .pi read (ha _ da) (hb _ db)

theorem reserved_app {s : parse.Input} {a b : RawTerm} {x y : Model.Term}
    (ha : ReservedReads s a x) (hb : ReservedReads s b y) : ReservedReads s (.app a b) (.app x y) := by
  intro e r
  cases r with | app read da db => exact .app read (ha _ da) (hb _ db)

theorem reserved_terms_extend {s : parse.Input} {t : term.Terms}
    (pre : TermsPhysOK s.t) (post : TermsPrivExt s.t t) : ArenasExtend s { s with t := t } := by
  have hw := pre.store.terms.store
  have hw' := post.1.terms.store
  have hx := post.nodesExt
  have hl := post.levelsExt
  exact ⟨⟨arenaVals_prefix_of_extends hw.packed hw'.packed hx.packed,
    arenaVals_prefix_of_extends hw.extra hw'.extra hx.extra,
    arenaVals_prefix_of_extends hw.level_args hw'.level_args hx.level_args,
    arenaVals_prefix_of_extends hw.wide_masks hw'.wide_masks hx.wide_masks,
    arenaVals_prefix_of_extends hw.nats hw'.nats hx.nats,
    arenaVals_prefix_of_extends hw.strs hw'.strs hx.strs,
    arenaVals_prefix_of_extends pre.levels.mem post.2.1.mem hl⟩,
    NamesPrefix.refl _, hx, hl, ArenaExtends.refl _, ArenaExtends.refl _⟩

theorem reserved_type_eq {s : parse.Input} {t : term.Terms} {ty expected : U32}
    {raw : RawTerm} {tm canonical : Model.Term}
    (pre : TermsPhysOK s.t) (post : TermsPrivExt s.t t)
    (denotes : DenotesTerm s ty tm) (closed : TermClosed s.t ty)
    (same : term.Terms.same_structure t ty expected = .ok true)
    (read : RawTermDenotes (termCell t.scope) expected raw)
    (decode : ReservedReads { s with t := t } raw canonical) : tm = canonical := by
  obtain ⟨actual, reads, _⟩ := closed
  unfold term.Terms.same_structure at same
  have matched := same_true _ post.1.terms.store _ _ _ same rfl _ _ (reads.mono post.nodesExt.cells) read
  exact DenotesTerm.functional (denotes.mono (reserved_terms_extend pre post))
    (decode _ (matched ▸ reads.mono post.nodesExt.cells))

private theorem reserved_quot_is_quot {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {text : Str}
    (read : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record
      ev.names (UScalar.cast .Usize d.name) = Result.ok text)
    (q : builtins.quotient_name text = .ok true) (ordinary : plainKind d.kind)
    (shaped : builtins.reserved_shape text = .ok none)
    (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate t ev ctx d = .ok (.Ok (), t')) : False := by
  have index : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names (UScalar.cast .Usize d.name) = .ok text := read
  unfold builtins.validate at run
  simp only [env.Environment.impl.names, lift, bind_ok, alloc.sync.Arc.as_ref, index, q, shaped,
    flags.1, flags.2, Bool.false_eq_true, ↓reduceIte] at run
  cases kd : d.kind <;> simp only [kd, plainKind] at ordinary
  all_goals
    simp only [kd, bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    unwind run
    cases (Prod.mk.inj (Result.ok_injective run)).1

private theorem reserved_axiom_pass {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {text : Str} {arity : Usize}
    (read : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record
      ev.names (UScalar.cast .Usize d.name) = Result.ok text)
    (q : builtins.quotient_name text = .ok false)
    (shaped : builtins.reserved_shape text = .ok (some (arity, .Axiom)))
    (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate t ev ctx d = .ok (.Ok (), t')) :
    d.kind = .Axiom ∧ d.params.val.length = arity.val ∧
    ∃ t₁ ck out root u,
      (if arity = 1#usize then
        ∃ p, d.params.val[0]? = some p ∧ term.Terms.level t (.Param p) = .ok (u, t₁)
      else t₁ = t ∧ u = 0#u32) ∧
      ck.en.t = t₁ ∧ ck.en.env = ev ∧ ck.en.context = ctx ∧ ck.en.locals.val = List.nil ∧
      builtins.expected_type ck text u = .ok (.Ok root, out) ∧
      term.Terms.same_structure out.en.t d.ty root = .ok true := by
  have index : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names (UScalar.cast .Usize d.name) = .ok text := read
  unfold builtins.validate at run
  simp only [env.Environment.impl.names, lift, bind_ok, alloc.sync.Arc.as_ref, index, q, shaped,
    flags.1, flags.2, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨route, routed, run⟩ := bind_eq_ok run
  have routeEq : route = Sum.inl (some (arity, builtins.Shape.Axiom)) :=
    (Result.ok_injective routed).symm
  subst route
  dsimp only at run
  change (if (d.params.len != arity) = true then _ else _) = _ at run
  split at run
  · iterate 5 obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  · rename_i rightLen
    have len : alloc.vec.Vec.len d.params = arity := by
      simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using rightLen
    have kd : d.kind = .Axiom := by
      cases kind : d.kind
      case Axiom => rfl
      all_goals
        simp only [kind] at run
        unwind run
        cases (Prod.mk.inj (Result.ok_injective run)).1
    simp only [kd, bind_ok] at run
    obtain ⟨⟨t₁, u⟩, level, run⟩ := bind_eq_ok run
    obtain ⟨⟨t₂, _⟩, take, run⟩ := bind_eq_ok run
    unfold core.mem.take at take
    obtain ⟨_, _, take⟩ := bind_eq_ok take
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective take)
    obtain ⟨store, _, run⟩ := bind_eq_ok run
    obtain ⟨ps, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨ck, make, run⟩ := bind_eq_ok run
    obtain ⟨⟨r, out⟩, signature, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective run)
    unfold check.Checker.new check.Checker.with_safety at make
    obtain ⟨_, _, make⟩ := bind_eq_ok make
    obtain ⟨en, enRun, make⟩ := bind_eq_ok make
    cases Result.ok_injective make
    obtain ⟨et, ee, ec, _, _, _, localEmpty, _⟩ := engine_new_fields enRun
    unfold builtins.check_signature at signature
    obtain ⟨⟨answer, finish⟩, expected, signature⟩ := bind_eq_ok signature
    cases answer with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective signature)).1
    | Ok root =>
      obtain ⟨b, same, signature⟩ := bind_eq_ok signature
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at signature
        unwind signature
        cases (Prod.mk.inj (Result.ok_injective signature)).1
      | true =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective signature)
        refine ⟨kd, congrArg UScalar.val len, t₁, _, finish, root, u, ?_, et, ee, ec, localEmpty, expected, same⟩
        by_cases onearg : arity = 1#usize
        · simp only [onearg, ↓reduceIte] at level ⊢
          obtain ⟨p, readP, level⟩ := bind_eq_ok level
          obtain ⟨⟨u0, t0⟩, inter, level⟩ := bind_eq_ok level
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective level)
          refine ⟨p, ?_, inter⟩
          exact Layered.Nbe.Physical.vec_index_usize_eq readP
        · simp only [onearg, ↓reduceIte] at level ⊢
          exact Prod.mk.inj (Result.ok_injective level).symm

private theorem fixedSpellings_registry :
    ((Leap.EndStatement.fixedSpellings).map fun k => toStr (k.toStringWithSep "." false)).Perm synthetic.SPELLINGS.val := by
  change (((Leap.EndStatement.fixedSpellings).map fun k => k.toStringWithSep "." false).map toStr).Perm _
  rw [spellings_val]
  exact List.Perm.map toStr (by decide)

theorem fixed_text_name {text : Str} (fixed : SpellingText text) :
    ∃ nm ∈ fixedSpellings, bv text = joinBytes nm := by
  obtain ⟨i, atText⟩ := fixed
  have member : text ∈ synthetic.SPELLINGS.val := List.mem_of_getElem? atText
  obtain ⟨nm, fixedName, rfl⟩ := List.mem_map.mp (fixedSpellings_registry.mem_iff.mpr member)
  have short : ∀ n ∈ fixedSpellings, (n.toStringWithSep "." false).length ≤ 1000 := by decide
  have ascii : ∀ n ∈ fixedSpellings,
      (n.toStringWithSep "." false).toList.all (fun c => decide (c.toNat < 128)) = true := by decide
  have text : ∀ n ∈ fixedSpellings,
      (n.toStringWithSep "." false).toList.map Char.toNat = joinBytes n := by decide
  refine ⟨nm, fixedName, ?_⟩
  rw [bv, toStr_ascii (lit_fits _ (short nm fixedName)), text nm fixedName]
  simpa only [List.all_eq_true, decide_eq_true_eq] using ascii nm fixedName

/-- Every spelling name in `Model.spelledNames` denoted by `h` has its exact spelling text stored
in `s.env.names` at `h`, and that text satisfies `SpellingText`. -/
theorem spelledName_cell {s : parse.Input} {h : U32} {nm : Model.Name}
    (namesOK : NameTablesOK s.env) (hsp : nm ∈ Model.spelledNames) (den : DenotesName s h nm) :
    let text := toStr (nm.toStringWithSep "." false)
    SpellingText text ∧ arenaCell s.env.names h.val = some text := by
  have hfs : nm ∈ fixedSpellings := (HostBridge.fixedSpellings_iff_spelledNames nm).mpr hsp
  have hmem : toStr (nm.toStringWithSep "." false) ∈ synthetic.SPELLINGS.val :=
    fixedSpellings_registry.mem_iff.mp (List.mem_map_of_mem hfs)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have short : ∀ n ∈ fixedSpellings, (n.toStringWithSep "." false).length ≤ 1000 := by decide
  have ascii : ∀ n ∈ fixedSpellings,
      (n.toStringWithSep "." false).toList.all (fun c => decide (c.toNat < 128)) = true := by decide
  have bytes : ∀ n ∈ fixedSpellings,
      (n.toStringWithSep "." false).toList.map Char.toNat = joinBytes n := by decide
  obtain ⟨pl, nz⟩ := fixed_plain nm hfs
  obtain ⟨str, atName, display⟩ := denotes_display namesOK den pl nz
  have eq : str = toStr (nm.toStringWithSep "." false) := by
    have eqBytes : bv str = bv (toStr (nm.toStringWithSep "." false)) := by
      rw [display, ← bytes nm hfs, bv, toStr_ascii (lit_fits _ (short nm hfs))]
      simpa only [List.all_eq_true, decide_eq_true_eq] using ascii nm hfs
    exact Slice.ext _ _ (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) eqBytes)
  exact ⟨⟨i, hi⟩, eq ▸ atName⟩

private theorem cached_context_rows {s : parse.Input} {k : Model.K} {g : RepGhost}
    (rows : RepRows s k g) (keys : NameKeysOK s.env) (cache : CachedContextOK s)
    (names : NameMapTotal s.env) (idle : ViewsIdle s g.marks.length) :
    ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env s.context text = Result.ok (some h) ↔
        ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text ∧
          nm ∈ (Model.allRows k.entries).map (·.name) := by
  intro text fixed h
  obtain ⟨sp, mem, bytes⟩ := fixed_text_name fixed
  have route := SpellingRouteTotal.idle idle.current idle.localMap.1
  obtain ⟨out, returns⟩ := spelling_returns rows.envRows names route fixed
  have agree := (cache.2.2.2 text fixed out returns).trans returns.symm
  obtain ⟨plain, nonempty⟩ := fixed_plain sp mem
  rw [agree]
  constructor
  · intro observed
    obtain ⟨lookup, present, _, _⟩ := spelling_positive rows.envRows observed
    obtain ⟨raw, live⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨r, hr, den⟩ := rows.sound h raw live
    have read := keys.tables.2.2.2.2.2.1 text h lookup
    exact ⟨r.name, (rows.envRows.names h raw live) ▸ den.name, read, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
  · rintro ⟨nm, den, atName, member⟩
    have isSpelled : DenotesName s h sp := display_denotes keys.tables plain nonempty atName bytes
    have e := DenotesName.functional isSpelled den
    subst nm
    have lookup := keys.spelling sp mem h text den atName
    obtain ⟨row, member, hnm⟩ := List.mem_map.mp member
    obtain ⟨n, raw, present, read⟩ := rows.complete row member
    have nDen : DenotesName s n sp := hnm ▸ (rows.envRows.names n raw present ▸ read.name)
    have hEq := DenotesName.inj keys nDen den
    subst n
    rw [spelling_idle_rows rows.envRows idle.current idle.localMap.1 lookup]
    simp [present]

private theorem cached_context_spelled {s : parse.Input} {k : Model.K} {g : RepGhost}
    (rows : RepRows s k g) (keys : NameKeysOK s.env) (cache : CachedContextOK s)
    (names : NameMapTotal s.env) (idle : ViewsIdle s g.marks.length) :
    ∃ sp : List Model.Name, sp ⊆ Model.spelledNames ∧
      ∀ nm, nm ∈ sp ↔ ∃ text h, SpellingText text ∧
        synthetic.resolve s.env s.context text = Result.ok (some h) ∧ DenotesName s h nm := by
  classical
  let has (nm : Model.Name) := ∃ text h, SpellingText text ∧
    synthetic.resolve s.env s.context text = Result.ok (some h) ∧ DenotesName s h nm
  refine ⟨Model.spelledNames.filter (fun nm => decide (has nm)), ?_, fun nm => ?_⟩
  · intro _ member
    exact (List.mem_filter.mp member).1
  · simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun hs => ⟨?_, hs⟩⟩
    obtain ⟨text, h, fixed, resolved, den⟩ := hs
    obtain ⟨sp, member, bytes⟩ := fixed_text_name fixed
    obtain ⟨plain, nonempty⟩ := fixed_plain sp member
    obtain ⟨_, _, atName, _⟩ := (cached_context_rows rows keys cache names idle text fixed h).mp resolved
    have isSpelled : DenotesName s h sp := display_denotes keys.tables plain nonempty atName bytes
    rw [DenotesName.functional den isSpelled]
    exact (HostBridge.fixedSpellings_iff_spelledNames sp).mp member

theorem reserved_start {s : parse.Input} {ck : check.Checker} {d : env.Decl}
    {row : Model.Row} {arity : Usize} {u : U32}
    (pre : TermsPhysOK s.t) (den : DenotesRow s d row)
    (len : d.params.val.length = arity.val) (empty : ck.en.locals.val = List.nil)
    (initial : if arity = 1#usize then
        ∃ p, d.params.val[0]? = some p ∧ term.Terms.level s.t (.Param p) = .ok (u, ck.en.t)
      else ck.en.t = s.t ∧ u = 0#u32) :
    CheckerPrivExt s.t ck ∧ (arity = 1#usize → ∃ nm,
      row.params = [nm] ∧ DenotesLevel { s with t := ck.en.t } u (.param nm)) := by
  have base := TermsPrivExt.of_base pre.store pre.levels pre.inst
  have noLocal : ∀ p ∈ ck.en.locals.val, p.1.val < termLen ck.en.t.scope := by simp [empty]
  by_cases one : arity = 1#usize
  · simp only [one, ↓reduceIte] at initial
    obtain ⟨p, read, level⟩ := initial
    have hl : d.params.val.length = 1 := by rw [len, one]; rfl
    obtain ⟨p', atParams⟩ := List.length_eq_one_iff.mp hl
    have eq : p' = p := by simpa only [atParams, List.getElem?_cons_zero, Option.some.injEq] using read
    subst p'
    have params := den.params
    rw [atParams] at params
    obtain ⟨nm, tail, atName, more, same⟩ := List.forall₂_cons_left_iff.mp params
    have noTail : tail = List.nil := by simpa using more.length_eq.symm
    subst tail
    have cell := (terms_level_ok pre.store pre.levels pre.inst level).2.2.2.2.2
    exact ⟨⟨terms_level_priv_ext base level, noLocal⟩, fun _ => ⟨nm, same, .param cell atName⟩⟩
  · simp only [one, ↓reduceIte] at initial
    exact ⟨⟨initial.1.symm ▸ base, noLocal⟩, fun impossible => (one impossible).elim⟩

theorem reserved_read_name {s : parse.Input} {nameKey : U32} {nm : Model.Name}
    (namesOK : NameTablesOK s.env) (den : DenotesName s nameKey nm)
    (text : String) (plain : plainNameB nm = true)
    (bytes : joinBytes nm = text.toList.map Char.toNat)
    (short : text.length ≤ 1000) (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
      (UScalar.cast .Usize nameKey) = .ok (toStr text) := by
  obtain ⟨pl, nz⟩ := plainName_of plain
  obtain ⟨str, atName, display⟩ := denotes_display namesOK den pl nz
  have eq : str = toStr text := by
    have eqBytes : bv str = bv (toStr text) := by
      rw [display, bytes, bv, toStr_ascii (lit_fits _ short)]
      simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
    exact Slice.ext _ _ (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) eqBytes)
  subst str
  apply arena_index_of_cell
  simpa only [cast_usize_val] using atName

private theorem reserved_resolved_name {s : parse.Input} {entries : List Model.Entry}
    {n : U32} {nm : Model.Name} (keys : NameKeysOK s.env)
    (hresolve : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env s.context text = Result.ok (some h) →
        ∃ observed, DenotesName s h observed ∧ arenaCell s.env.names h.val = some text ∧
          observed ∈ (Model.allRows entries).map (·.name))
    (text : String) (slot : SpellingText (toStr text)) (plain : plainNameB nm = true)
    (bytes : joinBytes nm = text.toList.map Char.toNat)
    (short : text.length ≤ 1000) (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
    (resolved : synthetic.resolve s.env s.context (toStr text) = .ok (some n)) :
    DenotesName s n nm ∧ nm ∈ (Model.allRows entries).map (·.name) := by
  obtain ⟨observed, den, atName, member⟩ := hresolve _ slot n resolved
  obtain ⟨pl, nz⟩ := plainName_of plain
  have den' := display_denotes keys.tables pl nz atName (by
    rw [bytes, bv, toStr_ascii (lit_fits _ short)]
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii)
  exact ⟨den', DenotesName.functional den den' ▸ member⟩

private theorem reserved_axiom_valid {s : parse.Input}
    {d : env.Decl} {row : Model.Row} {t' : term.Terms} {arity : Usize} {text : Str}
    (terms : TermsPhysOK s.t) (den : DenotesRow s d row)
    (atName : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
      (UScalar.cast .Usize d.name) = .ok text)
    (quot : builtins.quotient_name text = .ok false)
    (shaped : builtins.reserved_shape text = .ok (some (arity, .Axiom)))
    (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate s.t s.env s.context d = .ok (.Ok (), t')) :
    row.kind = .axiom ∧ row.params.length = arity.val ∧
    ∃ ck out root u, (arity = 1#usize → ∃ nm,
        row.params = [nm] ∧ DenotesLevel { s with t := ck.en.t } u (.param nm)) ∧
      ck.en.env = s.env ∧ ck.en.context = s.context ∧ ck.en.locals.val = List.nil ∧
      TermsPrivExt s.t ck.en.t ∧ TermsPrivExt s.t out.en.t ∧
      builtins.expected_type ck text u = .ok (.Ok root, out) ∧
      term.Terms.same_structure out.en.t d.ty root = .ok true := by
  obtain ⟨kind, len, t₁, ck, out, root, u, level, ht, he, hc, empty, build, same⟩ :=
    reserved_axiom_pass atName quot shaped flags run
  have level' : (if arity = 1#usize then
        ∃ p, d.params.val[0]? = some p ∧ term.Terms.level s.t (.Param p) = .ok (u, ck.en.t)
      else ck.en.t = s.t ∧ u = 0#u32) := by rw [ht]; exact level
  obtain ⟨start, param⟩ := reserved_start terms den len empty level'
  have endExt := (builtins_expected_type_priv_ext start build).1
  have modelKind : row.kind = .axiom := by
    have read := den.kind
    rw [kind] at read
    cases k : row.kind <;> simp [k, DenotesKind] at read ⊢
  exact ⟨modelKind, den.params.length_eq.symm.trans len, ck, out, root, u, param, he, hc, empty,
    start.1, endExt, build, same⟩

private theorem reserved_trust_model {s : parse.Input} {entries : List Model.Entry}
    {d : env.Decl} {row : Model.Row} {t' : term.Terms}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (hresolve : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env s.context text = Result.ok (some h) →
        ∃ observed, DenotesName s h observed ∧ arenaCell s.env.names h.val = some text ∧
          observed ∈ (Model.allRows entries).map (·.name))
    (den : DenotesRow s d row) (closed : TermClosed s.t d.ty)
    (atName : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
      (UScalar.cast .Usize d.name) = .ok (toStr "Lean.trustCompiler"))
    (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate s.t s.env s.context d = .ok (.Ok (), t')) :
    row.kind = .axiom ∧ row.params.length = 0 ∧ `True ∈ (Model.allRows entries).map (·.name) ∧
      row.type = Model.expectedType `Lean.trustCompiler row.params := by
  obtain ⟨kind, length, ck, finish, root, u, _, ev, ctx, _, start, last, expected, same⟩ :=
    reserved_axiom_valid (arity := 0#usize) terms den atName
      (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff])
      reservedShape_Lean_trustCompiler
      flags run
  obtain ⟨_, _, key, resolve, raw⟩ := expected_trust_raw ⟨start.1, start.2.1, start.2.2.1⟩ expected
  rw [ev, ctx] at resolve
  obtain ⟨trueName, member⟩ := reserved_resolved_name (nm := `True) keys hresolve "True"
    ⟨19, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩ (by decide) (by decide) (by decide) (by decide) resolve
  have params : row.params = List.nil := List.length_eq_zero_iff.mp length
  refine ⟨kind, length, member, reserved_type_eq terms last den.type closed same raw ?_⟩
  rw [params]
  exact reserved_const trueName .nil

private theorem reserved_choice_model {s : parse.Input} {entries : List Model.Entry}
    {d : env.Decl} {row : Model.Row} {t' : term.Terms}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (hresolve : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env s.context text = Result.ok (some h) →
        ∃ observed, DenotesName s h observed ∧ arenaCell s.env.names h.val = some text ∧
          observed ∈ (Model.allRows entries).map (·.name))
    (den : DenotesRow s d row) (closed : TermClosed s.t d.ty)
    (atName : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
      (UScalar.cast .Usize d.name) = .ok (toStr "Classical.choice"))
    (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate s.t s.env s.context d = .ok (.Ok (), t')) :
    row.kind = .axiom ∧ row.params.length = 1 ∧ `Nonempty ∈ (Model.allRows entries).map (·.name) ∧
      row.type = Model.expectedType `Classical.choice row.params := by
  obtain ⟨kind, length, ck, finish, root, u, param, ev, ctx, empty, start, last, expected, same⟩ :=
    reserved_axiom_valid (arity := 1#usize) terms den atName
      (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff])
      reservedShape_Classical_choice
      flags run
  obtain ⟨nm, params, uDen⟩ := param rfl
  obtain ⟨_, _, _, key, resolve, raw⟩ :=
    expected_choice_raw ⟨start.1, start.2.1, start.2.2.1⟩ expected
  have move : ArenasExtend { s with t := ck.en.t } { s with t := finish.en.t } :=
    reserved_terms_extend (s := { s with t := ck.en.t }) ⟨start.1, start.2.1, start.2.2.1⟩
      (builtins_expected_type_priv_ext (t₀ := ck.en.t)
        ⟨TermsPrivExt.of_base start.1 start.2.1 start.2.2.1, by simp [empty]⟩ expected).1
  rw [ev, ctx] at resolve
  obtain ⟨nonemptyName, member⟩ := reserved_resolved_name (nm := `Nonempty) keys hresolve "Nonempty"
    ⟨14, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩ (by decide) (by decide) (by decide) (by decide) resolve
  refine ⟨kind, length, member, reserved_type_eq terms last den.type closed same raw ?_⟩
  rw [params]
  unfold choiceRaw Model.expectedType
  have uDen' := uDen.mono move
  exact reserved_pi (reserved_sort uDen') (reserved_pi
    (reserved_app (reserved_const nonemptyName (.cons uDen' .nil)) reserved_bound) reserved_bound)

private theorem reserved_propext_model {s : parse.Input} {entries : List Model.Entry}
    {d : env.Decl} {row : Model.Row} {t' : term.Terms}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (hresolve : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env s.context text = Result.ok (some h) →
        ∃ observed, DenotesName s h observed ∧ arenaCell s.env.names h.val = some text ∧
          observed ∈ (Model.allRows entries).map (·.name))
    (den : DenotesRow s d row) (closed : TermClosed s.t d.ty)
    (atName : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
      (UScalar.cast .Usize d.name) = .ok (toStr "propext"))
    (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate s.t s.env s.context d = .ok (.Ok (), t')) :
    row.kind = .axiom ∧ row.params.length = 0 ∧ `Iff ∈ (Model.allRows entries).map (·.name) ∧
      `Eq ∈ (Model.allRows entries).map (·.name) ∧
      row.type = Model.expectedType `propext row.params := by
  obtain ⟨kind, length, ck, finish, root, u, _, ev, ctx, _, start, last, expected, same⟩ :=
    reserved_axiom_valid (arity := 0#usize) terms den atName
      (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff])
      reservedShape_propext
      flags run
  obtain ⟨_, _, iffKey, eqKey, one, iffFound, eqFound, oneCell, zeroCell, raw⟩ :=
    expected_propext_raw ⟨start.1, start.2.1, start.2.2.1⟩ expected
  rw [ev, ctx] at iffFound eqFound
  obtain ⟨iffDen, iffMember⟩ := reserved_resolved_name (nm := `Iff) keys hresolve "Iff"
    ⟨7, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩ (by decide) (by decide) (by decide) (by decide) iffFound
  obtain ⟨eqDen, eqMember⟩ := reserved_resolved_name (nm := `Eq) keys hresolve "Eq"
    ⟨6, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩ (by decide) (by decide) (by decide) (by decide) eqFound
  have params : row.params = List.nil := List.length_eq_zero_iff.mp length
  refine ⟨kind, length, iffMember, eqMember, reserved_type_eq terms last den.type closed same raw ?_⟩
  rw [params]
  unfold propextRaw Model.expectedType
  have z : DenotesLevel { s with t := finish.en.t } 0#u32 .zero := .zero zeroCell
  have o : DenotesLevel { s with t := finish.en.t } one (.succ .zero) := .succ oneCell z
  repeat first
    | exact reserved_bound
    | exact reserved_sort z
    | exact reserved_const iffDen .nil
    | exact reserved_const eqDen (.cons o .nil)
    | apply reserved_pi
    | apply reserved_app

private theorem reserved_quot_sound_model {s : parse.Input} {entries : List Model.Entry}
    {d : env.Decl} {row : Model.Row} {t' : term.Terms}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (hresolve : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env s.context text = Result.ok (some h) →
        ∃ observed, DenotesName s h observed ∧ arenaCell s.env.names h.val = some text ∧
          observed ∈ (Model.allRows entries).map (·.name))
    (den : DenotesRow s d row) (closed : TermClosed s.t d.ty)
    (atName : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
      (UScalar.cast .Usize d.name) = .ok (toStr "Quot.sound"))
    (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate s.t s.env s.context d = .ok (.Ok (), t')) :
    row.kind = .axiom ∧ row.params.length = 1 ∧ `Eq ∈ (Model.allRows entries).map (·.name) ∧
      `Quot ∈ (Model.allRows entries).map (·.name) ∧ `Quot.mk ∈ (Model.allRows entries).map (·.name) ∧
      row.type = Model.expectedType `Quot.sound row.params := by
  obtain ⟨kind, length, ck, finish, root, u, param, ev, ctx, empty, start, last, expected, same⟩ :=
    reserved_axiom_valid (arity := 1#usize) terms den atName
      (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff])
      reservedShape_Quot_sound
      flags run
  obtain ⟨nm, params, uDen⟩ := param rfl
  obtain ⟨_, _, _, zeroCell, quotKey, mkKey, eqKey, quotFound, mkFound, eqFound, raw⟩ :=
    expected_quot_sound_raw ⟨start.1, start.2.1, start.2.2.1⟩ expected
  rw [ev, ctx] at quotFound mkFound eqFound
  obtain ⟨quotDen, quotMember⟩ := reserved_resolved_name (nm := `Quot) keys hresolve "Quot"
    ⟨15, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩ (by decide) (by decide) (by decide) (by decide) quotFound
  obtain ⟨mkDen, mkMember⟩ := reserved_resolved_name (nm := `Quot.mk) keys hresolve "Quot.mk"
    ⟨16, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩ (by decide) (by decide) (by decide) (by decide) mkFound
  obtain ⟨eqDen, eqMember⟩ := reserved_resolved_name (nm := `Eq) keys hresolve "Eq"
    ⟨6, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩ (by decide) (by decide) (by decide) (by decide) eqFound
  refine ⟨kind, length, eqMember, quotMember, mkMember,
    reserved_type_eq terms last den.type closed same raw ?_⟩
  rw [params]
  unfold quotSoundRaw Model.expectedType
  have phys : TermsPhysOK ck.en.t := ⟨start.1, start.2.1, start.2.2.1⟩
  have grow := (builtins_expected_type_priv_ext (t₀ := ck.en.t)
    ⟨TermsPrivExt.of_base phys.store phys.levels phys.inst, by simp [empty]⟩ expected).1
  have uDen' := uDen.mono (reserved_terms_extend (s := { s with t := ck.en.t }) phys grow)
  have z : DenotesLevel { s with t := finish.en.t } 0#u32 .zero := .zero zeroCell
  repeat first
    | exact reserved_bound
    | exact reserved_sort z
    | exact reserved_sort uDen'
    | exact reserved_const eqDen (.cons uDen' .nil)
    | exact reserved_const quotDen (.cons uDen' .nil)
    | exact reserved_const mkDen (.cons uDen' .nil)
    | apply reserved_pi
    | apply reserved_app

theorem deferred_model_reserved {s : parse.Input} {entries : List Model.Entry}
    {d : env.Decl} {row : Model.Row} {t' : term.Terms}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (hresolve : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env s.context text = Result.ok (some h) →
        ∃ observed, DenotesName s h observed ∧ arenaCell s.env.names h.val = some text ∧
          observed ∈ (Model.allRows entries).map (·.name))
    (den : DenotesRow s d row) (ordinary : plainKind d.kind)
    (closed : TermClosed s.t d.ty) (flags : d.unsafe_ = false ∧ d.«partial» = false)
    (run : builtins.validate s.t s.env s.context d = .ok (.Ok (), t')) :
    Model.ReservedOK (Model.allRows entries) row := by
  have named {nm : Model.Name} (eq : row.name = nm) (text : String)
      (plain : plainNameB nm = true) (bytes : joinBytes nm = text.toList.map Char.toNat)
      (short : text.length ≤ 1000) (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true) :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
        (UScalar.cast .Usize d.name) = .ok (toStr text) :=
    reserved_read_name keys.tables (eq ▸ den.name) text plain bytes short ascii
  have noInd {text : Str} {arity np ni : Usize} {ctors : builtins.Ctors}
      (atName : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
        (UScalar.cast .Usize d.name) = .ok text)
      (test : builtins.reserved_shape text = .ok (some (arity, .Inductive np ni ctors))) : False := by
    obtain ⟨np', ni', ctors', rec, refl, nest, all, res, idx, kind, _⟩ := validate_shape_kind atName test run
    rw [kind] at ordinary
    exact ordinary
  have noCtor {text parent : Str} {arity np nf : Usize}
      (atName : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record s.env.names
        (UScalar.cast .Usize d.name) = .ok text)
      (test : builtins.reserved_shape text = .ok (some (arity, .Constructor parent np nf))) : False := by
    obtain ⟨par, np', nf', kind⟩ := validate_shape_kind atName test run
    rw [kind] at ordinary
    exact ordinary
  cases reserved : Model.isReservedName row.name
  · simp only [Model.isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at reserved
    simp [Model.ReservedOK, reserved]
  · simp only [Model.isReservedName, Bool.or_eq_true, beq_iff_eq, or_assoc] at reserved
    rcases reserved with nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm | nm
    · have atName := named nm "Quot" (by decide) (by decide) (by decide) (by decide)
      exact (reserved_quot_is_quot atName (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]) ordinary
        (reserved_shape_quot (.inl rfl)) flags run).elim
    · have atName := named nm "Quot.mk" (by decide) (by decide) (by decide) (by decide)
      exact (reserved_quot_is_quot atName (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]) ordinary
        (reserved_shape_quot (.inr (.inl rfl))) flags run).elim
    · have atName := named nm "Quot.lift" (by decide) (by decide) (by decide) (by decide)
      exact (reserved_quot_is_quot atName (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]) ordinary
        (reserved_shape_quot (.inr (.inr (.inl rfl)))) flags run).elim
    · have atName := named nm "Quot.ind" (by decide) (by decide) (by decide) (by decide)
      exact (reserved_quot_is_quot atName (by simp (disch := (rw [U32.max_eq]; decide)) [builtins.quotient_name, Str.Insts.CoreCmpPartialEqStr.eq, toStr_eq_iff]) ordinary
        (reserved_shape_quot (.inr (.inr (.inr rfl)))) flags run).elim
    · have atName := named nm "False" (by decide) (by decide) (by decide) (by decide)
      exact (noInd (arity := 0#usize) (np := 0#usize) (ni := 0#usize) (ctors := .None)
        atName reservedShape_False).elim
    · have atName := named nm "True" (by decide) (by decide) (by decide) (by decide)
      exact (noInd (arity := 0#usize) (np := 0#usize) (ni := 0#usize) (ctors := .TrueIntro)
        atName reservedShape_True).elim
    · have atName := named nm "True.intro" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 0#usize) (parent := toStr "True") (np := 0#usize) (nf := 0#usize)
        atName reservedShape_True_intro).elim
    · have atName := named nm "Eq" (by decide) (by decide) (by decide) (by decide)
      exact (noInd (arity := 1#usize) (np := 2#usize) (ni := 1#usize) (ctors := .EqRefl)
        atName reservedShape_Eq).elim
    · have atName := named nm "Eq.refl" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 1#usize) (parent := toStr "Eq") (np := 2#usize) (nf := 0#usize)
        atName reservedShape_Eq_refl).elim
    · have atName := named nm "Nat" (by decide) (by decide) (by decide) (by decide)
      exact (noInd (arity := 0#usize) (np := 0#usize) (ni := 0#usize) (ctors := .Nat)
        atName reserved_shape_nat).elim
    · have atName := named nm "Nat.zero" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 0#usize) (parent := toStr "Nat") (np := 0#usize) (nf := 0#usize)
        atName reserved_shape_natZero).elim
    · have atName := named nm "Nat.succ" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 0#usize) (parent := toStr "Nat") (np := 0#usize) (nf := 1#usize)
        atName reserved_shape_natSucc).elim
    · have atName := named nm "Bool" (by decide) (by decide) (by decide) (by decide)
      exact (noInd (arity := 0#usize) (np := 0#usize) (ni := 0#usize) (ctors := .Bool)
        atName reservedShape_Bool).elim
    · have atName := named nm "Bool.false" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 0#usize) (parent := toStr "Bool") (np := 0#usize) (nf := 0#usize)
        atName reserved_shape_boolFalse).elim
    · have atName := named nm "Bool.true" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 0#usize) (parent := toStr "Bool") (np := 0#usize) (nf := 0#usize)
        atName reserved_shape_boolTrue).elim
    · have atName := named nm "Nonempty" (by decide) (by decide) (by decide) (by decide)
      exact (noInd (arity := 1#usize) (np := 1#usize) (ni := 0#usize) (ctors := .NonemptyIntro)
        atName reservedShape_Nonempty).elim
    · have atName := named nm "Nonempty.intro" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 1#usize) (parent := toStr "Nonempty") (np := 1#usize) (nf := 1#usize)
        atName reservedShape_Nonempty_intro).elim
    · have atName := named nm "Iff" (by decide) (by decide) (by decide) (by decide)
      exact (noInd (arity := 0#usize) (np := 2#usize) (ni := 0#usize) (ctors := .IffIntro)
        atName reservedShape_Iff).elim
    · have atName := named nm "Iff.intro" (by decide) (by decide) (by decide) (by decide)
      exact (noCtor (arity := 0#usize) (parent := toStr "Iff") (np := 2#usize) (nf := 2#usize)
        atName reservedShape_Iff_intro).elim
    · have atName := named nm "propext" (by decide) (by decide) (by decide) (by decide)
      obtain ⟨kind, length, schema⟩ := reserved_propext_model keys terms hresolve den closed atName flags run
      simpa [Model.ReservedOK, nm, ← den.unsafeEq, ← den.partialEq, flags.1, flags.2] using
        And.intro length (And.intro kind schema)
    · have atName := named nm "Classical.choice" (by decide) (by decide) (by decide) (by decide)
      obtain ⟨kind, length, schema⟩ := reserved_choice_model keys terms hresolve den closed atName flags run
      simpa [Model.ReservedOK, nm, ← den.unsafeEq, ← den.partialEq, flags.1, flags.2] using
        And.intro length (And.intro kind schema)
    · have atName := named nm "Quot.sound" (by decide) (by decide) (by decide) (by decide)
      obtain ⟨kind, length, schema⟩ := reserved_quot_sound_model keys terms hresolve den closed atName flags run
      simpa [Model.ReservedOK, nm, ← den.unsafeEq, ← den.partialEq, flags.1, flags.2] using
        And.intro length (And.intro kind schema)
    · have atName := named nm "Lean.trustCompiler" (by decide) (by decide) (by decide) (by decide)
      obtain ⟨kind, length, schema⟩ := reserved_trust_model keys terms hresolve den closed atName flags run
      simpa [Model.ReservedOK, nm, ← den.unsafeEq, ← den.partialEq, flags.1, flags.2] using
        And.intro length (And.intro kind schema)

/-- The fixed constructors and literal packages needed by logical predecessor rows in a cone. -/
def PredecessorSupport (sp : List Model.Name) (before : List Model.Entry) (d : Model.Decl)
    (rs : List Model.Row) : Prop :=
  let C := Model.cone sp before d rs
  let Ready (nm : Model.Name) : Prop := nm ∈ sp ∧ ∃ r ∈ Model.logical before, r.name = nm
  (Ready `Nat → Ready `Nat.zero ∧ Ready `Nat.succ) ∧
  (Ready `Bool → Ready `Bool.true ∧ Ready `Bool.false) ∧
  ((∃ r ∈ C, Model.RowHasNatTree r) → ∀ nm ∈ Model.natLitNames, Ready nm) ∧
  ((∃ r ∈ C, Model.RowHasStrTree r) → ∀ nm ∈ Model.strLitNames, Ready nm)

private theorem session_ready_of_logical {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {sp : List Model.Name} (rep : Rep s k g ctr)
    (spelled : ∀ nm ∈ Model.fixedNames, nm ∈ Model.spelledNames → (nm ∈ sp ↔
      ∃ text h, SpellingText text ∧ synthetic.resolve s.env s.context text = .ok (some h) ∧ DenotesName s h nm)) :
    ∀ nm ∈ Model.fixedNames, nm ∈ Model.spelledNames →
      (∃ r ∈ Model.logical k.entries, r.name = nm) →
      nm ∈ sp ∧ ∃ r ∈ Model.logical k.entries, r.name = nm := by
  have phys := rep.2.2.1.core
  have readyRows := rep.2.2.2.1
  have marks := rep.2.2.2.2.1
  have caches := rep.2.2.2.2.2.1
  have namesTotal := NameMapTotal.of_unpacked phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  have spec := cached_context_rows readyRows phys.keys caches.cached namesTotal marks.views
  intro nm fixed hspMem hlog
  obtain ⟨r, hrLog, rfl⟩ := hlog
  have hrAll := (List.mem_filter.mp hrLog).1
  obtain ⟨h, raw, hrow, hdenR⟩ := readyRows.complete r hrAll
  have hdenN : DenotesName s h r.name :=
    readyRows.envRows.names h raw hrow ▸ hdenR.name
  obtain ⟨hfixed, hcell⟩ := spelledName_cell phys.keys.tables hspMem hdenN
  have hres := (spec _ hfixed h).mpr ⟨r.name, hdenN, hcell, List.mem_map.mpr ⟨r, hrAll, rfl⟩⟩
  exact ⟨(spelled r.name fixed hspMem).mpr ⟨_, h, hfixed, hres, hdenN⟩, r, hrLog, rfl⟩

private theorem session_nat_ready {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {sp : List Model.Name} (rep : Rep s k g ctr)
    (spelled : ∀ nm ∈ Model.fixedNames, nm ∈ Model.spelledNames → (nm ∈ sp ↔
      ∃ text h, SpellingText text ∧ synthetic.resolve s.env s.context text = .ok (some h) ∧ DenotesName s h nm))
    (hinv : Model.Inv k) (nm : Model.Name) (hnm : nm ∈ Model.natLitNames) (hspE : Spelled s.env nm) :
    nm ∈ sp ∧ ∃ r ∈ Model.logical k.entries, r.name = nm := by
  have readyRows := rep.2.2.2.1
  refine session_ready_of_logical rep spelled nm ?_ ?_ ?_
  · simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> decide
  · simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl <;> decide
  · obtain ⟨n, rawD, _, hdenN, hdecl⟩ := hspE
    have hrow : g.rows n = some rawD := Result.ok_injective ((readyRows.envRows.map n).symm.trans hdecl)
    obtain ⟨r, hrAll, hrDen⟩ := readyRows.sound n rawD hrow
    have hrNm : r.name = nm :=
      DenotesName.functional (readyRows.envRows.names n rawD hrow ▸ hrDen.name) hdenN
    have ⟨hu, hp⟩ := hinv.safe_of_nat_bool hrAll (by
      rw [hrNm]
      simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm ⊢
      rcases hnm with rfl | rfl | rfl <;> simp)
    exact ⟨r, List.mem_filter.mpr ⟨hrAll, by simp [hu, hp]⟩, hrNm⟩

private theorem session_string_ready {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {sp : List Model.Name} (rep : Rep s k g ctr)
    (spelled : ∀ nm ∈ Model.fixedNames, nm ∈ Model.spelledNames → (nm ∈ sp ↔
      ∃ text h, SpellingText text ∧ synthetic.resolve s.env s.context text = .ok (some h) ∧ DenotesName s h nm))
    (nm : Model.Name) (hnm : nm ∈ Model.strLitNames) (hlog : ∃ r ∈ Model.logical k.entries, r.name = nm) :
    nm ∈ sp ∧ ∃ r ∈ Model.logical k.entries, r.name = nm := by
  refine session_ready_of_logical rep spelled nm ?_ ?_ hlog <;>
    simp only [Model.strLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm <;>
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- In a session, the cached context resolves the support of every logical predecessor cone. -/
theorem session_predecessor_support {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {sp : List Model.Name} (rep : Rep s k g ctr)
    (spelled : ∀ nm ∈ Model.fixedNames, nm ∈ Model.spelledNames → (nm ∈ sp ↔
      ∃ text h, SpellingText text ∧ synthetic.resolve s.env s.context text = .ok (some h) ∧ DenotesName s h nm))
    (hinv : Model.Inv k) (d : Model.Decl) (rs : List Model.Row) : PredecessorSupport sp k.entries d rs := by
  have readyRows := rep.2.2.2.1
  have caches := rep.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, r, hrLog, hrNm⟩
    have hrAll := (List.mem_filter.mp hrLog).1
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hrAll
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
    obtain ⟨⟨rz, hrz, hzn, hzu, hzp⟩, ⟨rs, hrs, hsn, hsu, hsp'⟩⟩ :=
      hinv.nat_ctors_same_entry (by rw [List.getElem?_eq_getElem hi, heq]) hre hrNm
    exact ⟨session_ready_of_logical rep spelled `Nat.zero (by decide) (by decide) ⟨rz, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, he, hrz⟩, by simp [hzu, hzp]⟩, hzn⟩,
      session_ready_of_logical rep spelled `Nat.succ (by decide) (by decide) ⟨rs, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, he, hrs⟩, by simp [hsu, hsp']⟩, hsn⟩⟩
  · rintro ⟨_, r, hrLog, hrNm⟩
    have hrAll := (List.mem_filter.mp hrLog).1
    obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hrAll
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp he
    obtain ⟨⟨rt, hrt, htn, htu, htp⟩, ⟨rf, hrf, hfn, hfu, hfp⟩⟩ :=
      hinv.bool_ctors_same_entry (by rw [List.getElem?_eq_getElem hi, heq]) hre hrNm
    exact ⟨session_ready_of_logical rep spelled `Bool.true (by decide) (by decide) ⟨rt, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, he, hrt⟩, by simp [htu, htp]⟩, htn⟩,
      session_ready_of_logical rep spelled `Bool.false (by decide) (by decide) ⟨rf, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, he, hrf⟩, by simp [hfu, hfp]⟩, hfn⟩⟩
  · rintro ⟨r, hrC, hrNat⟩ nm hnm
    apply session_nat_ready rep spelled hinv nm hnm
    have hrAll := (List.mem_filter.mp ((Model.cone_sublist sp k.entries d rs).subset hrC)).1
    obtain ⟨h, rawD, hrow, hrDen⟩ := readyRows.complete r hrAll
    have hdecl := (readyRows.envRows.map h).trans (congrArg Result.ok hrow)
    rcases hrNat with htyN | hkdN
    · obtain ⟨eN, kN, hnb, hcell⟩ := denotesTerm_hasNat_nodeBelow hrDen.type htyN
      exact caches.declsClosed.nat h rawD hdecl rawD.ty
        (by cases rawD.kind <;> simp [declRoots]) eN kN hnb hcell nm hnm
    · cases rmk : r.kind with
      | definition v h' =>
        simp only [rmk] at hkdN
        cases rk : rawD.kind with
        | Definition vh hints =>
          have hkd := hrDen.kind
          rw [rk, rmk] at hkd
          obtain ⟨eN, kN, hnb, hcell⟩ := denotesTerm_hasNat_nodeBelow hkd.1 hkdN
          exact caches.declsClosed.nat h rawD hdecl vh
            (by simp [declRoots, rk]) eN kN hnb hcell nm hnm
        | _ => have hkd := hrDen.kind; rw [rk, rmk] at hkd; exact hkd.elim
      | recursor _ _ _ _ rules _ _ =>
        simp only [rmk] at hkdN
        cases rk : rawD.kind with
        | Recursor _ _ _ _ rawRules _ _ =>
          have hkd := hrDen.kind
          rw [rk, rmk] at hkd
          obtain ⟨rl, hrl, hrlN⟩ := hkdN
          have hmemRight : ∀ {α β : Type _} {R : α → β → Prop} {xs : List α} {ys : List β} {y : β},
              List.Forall₂ R xs ys → y ∈ ys → ∃ x ∈ xs, R x y := by
            intro α β R xs ys y hfa hmem
            induction hfa with
            | nil => cases hmem
            | cons hab _ ih =>
              rcases List.mem_cons.mp hmem with rfl | htl
              · exact ⟨_, List.mem_cons_self .., hab⟩
              · obtain ⟨x, hx, hd⟩ := ih htl
                exact ⟨x, List.mem_cons_of_mem _ hx, hd⟩
          obtain ⟨rawRl, hrawRl, hdenRl⟩ := hmemRight hkd.2.2.2.2.1 hrl
          obtain ⟨eN, kN, hnb, hcell⟩ := denotesTerm_hasNat_nodeBelow hdenRl.2.2 hrlN
          exact caches.declsClosed.nat h rawD hdecl rawRl.rhs
            (by simp only [declRoots, rk, List.mem_cons]; exact Or.inr (List.mem_map_of_mem hrawRl))
            eN kN hnb hcell nm hnm
        | _ => have hkd := hrDen.kind; rw [rk, rmk] at hkd; exact hkd.elim
      | _ => simp only [rmk] at hkdN
  · rintro ⟨r, hrC, hrStr⟩ nm hnm
    apply session_string_ready rep spelled nm hnm
    exact List.mem_map.mp (readyRows.strLitSafe r ((Model.cone_sublist sp k.entries d rs).subset hrC) hrStr nm hnm)

/-- The model step and represented state after the checks and insertion of a deferred declaration. -/
theorem install_deferred_sim_of_pass {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hfp : fp = true → isThm = true)
    (hnotImm : ¬ Model.Immediate d)
    (pass : DeferredInstallPass (s := s) (s' := s') (k := k) (g := g) (ctr := ctr) rawRow val isThm fp) :
    ArenasExtend s s' ∧
    ∃ sp rs g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries d rs ∧
      g'.marks = g.marks ∧
      Rep s' { k with entries := k.entries ++ [⟨d, rs, false, sp⟩] } g' ctr := by
  obtain ⟨flags, _, ordinary, params, defValue, _, sig, denSig, _⟩ :=
    deferred_install_inputs hden hnotImm
  obtain ⟨row, rowDen, layout, identityOK⟩ := deferred_model_row hrep.2.2.1.core.keys hden hnotImm hfp
  obtain ⟨typeCall, valueCall, typeDeps, valueDeps, tyRoot, valRoot, a, t, out, lim, o,
    growA, repA, aT, aE, aV, valid, insArc, id, appended, result⟩ := pass
  obtain ⟨growT, _, repT, validRaw⟩ := validate_signature_rep_frame repA valid
  obtain ⟨_, validated⟩ := validRaw rfl
  let rowRaw := { rawRow with identity := o }
  let prepared : parse.Input := { a with t := t }
  have growPrep : ArenasExtend s prepared := growA.trans growT
  have denPrep : DenotesRow prepared rowRaw row := (rowDen o).mono growPrep
  have phys := repT.2.2.1.core
  have typeClosed : TermClosed prepared.t rowRaw.ty :=
    termClosed_mono (check_closed_ok hrep.2.2.1.core.terms.store typeCall).toTermClosed growPrep.2.2.1
  have valueClosed (v : U32) (hints : env.Hints)
      (eq : rowRaw.kind = .Definition v hints) : ValueClosed prepared.t v :=
    (check_closed_ok hrep.2.2.1.core.terms.store (valueCall v (defValue v hints eq))).mono
      growPrep.2.2.1.cells
  obtain ⟨names, handles, admitted⟩ := plain_row_admissible phys denPrep ordinary typeClosed valueClosed (fun _ _ _ => flags)
  have ins : parse.Input.insert_decl prepared rowRaw = .ok (.Ok (), out) := by
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok] using insArc
  have fresh := install_fresh_name phys repT.2.2.2.1.complete hinv denPrep.name (insert_decl_env ins)
  have closedAtValidation : TermClosed a.t rowRaw.ty :=
    termClosed_mono (check_closed_ok hrep.2.2.1.core.terms.store typeCall).toTermClosed growA.2.2.1
  have reserved := deferred_model_reserved (entries := k.entries) repA.2.2.1.core.keys repA.2.2.1.core.terms
    (fun text slot n resolved =>
      (cached_context_rows repA.2.2.2.1 repA.2.2.1.core.keys repA.2.2.2.2.2.1.cached
        (NameMapTotal.of_unpacked repA.2.2.1.core.unpacked.2.2.2.2.2.2.2.2.2.2.2.1)
        repA.2.2.2.2.1.views text slot n).mp resolved)
    ((rowDen o).mono growA) ordinary closedAtValidation flags validated
  let job : parse.Job := ⟨alloc.sync.Arc.new rowRaw, val, isThm, lim, a.context⟩
  have body : JobBodyMatches s job d := deferred_job_body hden hnotImm rfl rfl
  have bodyPrep : JobBodyMatches prepared job d := by
    cases d <;> try exact body
    case' «axiom» sig flag => cases flag
    case' definition sig v h sf => cases sf
    case' «opaque» sig v flag => cases flag
    all_goals first | exact body | obtain ⟨v, atVal, den, atThm⟩ := body; exact ⟨v, atVal, den.mono growPrep, atThm⟩
  have mentions : ∀ nm ∈ d.mentions, nm ∈ (Model.allRows k.entries).map (·.name) := by
    intro nm mem
    have ty {q : Model.Term} (hn : DenotesTerm s rawRow.ty q) (hit : nm ∈ q.mentions) :
        nm ∈ (Model.allRows k.entries).map (·.name) := by
      obtain ⟨r, hr, atName⟩ := (typeDeps q hn).1 nm hit
      exact List.mem_map.mpr ⟨r, hr, atName⟩
    have value {v : U32} {q : Model.Term} (hv : val = some v) (hn : DenotesTerm s v q) (hit : nm ∈ q.mentions) :
        nm ∈ (Model.allRows k.entries).map (·.name) := by
      obtain ⟨r, hr, atName⟩ := (valueDeps v hv q hn).1 nm hit
      exact List.mem_map.mpr ⟨r, hr, atName⟩
    cases d with
    | «axiom» sig _ => exact ty hden.1.2.2 mem
    | definition sig v h sf =>
      obtain ⟨root, _, ds, _, den, _, _, _, _, _, atVal, _⟩ := hden
      exact (List.mem_append.mp mem).elim (ty ds.2.2) (value atVal den)
    | «theorem» sig v =>
      obtain ⟨root, ds, _, den, _, _, _, _, atVal, _⟩ := hden
      exact (List.mem_append.mp mem).elim (ty ds.2.2) (value atVal den)
    | «opaque» sig v _ =>
      obtain ⟨root, ds, _, den, _, _, _, _, atVal, _⟩ := hden
      exact (List.mem_append.mp mem).elim (ty ds.2.2) (value atVal den)
    | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
  have readyRows := repT.2.2.2.1
  have marks := repT.2.2.2.2.1
  have caches := repT.2.2.2.2.2.1
  have namesTotal := NameMapTotal.of_unpacked phys.unpacked.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sp, subset, spelled⟩ := cached_context_spelled readyRows phys.keys caches.cached namesTotal marks.views
  have spec := cached_context_rows readyRows phys.keys caches.cached namesTotal marks.views
  have strAdmOfDecl : Model.DeclHasStrTree d → StringPackageAdmitted s := by
    intro hstr
    cases d with
    | «axiom» sig _ => exact (typeDeps sig.type hden.1.2.2).2 hstr
    | definition sig v h sf =>
      obtain ⟨root, _, ds, _, den, _, _, _, _, _, atVal, _⟩ := hden
      exact hstr.elim (typeDeps sig.type ds.2.2).2 (valueDeps root atVal v den).2
    | «theorem» sig v =>
      obtain ⟨root, ds, _, den, _, _, _, _, atVal, _⟩ := hden
      exact hstr.elim (typeDeps sig.type ds.2.2).2 (valueDeps root atVal v den).2
    | «opaque» sig v _ =>
      obtain ⟨root, ds, _, den, _, _, _, _, atVal, _⟩ := hden
      exact hstr.elim (typeDeps sig.type ds.2.2).2 (valueDeps root atVal v den).2
    | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
  have strAdmLogical : StringPackageAdmitted s →
      ∀ nm ∈ Model.strLitNames, ∃ r ∈ Model.logical k.entries, r.name = nm := by
    intro hadm nm hnm
    have hadmP := StringPackageAdmitted.congr aE aV hadm
    obtain ⟨_, n, rawD, _, _, _, hdecl, hu, hp, hdenN⟩ := hadmP nm hnm
    have hrow : g.rows n = some rawD := Result.ok_injective ((readyRows.envRows.map n).symm.trans hdecl)
    obtain ⟨r, hrAll, hrDen⟩ := readyRows.sound n rawD hrow
    have hrNm : r.name = nm :=
      DenotesName.functional (readyRows.envRows.names n rawD hrow ▸ hrDen.name) hdenN
    have hrSafe : r.safe = true := by
      simp [Model.Row.safe, ← hrDen.unsafeEq, ← hrDen.partialEq, hu, hp]
    exact ⟨r, List.mem_filter.mpr ⟨hrAll, hrSafe⟩, hrNm⟩
  have strSafeRow : row.safe = true → Model.RowHasStrTree row →
      ∀ nm ∈ Model.strLitNames, nm ∈ (Model.logical k.entries).map (·.name) := by
    intro _ hstr nm hnm
    have hdeclStr : Model.DeclHasStrTree d := by
      have htyEq : row.type = sig.type := DenotesTerm.functional (rowDen o).type denSig.2.2
      cases d with
      | «axiom» sig0 flag =>
        cases flag
        · obtain ⟨ds, _, kd, _, _, _, _, _⟩ := hden
          have hkd := (rowDen o).kind; rw [kd] at hkd
          cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
          rcases hstr with h1 | h2
          · have hte := DenotesTerm.functional (rowDen o).type ds.2.2
            dsimp only [Model.DeclHasStrTree]; rwa [← hte]
          · simp [hrk] at h2
        · exact (hnotImm trivial).elim
      | definition sig0 v0 h0 sf0 =>
        cases sf0
        · obtain ⟨root0, _, ds, _, den0, _, kd, _, _, _, _, _⟩ := hden
          have hkd := (rowDen o).kind; rw [kd] at hkd
          cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
          rcases hstr with h1 | h2
          · have hte := DenotesTerm.functional (rowDen o).type ds.2.2
            exact Or.inl (by rwa [← hte])
          · simp only [hrk] at h2
            have hve := DenotesTerm.functional hkd.1 den0
            exact Or.inr (by rwa [← hve])
        all_goals exact (hnotImm trivial).elim
      | «theorem» sig0 v0 =>
        obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
        have hkd := (rowDen o).kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        rcases hstr with h1 | h2
        · have hte := DenotesTerm.functional (rowDen o).type ds.2.2
          exact Or.inl (by rwa [← hte])
        · simp [hrk] at h2
      | «opaque» sig0 v0 flag =>
        cases flag
        · obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
          have hkd := (rowDen o).kind; rw [kd] at hkd
          cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
          rcases hstr with h1 | h2
          · have hte := DenotesTerm.functional (rowDen o).type ds.2.2
            exact Or.inl (by rwa [← hte])
          · simp [hrk] at h2
        · exact (hnotImm trivial).elim
      | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
    obtain ⟨r, hrLog, rfl⟩ := strAdmLogical (strAdmOfDecl hdeclStr) nm hnm
    exact List.mem_map_of_mem hrLog
  obtain ⟨hNatC, hBoolC, predNat, predStr⟩ :=
    session_predecessor_support repT (sp := sp) (fun n _ _ => spelled n) hinv d ([row])
  have hNatL : ((∃ r ∈ Model.cone sp k.entries d ([row]), Model.RowHasNatTree r) ∨
      Model.DeclHasNatTree d) →
      ∀ nm ∈ Model.natLitNames, nm ∈ sp ∧ ∃ r ∈ Model.logical k.entries, r.name = nm := by
    rintro (hc | hdNat) nm hnm
    · exact predNat hc nm hnm
    apply session_nat_ready repT (sp := sp) (fun n _ _ => spelled n) hinv nm hnm
    have tyLit {q : Model.Term} (hn : DenotesTerm s rawRow.ty q) (hq : Model.TermHasNatTree q) :
        Spelled prepared.env nm := by
      obtain ⟨eN, kN, hnb, hcell⟩ := denotesTerm_hasNat_nodeBelow hn hq
      exact aE.symm ▸ tyRoot.2 nm ⟨eN, hnb, Or.inl ⟨⟨kN, hcell⟩, hnm⟩⟩
    have valLit {v : U32} {q : Model.Term} (hv : val = some v) (hn : DenotesTerm s v q)
        (hq : Model.TermHasNatTree q) : Spelled prepared.env nm := by
      obtain ⟨eN, kN, hnb, hcell⟩ := denotesTerm_hasNat_nodeBelow hn hq
      exact aE.symm ▸ (valRoot v hv).2 nm ⟨eN, hnb, Or.inl ⟨⟨kN, hcell⟩, hnm⟩⟩
    cases d with
    | «axiom» sig _ => exact tyLit hden.1.2.2 hdNat
    | definition sig v h sf =>
      obtain ⟨root, _, ds, _, den, _, _, _, _, _, atVal, _⟩ := hden
      exact hdNat.elim (tyLit ds.2.2) (valLit atVal den)
    | «theorem» sig v =>
      obtain ⟨root, ds, _, den, _, _, _, _, atVal, _⟩ := hden
      exact hdNat.elim (tyLit ds.2.2) (valLit atVal den)
    | «opaque» sig v _ =>
      obtain ⟨root, ds, _, den, _, _, _, _, atVal, _⟩ := hden
      exact hdNat.elim (tyLit ds.2.2) (valLit atVal den)
    | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
  have hStrL : ((∃ r ∈ Model.cone sp k.entries d ([row]), Model.RowHasStrTree r) ∨
      Model.DeclHasStrTree d) →
      ∀ nm ∈ Model.strLitNames, nm ∈ sp ∧ ∃ r ∈ Model.logical k.entries, r.name = nm := by
    rintro (hc | hdStr) nm hnm
    · exact predStr hc nm hnm
    exact session_string_ready repT (sp := sp) (fun n _ _ => spelled n) nm hnm (strAdmLogical (strAdmOfDecl hdStr) nm hnm)
  have closed : TermClosed prepared.t rowRaw.ty ∧ ∀ e ∈ job.value.toList, TermClosed prepared.t e := by
    refine ⟨typeClosed, fun e mem => ?_⟩
    exact termClosed_mono (check_closed_ok hrep.2.2.1.core.terms.store
      (valueCall e (Option.mem_toList.mp mem))).toTermClosed growPrep.2.2.1
  have ctx : EnvOK prepared.t prepared.env job.context g.rows := by
    apply envOK_change_ctx (show EnvOK prepared.t prepared.env synthetic.Context.LIVE g.rows from repT.2.2.1.live)
    intro text n reserved resolved
    have fixed : SpellingText text := by
      simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at reserved
      rcases reserved with rfl | rfl | rfl | rfl | rfl
      · refine ⟨11, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
      · refine ⟨13, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
      · refine ⟨12, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
      · refine ⟨3, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
      · refine ⟨2, ?_⟩; rw [synthetic.SPELLINGS, Array.make_val]; rfl
    exact ((spec text fixed n).mp resolved).choose_spec.2.1
  have hdcOut : DeclsClosed out.t out.env := by
    have hord : plainKind rowRaw.kind := ordinary
    have hroots : ∀ root ∈ declRoots rowRaw, RootOK prepared rowRaw.name root := by
      intro root mem
      have hokS := hrep.2.2.1.core.terms.store
      have hgrow : TermArenasExtend s.t.scope prepared.t.scope := growPrep.2.2.1
      have hltTy : rowRaw.ty.val < termLen s.t.scope :=
        (check_closed_ok hokS typeCall).toTermClosed.lt (TermArenasExtend.refl _) hokS.terms.store
      cases kd : rowRaw.kind with
      | Axiom =>
        simp only [kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at mem
        rw [mem]
        exact rootOK_mono_terms hokS hgrow hltTy aE aV tyRoot
      | Definition v hints =>
        simp only [kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with h1 | h2
        · rw [h1]; exact rootOK_mono_terms hokS hgrow hltTy aE aV tyRoot
        · rw [h2]
          have hv := defValue v hints kd
          have hltV : v.val < termLen s.t.scope :=
            (check_closed_ok hokS (valueCall v hv)).toTermClosed.lt (TermArenasExtend.refl _) hokS.terms.store
          exact rootOK_mono_terms hokS hgrow hltV aE aV (valRoot v hv)
      | Opaque =>
        simp only [kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at mem
        rw [mem]
        exact rootOK_mono_terms hokS hgrow hltTy aE aV tyRoot
      | _ => simp only [kd, plainKind] at hord
    have hmeta : declMeta rowRaw = [] := by
      cases kd : rowRaw.kind with
      | Axiom | Definition _ _ | Opaque => simp only [kd, declMeta]
      | _ => simp only [kd, plainKind] at hord
    exact declsClosed_insert_rootOK caches.declsClosed phys.envRows ins (fun _ => hord) hmeta hroots
  let entry : Model.Entry := ⟨d, [row], false, sp⟩
  obtain ⟨growOut, repOut⟩ := install_deferred_single (entry := entry) (job := job)
      repT ins names handles ordinary admitted denPrep rfl rfl ((identityOK o id k.entries sp).of_arenasExtend growPrep)
      strSafeRow appended rfl rfl flags params closed bodyPrep mentions
      (fun text fixed h hr => (spec text fixed h).mp hr) (fun nm _ => spelled nm)
      hNatC hBoolC hNatL hStrL ctx hdcOut
  have countStep : RepStep { out with jobs := s'.jobs } s' := result.symm ▸ RepStep.of_count s'.count
  exact ⟨growPrep.trans (growOut.trans (ArenasExtend.of_repFields countStep.fields)),
    ⟨sp, [row], { g with rows := Function.update g.rows rowRaw.name (some rowRaw) }, subset,
      layout _ fresh reserved, rfl, repOut.of_repStep countStep⟩⟩

/-- Deferred installation (`parse.Input.install`) for a safe constant (`Axiom false`,
`Definition .safe`, `Theorem`, `Opaque false`), chaining `reject_copy_name`, `has_root "_nested"`,
`taken`, `check_closed`, `check_dependencies`, `check_universe_scope`, `fingerprint_of`,
`validate_signature`, `insert_decl_arc`, and job queuing:
- on `.Ok ()`, appends one unchecked deferred `Entry` (matching `Model.Step.declareDeferred`)
  and preserves `Rep` and `ArenasExtend`;
- on `.Err _`, preserves `IndFailCore` (including `RepRowsForward`) before `transaction_result`. -/
theorem install_deferred_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hfp : fp = true → isThm = true)
    (hnotImm : ¬ Model.Immediate d)
    (hcall : parse.Input.install s rawRow val isThm fp = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries d rs ∧
        Rep s' { k with entries := k.entries ++ [⟨d, rs, false, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  obtain ⟨flags, identity, ordinary, params, defValue, opaqueValue, sig, denSig, denValue⟩ :=
    deferred_install_inputs hden hnotImm
  obtain ⟨row, rowDen, layout, identityOK⟩ := deferred_model_row hrep.2.2.1.core.keys hden hnotImm hfp
  have typeDen : ∃ ty, DenotesTerm s rawRow.ty ty := ⟨sig.type, denSig.2.2⟩
  cases r with
  | Err err =>
    have fail : IndFailCore s k g ctr s' := install_deferred_result hrep flags identity opaqueValue typeDen denValue hcall
    exact ⟨fail.2.1, (fun h => by cases h), fun _ h => by cases h; exact fail⟩
  | Ok u =>
    cases u
    obtain ⟨grow, sp, rs, g', subset, rows, _, rep⟩ :=
      install_deferred_sim_of_pass hrep hinv hden hfp hnotImm
        (install_deferred_result hrep flags identity opaqueValue typeDen denValue hcall)
    exact ⟨grow, fun _ => ⟨sp, rs, g', subset, rows, rep⟩, fun _ h => by cases h⟩

/-- The model step and represented state after the checks and insertion of a immediate declaration. -/
theorem install_immediate_sim_of_pass {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm : Bool}
    {d : Model.Decl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (himm : Model.Immediate d)
    (pass : ImmediateInstallPass (s := s) (s' := s') (k := k) (g := g) (ctr := ctr) rawRow val isThm) :
    ArenasExtend s s' ∧
    ∃ sp rs g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries d rs ∧
      Model.Checks sp k.entries d rs ∧
      g'.marks = g.marks ∧
      Rep s' { k with entries := k.entries ++ [⟨d, rs, true, sp⟩] } g' ctr := by
  obtain ⟨_, flag, _, ordinary, defValue, _, row, den, layout, checks, identityOK⟩ :=
    immediate_install_model hrep.2.2.1.core.keys hden himm
  obtain ⟨typeCall, valueCall, tyRoot, valRoot, a, ctx, t, out, growA, repA, aT, aE, aV, valid, ins, result⟩ := pass
  obtain ⟨growT, _, repT, validRaw⟩ := validate_signature_rep_frame repA valid
  obtain ⟨_, validated⟩ := validRaw rfl
  let rowRaw := immediateRow rawRow val isThm
  let prepared : parse.Input := { a with t := t }
  have growPrep : ArenasExtend s prepared := growA.trans growT
  have denPrep : DenotesRow prepared rowRaw row := den.mono growPrep
  have phys := repT.2.2.1.core
  have typeClosed : TermClosed prepared.t rowRaw.ty :=
    termClosed_mono (check_closed_ok hrep.2.2.1.core.terms.store typeCall).toTermClosed growPrep.2.2.1
  have valueClosed (v : U32) (hints : env.Hints)
      (eq : rowRaw.kind = .Definition v hints) : ValueClosed prepared.t v :=
    (check_closed_ok hrep.2.2.1.core.terms.store (valueCall v (defValue v hints eq))).mono
      growPrep.2.2.1.cells
  have safe (text : Str) (named : arenaCell prepared.env.names rowRaw.name.val = some text)
      (reserved : text ∈ reservedTexts) : rowRaw.unsafe_ = false ∧ rowRaw.«partial» = false := by
    obtain ⟨read, atName, _, noneShape⟩ := flagged_validation_name flag validated
    have eq := Option.some.inj (named.symm.trans atName)
    subst read
    obtain ⟨_, shape⟩ := reserved_shape_reserved reserved
    cases Result.ok_injective (noneShape.symm.trans shape)
  obtain ⟨names, handles, admitted⟩ := plain_row_admissible phys denPrep ordinary typeClosed valueClosed safe
  have ord := insert_decl_env ins
  have fresh := install_fresh_name phys repT.2.2.2.1.complete hinv denPrep.name ord
  have denA : DenotesRow a rowRaw row := den.mono growA
  have reserved := flagged_model_reserved (before := Model.allRows k.entries)
    repA.2.2.1.core.keys.tables denA.name flag validated
  have hdcOut : DeclsClosed out.t out.env := by
    have hord : plainKind rowRaw.kind := ordinary
    have hroots : ∀ root ∈ declRoots rowRaw, RootOK prepared rowRaw.name root := by
      intro root mem
      have hokS := hrep.2.2.1.core.terms.store
      have hgrow : TermArenasExtend s.t.scope prepared.t.scope := growPrep.2.2.1
      have hltTy : rowRaw.ty.val < termLen s.t.scope :=
        (check_closed_ok hokS typeCall).toTermClosed.lt (TermArenasExtend.refl _) hokS.terms.store
      cases kd : rowRaw.kind with
      | Axiom =>
        simp only [kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at mem
        rw [mem]
        exact rootOK_mono_terms hokS hgrow hltTy aE aV tyRoot
      | Definition v hints =>
        simp only [kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with h1 | h2
        · rw [h1]; exact rootOK_mono_terms hokS hgrow hltTy aE aV tyRoot
        · rw [h2]
          have hv := defValue v hints kd
          have hltV : v.val < termLen s.t.scope :=
            (check_closed_ok hokS (valueCall v hv)).toTermClosed.lt (TermArenasExtend.refl _) hokS.terms.store
          exact rootOK_mono_terms hokS hgrow hltV aE aV (valRoot v hv)
      | Opaque =>
        simp only [kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at mem
        rw [mem]
        exact rootOK_mono_terms hokS hgrow hltTy aE aV tyRoot
      | _ => simp only [kd, plainKind] at hord
    have hmeta : declMeta rowRaw = [] := by
      cases kd : rowRaw.kind with
      | Axiom | Definition _ _ | Opaque => simp only [kd, declMeta]
      | _ => simp only [kd, plainKind] at hord
    exact declsClosed_insert_rootOK repT.2.2.2.2.2.1.declsClosed phys.envRows ins (fun _ => hord) hmeta hroots
  let entry : Model.Entry := ⟨d, [row], true, []⟩
  obtain ⟨growOut, repOut⟩ :=
    install_checked_single (entry := entry) repT ins names handles ordinary admitted denPrep rfl rfl
      ((identityOK k.entries).of_arenasExtend growPrep)
      (fun hsafe => by
        unfold Model.Row.safe at hsafe
        rcases flag with hu | hp
        · have : row.unsafeFlag = true := by rw [← den.unsafeEq]; exact hu
          simp [this] at hsafe
        · have : row.partialFlag = true := by rw [← den.partialEq]; exact hp
          simp [this] at hsafe) hdcOut
  have countStep : RepStep out s' := result.symm ▸ RepStep.of_count s'.count
  exact ⟨growPrep.trans (growOut.trans (ArenasExtend.of_repFields countStep.fields)),
    ⟨[], [row], { g with rows := Function.update g.rows rowRaw.name (some rowRaw) },
      List.nil_subset _, layout _ fresh reserved, checks _, rfl, repOut.of_repStep countStep⟩⟩

/-- Immediate flagged single-row installation (`parse.Input.install`) for `Axiom true`,
`Definition .unsafe/.partial`, or `Opaque true`, chaining `reject_copy_name`, `has_root "_nested"`,
`taken`, `check_closed`, `check_uninterpreted_expr`, `validate_signature`, and `insert_decl`:
- on `.Ok ()`, appends one checked immediate `Entry` (matching `Model.Step.declareNow`, where
  `Model.Checks` is vacuous) and preserves `Rep` and `ArenasExtend`;
- on `.Err _`, preserves `IndFailCore`. -/
theorem install_immediate_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool}
    {d : Model.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hfp : fp = true → isThm = true)
    (himm : Model.Immediate d)
    (hcall : parse.Input.install s rawRow val isThm fp = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries d rs ∧
        Model.Checks sp k.entries d rs ∧
        Rep s' { k with entries := k.entries ++ [⟨d, rs, true, sp⟩] } g' ctr) ∧
(∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  obtain ⟨identity, flag, noTheorem, ordinary, defValue, opaqueValue, row, den, layout, checks, identityOK⟩ :=
    immediate_install_model hrep.2.2.1.core.keys hden himm
  have noFp : fp = false := by cases fp <;> simp_all
  subst fp
  cases r with
  | Err _ =>
    have fail : IndFailCore s k g ctr s' := install_immediate_result hrep flag identity opaqueValue hcall
    exact ⟨fail.2.1, (fun h => by cases h), fun _ _ => fail⟩
  | Ok u =>
    cases u
    obtain ⟨grow, sp, rs, g', subset, rows, checks, _, rep⟩ :=
      install_immediate_sim_of_pass hrep hinv hden himm
        (install_immediate_result hrep flag identity opaqueValue hcall)
    exact ⟨grow, fun _ => ⟨sp, rs, g', subset, rows, checks, rep⟩, fun _ h => by cases h⟩

section


private abbrev DeclareVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

def MutualRow (s : parse.Input) (u p : Bool) (m : declaration.MutualDefinition)
    (q : env.Decl × U32) (defn : Model.MutualDef) : Prop :=
  DenotesMutualDef s m defn ∧
  DenotesRow s q.1 ⟨defn.sig.name, defn.sig.params, defn.sig.type, .definition defn.value defn.hints, u, p⟩ ∧
  q.1.kind = .Definition q.2 m.hints ∧
  q.1.unsafe_ = u ∧ q.1.«partial» = p ∧ q.1.identity = none ∧ q.1.params.val.Nodup

private theorem mutual_build_loop {s : parse.Input}
    (arenas : DenotationArenasOK s) (sf : declaration.Safety) (u p : Bool) :
    ∀ (iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition) (ds : alloc.vec.Vec (env.Decl × U32)) res,
      declaration.Input.mutual_definition_block_loop iter s sf u p ds = .ok res →
      ∀ verdict finish, res = .inl (verdict, finish) →
      ∃ (built : alloc.vec.Vec (env.Decl × U32)) (more : List (env.Decl × U32)) (defs : List Model.MutualDef),
        built.val = ds.val ++ more ∧
        List.Forall₂ (fun m (pair : (env.Decl × U32) × Model.MutualDef) => MutualRow s u p m pair.1 pair.2)
          iter.val (more.zip defs) ∧
        more.length = defs.length ∧ parse.Input.mutual_definitions s built = .ok (verdict, finish) := by
  partial_induct declaration.Input.mutual_definition_block_loop
  intro loop ih iter ds res call verdict finish accepted
  obtain ⟨⟨o, iter1⟩, next, call⟩ := bind_eq_ok call
  rcases intoIter_next next with ⟨rfl, done⟩ | ⟨m, rfl, rest⟩
  · obtain ⟨⟨r, out⟩, run, call⟩ := bind_eq_ok call

    cases Result.ok_injective call
    cases accepted
    exact ⟨ds, [], [], by simp, by rw [done]; exact .nil, rfl, run⟩
  · obtain ⟨v, checkValue, call⟩ := bind_eq_ok call

    obtain ⟨state, prep, call⟩ := bind_eq_ok call
    cases v with
    | Err _ =>
      cases Result.ok_injective prep
      simp only at call
      cases Result.ok_injective call
      cases accepted
    | Ok uv =>
      cases uv
      simp only at prep
      obtain ⟨r, buildRow, prep⟩ := bind_eq_ok prep
      cases r with
      | Err _ =>
        cases Result.ok_injective prep
        simp only at call
        cases Result.ok_injective call
        cases accepted
      | Ok row =>
        simp only at prep
        obtain ⟨ds1, push, prep⟩ := bind_eq_ok prep
        cases Result.ok_injective prep
        simp only at call
        obtain ⟨built, more, defs, grown, align, sizes, run⟩ := ih _ _ _ call verdict finish accepted
        obtain ⟨sig, rawSig, denSig, params, kind, uEq, pEq, ident⟩ := into_decl_denotes_of_arenas arenas buildRow
        obtain ⟨value, read⟩ := valid_expr_denotes_of_arenas arenas checkValue
        let definition : Model.MutualDef := ⟨sig, value, hintsOfRaw m.hints⟩
        let denRow : Model.Row := ⟨sig.name, sig.params, sig.type, .definition value (hintsOfRaw m.hints), u, p⟩
        have readRow : DenotesRow s row denRow := ⟨denSig.1, denSig.2.1, denSig.2.2,
          by simp only [denRow, kind, DenotesKind]; exact ⟨read, trivial⟩, uEq, pEq⟩
        refine ⟨built, (row, m.value) :: more, definition :: defs, ?_, ?_, by simp [sizes], run⟩
        · rw [grown, vec_push_eq push]; simp
        · rw [rest]
          exact .cons ⟨⟨rawSig, read, rfl⟩, readRow, kind, uEq, pEq, ident, params⟩ align

theorem mutual_build_decls {s s' : parse.Input}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {sf : declaration.Safety} {r : DeclareVerdict}
    (arenas : DenotationArenasOK s)
    (call : declaration.Input.mutual_definition_block s defs sf = .ok (r, s')) :
    (s' = s ∧ r ≠ .Ok ()) ∨
    ∃ (built : alloc.vec.Vec (env.Decl × U32)) (values : List Model.MutualDef) (u p : Bool),
      (u = true ∨ p = true) ∧ u = (safetyOfRaw sf == .unsafe) ∧ p = (safetyOfRaw sf == .partial) ∧
      defs.val ≠ List.nil ∧ built.val.length = values.length ∧
      List.Forall₂ (fun m (pair : (env.Decl × U32) × Model.MutualDef) => MutualRow s u p m pair.1 pair.2)
        defs.val (built.val.zip values) ∧ parse.Input.mutual_definitions s built = .ok (r, s') := by
  have finish {u p : Bool} (flag : u = true ∨ p = true) (ue : u = (safetyOfRaw sf == .unsafe))
      (pe : p = (safetyOfRaw sf == .partial)) {iter : alloc.vec.into_iter.IntoIter declaration.MutualDefinition} {res}
      (intoIter : alloc.vec.IntoIteratorVec.into_iter defs = .ok iter) (notEmpty : defs.val ≠ List.nil)
      (run : declaration.Input.mutual_definition_block_loop iter s sf u p
        (alloc.vec.Vec.with_capacity (env.Decl × U32) (alloc.vec.Vec.len defs)) = .ok res)
      (verdict : (match res with | .inl pair => Result.ok pair | .inr r => Result.ok (r, s)) = .ok (r, s')) :
      (s' = s ∧ r ≠ .Ok ()) ∨
        ∃ (built : alloc.vec.Vec (env.Decl × U32)) (values : List Model.MutualDef) (u p : Bool),
          (u = true ∨ p = true) ∧ u = (safetyOfRaw sf == .unsafe) ∧ p = (safetyOfRaw sf == .partial) ∧
          defs.val ≠ List.nil ∧ built.val.length = values.length ∧
          List.Forall₂ (fun m (pair : (env.Decl × U32) × Model.MutualDef) => MutualRow s u p m pair.1 pair.2)
            defs.val (built.val.zip values) ∧ parse.Input.mutual_definitions s built = .ok (r, s') := by
    cases res with
    | inr out =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective verdict)
      exact .inl ⟨rfl, mutual_block_loop_err _ _ _ _ _ _ _ run _ rfl⟩
    | inl pair =>
      obtain ⟨rfl⟩ := Result.ok_injective verdict
      obtain ⟨built, more, values, n, read, len, call⟩ := mutual_build_loop arenas sf u p iter _ _ run r s' rfl
      have eq : iter.val = defs.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at intoIter
        cases Result.ok_injective intoIter
        rfl
      have vals : built.val = more := by simpa [alloc.vec.Vec.with_capacity] using n
      exact .inr ⟨built, values, u, p, flag, ue, pe, notEmpty, vals.symm ▸ len, eq ▸ vals.symm ▸ read, call⟩
  unfold declaration.Input.mutual_definition_block at call
  peel call as ⟨isEmpty, checkEmpty⟩
  cases isEmpty with
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨rfl, by intro no; cases no⟩
  | false =>
    have nonempty : defs.val ≠ List.nil := by
      intro empty
      unfold alloc.vec.Vec.is_empty at checkEmpty
      simp [empty] at checkEmpty
    cases sf <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at call
    case Safe =>
      unwind call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inl ⟨rfl, by intro no; cases no⟩
    case Unsafe =>
      peel call as ⟨iter, intoIter⟩
      peel call as ⟨outcome, run⟩
      exact finish (.inl rfl) rfl rfl intoIter nonempty run (by cases outcome <;> exact call)
    case Partial =>
      peel call as ⟨iter, intoIter⟩
      peel call as ⟨outcome, run⟩
      exact finish (.inr rfl) rfl rfl intoIter nonempty run (by cases outcome <;> exact call)

def MutualMemberChecked (base : parse.Input) (p : env.Decl × U32) : Prop :=
  TermClosed base.t p.1.ty ∧ ValueClosed base.t p.2 ∧
  ∃ ctx, builtins.validate base.t base.env ctx p.1 = .ok (.Ok (), base.t)

private theorem checkedMutualMember {base self : parse.Input} {q : env.Decl × U32}
    {t1 : term.Terms} {a b : parse.Input} {ps ps' : Slice U32} {scope scope' : Slice (U32 × Usize)}
    {b1 b2 : Bool} {ctx : synthetic.Context} (state : RepStep base self) (names : NameTablesOK base.env)
    (terms : TermsPhysOK base.t) (flag : q.1.unsafe_ = true ∨ q.1.«partial» = true)
    (typeClosed : parse.Input.check_closed self q.1.name q.1.ty = .ok (.Ok ()))
    (valueClosed : parse.Input.check_closed self q.1.name q.2 = .ok (.Ok ()))
    (typeRun : parse.Input.check_uninterpreted_expr self q.1.ty ps scope b1 = .ok (.Ok (), a))
    (valRun : parse.Input.check_uninterpreted_expr a q.2 ps' scope' b2 = .ok (.Ok (), b))
    (validate : builtins.validate b.t b.env ctx q.1 = .ok (.Ok (), t1)) :
    MutualMemberChecked base q ∧ RepStep base { b with t := t1 } := by
  have saved := check_uninterpreted_expr_repStep (state.fields.env.symm ▸ names) typeRun
  have afterA := state.trans saved
  have afterB := afterA.trans (check_uninterpreted_expr_repStep (afterA.fields.env.symm ▸ names) valRun)
  have keep := validate_flagged_terms flag validate
  subst t1
  have parsed := state.fields.t.symm ▸ terms.store
  refine ⟨⟨?_, ?_, ctx, ?_⟩, afterB⟩
  · exact state.fields.t ▸ (check_closed_ok parsed typeClosed).toTermClosed
  · exact state.fields.t ▸ check_closed_ok parsed valueClosed
  · rw [afterB.fields.t, afterB.fields.env] at validate
    exact validate

private theorem map_err_accepts {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {x : Result (core.result.Result T E × parse.Input)} {r : core.result.Result T E} {s : parse.Input} {f : O} {v : T}
    (hc : x = Result.ok (r, s)) (hm : core.result.Result.map_err inst r f = Result.ok (.Ok v)) :
    x = Result.ok (.Ok v, s) := by
  rw [map_err_ok_inv hm] at hc
  exact hc

private theorem mutual_scan {base : parse.Input} (terms : TermsPhysOK base.t)
    (namesOK : NameTablesOK base.env) (decls : alloc.vec.Vec (env.Decl × U32))
    (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize))
    (flagged : ∀ q ∈ decls.val, q.1.unsafe_ = true ∨ q.1.«partial» = true) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = .ok res →
      RepStep base self → (∀ q ∈ sliceRest iter, q ∈ decls.val) →
      (∃ err out, res = .inl (.Err err, out) ∧ RepStep base out) ∨
        ((∀ q ∈ sliceRest iter, MutualMemberChecked base q) ∧
          ∃ (mid : parse.Input) (dst : alloc.vec.into_iter.IntoIter (env.Decl × U32)), ∃ ins,
            RepStep base mid ∧ alloc.vec.IntoIteratorVec.into_iter decls = .ok dst ∧
            parse.Input.mutual_definitions_loop0_loop0 dst mid names scope = .ok ins ∧
            res = (match ins with | .inl out => .inr out | .inr p => .inl p)) := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih self iter res run start members
  obtain ⟨⟨o, iter1⟩, next, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest next
  obtain ⟨step, stepRun, run⟩ := bind_eq_ok run
  cases old : sliceRest iter with
  | nil =>
    rw [old, List.head?_nil] at head
    subst o
    simp only at stepRun
    obtain ⟨dst, ready, stepRun⟩ := bind_eq_ok stepRun
    obtain ⟨ins, insert, stepRun⟩ := bind_eq_ok stepRun
    refine .inr ⟨by simp, self, dst, ins, start, ready, insert, ?_⟩
    cases ins <;> (cases Result.ok_injective stepRun; cases Result.ok_injective run; rfl)
  | cons q rest =>
    rw [old, List.head?_cons] at head
    subst o
    obtain ⟨d, value⟩ := q
    have member : (d, value) ∈ decls.val := members _ (by rw [old]; exact List.Mem.head _)
    have flaggedHere := flagged _ member
    have tailMembers : ∀ q ∈ sliceRest iter1, q ∈ decls.val := by
      intro q mem
      apply members
      rw [old]
      rw [tail, old, List.tail_cons] at mem
      exact .tail _ mem
    simp only at stepRun
    have outcome : (∃ err out, step = .inl (.Err err, out) ∧ RepStep base out) ∨
        ∃ next, step = .inr (.inl (next, decls, names, scope, iter1)) ∧
          MutualMemberChecked base (d, value) ∧ RepStep base next := by
      unwind stepRun
      all_goals cases Result.ok_injective stepRun
      all_goals try
        refine .inl ⟨_, _, rfl, ?_⟩
        first
        | exact start
        | exact start.trans (check_uninterpreted_expr_repStep (start.fields.env.symm ▸ namesOK) ‹_›)
        | have s1 := start.trans (check_uninterpreted_expr_repStep (start.fields.env.symm ▸ namesOK) ‹_›)
          have s2 := s1.trans (check_uninterpreted_expr_repStep (s1.fields.env.symm ▸ namesOK) ‹_›)
          first
          | exact s2
          | have eq := validate_flagged_terms flaggedHere ‹_›
            rw [eq]
            exact s2
      have unitEq (x : Unit) : x = () := by cases x; rfl
      simp only [unitEq] at *
      have type : parse.Input.check_closed self d.name d.ty = .ok (.Ok ()) := by assumption
      have body : parse.Input.check_closed self d.name value = .ok (.Ok ()) := by assumption
      have checked := checkedMutualMember (q := (d, value)) start namesOK terms flaggedHere type body
        (map_err_accepts ‹_› ‹_›) (map_err_accepts ‹_› ‹_›) ‹_›
      exact .inr ⟨_, rfl, checked.1, checked.2⟩
    rcases outcome with ⟨err, out, rfl, state⟩ | ⟨after, rfl, ready, rep⟩
    · cases Result.ok_injective run
      exact .inl ⟨err, out, rfl, state⟩
    simp only at run
    rcases ih _ _ _ run rep tailMembers with denied | ⟨done, mid, dst, ins, kept, indices, calls, out⟩
    · exact .inl denied
    · refine .inr ⟨?_, mid, dst, ins, kept, indices, calls, out⟩
      intro h hm
      rcases List.mem_cons.mp hm with rfl | later
      · exact ready
      · exact done _ (by rw [tail, old, List.tail_cons]; exact later)

def SingletonDefs (extra : List Model.Entry) : Prop :=
  ∀ e ∈ extra, ∃ sig val hints sf, e.decl = .definition sig val hints sf ∧ e.checked = true

private theorem regroup_identity {s : parse.Input} {before extra : List Model.Entry} {entry : Model.Entry}
    {rows : U32 → Option env.Decl} (defs : SingletonDefs extra)
    (identity : DeclIdentityOK s (before ++ extra) rows) :
    DeclIdentityOK s (before ++ [entry]) rows := by
  intro n d hit
  have known := identity n d hit
  have keep {e : Model.Entry} (mem : e ∈ before ++ extra)
      (notDef : ∀ sig val hints flag, e.decl ≠ .definition sig val hints flag) :
      e ∈ before ++ [entry] := by
    rcases List.mem_append.mp mem with old | new
    · exact List.mem_append_left _ old
    · obtain ⟨sig, val, hints, flag, eq, _⟩ := defs e new
      exact (notDef sig val hints flag eq).elim
  cases hd : d.identity with
  | none => exact True.intro
  | some id =>
    rw [hd] at known
    cases id with
    | Inductive => exact known
    | Constructor => exact known
    | Theorem fp =>
      obtain ⟨e, mem, sig, val, decl, ds⟩ := known
      exact ⟨e, keep mem (by intro a b c f same; rw [decl] at same; cases same), sig, val, decl, ds⟩
    | Body val flag =>
      cases flag
      · obtain ⟨e, mem, sig, v, sf, decl, ds, value, safe⟩ := known
        exact ⟨e, keep mem (by intro a b c f same; rw [decl] at same; cases same), sig, v, sf,
          decl, ds, value, safe⟩
      · obtain ⟨e, mem, sig, v, decl, ds, value⟩ := known
        exact ⟨e, keep mem (by intro a b c f same; rw [decl] at same; cases same), sig, v,
          decl, ds, value⟩

private theorem regroup_rows {s : parse.Input} {k : Model.K} {g : RepGhost}
    {extra : List Model.Entry} {entry : Model.Entry} (defs : SingletonDefs extra)
    (all : Model.allRows extra = entry.rows)
    (h : RepRows s { k with entries := k.entries ++ extra } g) :
    RepRows s { k with entries := k.entries ++ [entry] } g := by
  have eq : Model.allRows (k.entries ++ extra) = Model.allRows (k.entries ++ [entry]) := by
    simp only [Model.allRows, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact congrArg (Model.allRows k.entries ++ ·) all
  have hlogEq : Model.logical (k.entries ++ extra) = Model.logical (k.entries ++ [entry]) :=
    congrArg (List.filter Model.Row.safe) eq
  exact ⟨h.envRows, eq ▸ h.complete, eq ▸ h.sound, regroup_identity defs h.identityOK, h.safeBlockRefs,
    fun row hmem hstr nm hnm => hlogEq ▸ h.strLitSafe row (hlogEq ▸ hmem) hstr nm hnm⟩

private theorem deferredIndices_of_all_checked (es extra : List Model.Entry)
    (checks : ∀ e ∈ extra, e.checked = true) : deferredIndices (es ++ extra) = deferredIndices es := by
  induction extra using List.reverseRecOn with
  | nil => simp
  | append_singleton init last ih =>
    rw [← List.append_assoc, deferred_indices_snoc, checks last (List.mem_append_right _ (List.mem_singleton_self _))]
    simpa only [↓reduceIte, List.append_nil] using ih (fun e mem => checks e (List.mem_append_left _ mem))

private theorem deferredIndices_mem_lt {es : List Model.Entry} {idx : Nat}
    (atIndex : idx ∈ deferredIndices es) : idx < es.length := by
  unfold deferredIndices at atIndex
  obtain ⟨i, _, eq⟩ := List.mem_filterMap.mp atIndex
  split at eq
  · cases eq
  · cases Option.some.inj eq
    exact i.isLt

theorem regroup_jobs {s : parse.Input} {k : Model.K} {g : RepGhost}
    {extra : List Model.Entry} {entry : Model.Entry} (defs : SingletonDefs extra)
    (checked : entry.checked = true) (h : RepJobs s { k with entries := k.entries ++ extra } g) :
    RepJobs s { k with entries := k.entries ++ [entry] } g := by
  have a : deferredIndices (k.entries ++ extra) = deferredIndices k.entries :=
    deferredIndices_of_all_checked _ _ (fun e mem => (defs e mem).choose_spec.choose_spec.choose_spec.choose_spec.2)
  have b : deferredIndices (k.entries ++ [entry]) = deferredIndices k.entries := by
    simp only [deferred_indices_snoc, checked, ↓reduceIte, List.append_nil]
  have len : s.jobs.val.length = (deferredIndices (k.entries ++ [entry])).length := by
    rw [b, ← a]
    exact h.model.lenEq
  refine ⟨h.jobs, h.gens, h.gensCached, len, fun i hi => ?_⟩
  have agree : (deferredIndices (k.entries ++ [entry]))[i]'(len ▸ hi) =
      (deferredIndices (k.entries ++ extra))[i]'(h.model.lenEq ▸ hi) := by simp [a, b]
  rw [agree]
  let idx := (deferredIndices (k.entries ++ extra))[i]'(h.model.lenEq ▸ hi)
  have present : idx ∈ deferredIndices k.entries := by
    rw [← a]
    exact List.getElem_mem (h.model.lenEq ▸ hi)
  have lt := deferredIndices_mem_lt present
  obtain ⟨e, lookup, waiting, rows, body, mentions, spec, spelled, hnatC, hboolC, hnatL, hstrL⟩ := h.model.entries i hi
  have eRead : (k.entries ++ [entry])[idx]? = some e := by
    rw [List.getElem?_append_left lt]
    rw [← List.getElem?_append_left (l₂ := extra) lt]
    exact lookup
  have takeEq : (k.entries ++ [entry]).take idx = (k.entries ++ extra).take idx := by
    rw [List.take_append_of_le_length lt.le, List.take_append_of_le_length lt.le]
  exact ⟨e, eRead, waiting, rows, body, takeEq.symm ▸ mentions, takeEq.symm ▸ spec, spelled,
    takeEq.symm ▸ hnatC, takeEq.symm ▸ hboolC, takeEq.symm ▸ hnatL, takeEq.symm ▸ hstrL⟩

private theorem install_checked_single_open {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {row : Model.Row} {entry : Model.Entry}
    (hrep : RepOpen s k g ctr) (call : parse.Input.insert_decl s d = .ok (.Ok (), s'))
    (namesOK : DeclNamesIn (arenaLen s.env.names) d) (handlesOK : DeclHandlesIn s.t d)
    (ordinary : plainKind d.kind) (admissible : RowOK s.t s.env d)
    (denotes : DenotesRow s d row) (one : entry.rows = [row]) (done : entry.checked = true)
    (identity : DeclIdentityOK s (k.entries ++ [entry])
      (Function.update (fun _ => none) d.name (some d)))
    (strSafe : row.safe = true → Model.RowHasStrTree row →
      ∀ nm ∈ Model.strLitNames, nm ∈ (Model.logical k.entries).map (·.name)) :
    ArenasExtend s s' ∧ RepOpen s' { k with entries := k.entries ++ [entry] }
      { g with rows := Function.update g.rows d.name (some d) } ctr := by
  have noBlock : ¬ (isInductiveKind d.kind ∨ isConstructorKind d.kind) := by
    cases kind : d.kind <;> simp only [kind, plainKind, isInductiveKind, isConstructorKind, or_false,
      not_false_eq_true] at ordinary ⊢

  obtain ⟨failed, ready, oldPhys, oldRows, marks, caches, jobs⟩ := hrep
  obtain ⟨newPhys, grow, fresh⟩ :=
    install_phys_frame oldPhys namesOK handlesOK (fun _ => ordinary)
      (fun q eq => by rw [eq] at ordinary; exact ordinary.elim) admissible call
  obtain ⟨record, _⟩ := insert_decl_frame call
  have failed' : s'.transaction_failed = false := by rw [record]; exact failed
  exact ⟨grow, failed', ready, newPhys,
    rep_rows_insert_single oldRows grow newPhys.core.envRows fresh (denotes.mono grow) one noBlock
      (identity.of_arenasExtend grow) strSafe,
    install_marks_frame marks oldPhys.core.envRows call entry,
    install_caches_frame_open oldPhys marks.views caches newPhys grow call,
    install_keeps_jobs oldPhys jobs done admissible grow call⟩

private theorem RepOpen.of_count {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {n : Usize} (h : RepOpen s k g ctr) : RepOpen { s with count := n } k g ctr := by
  obtain ⟨failed, ready, phys, rows, marks, caches, jobs⟩ := h
  have ext : ArenasExtend s { s with count := n } := ArenasExtend.of_repFields (RepStep.of_count n).fields
  refine ⟨failed, ready, ⟨{ phys.core with }, phys.partialShape, phys.live⟩,
    rows.of_arenasExtend ext rows.envRows,
    ⟨marks.mark, marks.views.congr rfl rfl, marks.readers, marks.transaction, marks.parents,
      marks.owners, marks.journaled, marks.chain, marks.nameChain, marks.depUndo, marks.outermost,
      marks.depUndoDesc, marks.outermostUndo, marks.constant, marks.model⟩,
    ⟨caches.cached, caches.packageHolder, caches.baseHolder, ?_, caches.poolPhys,
      caches.entry, ⟨caches.literals.cached, caches.literals.memo⟩, caches.stringPackageSafe,
      caches.natLitVisible,
      caches.fingerprints.mono ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩, caches.constant⟩,
    ⟨fun job mem => ?_, jobs.gens, jobs.gensCached, jobs.model.lenEq, fun i bounded => ?_⟩⟩
  · intro store mem
    rcases caches.pool store mem with fresh | ⟨tag, gen, hlive, bounded, hold, names, atReader⟩
    · exact .inl fresh
    · refine .inr ⟨tag, gen, hlive, bounded, hold, names, fun reader ctx eligible num => ?_⟩
      cases eligible with
      | captured => exact atReader _ _ .captured num
      | queued hj => exact atReader _ _ (.queued hj) num
  · have hj := jobs.jobs job mem
    exact ⟨hj.row, hj.safe, hj.params, hj.dead, hj.known, hj.env, hj.closed⟩
  · obtain ⟨entry, index, checked, ⟨row, one, hit, read⟩, body, mentions, spec, spelled, hnatC, hboolC, hnatL, hstrL⟩ :=
      jobs.model.entries i bounded
    refine ⟨entry, index, checked, ⟨row, one, hit, read.mono ext⟩, ?_, mentions, spec, spelled, hnatC, hboolC, hnatL, hstrL⟩
    cases decl : entry.decl <;> rw [decl] at body
    case' «axiom» _ flag => cases flag
    case' definition _ _ _ sf => cases sf
    case' «opaque» _ _ flag => cases flag
    all_goals first | exact body | obtain ⟨e, he, hd, hf⟩ := body; exact ⟨e, he, hd.mono ext, hf⟩

private theorem regroup_rep {base s : parse.Input} {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {extra : List Model.Entry} {entry : Model.Entry} (defs : SingletonDefs extra)
    (all : Model.allRows extra = entry.rows) (checked : entry.checked = true)
    (old : Rep base k g ctr) (marks : g'.marks = g.marks)
    (h : RepOpen s { k with entries := k.entries ++ extra } g' ctr) :
    RepOpen s { k with entries := k.entries ++ [entry] } g' ctr := by
  obtain ⟨failed, ready, phys, rows, current, caches, jobs⟩ := h
  have marks_model : RepMarksModel { k with entries := k.entries ++ [entry] } g' := by
    have before := old.2.2.2.2.1.model.append [entry]
    have ghost : { g with rows := g'.rows } = g' := by
      cases g
      cases g'
      cases marks
      rfl
    rw [← ghost]
    exact ⟨before.lenEq, before.markBounds, before.markDesc, before.markRows, before.markChecked⟩
  obtain ⟨slots, views, readers, transactions, parents, owners, journaled, chain, nameChain,
    depUndo, outermost, depUndoDesc, outermostUndo, constant, _⟩ := current
  exact ⟨failed, ready, phys, regroup_rows defs all rows,
    ⟨slots, views, readers, transactions, parents, owners, journaled, chain, nameChain,
      depUndo, outermost, depUndoDesc, outermostUndo, constant, marks_model⟩,
    caches, regroup_jobs defs checked jobs⟩

private theorem mutual_fail_of_partial {base s : parse.Input} {k : Model.K} {g g' : RepGhost} {ctr : Nat}
    {extra : List Model.Entry} (old : Rep base k g ctr) (marks : g'.marks = g.marks)
    (h : RepOpen s { k with entries := k.entries ++ extra } g' ctr)
    (grow : ArenasExtend base s) : IndFailCore base k g ctr s := by
  have gEq : { g with rows := g'.rows } = g' := by
    cases g
    cases g'
    cases marks
    rfl
  obtain ⟨failed, _, phys, rows, current, cache, _⟩ := h
  refine ⟨failed, grow, g'.rows, phys.core, ?_, ?_, ⟨cache.baseHolder, cache.constant⟩⟩
  · rw [gEq]
    intro row member
    apply rows.complete
    exact List.mem_flatMap.mpr (by
      obtain ⟨e, he, hr⟩ := List.mem_flatMap.mp member
      exact ⟨e, List.mem_append_left _ he, hr⟩)
  · rw [gEq]
    have before : RepMarksModel k g' := by
      rw [← gEq]
      have prior := old.2.2.2.2.1.model
      exact ⟨prior.lenEq, prior.markBounds, prior.markDesc, prior.markRows, prior.markChecked⟩
    obtain ⟨slots, views, readers, transactions, parents, owners, journaled, chain, nameChain,
      depUndo, outermost, depUndoDesc, outermostUndo, constant, _⟩ := current
    exact ⟨slots, views, readers, transactions, parents, owners, journaled, chain, nameChain,
      depUndo, outermost, depUndoDesc, outermostUndo, constant, before⟩

private def mutualModelRow (u p : Bool) (value : Model.MutualDef) : Model.Row :=
  ⟨value.sig.name, value.sig.params, value.sig.type, .definition value.value value.hints, u, p⟩

def mutualSingleton (sf : Model.Safety) (u p : Bool) (value : Model.MutualDef) : Model.Entry :=
  ⟨.definition value.sig value.value value.hints sf, [mutualModelRow u p value], true, []⟩

def ReadyMutualRow (base : parse.Input) (u p : Bool) (q : env.Decl × U32)
    (value : Model.MutualDef) : Prop :=
  (∃ raw, MutualRow base u p raw q value) ∧ MutualMemberChecked base q

private theorem install_mutual_member {base self out : parse.Input} {k : Model.K} {current : RepGhost} {ctr : Nat}
    {extra : List Model.Entry} {r : env.Decl × U32} {value : Model.MutualDef} {u p : Bool} {sf : Model.Safety}
    (orig : Model.Inv k) (flags : u = true ∨ p = true) (table : NameTablesOK base.env)
    (rep : RepOpen self { k with entries := k.entries ++ extra } current ctr)
    (grow : ArenasExtend base self) (checked : ReadyMutualRow base u p r value)
    (run : parse.Input.insert_decl self r.1 = .ok (.Ok (), out)) :
    ArenasExtend base out ∧
    RepOpen out { k with entries := k.entries ++ (extra ++ [mutualSingleton sf u p value]) }
      { current with rows := Function.update current.rows r.1.name (some r.1) } ctr ∧
    value.sig.params.Nodup ∧ Model.FreshName k.entries value.sig.name ∧
      Model.ReservedOK (Model.allRows k.entries) (mutualModelRow u p value) := by
  obtain ⟨⟨raw, _, den, kind, uEq, pEq, ident, nodup⟩, typeClosed, valueClosed, ctx, validated⟩ := checked
  have flagged : r.1.unsafe_ = true ∨ r.1.«partial» = true := by rw [uEq, pEq]; exact flags
  have reserved := flagged_model_reserved (before := Model.allRows k.entries) table den.name flagged validated
  let entry := mutualSingleton sf u p value
  have currentDen : DenotesRow self r.1 (mutualModelRow u p value) := den.mono grow
  have ordinary : plainKind r.1.kind := by rw [kind]; trivial
  have closedType := termClosed_mono typeClosed grow.2.2.1
  have closedVal (v : U32) (hints : env.Hints) (eq : r.1.kind = .Definition v hints) : ValueClosed self.t v := by
    rw [kind] at eq
    cases eq
    exact valueClosed.mono grow.2.2.1.cells
  have safe (text : Str) (named : arenaCell self.env.names r.1.name.val = some text) (mem : text ∈ reservedTexts) :
      r.1.unsafe_ = false ∧ r.1.«partial» = false := by
    obtain ⟨spelling, textCell, _, notReserved⟩ := flagged_validation_name flagged validated
    have here := grow.2.2.2.2.1 _ _ textCell
    have same := Option.some.inj (named.symm.trans here)
    subst spelling
    obtain ⟨_, shape⟩ := reserved_shape_reserved mem
    cases Result.ok_injective (notReserved.symm.trans shape)
  have phys := rep.2.2.1.core
  obtain ⟨names, handles, admitted⟩ := plain_row_admissible phys currentDen ordinary closedType closedVal safe
  have present : RepRowsForward self k current := by
    intro row member
    apply rep.2.2.2.1.complete
    exact List.mem_flatMap.mpr (by
      obtain ⟨e, mem, one⟩ := List.mem_flatMap.mp member
      exact ⟨e, List.mem_append_left _ mem, one⟩)
  have fresh := install_fresh_name (s' := out) phys present orig currentDen.name (insert_decl_env run)
  have identity : DeclIdentityOK self ((k.entries ++ extra) ++ [entry])
      (Function.update (fun _ => none) r.1.name (some r.1)) := by
    intro nm d lookup
    by_cases atNew : nm = r.1.name
    · subst nm
      rw [Function.update_self] at lookup
      cases Option.some.inj lookup
      rw [ident]
      trivial
    · rw [Function.update_of_ne atNew] at lookup
      cases lookup
  obtain ⟨ext, result⟩ := install_checked_single_open (entry := entry) rep run names handles ordinary admitted
    currentDen rfl rfl identity (fun hsafe => by
      unfold Model.Row.safe at hsafe
      rcases flags with hu | hp
      · simp [mutualModelRow, hu] at hsafe
      · simp [mutualModelRow, hp] at hsafe)
  have nd : value.sig.params.Nodup := install_params_nodup phys.keys ⟨currentDen.name, currentDen.params, currentDen.type⟩ nodup
  exact ⟨grow.trans ext, by simpa only [List.append_assoc] using result, nd, fresh, reserved⟩

private theorem mutual_insert_loop {base : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {u p : Bool} {sf : Model.Safety} (origRep : Rep base k g ctr) (orig : Model.Inv k)
    (flags : u = true ∨ p = true) (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input) out,
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = .ok out →
      ∀ (extra : List Model.Entry) (current : RepGhost) (vals : List Model.MutualDef),
        RepOpen self { k with entries := k.entries ++ extra } current ctr →
        current.marks = g.marks → ArenasExtend base self → List.Forall₂ (ReadyMutualRow base u p) iter.val vals →
        (∃ err finish, out = .inr (.Err err, finish) ∧ IndFailCore base k g ctr finish) ∨
        (∃ finish final, out = .inl finish ∧ final.marks = g.marks ∧ ArenasExtend base finish ∧
          RepOpen finish { k with entries := k.entries ++ (extra ++ vals.map (mutualSingleton sf u p)) } final ctr ∧
          ∀ v ∈ vals, v.sig.params.Nodup ∧ Model.FreshName k.entries v.sig.name ∧
            Model.ReservedOK (Model.allRows k.entries) (mutualModelRow u p v)) := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self out h extra current vals rep marks grow ready
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  rcases intoIter_next hn with ⟨rfl, empty⟩ | ⟨⟨d, v⟩, rfl, rest⟩
  · cases Result.ok_injective h

    rw [empty] at ready
    cases ready
    exact .inr ⟨self, current, rfl, marks, grow, by simpa using rep, by simp⟩
  · rw [rest] at ready

    obtain ⟨mdl, remaining, here, later, rfl⟩ := List.forall₂_cons_left_iff.mp ready
    obtain ⟨⟨result, output⟩, inserted, h⟩ := bind_eq_ok h
    cases result with
    | Err err =>
      cases Result.ok_injective h
      have eq := insert_decl_refused inserted
      subst output
      exact .inl ⟨err, self, rfl, mutual_fail_of_partial origRep marks rep grow⟩
    | Ok accepted =>
      cases accepted
      simp only [lift, bind_ok] at h
      have prev := origRep.2.2.1.core.keys.tables
      obtain ⟨grow', rep', params, fresh, reserved⟩ := install_mutual_member
        (sf := sf) orig flags prev rep grow here inserted
      have count := RepStep.of_count (Usize.wrapping_add output.count 1#usize) (s := output)
      rcases ih _ _ _ h _ _ _ rep'.of_count marks
        (grow'.trans (ArenasExtend.of_repFields count.fields)) later with bad | ⟨finish, final, call, currentMarks, ext, represented, restFacts⟩
      · exact .inl bad
      · refine .inr ⟨finish, final, call, currentMarks, ext, ?_, ?_⟩
        · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using represented
        · intro value mem
          rcases List.mem_cons.mp mem with rfl | other
          · exact ⟨params, fresh, reserved⟩
          · exact restFacts _ other

theorem mutual_alignment {base : parse.Input} {u p : Bool} :
    ∀ {raw : List declaration.MutualDefinition} {rs : List (env.Decl × U32)} {values : List Model.MutualDef},
      rs.length = values.length →
      List.Forall₂ (fun m (pair : (env.Decl × U32) × Model.MutualDef) => MutualRow base u p m pair.1 pair.2)
        raw (rs.zip values) →
      (∀ q ∈ rs, MutualMemberChecked base q) →
      List.Forall₂ (DenotesMutualDef base) raw values ∧
      List.Forall₂ (ReadyMutualRow base u p) rs values ∧
      List.Forall₂ (DenotesName base) (rs.map fun q => q.1.name) (values.map fun v => v.sig.name) := by
  intro raw
  induction raw with
  | nil =>
    intro rs values len relate _
    cases rs with
    | nil =>
      cases values with
      | nil => exact ⟨.nil, .nil, .nil⟩
      | cons v values => simp at len
    | cons q rs =>
      cases values with
      | nil => simp at len
      | cons v values => cases relate
  | cons m raw ih =>
    intro rs values len relate checked
    cases rs with
    | nil => cases relate
    | cons q rs =>
      cases values with
      | nil => simp at len
      | cons v values =>
        cases relate with
        | cons here rest =>
          obtain ⟨den, ready, names⟩ := ih (by simpa using len) rest
            (fun q mem => checked q (List.mem_cons_of_mem _ mem))
          exact ⟨.cons here.1 den, .cons ⟨⟨m, here⟩, checked q (List.mem_cons_self ..)⟩ ready,
            .cons here.2.1.name names⟩

theorem mutual_scan_start {base : parse.Input} {rs : alloc.vec.Vec (env.Decl × U32)}
    {r : DeclareVerdict} {out : parse.Input}
    (terms : TermsPhysOK base.t) (keys : NameTablesOK base.env)
    (flaggedRows : ∀ q ∈ rs.val, q.1.unsafe_ = true ∨ q.1.«partial» = true)
    (call : parse.Input.mutual_definitions base rs = .ok (r, out)) :
    (∃ err, r = .Err err ∧ RepStep base out) ∨
    ∃ (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)), ∃ mid iter ins,
      (rs.val.map fun q => q.1.name).Nodup ∧
      (∀ q ∈ rs.val, MutualMemberChecked base q) ∧ RepStep base mid ∧
      iter.val = rs.val ∧ parse.Input.mutual_definitions_loop0_loop0 iter mid names scope = .ok ins ∧
      (r, out) = (match ins with | .inl out => (.Ok (), out) | .inr p => p) := by
  unfold parse.Input.mutual_definitions at call
  obtain ⟨i, iterating, call⟩ := bind_eq_ok call
  obtain ⟨m, mapped, call⟩ := bind_eq_ok call
  obtain ⟨names, collected, call⟩ := bind_eq_ok call
  obtain ⟨dups, duplicate, call⟩ := bind_eq_ok call
  cases dups with
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨err, _, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .inl ⟨err, rfl, RepStep.refl _⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    have namesVal : names.val = rs.val.map (fun q => q.1.name) := by
      unfold core.slice.Slice.iter at iterating
      cases Result.ok_injective iterating
      simp only [core.iter.traits.iterator.Iterator.map.default] at mapped
      cases Result.ok_injective mapped
      have res := collect_map_slice (g := fun q : env.Decl × U32 => q.1.name)
        (fun _ x => ⟨(), rfl⟩) collected
      simpa [sliceRest, vec_deref_val] using res
    have unique : (rs.val.map fun q => q.1.name).Nodup := by
      rw [← namesVal]
      simpa only [vec_deref_val] using has_duplicates_false duplicate
    obtain ⟨i, _, call⟩ := bind_eq_ok call
    obtain ⟨m, _, call⟩ := bind_eq_ok call
    obtain ⟨scope, _, call⟩ := bind_eq_ok call
    obtain ⟨iter, start, call⟩ := bind_eq_ok call
    obtain ⟨res, scan, call⟩ := bind_eq_ok call
    have elems : sliceRest iter = rs.val := by
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at start
      cases Result.ok_injective start
      simp only [sliceRest, List.drop_zero]
      rfl
    rcases mutual_scan terms keys rs names scope flaggedRows base iter res scan (RepStep.refl _)
      (fun q mem => by rwa [elems] at mem) with ⟨err, failed, rfl, st⟩ | ⟨checked, mid, endIter, ins, st, intoIter, insert, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      exact .inl ⟨err, rfl, st⟩
    · have endElems : endIter.val = rs.val := by
        unfold alloc.vec.IntoIteratorVec.into_iter at intoIter
        cases Result.ok_injective intoIter
        rfl
      refine .inr ⟨names, scope, mid, endIter, ins, unique, ?_, st, endElems, insert, ?_⟩
      · simpa only [elems] using checked
      · cases ins <;> exact (Result.ok_injective call).symm

private theorem mutual_insert_cache_fold {names : alloc.vec.Vec U32}
    {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (s : parse.Input)
      (answer : Sum parse.Input (DeclareVerdict × parse.Input)) (k : Model.K) (g : RepGhost)
      (entries : List Model.Entry),
      EnvOK s.t s.env synthetic.Context.LIVE g.rows →
      NameTablesOK s.env →
      StoreOK s.t.u.levels s.t.scope →
      SpellingRouteTotal s →
      NameMapTotal s.env →
      RepCachesOpen s g →
      RepJobs s k g →
      List.Forall₂ (fun q e => RowOK s.t s.env q.1 ∧ e.checked = true) iter.val entries →
      parse.Input.mutual_definitions_loop0_loop0 iter s names scope = .ok answer →
      ∀ out, answer = .inl out →
        let rows := iter.val.foldl (fun (rows : U32 → Option env.Decl) q => Function.update rows q.1.name (some q.1)) g.rows
        let g' : RepGhost := { g with rows }
        RepCachesOpen out g' ∧ RepJobs out { k with entries := k.entries ++ entries } g' := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter s answer k g entries live keys terms route namesTotal caches jobs rowsOK call out finished
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, value⟩, rfl, order⟩
  · cases Result.ok_injective call
    cases finished
    rw [empty] at rowsOK ⊢
    cases rowsOK
    exact ⟨caches, by simpa using jobs⟩
  · rw [order] at rowsOK
    cases rowsOK with
    | @cons _ e _ es rowOK restOK =>
      obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
      cases status with
      | Err _ =>
        cases Result.ok_injective call
        cases finished
      | Ok admitted =>
        cases admitted
        simp only [lift, bind_ok] at call
        let post : parse.Input := { next with count := next.count.wrapping_add 1#usize }
        let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
        let k' : Model.K := { k with entries := k.entries ++ [e] }
        have envCall := insert_decl_env inserted
        obtain ⟨vacant, table, namesKept, map, keysKept, intern⟩ := env_insert_rows live.table envCall
        have th := congrArg (·.t) (insert_decl_frame inserted).1
        have views := congrArg (·.views) (insert_decl_frame inserted).1
        have grow : ArenasExtend s next := by
          simpa only [ArenasExtend, NamesPrefix, th, namesKept, keysKept] using ArenasExtend.refl s
        have liveNext : EnvOK next.t next.env synthetic.Context.LIVE g'.rows := by
          rw [th]
          exact live.insert envCall rowOK.1
        have jobsKeep := congrArg (·.jobs) (insert_decl_frame inserted).1
        have cachesNext : RepCachesOpen next g' :=
          install_caches_jobs_frame_open_of_routes live.table keys route namesTotal
            caches liveNext grow inserted next.jobs (fun _ mem => .inl (jobsKeep ▸ mem))
        have poolPost : ∀ st ∈ post.stores.val, StorePoolEntryOK post g'.rows st := by
          intro store mem
          rcases (RepCachesOpen.pool cachesNext) store mem with fresh | ⟨tag, gen, dead, bounded, hold, named, atReader⟩
          · exact .inl fresh
          · refine .inr ⟨tag, gen, dead, bounded, hold, named, fun reader ctx eligible num => ?_⟩
            cases eligible with
            | captured => exact atReader _ _ .captured num
            | queued job => exact atReader _ _ (.queued job) num
        have cachesPost : RepCachesOpen post g' :=
          { cachesNext with pool := poolPost
                            literals := ⟨cachesNext.literals.cached, cachesNext.literals.memo⟩
                            fingerprints := cachesNext.fingerprints.mono
                              ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩ }
        have jobsNext := insert_decl_keeps_jobs_of_rows live.table jobs rowOK.2 rowOK.1 grow inserted
        have jobsPost : RepJobs post k' g' := jobsNext.of_repFields (RepFieldsEq.of_count _)
        have routePost : SpellingRouteTotal post := route.of_frame views (by intro text key; simp only [post, nameGet, map])
        have totals : NameMapTotal post.env := by
          intro text
          simpa only [post, nameGet, map] using namesTotal text
        have afterKeys : NameTablesOK next.env := keys.congr namesKept map keysKept intern
        have restWF : List.Forall₂ (fun q e => RowOK post.t post.env q.1 ∧ e.checked = true) rest.val es := by
          apply restOK.imp
          intro q e h
          obtain ⟨ht, hv, hctor, hmeta, hres, safe, present, valid⟩ := h.1
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, valid⟩, h.2⟩
          · simpa only [post, th] using ht
          · simpa only [post, th] using hv
          · simpa only [post, th] using hctor
          · simpa only [post, th] using hmeta
          · simpa only [post, th] using hres
          · simpa only [post, namesKept] using safe
          · simpa only [post, namesKept] using present
        have tail := ih rest post answer k' g' es liveNext afterKeys
          (by simpa only [post, th] using terms) routePost totals cachesPost jobsPost restWF call out finished
        simpa only [g', k', order, List.foldl_cons, List.append_assoc, List.singleton_append] using tail

theorem mutual_definitions_caches_jobs {s out : parse.Input} {k : Model.K} {g : RepGhost}
    {built : alloc.vec.Vec (env.Decl × U32)} {entries : List Model.Entry}
    (live : EnvOK s.t s.env synthetic.Context.LIVE g.rows)
    (terms : TermsPhysOK s.t) (keys : NameTablesOK s.env)
    (route : SpellingRouteTotal s) (nameMapTotal : NameMapTotal s.env)
    (caches : RepCaches s g) (jobs : RepJobs s k g)
    (flags : ∀ q ∈ built.val, q.1.unsafe_ = true ∨ q.1.«partial» = true)
    (admissible : List.Forall₂ (fun q e => RowOK s.t s.env q.1 ∧ e.checked = true) built.val entries)
    (call : parse.Input.mutual_definitions s built = .ok (.Ok (), out))
    (closed : DeclsClosed out.t out.env) :
    let rows := built.val.foldl (fun (rows : U32 → Option env.Decl) q => Function.update rows q.1.name (some q.1)) g.rows
    let g' : RepGhost := { g with rows }
    RepCaches out g' ∧ RepJobs out { k with entries := k.entries ++ entries } g' := by
  rcases mutual_scan_start terms keys flags call with ⟨_, impossible, _⟩ |
    ⟨_, _, mid, iter, outcome, _, _, step, members, insert, final⟩
  · cases impossible
  · rcases outcome with ⟨ready⟩ | ⟨⟨res, refused⟩⟩
    · have outEq := congrArg Prod.snd final
      change out = ready at outEq
      subst ready
      have liveMid : EnvOK mid.t mid.env synthetic.Context.LIVE g.rows := by
        rwa [step.fields.t, step.fields.env]
      have routeMid : SpellingRouteTotal mid := route.of_frame step.fields.views (fun _ _ => by rw [step.fields.env])
      have cache := caches.of_repStep step
      have midJobs := jobs.of_repFields step.fields
      have insertRows : List.Forall₂ (fun q e => RowOK mid.t mid.env q.1 ∧ e.checked = true) iter.val entries := by
        rwa [step.fields.t, step.fields.env, members]
      have folded := mutual_insert_cache_fold iter mid (.inl out) k g entries liveMid
        (step.fields.env.symm ▸ keys) (step.fields.t.symm ▸ terms.store) routeMid
        (step.fields.env.symm ▸ nameMapTotal) (RepCaches.toOpen cache) midJobs insertRows insert out rfl
      obtain ⟨cacheOut, jobsOut⟩ := folded
      have assembled := RepCachesOpen.toRepCaches cacheOut closed
      simpa only [members] using And.intro assembled jobsOut
    · have status := congrArg Prod.fst final
      change .Ok () = res at status
      subst res
      exact (mutual_insert_loop_err _ _ _ _ _ insert _ rfl).elim

theorem mutual_aligned_flags {base : parse.Input} {u p : Bool} (flag : u = true ∨ p = true) :
    ∀ {raw : List declaration.MutualDefinition} {rs : List (env.Decl × U32)} {values : List Model.MutualDef},
      rs.length = values.length →
      List.Forall₂ (fun m (pair : (env.Decl × U32) × Model.MutualDef) => MutualRow base u p m pair.1 pair.2)
        raw (rs.zip values) →
      ∀ q ∈ rs, q.1.unsafe_ = true ∨ q.1.«partial» = true := by
  intro raw
  induction raw with
  | nil =>
    intro rs values len relate q mem
    cases rs with
    | nil => cases mem
    | cons hd tl =>
      cases values with
      | nil => simp at len
      | cons hd tl => cases relate
  | cons m raw ih =>
    intro rs values len relate q mem
    cases rs with
    | nil => cases mem
    | cons hd rs =>
      cases values with
      | nil => simp at len
      | cons v values =>
        cases relate with
        | cons here rest =>
          rcases List.mem_cons.mp mem with rfl | other
          · rw [here.2.2.2.1, here.2.2.2.2.1]; exact flag
          · exact ih (by simpa using len) rest q other

/-- `declaration.Input.mutual_definition_block`: validates every member via `valid_expr` and
`into_decl` and installs a non-empty unsafe/partial mutual definition block with `checked = true`
(`Model.Step.declareNow` on `.mutualDefs`), preserving `ArenasExtend`, producing the denoted
`defs` and `Rep` on `Ok` with the original mark stack, and preserving `IndFailCore` on `Err` (including when a handle is
unknown). -/
theorem mutual_definition_block_sim_marks {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawDefs : alloc.vec.Vec declaration.MutualDefinition} {rawSf : declaration.Safety}
    {sf : Model.Safety}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hsf : safetyOfRaw rawSf = sf)
    (hcall : declaration.Input.mutual_definition_block s rawDefs rawSf = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ defs sp rs g',
        List.Forall₂ (DenotesMutualDef s) rawDefs.val defs ∧
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.mutualDefs defs sf) rs ∧
        Model.Checks sp k.entries (.mutualDefs defs sf) rs ∧
        g'.marks = g.marks ∧
        Rep s' { k with entries := k.entries ++ [⟨.mutualDefs defs sf, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  have phys := hrep.2.2.1.core
  have failure {out : parse.Input} (step : RepStep s out) : IndFailCore s k g ctr out := by
    have kept := hrep.of_repStep step
    exact ⟨kept.1, ArenasExtend.of_repFields step.fields, g.rows, kept.2.2.1.core, kept.2.2.2.1.complete,
      kept.2.2.2.2.1, kept.2.2.2.2.2.1.baseHolder, kept.2.2.2.2.2.1.constant⟩
  rcases mutual_build_decls phys.denotationArenas hcall with ⟨rfl, rejected⟩ | ⟨built, vals, u, p, flags, uEq, pEq, filled, size, read, passed⟩
  · exact ⟨ArenasExtend.refl _, fun h => (rejected h).elim, fun _ _ => failure (RepStep.refl _)⟩
  have allFlags := mutual_aligned_flags flags size read
  rcases mutual_scan_start phys.terms phys.keys.tables allFlags passed with ⟨err, rfl, step⟩ |
    ⟨names, scope, mid, iter, ins, unique, checked, midStep, iterVal, insRun, finish⟩
  · have fail := failure step
    exact ⟨fail.2.1, (fun h => by cases h), fun _ _ => fail⟩
  obtain ⟨aligned, ready, namesAgree⟩ := mutual_alignment size read checked
  have uniq : (vals.map fun v => v.sig.name).Nodup := by
    have bi : Relator.BiUnique (DenotesName s) :=
      ⟨fun _ _ _ a b => DenotesName.inj phys.keys a b, fun _ _ _ a b => DenotesName.functional a b⟩
    exact (List.rel_nodup bi namesAgree).mp unique
  have ready' : List.Forall₂ (ReadyMutualRow s u p) iter.val vals := iterVal.symm ▸ ready
  have midRep := hrep.of_repStep midStep
  have init : RepOpen mid { k with entries := k.entries ++ [] } g ctr := by simpa using midRep.toOpen
  rcases mutual_insert_loop (sf := sf) hrep hinv flags names scope iter mid ins insRun (List.nil : List Model.Entry) g vals
    init rfl (ArenasExtend.of_repFields midStep.fields) ready' with ⟨err, failed, rfl, fail⟩ |
    ⟨out, final, rfl, marks, grew, result, newly⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj finish
    exact ⟨fail.2.1, (fun h => by cases h), fun _ _ => fail⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj finish
    have nonempty : vals ≠ List.nil := by
      intro empty
      have eq := aligned.length_eq
      rw [empty, List.length_nil] at eq
      exact filled (List.length_eq_zero_iff.mp eq)
    have sfOk : sf = .«unsafe» ∨ sf = .«partial» := by
      cases sf with
      | safe =>
        have notUnsafe : u = false := by rw [uEq, hsf]; rfl
        have notPartial : p = false := by rw [pEq, hsf]; rfl
        rw [notUnsafe, notPartial] at flags
        rcases flags with h | h <;> cases h
      | «unsafe» => exact .inl rfl
      | «partial» => exact .inr rfl
    let rows := vals.map (mutualModelRow u p)
    let entry : Model.Entry := ⟨.mutualDefs vals sf, rows, true, []⟩
    have model : Model.RowsOf k.entries (.mutualDefs vals sf) rows := by
      refine ⟨nonempty, sfOk, uniq, ?_, ?_⟩
      · intro v mem
        simpa only [mutualModelRow, uEq, pEq, hsf] using newly v mem
      · simp only [rows, uEq, pEq, hsf]
        rfl
    have grouped : Rep s' { k with entries := k.entries ++ [entry] } final ctr := by
      have defs : SingletonDefs (vals.map (mutualSingleton sf u p)) := by
        intro e mem
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
        exact ⟨_, _, _, _, rfl, rfl⟩
      have all : Model.allRows (vals.map (mutualSingleton sf u p)) = entry.rows := by
        simp only [Model.allRows, List.flatMap_map, mutualSingleton, entry, rows]
        have flatten (xs : List Model.MutualDef) :
            xs.flatMap (fun x => [mutualModelRow u p x]) = xs.map (mutualModelRow u p) := by
          induction xs with
          | nil => rfl
          | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
        exact flatten vals
      have openGrouped : RepOpen s' { k with entries := k.entries ++ [entry] } final ctr := by
        apply regroup_rep defs all rfl hrep marks
        simpa only [List.nil_append] using result
      have hdcOut : DeclsClosed s'.t s'.env :=
        (mutual_definition_block_facts phys.keys.tables phys.terms.store hrep.2.2.1.live
          hrep.2.2.2.2.2.1.declsClosed hrep.2.2.2.2.2.1.literals hcall).1
      exact openGrouped.toRep hdcOut
    exact ⟨grew, fun _ => ⟨vals, [], rows, final, aligned, List.nil_subset _, model,
      (fun _ _ _ _ _ => ⟨⟨⟩⟩), marks, grouped⟩, fun _ eq => by cases eq⟩

/-- Simulate the source mutual declaration through its declaration result. -/
theorem mutual_definition_block_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawDefs : alloc.vec.Vec declaration.MutualDefinition} {rawSf : declaration.Safety}
    {sf : Model.Safety}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hsf : safetyOfRaw rawSf = sf)
    (hcall : declaration.Input.mutual_definition_block s rawDefs rawSf = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      ∃ defs sp rs g',
        List.Forall₂ (DenotesMutualDef s) rawDefs.val defs ∧
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.mutualDefs defs sf) rs ∧
        Model.Checks sp k.entries (.mutualDefs defs sf) rs ∧
        Rep s' { k with entries := k.entries ++ [⟨.mutualDefs defs sf, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  obtain ⟨growth, accepted, refused⟩ := mutual_definition_block_sim_marks hrep hinv hsf hcall
  refine ⟨growth, ?_, refused⟩
  intro success
  obtain ⟨defs, sp, rows, g', den, spellings, rowFacts, checks, _, rep⟩ := accepted success
  exact ⟨defs, sp, rows, g', den, spellings, rowFacts, checks, rep⟩

end

/-- `parse.Input.finish_package`: on `.Ok ()`, wraps-increments `s.count` and leaves all arenas,
environment, marks, and verdicts unchanged; on `.Err _`, returns `(res, s)` verbatim, preserving
`RepPhysFailed`, `IndFailCore`, and `Rep`. -/
theorem finish_package_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {res r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.finish_package s res = .ok (r', s')) :
    r' = res ∧
    (res = .Ok () → s' = { s with count := Std.Usize.wrapping_add s.count 1#usize }) ∧
    (∀ err, res = .Err err → s' = s) ∧
    s'.t = s.t ∧ s'.env = s.env ∧ s'.package_verdicts = s.package_verdicts ∧
    (∀ rows, RepPhysFailed s rows → RepPhysFailed s' rows) ∧
    (IndFailCore s₀ k g ctr s → IndFailCore s₀ k g ctr s') ∧
    (Rep s k g ctr → Rep s' k g ctr) := by
  unfold parse.Input.finish_package at hcall
  cases res with
  | Err e =>
    cases Result.ok_injective hcall
    exact ⟨rfl, (fun h => by cases h), (fun err he => by cases he; rfl), rfl, rfl, rfl,
      (fun rows hp => hp), (fun h => h), (fun h => h)⟩
  | Ok u =>
    cases u
    obtain ⟨i, hi, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases Result.ok_injective hi
    cases Result.ok_injective hcall
    have hs : RepStep s { s with count := Std.Usize.wrapping_add s.count 1#usize } :=
      RepStep.of_count _
    refine ⟨rfl, (fun _ => rfl), (fun err he => by cases he), rfl, rfl, rfl,
      (fun rows hp => hp.of_repFields hs.fields), ?_, (fun h => h.of_repStep hs)⟩
    rintro ⟨htf, hext, rows', hpf, hrf, hm, hcf⟩
    exact ⟨hs.fields.transaction_failed.trans htf,
      hext.trans (ArenasExtend.of_repFields hs.fields), rows',
      hpf.of_repFields hs.fields, hrf.of_repFields hs.fields, hm.of_repFields hs.fields,
      hcf.of_repFields hs.fields⟩

/-! ### Quotient declarations (`quotient.rs`) -/

private theorem quotientLocalFrame {rows : U32 → Option env.Decl} {ck ck' : check.Checker} {ty res : U32}
    (pre : EnginePhysOK rows ck.en) (bound : ty.val < termLen ck.en.t.scope)
    (run : check.Checker.local ck ty none none = .ok (res, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
      res.val < termLen ck'.en.t.scope := by
  obtain ⟨terms, pref, env, resBound⟩ := checker_local_terms_phys_frame pre.terms bound (by simp) run
  unfold check.Checker.local at run
  obtain ⟨⟨ind, mid⟩, pushed, run⟩ := bind_eq_ok run
  obtain ⟨_, locals, _, rfl⟩ := push_local_spec pushed
  obtain ⟨⟨out, t⟩, made, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have names := (terms_node_phys_frame pre.terms.terms pre.names.tNames (nd := .Free ind) trivial made).2.1
  exact ⟨⟨terms, { pre.names with tNames := names }⟩, pref, env, resBound⟩

private theorem quotientAppsFrame {t t' : term.Terms} {f out : U32} {args : Slice U32}
    {names : verified_arena.Arena (alloc.sync.Arc Str)} (pre : TermsPhysOK t) (named : TermNamesIn t names)
    (bound : f.val < termLen t.scope) (run : term.Terms.apps t f args = .ok (out,t')) :
    TermsPhysOK t' ∧ TermNamesIn t' names ∧ TermsPrefix t t' ∧ out.val < termLen t'.scope ∧
      TermsBackingKept t t' := by
  have loopFrame : ∀ it src f out, term.Terms.apps_loop it src f = .ok out →
      TermsPhysOK src → TermNamesIn src names → f.val < termLen src.scope →
      TermsPhysOK out.2 ∧ TermNamesIn out.2 names ∧ TermsPrefix src out.2 ∧ out.1.val < termLen out.2.scope ∧
        TermsBackingKept src out.2 := by
    partial_induct term.Terms.apps_loop
    intro loop ih it src f out run phys names bound
    obtain ⟨⟨arg, it'⟩, _, run⟩ := bind_eq_ok run
    cases arg with
    | none =>
      cases Result.ok_injective run
      exact ⟨phys, names, Layered.Check.TermsPrefix.refl _, bound, by simp [TermsBackingKept]⟩
    | some a =>
      obtain ⟨⟨head, terms⟩, app, run⟩ := bind_eq_ok run
      obtain ⟨p, n, pref, bound⟩ := terms_app_phys_frame phys names app
      obtain ⟨phys, names, further, out, kept⟩ := ih _ _ _ _ run p n bound
      have backing := (terms_node_backing (nd := .App f a) app).2
      exact ⟨phys, names, pref.trans further, out, backing.trans kept⟩
  unfold term.Terms.apps at run
  obtain ⟨it, _, run⟩ := bind_eq_ok run
  exact loopFrame it t f (out, t') run pre named bound

private theorem quotientFailStrFrame {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {msg : Str} {f : nbe.Fail} (pre : EnginePhysOK rows en)
    (run : nbe.Engine.fail_str en msg = .ok (f, out)) : EnginePhysOK rows out := by
  unfold nbe.Engine.fail_str at run
  obtain ⟨pending, hpending, run⟩ := bind_eq_ok run
  have termOk := failure_str_fact en.t hpending
  cases Result.ok_injective run
  change nbe.Failure.Insts.CoreConvertFromShared0Str.from msg = .ok pending at hpending
  unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at hpending
  obtain ⟨_, -, hpending⟩ := bind_eq_ok hpending
  cases Result.ok_injective hpending
  exact ⟨{ pre.terms with failureExpr := fun _ h => by cases Option.some.inj h; exact termOk },
    { pre.names with failureNames := fun _ h => by cases Option.some.inj h; trivial }⟩

private theorem quotientSortFrame {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {v : nbe.V} {r : core.result.Result U32 nbe.Fail} (pre : EnginePhysOK rows en)
    (run : nbe.Engine.sort_level en v = .ok (r, out)) : EnginePhysOK rows out := by
  rw [nbe.Engine.sort_level.eq_def] at run
  obtain ⟨⟨val, next⟩, call, run⟩ := bind_eq_ok run
  have h := (engine_whnf_phys_frame pre call).1
  cases val with
  | Err err =>
    cases Result.ok_injective run
    exact h
  | Ok val =>
    peel run as ⟨view, _readView⟩
    peel run as ⟨cell, _readCell⟩
    cases cell
    all_goals first
      | (cases Result.ok_injective run; exact h)
      | (peel run as ⟨fail, pending⟩; obtain ⟨_, after⟩ := fail
         cases Result.ok_injective run
         exact quotientFailStrFrame h pending)

private theorem quotientInferTermFrame {rows : U32 → Option env.Decl} {en out : nbe.Engine}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)} {e : U32} {check1 : Bool}
    (pre : EnginePhysOK rows en)
    (run : nbe.Engine.infer_term en check1 e = .ok (r,out)) :
    EnginePhysOK rows out ∧ TermsPrefix en.t out.t := by
  unfold nbe.Engine.infer_term at run
  obtain ⟨⟨_, _⟩, infer, run⟩ := bind_eq_ok run
  obtain ⟨post, same⟩ := engine_infer_phys_frame pre infer
  obtain ⟨final, pref, _⟩ := diagnostic_verdict_phys_frame post run
  exact ⟨final, same ▸ pref⟩

private theorem quotientInferSortFrame {rows : U32 → Option env.Decl} {ck post : check.Checker}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {e : U32}
    (pre : EnginePhysOK rows ck.en)
    (run : check.Checker.infer_sort ck e true = .ok (r,post)) :
    EnginePhysOK rows post.en ∧ TermsPrefix ck.en.t post.en.t ∧ post.en.env = ck.en.env ∧
      TermsBackingKept ck.en.t post.en.t := by
  unfold check.Checker.infer_sort at run
  peel run as ⟨step, infer⟩
  obtain ⟨verdict, en⟩ := step
  obtain ⟨p1, pref1⟩ := quotientInferTermFrame pre infer
  have backing1 : TermsBackingKept ck.en.t en.t := queryInferTermBacking infer
  have ev1 := congrArg NamesKey.env (engine_infer_term_keeps_key infer)
  cases verdict with
  | Err err =>
    cases Result.ok_injective run
    exact ⟨p1, pref1, ev1, backing1⟩
  | Ok v =>
    peel run as ⟨step, found⟩
    obtain ⟨result, en'⟩ := step
    have ev2 := congrArg NamesKey.env (engine_level_of_sort_keeps_key found)
    obtain ⟨_, pref2⟩ := engine_level_of_sort_terms_phys_frame p1.terms found
    have ⟨p2, backing2⟩ : EnginePhysOK rows en' ∧ TermsBackingKept en.t en'.t := by
      unfold nbe.Engine.level_of_sort at found
      obtain ⟨⟨_, _⟩, sort, found⟩ := bind_eq_ok found
      exact ⟨(diagnostic_verdict_phys_frame (quotientSortFrame p1 sort) found).1,
        engine_sort_level_terms_frame sort ▸ queryVerdictBacking found⟩
    peel run as ⟨answer, mapped⟩
    cases answer with
    | Err err =>
      cases Result.ok_injective run
      exact ⟨p2, pref1.trans pref2, ev2.trans ev1, backing1.trans backing2⟩
    | Ok lv =>
      peel run as ⟨step, exported⟩
      obtain ⟨ret, en''⟩ := step
      cases Result.ok_injective run
      obtain ⟨p3,pref3,_⟩ := export_level_phys_frame p2 exported
      have ev3 := congrArg NamesKey.env (engine_export_level_keeps_key exported)
      exact ⟨p3, (pref1.trans pref2).trans pref3, ev3.trans (ev2.trans ev1),
        (backing1.trans backing2).trans (queryExportLevelBacking en' lv (ret, en'') exported)⟩

structure QuotBuild (rows : U32 → Option env.Decl) (start ck : check.Checker) (roots : List U32) : Prop where
  phys : EnginePhysOK rows ck.en
  pref : TermsPrefix start.en.t ck.en.t
  env : ck.en.env = start.en.env
  backing : TermsBackingKept start.en.t ck.en.t
  inRange : ∀ root ∈ roots, root.val < termLen ck.en.t.scope

private theorem QuotBuild.add {rows : U32 → Option env.Decl} {start ck next : check.Checker} {roots : List U32}
    {root : U32} (pre : QuotBuild rows start ck roots) (phys : EnginePhysOK rows next.en)
    (pref : TermsPrefix ck.en.t next.en.t) (env : next.en.env = ck.en.env)
    (keep : TermsBackingKept ck.en.t next.en.t) (bound : root.val < termLen next.en.t.scope) : QuotBuild rows start next (root :: roots) := by
  refine ⟨phys, pre.pref.trans pref, env.trans pre.env, pre.backing.trans keep, ?_⟩
  intro x mem
  rcases List.mem_cons.mp mem with rfl | prior
  · exact bound
  · exact (pre.inRange x prior).trans_le (termLen_le_of_prefix pre.phys.terms.terms.store.terms.store
        phys.terms.terms.store.terms.store pref)

private theorem QuotBuild.write {rows : U32 → Option env.Decl} {start ck : check.Checker} {roots : List U32}
    {t : term.Terms} {root : U32} (pre : QuotBuild rows start ck roots)
    (phys : TermsPhysOK t ∧ TermNamesIn t ck.en.env.names ∧ TermsPrefix ck.en.t t ∧ root.val < termLen t.scope)
    (backing : TermsBackingKept ck.en.t t) :
    QuotBuild rows start { ck with en := { ck.en with t } } (root :: roots) :=
  pre.add ⟨pre.phys.terms.withTerms phys.1 phys.2.2.1, pre.phys.names.withTerms phys.2.1⟩
    phys.2.2.1 rfl backing phys.2.2.2

theorem QuotBuild.sort {rows : U32 → Option env.Decl} {start ck : check.Checker} {roots : List U32}
    {t : term.Terms} {u root : U32} (pre : QuotBuild rows start ck roots)
    (run : term.Terms.node ck.en.t (.Sort u) = .ok (root,t)) :
    QuotBuild rows start { ck with en := { ck.en with t } } (root :: roots) :=
  pre.write (terms_node_phys_frame pre.phys.terms.terms pre.phys.names.tNames (nd := .Sort u) trivial run) (terms_node_backing run).2

theorem QuotBuild.constant {rows : U32 → Option env.Decl} {start ck : check.Checker} {roots : List U32}
    {t : term.Terms} {n root : U32} {levels : Slice U32} (pre : QuotBuild rows start ck roots)
    (bound : n.val < arenaLen start.en.env.names) (run : term.Terms.constant ck.en.t n levels = .ok (root,t)) :
    QuotBuild rows start { ck with en := { ck.en with t } } (root :: roots) := by
  have keep : TermsBackingKept ck.en.t t := by
    unfold term.Terms.constant at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    exact (terms_node_backing run).2
  exact pre.write (terms_constant_phys_frame pre.phys.terms.terms pre.phys.names.tNames (pre.env.symm ▸ bound) run) keep

theorem QuotBuild.app {rows : U32 → Option env.Decl} {start ck : check.Checker} {roots : List U32}
    {t : term.Terms} {fn arg root : U32} (pre : QuotBuild rows start ck roots)
    (run : term.Terms.app ck.en.t fn arg = .ok (root,t)) :
    QuotBuild rows start { ck with en := { ck.en with t } } (root :: roots) :=
  pre.write (terms_app_phys_frame pre.phys.terms.terms pre.phys.names.tNames run) (terms_node_backing (nd := .App fn arg) run).2

theorem QuotBuild.apps {rows : U32 → Option env.Decl} {start ck : check.Checker} {roots : List U32}
    {t : term.Terms} {fn root : U32} {args : Slice U32} (pre : QuotBuild rows start ck roots)
    (found : fn ∈ roots) (run : term.Terms.apps ck.en.t fn args = .ok (root,t)) :
    QuotBuild rows start { ck with en := { ck.en with t } } (root :: roots) := by
  obtain ⟨phys, names, pref, bound, keep⟩ :=
    quotientAppsFrame pre.phys.terms.terms pre.phys.names.tNames (pre.inRange fn found) run
  exact pre.write ⟨phys, names, pref, bound⟩ keep

theorem QuotBuild.local_ {rows : U32 → Option env.Decl} {start ck next : check.Checker} {roots : List U32}
    {ty out : U32} (pre : QuotBuild rows start ck roots) (found : ty ∈ roots)
    (run : check.Checker.local ck ty none none = .ok (out,next)) : QuotBuild rows start next (out :: roots) := by
  obtain ⟨phys, pref, env, bound⟩ := quotientLocalFrame pre.phys (pre.inRange ty found) run
  exact pre.add phys pref env (queryCheckerLocalBacking run) bound

theorem QuotBuild.bind {rows : U32 → Option env.Decl} {start ck next : check.Checker} {roots : List U32}
    {vars : Slice U32} {body out : U32} (pre : QuotBuild rows start ck roots) (found : body ∈ roots)
    (members : ∀ v ∈ vars.val, v ∈ roots) (run : check.Checker.bind ck vars body false = .ok (out,next)) :
    QuotBuild rows start next (out :: roots) := by
  obtain ⟨phys, pref, bound⟩ := checker_bind_phys_frame pre.phys (fun v mem => pre.inRange v (members v mem))
    (pre.inRange body found) run
  have env := (checker_bind_terms_phys_frame pre.phys.terms (fun v mem => pre.inRange v (members v mem))
    (pre.inRange body found) run).2.2.1
  exact pre.add phys pref env (checker_bind_backing run) bound

/-- A returning `named_const` adds the resolved constant to the build: the resolved name has a present row, whose name
is in range. A refusal returns its input checker. -/
theorem QuotBuild.named_const {rows : U32 → Option env.Decl} {start ck next : check.Checker} {roots : List U32}
    {nm : Str} {us : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (pre : QuotBuild rows start ck roots) (run : check.Checker.named_const ck nm us = .ok (r, next)) :
    (∀ out, r = .Ok out → QuotBuild rows start next (out :: roots)) ∧ (∀ err, r = .Err err → next = ck) := by
  unfold check.Checker.named_const at run
  obtain ⟨resolved, -, run⟩ := bind_eq_ok run
  cases resolved with
  | Err _ =>
    cases Result.ok_injective run
    exact ⟨fun _ hit => (by cases hit), fun _ _ => rfl⟩
  | Ok n =>
    obtain ⟨found, found_run, run⟩ := bind_eq_ok run
    cases found with
    | Err _ =>
      cases Result.ok_injective run
      exact ⟨fun _ hit => (by cases hit), fun _ _ => rfl⟩
    | Ok d =>
      obtain ⟨⟨root, t⟩, made, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      have present := (env_get_rows pre.phys.names.envRows n d).mp found_run
      have named := pre.phys.names.envRows.names n d present
      have bound : n.val < arenaLen start.en.env.names := by
        rw [← pre.env, ← named]
        exact (pre.phys.names.envNames n d present).1
      refine ⟨fun out hit => ?_, fun _ hit => by cases hit⟩
      cases hit
      exact pre.constant bound made

/-- A `named_const` on either verdict keeps a build. -/
theorem QuotBuild.named_const_any {rows : U32 → Option env.Decl} {start ck next : check.Checker} {roots : List U32}
    {nm : Str} {us : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (pre : QuotBuild rows start ck roots) (run : check.Checker.named_const ck nm us = .ok (r, next)) :
    ∃ roots', QuotBuild rows start next roots' := by
  cases r with
  | Ok out => exact ⟨_, (pre.named_const run).1 out rfl⟩
  | Err err => exact ⟨roots, (pre.named_const run).2 err rfl ▸ pre⟩

/-- Interning a successor level keeps a build and its roots. -/
theorem QuotBuild.succ {rows : U32 → Option env.Decl} {start ck : check.Checker} {roots : List U32}
    {t : term.Terms} {l one : U32} (pre : QuotBuild rows start ck roots)
    (run : term.Terms.succ ck.en.t l = .ok (one, t)) :
    QuotBuild rows start { ck with en := { ck.en with t } } roots := by
  unfold term.Terms.succ term.Universes.succ at run
  obtain ⟨step, call, run⟩ := bind_eq_ok run
  obtain ⟨i, u⟩ := step
  have leveled : term.Terms.level ck.en.t (.Succ l) = .ok (i, { ck.en.t with u }) := by
    simp only [term.Terms.level, call, bind_ok, Aeneas.Std.uncurry_apply_pair]
  cases Result.ok_injective run
  obtain ⟨phys, names, pref, -⟩ :=
    terms_level_phys_frame pre.phys.terms.terms pre.phys.names.tNames (u := .Succ l) trivial leveled
  refine ⟨⟨pre.phys.terms.withTerms phys pref, pre.phys.names.withTerms names⟩, pre.pref.trans pref, pre.env,
    pre.backing.trans (terms_level_backing leveled).2, fun x mem => ?_⟩
  exact (pre.inRange x mem).trans_le (termLen_le_of_prefix pre.phys.terms.terms.store.terms.store
    phys.store.terms.store pref)

private theorem roots_cons {x : U32} {xs ys : List U32} (first : x ∈ ys)
    (tail : ∀ v ∈ xs, v ∈ ys) : ∀ v ∈ x :: xs, v ∈ ys := by
  intro v mem
  rcases List.mem_cons.mp mem with rfl | rest
  · exact first
  · exact tail v rest

local macro "quot_vars" : tactic => `(tactic|
  (simp only [to_slice_make_val]
   repeat (apply roots_cons; qmem)
   exact fun _ h => nomatch h))

-- The quotient signatures share a prefix and then build distinct binders for their four sorts.
open scoped Model.ProofParts

start_proof quotientTypePhysicalFrame {rows : U32 → Option env.Decl} {ck ck' : check.Checker} {d : env.Decl}
    {kind : Str} {quot mk eq u v : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (pre : EnginePhysOK rows ck.en) (ty : d.ty.val < termLen ck.en.t.scope)
    (quotBound : quot.val < arenaLen ck.en.env.names) (mkBound : mk.val < arenaLen ck.en.env.names)
    (eqBound : kind = toStr "lift" → eq.val < arenaLen ck.en.env.names)
    (run : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (r,ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
      TermsBackingKept ck.en.t ck'.en.t := by
  have start : QuotBuild rows ck ck ([d.ty]) := ⟨pre, Layered.Check.TermsPrefix.refl _, rfl, by simp [TermsBackingKept], by simpa⟩
  unfold quotient.check_quotient_type at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨su,t⟩, hsu, run⟩ := bind_eq_ok run
  have bSort := start.sort hsu
  obtain ⟨⟨prop,t1⟩, hProp, run⟩ := bind_eq_ok run
  have bProp := bSort.sort hProp
  obtain ⟨⟨alpha,ck1⟩, hAlpha, run⟩ := bind_eq_ok run
  have bAlpha := bProp.local_ (by qmem) hAlpha
  obtain ⟨⟨a,ck2⟩, ha, run⟩ := bind_eq_ok run
  have ba := bAlpha.local_ (by qmem) ha
  obtain ⟨⟨b,ck3⟩, hb, run⟩ := bind_eq_ok run
  have bb := ba.local_ (by qmem) hb
  obtain ⟨⟨rt,ck4⟩, hrt, run⟩ := bind_eq_ok run
  have bRt := bb.bind (by qmem) (by quot_vars) hrt
  obtain ⟨⟨rel,ck5⟩, hRel, run⟩ := bind_eq_ok run
  have bRel := bRt.local_ (by qmem) hRel
  obtain ⟨⟨q,t2⟩, hq, run⟩ := bind_eq_ok run
  have bq := bRel.constant quotBound hq
  obtain ⟨⟨q1,t3⟩, hq1, run⟩ := bind_eq_ok run
  have bq1 := bq.apps (by qmem) hq1
  obtain ⟨isType, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨ck6, expected⟩, build, run⟩ := bind_eq_ok run
  have ready : ∃ roots, QuotBuild rows ck ck6 roots ∧ d.ty ∈ roots := by
    by_cases atType : isType = true
    · simp only [atType, ↓reduceIte] at build
      obtain ⟨⟨_,_⟩, h, build⟩ := bind_eq_ok build
      cases Result.ok_injective build
      exact ⟨_, bq1.bind (by qmem) (by quot_vars) h, by qmem⟩
    · simp only [atType] at build
      obtain ⟨isCtor, -, build⟩ := bind_eq_ok build
      by_cases atCtor : isCtor = true
      · simp only [atCtor, ↓reduceIte] at build
        obtain ⟨⟨_,_⟩, h, build⟩ := bind_eq_ok build
        cases Result.ok_injective build
        exact ⟨_, bq1.bind (by qmem) (by quot_vars) h, by qmem⟩
      · simp only [atCtor] at build
        obtain ⟨isLift, hLift, build⟩ := bind_eq_ok build
        by_cases atLift : isLift = true
        · have kindLift : kind = toStr "lift" := by simpa only [atLift, decide_eq_true_eq] using (str_eq_ok hLift).symm
          simp only [atLift, ↓reduceIte] at build
          obtain ⟨⟨sv,t4⟩, hSv, build⟩ := bind_eq_ok build
          have bSv := bq1.sort hSv
          obtain ⟨⟨beta,ck7⟩, hBeta, build⟩ := bind_eq_ok build
          have bBeta := bSv.local_ (by qmem) hBeta
          obtain ⟨⟨ft,ck8⟩, hFt, build⟩ := bind_eq_ok build
          have bFt := bBeta.bind (by qmem) (by quot_vars) hFt
          obtain ⟨⟨f,ck9⟩, hf, build⟩ := bind_eq_ok build
          have bf := bFt.local_ (by qmem) hf
          obtain ⟨⟨rab,t5⟩, hRab, build⟩ := bind_eq_ok build
          have bRab := bf.apps (by qmem) hRab
          obtain ⟨⟨h,ck10⟩, hh, build⟩ := bind_eq_ok build
          have bh := bRab.local_ (by qmem) hh
          obtain ⟨⟨fa,t6⟩, hFa, build⟩ := bind_eq_ok build
          have bFa := bh.app hFa
          obtain ⟨⟨fb,t7⟩, hFb, build⟩ := bind_eq_ok build
          have bFb := bFa.app hFb
          obtain ⟨⟨eq1,t8⟩, hEq1, build⟩ := bind_eq_ok build
          have bEq1 := bFb.constant (eqBound kindLift) hEq1
          obtain ⟨⟨eq2,t9⟩, hEq2, build⟩ := bind_eq_ok build
          have bEq2 := bEq1.apps (by qmem) hEq2
          obtain ⟨⟨ht,ck11⟩, hHt, build⟩ := bind_eq_ok build
          have bHt := bEq2.bind (by qmem) (by quot_vars) hHt
          obtain ⟨⟨h1,ck12⟩, hH1, build⟩ := bind_eq_ok build
          have bH1 := bHt.local_ (by qmem) hH1
          obtain ⟨⟨x,ck13⟩, hx, build⟩ := bind_eq_ok build
          have bx := bH1.local_ (by qmem) hx
          obtain ⟨⟨_,_⟩, h, build⟩ := bind_eq_ok build
          cases Result.ok_injective build
          exact ⟨_, bx.bind (by qmem) (by quot_vars) h, by qmem⟩
        · simp only [atLift] at build
          obtain ⟨isInd, _, build⟩ := bind_eq_ok build
          obtain ⟨_, _, build⟩ := bind_eq_ok build
          obtain ⟨⟨x,ck7⟩, hx, build⟩ := bind_eq_ok build
          have bx := bq1.local_ (by qmem) hx
          obtain ⟨⟨bt,ck8⟩, hBt, build⟩ := bind_eq_ok build
          have bBt := bx.bind (by qmem) (by quot_vars) hBt
          obtain ⟨⟨beta,ck9⟩, hBeta, build⟩ := bind_eq_ok build
          have bBeta := bBt.local_ (by qmem) hBeta
          obtain ⟨⟨ctor,t4⟩, hCtor, build⟩ := bind_eq_ok build
          have bCtor := bBeta.constant mkBound hCtor
          obtain ⟨⟨ctor1,t5⟩, hCtor1, build⟩ := bind_eq_ok build
          have bCtor1 := bCtor.apps (by qmem) hCtor1
          obtain ⟨⟨ba,t6⟩, hBa, build⟩ := bind_eq_ok build
          have bBa := bCtor1.app hBa
          obtain ⟨⟨ht,ck10⟩, hHt, build⟩ := bind_eq_ok build
          have bHt := bBa.bind (by qmem) (by quot_vars) hHt
          obtain ⟨⟨h,ck11⟩, hh, build⟩ := bind_eq_ok build
          have bh := bHt.local_ (by qmem) hh
          obtain ⟨⟨x1,ck12⟩, hX1, build⟩ := bind_eq_ok build
          have bX1 := bh.local_ (by qmem) hX1
          obtain ⟨⟨bx,t7⟩, hBx, build⟩ := bind_eq_ok build
          have bBx := bX1.app hBx
          obtain ⟨⟨_,_⟩, h, build⟩ := bind_eq_ok build
          cases Result.ok_injective build
          exact ⟨_, bBx.bind (by qmem) (by quot_vars) h, by qmem⟩
  clear * - ready run

finish_proof quotientTypePhysicalFrame := by
  obtain ⟨roots, ready, -⟩ := ready
  obtain ⟨sameShape, _, run⟩ := bind_eq_ok run
  cases sameShape with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨ready.phys, ready.pref, ready.env, ready.backing⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨res, ck7⟩, infer, run⟩ := bind_eq_ok run
    have ⟨out, pref, env, backing⟩ := quotientInferSortFrame ready.phys infer
    cases res <;> cases Result.ok_injective run <;> exact ⟨out, ready.pref.trans pref, env.trans ready.env, ready.backing.trans backing⟩

theorem quotientTypePhysical {rows : U32 → Option env.Decl} {ck ck' : check.Checker} {d : env.Decl}
    {kind : Str} {quot mk eq u v : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (pre : EnginePhysOK rows ck.en) (ty : d.ty.val < termLen ck.en.t.scope)
    (quotBound : quot.val < arenaLen ck.en.env.names) (mkBound : mk.val < arenaLen ck.en.env.names)
    (eqBound : kind = toStr "lift" → eq.val < arenaLen ck.en.env.names)
    (run : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (r,ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
      TermsBackingKept ck.en.t ck'.en.t := by
  exact quotientTypePhysicalFrame pre ty quotBound mkBound eqBound run

private theorem quotientWireString {s : String} (short : s.length ≤ 1000)
    (ascii : (s.toList.all fun c => decide (c.toNat < 128)) = true) : strToUTF8? (toStr s) = some s := by
  have bytes : ∀ c ∈ s.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  apply strToUTF8_of_bytes
  rw [bv, toStr_ascii (lit_fits _ short) bytes, sbv_ascii bytes]

theorem quotientWireStrings :
    strToUTF8? (toStr "type") = some "type" ∧ strToUTF8? (toStr "ctor") = some "ctor" ∧
      strToUTF8? (toStr "lift") = some "lift" ∧ strToUTF8? (toStr "ind") = some "ind" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact quotientWireString (by decide) (by decide)

private theorem quotient_schema_reads {s : parse.Input} {quot mk eq u v : U32}
    {quotNm mkNm eqNm uNm vNm : Model.Name} {qk : Model.QuotKind}
    (qKey : DenotesName s quot quotNm) (mkKey : DenotesName s mk mkNm)
    (eqKey : qk = .lift → DenotesName s eq eqNm)
    (du : DenotesLevel s u (.param uNm)) (dv : qk = .lift → DenotesLevel s v (.param vNm))
    (zero : DenotesLevel s 0#u32 .zero) :
    ReservedReads s
      (quotSigRaw (toStr (match qk with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
        quot mk eq u v)
      (Model.canonicalQuotTypeAt qk quotNm mkNm eqNm (if qk = .lift then [uNm, vNm] else [uNm])) := by
  cases qk
  all_goals
    simp (disch := (rw [U32.max_eq]; decide)) only [quotSigRaw, quotTypeRaw, quotCtorRaw, quotLiftRaw, quotIndRaw,
      quotRelRaw, Model.canonicalQuotTypeAt, toStr_eq_iff, String.reduceEq, reduceCtorEq, ↓reduceIte]
    repeat first
      | exact reserved_bound
      | exact reserved_sort zero
      | exact reserved_sort du
      | exact reserved_sort (dv rfl)
      | exact reserved_const qKey (.cons du .nil)
      | exact reserved_const mkKey (.cons du .nil)
      | exact reserved_const (eqKey rfl) (.cons (dv rfl) .nil)
      | apply reserved_pi
      | apply reserved_app

private theorem quotient_type_meaning {s : parse.Input} {ck ck' : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {qk : Model.QuotKind} {quotNm mkNm eqNm uNm vNm : Model.Name} {dTy : Model.Term}
    (store : StoreOK ck.en.t.u.levels ck.en.t.scope) (bound : d.ty.val < termLen ck.en.t.scope)
    (hdTy : DenotesTerm { s with t := ck.en.t } d.ty dTy)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : qk = .lift → DenotesName s eq eqNm)
    (hu : DenotesLevel { s with t := ck.en.t } u (.param uNm))
    (hv : qk = .lift → DenotesLevel { s with t := ck.en.t } v (.param vNm))
    (zero : arenaCell ck.en.t.u.levels 0 = some .Zero)
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (run : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (.Ok (), ck')) :
    dTy = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm (if qk = .lift then [uNm, vNm] else [uNm]) := by
  obtain ⟨raw, read⟩ := store.terms.decodes d.ty bound
  have same := (check_quotient_type_sig store read run).1
  have decode := quotient_schema_reads (s := { s with t := ck.en.t }) (qk := qk)
    hquot hmk heq hu hv (.zero zero)
  obtain ⟨ty, ct, lf, ind⟩ := quotientWireStrings
  cases qk
  case' type => have which := strToUTF8?_inj hkind ty
  case' ctor => have which := strToUTF8?_inj hkind ct
  case' lift => have which := strToUTF8?_inj hkind lf
  case' ind => have which := strToUTF8?_inj hkind ind
  all_goals
    rw [which] at same
    rw [same] at read
    exact DenotesTerm.functional hdTy (decode _ read)

theorem quotientNameBound {s : parse.Input} {n : U32} {nm : Model.Name}
    (keys : NameKeysOK s.env) (den : DenotesName s n nm) : n.val < arenaLen s.env.names := by
  rw [keys.tables.2.2.1]
  cases den <;> exact keys.tables.2.1.some_lt ‹_›

private theorem quotientEqTypeRead {s : parse.Input} {eu : U32} {uNm eqNm : Model.Name}
    (hu : DenotesLevel s eu (.param uNm)) (zero : DenotesLevel s 0#u32 .zero) :
    ReservedReads s (eqTypeRaw eu) (Model.expectedEqType eqNm ([uNm])) :=
  reserved_pi (reserved_sort hu) (reserved_pi reserved_bound (reserved_pi reserved_bound (reserved_sort zero)))

private theorem quotientEqReflRead {s : parse.Input} {eu eq : U32} {uNm eqNm : Model.Name}
    (hu : DenotesLevel s eu (.param uNm)) (heq : DenotesName s eq eqNm) :
    ReservedReads s (eqReflRaw eq eu) (Model.expectedEqReflType eqNm ([uNm])) :=
  reserved_pi (reserved_sort hu) (reserved_pi reserved_bound
    (reserved_app (reserved_app (reserved_app (reserved_const heq (.cons hu .nil)) reserved_bound)
      reserved_bound) reserved_bound))

-- The two signature comparisons follow construction of the former and constructor schemas.
theorem quotientEqPhysical {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {eq eu : U32} {eqInfo eqCtor : env.Decl} {rawInfo rawCtor : RawTerm}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (pre : EnginePhysOK rows ck.en)
    (eqName : eq.val < arenaLen ck.en.env.names)
    (bound : eqCtor.ty.val < termLen ck.en.t.scope)
    (levelBound : eu.val < arenaLen ck.en.t.u.levels)
    (infoRead : RawTermDenotes (termCell ck.en.t.scope) eqInfo.ty rawInfo)
    (ctorRead : RawTermDenotes (termCell ck.en.t.scope) eqCtor.ty rawCtor)
    (run : quotient.check_eq ck eq eu eqInfo eqCtor = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
      TermsBackingKept ck.en.t ck'.en.t ∧
      (r = .Ok () → rawInfo = eqTypeRaw eu ∧
        ∀ p, eqCtor.params.val = [p] → arenaCell ck.en.t.u.levels eu.val = some (.Param p) →
        rawCtor = eqReflRaw eq eu) := by
  have start : QuotBuild rows ck ck ([eqCtor.ty]) :=
    ⟨pre, Layered.Check.TermsPrefix.refl _, rfl, by simp [TermsBackingKept], by simpa⟩
  have qStart : QS ck.en.t ck.en.t ck.en.locals ([(eqInfo.ty, rawInfo), (eqCtor.ty, rawCtor)]) ([]) := by
    refine ⟨pre.terms.terms.store, ?_, ?_, TermArenasExtend.refl _, ScopeOnly.refl _⟩
    · intro p present
      rcases List.mem_cons.mp present with rfl | ctor
      · exact infoRead
      · rw [List.mem_singleton] at ctor
        cases ctor
        exact ctorRead
    · simp
  unfold quotient.check_eq at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨sort, t⟩, hSort, run⟩ := bind_eq_ok run
  have bSort := start.sort hSort
  have qSort := qs_node (n := .Sort eu) (r := .sort eu) qStart rfl hSort
  obtain ⟨⟨prop, t1⟩, hProp, run⟩ := bind_eq_ok run
  have bProp := bSort.sort hProp
  have qProp := qs_node (n := .Sort 0#u32) (r := .sort 0#u32) qSort rfl hProp
  obtain ⟨⟨a, ck1⟩, ha, run⟩ := bind_eq_ok run
  have ba := bProp.local_ (by qmem) ha
  obtain ⟨ia, iA, lenA, qa, _, _⟩ := qs_local (ck := { ck with en := { ck.en with t := t1 } }) qProp (by qmem) ha
  obtain ⟨⟨x, ck2⟩, hx, run⟩ := bind_eq_ok run
  have bx := ba.local_ (by qmem) hx
  obtain ⟨ix, iX, lenX, qx, _, _⟩ := qs_local (ck := ck1) qa (by qmem) hx
  obtain ⟨⟨y, ck3⟩, hy, run⟩ := bind_eq_ok run
  have by' := bx.local_ (by qmem) hy
  obtain ⟨iy, iY, lenY, qy, _, _⟩ := qs_local (ck := ck2) qx (by qmem) hy
  obtain ⟨⟨expected, ck4⟩, hExpected, run⟩ := bind_eq_ok run
  have bExpected := by'.bind (by qmem) (by quot_vars) hExpected
  obtain ⟨sameLocals, qExpected, _, _⟩ := qs_bind (ck := ck3)
    (xs := [(ia, .sort eu), (ix, .free ia), (iy, .free ia)]) qy
    (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil)))
    (by simp) (by qmem) hExpected
  obtain ⟨compared, comparedRun, run⟩ := bind_eq_ok run
  cases compared with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨bExpected.phys, bExpected.pref, bExpected.env, bExpected.backing, fun h => by cases h⟩
  | true =>
    simp only [↓reduceIte] at run
    unfold term.Terms.same_structure at comparedRun
    have sameInfo := same_true _ qExpected.ok.terms.store _ _ _ comparedRun rfl _ _
      (qExpected.raws _ (List.Mem.head _)) (qExpected.raws (eqInfo.ty, rawInfo) (by qmem))
    obtain ⟨⟨eqTerm, t2⟩, hEqTerm, run⟩ := bind_eq_ok run
    have bEqTerm := bExpected.constant eqName hEqTerm
    have qEqTerm := qs_constant qExpected hEqTerm
    obtain ⟨⟨app, t3⟩, hApp, run⟩ := bind_eq_ok run
    have bApp := bEqTerm.apps (by qmem) hApp
    have qApp := qs_apps qEqTerm (by qmem)
      (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) (.cons (by qmem) .nil))) hApp
    obtain ⟨⟨expectedCtor, ck5⟩, hExpectedCtor, run⟩ := bind_eq_ok run
    have bCtor := bApp.bind (by qmem) (by quot_vars) hExpectedCtor
    obtain ⟨_, qCtor, _, _⟩ := qs_bind (ck := { ck4 with en := { ck4.en with t := t3 } })
      (xs := [(ia, .sort eu), (ix, .free ia)]) qApp
      (by simp only [to_slice_make_val]; exact .cons (by qmem) (.cons (by qmem) .nil))
      (by simp) (by qmem) hExpectedCtor
    obtain ⟨⟨actual, t4⟩, inst, run⟩ := bind_eq_ok run
    have levelsEq : ck5.en.t.u = ck.en.t.u := qCtor.scope.u
    have bInst := bCtor.write (terms_instantiate_levels_phys_frame bCtor.phys.terms.terms bCtor.phys.names.tNames
      (bCtor.inRange _ (by qmem)) (by simpa only [to_slice_make_val, List.mem_singleton, forall_eq, levelsEq] using levelBound) inst)
      (terms_instantiate_levels_backing inst)
    obtain ⟨matched, comparedCtor, run⟩ := bind_eq_ok run
    cases matched with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      cases Result.ok_injective run
      exact ⟨bInst.phys, bInst.pref, bInst.env, bInst.backing, fun h => by cases h⟩
    | true =>
      simp only [↓reduceIte] at run
      cases Result.ok_injective run
      refine ⟨bInst.phys, bInst.pref, bInst.env, bInst.backing, fun _ => ⟨?_, ?_⟩⟩
      · change _ = rawInfo at sameInfo
        rw [← sameInfo]
        unfold eqTypeRaw
        qclose
      · intro p params paramCell
        have aligned : List.Forall₂ (fun l n : U32 => arenaCell ck5.en.t.u.levels l.val = some (.Param n))
            (eu :: List.nil) eqCtor.params.val := by
          rw [params]
          exact .cons (levelsEq.symm ▸ paramCell) .nil
        have identity := instantiate_levels_identity bCtor.phys.terms.terms.levels
          (by simpa only [to_slice_make_val, vec_deref_val] using aligned) inst
        obtain ⟨rfl, rfl⟩ := identity
        have same := same_true _ qCtor.ok.terms.store _ _ _ comparedCtor rfl _ _
          (qCtor.raws _ (List.Mem.head _)) (qCtor.raws (eqCtor.ty, rawCtor) (by qmem))
        change _ = rawCtor at same
        rw [← same]
        unfold eqReflRaw
        qclose

/-- Quotient helper 1 (`quotient.check_eq`, `quotient.rs:255-282`):
verifies by structural α-equality (`Terms::same_structure`) that `eqInfo` and `eqCtor` match the
canonical `Eq` schema at universe `eu`, preserving `EnginePhysOK` and `TermsPrefix`. When
`eqCtor.params` is the single parameter `p` whose `.Param p` level is `eu`,
`Terms::instantiate_levels` takes its `verified_level_subst::identity` fast path (no `make_max`
normalization; `Check.instantiate_levels_identity`) and `same_structure` pins `eqCtorTy`
syntactically to `Model.expectedEqReflType eqNm [uNm]`. -/
theorem quotient_check_eq_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {eq eu : U32} {eqInfo eqCtor : env.Decl}
    {eqNm uNm : Model.Name} {eqTy eqCtorTy : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (henv : ck.en.env = s.env)
    (heq : DenotesName s eq eqNm)
    (heu : DenotesLevel { s with t := ck.en.t } eu (.param uNm))
    (hinfoH : DeclHandlesIn ck.en.t eqInfo ∧ DeclNamesIn (arenaLen ck.en.env.names) eqInfo)
    (hctorH : DeclHandlesIn ck.en.t eqCtor ∧ DeclNamesIn (arenaLen ck.en.env.names) eqCtor)
    (hinfoTy : DenotesTerm { s with t := ck.en.t } eqInfo.ty eqTy)
    (hctorTy : DenotesTerm { s with t := ck.en.t } eqCtor.ty eqCtorTy)
    (hcall : quotient.check_eq ck eq eu eqInfo eqCtor = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (r = .Ok () →
      eqTy = Model.expectedEqType eqNm ([uNm]) ∧
      ∀ p, eqCtor.params.val = [p] →
        arenaCell ck.en.t.u.levels eu.val = some (.Param p) →
        eqCtorTy = Model.expectedEqReflType eqNm ([uNm])) := by
  let here := { s with t := ck.en.t }
  have keys : NameKeysOK s.env := henv ▸ hp.names.keys
  have eqBound : eq.val < arenaLen ck.en.env.names := by rw [henv]; exact quotientNameBound keys heq
  have lv := hp.terms.terms.levels
  have euBound : eu.val < arenaLen ck.en.t.u.levels := by
    cases heu with | param cell _ => exact lv.mem.some_lt cell
  have zero : DenotesLevel here 0#u32 .zero := .zero lv.zeroAt0
  obtain ⟨rawInfo, infoRead⟩ := hp.terms.terms.store.terms.decodes eqInfo.ty hinfoH.1.1
  obtain ⟨rawCtor, ctorRead⟩ := hp.terms.terms.store.terms.decodes eqCtor.ty hctorH.1.1
  obtain ⟨post, pref, env, _, sem⟩ := quotientEqPhysical hp eqBound hctorH.1.1 euBound infoRead ctorRead hcall
  refine ⟨post, pref, env, fun success => ?_⟩
  obtain ⟨sameInfo, sameCtor⟩ := sem success
  refine ⟨DenotesTerm.functional hinfoTy (quotientEqTypeRead heu zero _ (sameInfo ▸ infoRead)), ?_⟩
  intro p params levelCell
  have h := sameCtor p params levelCell
  exact DenotesTerm.functional hctorTy (quotientEqReflRead heu (show DenotesName here eq eqNm from heq) _
    (h ▸ ctorRead))

/-- Quotient helper 2 (`quotient.check_quotient_type`, `quotient.rs:287-340`): builds the canonical
schema type for `kind ∈ {"type", "ctor", "lift", "ind"}` over `(quot, mk, eq, u, v)` and checks
structural α-equality (`Terms::same_structure`) with `d.ty`, preserving `EnginePhysOK` and
`TermsPrefix` and establishing `Model.canonicalQuotTypeAt` on `.Ok ()`. -/
theorem quotient_check_quotient_type_sim {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl} {kind : Str} {quot mk eq u v : U32}
    {qk : Model.QuotKind} {quotNm mkNm eqNm uNm vNm : Model.Name} {dTy : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (henv : ck.en.env = s.env)
    (hdH : DeclHandlesIn ck.en.t d ∧ DeclNamesIn (arenaLen ck.en.env.names) d)
    (hdTy : DenotesTerm { s with t := ck.en.t } d.ty dTy)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : qk = .lift → DenotesName s eq eqNm)
    (hu : DenotesLevel { s with t := ck.en.t } u (.param uNm))
    (hv : qk = .lift → DenotesLevel { s with t := ck.en.t } v (.param vNm))
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hcall : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (r = .Ok () →
      dTy = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm
        (if qk = .lift then [uNm, vNm] else [uNm])) := by
  have keys : NameKeysOK s.env := henv ▸ hp.names.keys
  have bound {n : U32} {nm : Model.Name} (den : DenotesName s n nm) : n.val < arenaLen ck.en.env.names := by
    rw [henv]
    exact quotientNameBound keys den
  have eqBound (text : kind = toStr "lift") : eq.val < arenaLen ck.en.env.names := by
    have read := hkind
    rw [text, quotientWireStrings.2.2.1] at read
    apply bound (heq ?_)
    cases qk <;> first | rfl | (simp at read)
  obtain ⟨post, pref, env, _⟩ := quotientTypePhysical hp hdH.1.1 (bound hquot) (bound hmk) eqBound hcall
  refine ⟨post, pref, env, fun accepted => ?_⟩
  subst r
  exact quotient_type_meaning hp.terms.terms.store hdH.1.1 hdTy hquot hmk heq hu hv
    hp.terms.terms.levels.zeroAt0 hkind hcall

private theorem model_same_row {k : Model.K} (inv : Model.Inv k) {a b : Model.Row}
    (ha : a ∈ Model.allRows k.entries) (hb : b ∈ Model.allRows k.entries) (same : a.name = b.name) : a = b := by
  have short : Model.Inv ⟨k.entries, [], false⟩ :=
    ⟨inv.rows, inv.checks, inv.spelled, inv.refsInCone, .nil, by simp⟩
  have names := short.allRows_names_nodup
  obtain ⟨i, hi, readA⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, readB⟩ := List.getElem_of_mem hb
  have iSame : i = j := (List.Nodup.getElem_inj_iff names (i := i) (j := j)
    (hi := by simpa using hi) (hj := by simpa using hj)).mp (by
      simpa only [List.getElem_map, readA, readB] using same)
  subst j
  exact readA.symm.trans readB

private theorem safeBlockCtorParams {before : List Model.Entry} {np : Nat} {types : List Model.IndDecl}
    {rows : List Model.Row} {f : Model.Row} {np' ni nst : Nat} {cs all : List Model.Name}
    {rec refl : Bool} {res idx : Model.ULevel} {n : Model.Name}
    (layout : Model.RowsOf before (.inductive np types) rows) (mem : f ∈ rows) (safe : f.unsafeFlag = false)
    (kind : f.kind = .former np' ni cs rec refl nst all res idx) (member : n ∈ cs) :
    ∃ c ∈ rows, c.name = n ∧ c.params = f.params := by
  let block : Model.BlockDecl := ⟨np, types⟩
  change Model.BlockRows (Model.logical before) (Model.flaggedNames before) block rows at layout
  obtain ⟨nst₀, shape⟩ := layout.shape
  have pos := layout.2.2
  by_cases flagged : block.isUnsafe = true
  · simp only [flagged, ↓reduceIte] at pos
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, flags, _⟩ := pos
    have no := (flags f mem).1
    rw [safe] at no
    cases no
  simp only [flagged] at pos
  obtain ⟨syn, pos⟩ := pos
  rcases shape.cases mem with ⟨index, sig, rec₀, refl₀, res₀, idx₀, k⟩ |
    ⟨t, hT, ctor, hC, sig, k⟩ | ⟨_, _, _, _, _, _, _, _, k⟩
  · have eq : (block.types[index]).ctors.map (·.sig.name) = cs := by
      rw [k] at kind
      cases kind
      rfl
    rw [← eq] at member
    obtain ⟨ctor, found, ctorName⟩ := List.mem_map.mp member
    have occurs : (block.types[index], ctor) ∈ block.types.flatMap (fun i => i.ctors.map (i, ·)) :=
      List.mem_flatMap.mpr ⟨_, List.getElem_mem index.isLt, List.mem_map.mpr ⟨_, found, rfl⟩⟩
    obtain ⟨row, inRows, shape, _⟩ := List.Forall₂.mem_left shape.ctors occurs
    have readType := pos.2.1 _ (List.getElem_mem index.isLt)
    have readCtor := readType.2.2 _ found
    exact ⟨row, List.mem_of_mem_drop (List.mem_of_mem_take inRows), shape.1.symm.trans ctorName,
      shape.2.1.symm.trans (readCtor.2.trans (readType.2.1.symm.trans sig.2.1))⟩
  · rw [kind] at k
    cases k
  · rw [kind] at k
    cases k

private theorem safeFormerCtorParams {k : Model.K} (inv : Model.Inv k) {f c : Model.Row}
    {np ni nst : Nat} {cs all : List Model.Name} {rec refl : Bool} {res idx : Model.ULevel}
    (hF : f ∈ Model.allRows k.entries) (hC : c ∈ Model.allRows k.entries) (safe : f.unsafeFlag = false)
    (kind : f.kind = .former np ni cs rec refl nst all res idx) (member : c.name ∈ cs) : c.params = f.params := by
  obtain ⟨entry, present, fromEntry⟩ := List.mem_flatMap.mp hF
  obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp present
  have layout := inv.rows i entry index
  cases declaration : entry.decl with
  | «axiom» sig u =>
    rw [declaration] at layout
    cases u
    · obtain ⟨_, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at fromEntry
      rw [fromEntry] at kind
      cases kind
    · obtain ⟨_, _, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at fromEntry
      rw [fromEntry] at kind
      cases kind
  | definition sig v h sf =>
    rw [declaration] at layout
    cases sf
    case safe =>
      obtain ⟨_, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at fromEntry
      rw [fromEntry] at kind
      cases kind
    all_goals
      obtain ⟨_, _, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at fromEntry
      rw [fromEntry] at kind
      cases kind
  | «theorem» sig v =>
    rw [declaration] at layout
    obtain ⟨_, _, _, same⟩ := layout
    rw [same, List.mem_singleton] at fromEntry
    rw [fromEntry] at kind
    cases kind
  | «opaque» sig v u =>
    rw [declaration] at layout
    cases u
    · obtain ⟨_, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at fromEntry
      rw [fromEntry] at kind
      cases kind
    · obtain ⟨_, _, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at fromEntry
      rw [fromEntry] at kind
      cases kind
  | quotient sig qk =>
    rw [declaration] at layout
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, same⟩ := layout
    rw [same, List.mem_singleton] at fromEntry
    rw [fromEntry] at kind
    cases kind
  | «inductive» np types =>
    rw [declaration] at layout
    obtain ⟨actual, present', sameName, params⟩ := safeBlockCtorParams layout fromEntry safe kind member
    have same := model_same_row inv (List.mem_flatMap.mpr ⟨entry, present, present'⟩) hC sameName
    exact same ▸ params
  | mutualDefs defs sf =>
    rw [declaration] at layout
    obtain ⟨_, _, _, _, same⟩ := layout
    rw [same] at fromEntry
    obtain ⟨_, _, row⟩ := List.mem_map.mp fromEntry
    rw [← row] at kind
    cases kind

structure QuotTerms (base : parse.Input) (t : term.Terms) : Prop where
  terms : TermsPhysOK t
  names : TermNamesIn t base.env.names
  pref : TermsPrefix base.t t
  backing : TermsBackingKept base.t t

theorem QuotTerms.start {s : parse.Input}
    (terms : TermsPhysOK s.t) (names : TermNamesIn s.t s.env.names) :
    QuotTerms s s.t := ⟨terms, names, Layered.Check.TermsPrefix.refl _, by simp [TermsBackingKept]⟩

private abbrev SafeQuotientRows (s : parse.Input) (rows : U32 → Option env.Decl)
    (entries : List Model.Entry) : Prop :=
  ∀ key row, rows key = some row → row.unsafe_ = false →
    ∃ r ∈ Model.allRows entries, DenotesRow s row r

theorem QuotTerms.advance {s : parse.Input} {t out : term.Terms} (state : QuotTerms s t)
    (phys : TermsPhysOK out) (names : TermNamesIn out s.env.names)
    (pref : TermsPrefix t out) (backing : TermsBackingKept t out) : QuotTerms s out :=
  ⟨phys, names, state.pref.trans pref, state.backing.trans backing⟩

private theorem QuotTerms.param {s : parse.Input} {t out : term.Terms} {p l : U32} {nm : Model.Name}
    (keys : NameKeysOK s.env) (state : QuotTerms s t) (denName : DenotesName s p nm)
    (run : term.Terms.level t (.Param p) = .ok (l, out)) :
    QuotTerms s out ∧ DenotesLevel { s with t := out } l (.param nm) := by
  obtain ⟨phys, names, pref, _⟩ := terms_level_phys_frame state.terms state.names (u := .Param p) (quotientNameBound keys denName) run
  obtain ⟨_, _, _, _, _, cell⟩ := terms_level_ok state.terms.store state.terms.levels state.terms.inst run
  exact ⟨state.advance phys names pref (terms_level_backing run).2, .param cell denName⟩

theorem QuotTerms.rep {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {t : term.Terms}
    (state : QuotTerms s t) (hrep : Rep s k g ctr) :
    ArenasExtend s { s with t } ∧ Rep { s with t } k g ctr := by
  obtain ⟨notFailed, modelOK, phys, rows, marks, caches, jobs⟩ := hrep
  have envBacking : EnvBackingKept s.env s.env := by simp [EnvBackingKept]
  have unpacked : InputUnpacked { s with t } := InputUnpacked.of_backing phys.core.unpacked envBacking state.backing
  have unleased : Unleased { s with t } := Unleased.of_backing phys.core.unleased envBacking state.backing
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint, base, _⟩ := state.backing
  obtain ⟨out, marks', caches', jobs'⟩ := rep_phys_after_refused_query phys marks caches jobs state.terms
    state.names state.pref unpacked ⟨hint.trans phys.core.freshBase.1, base.trans phys.core.freshBase.2⟩ unleased
    (state.backing.hintBasesUnpacked phys.core.hintBasesUnpacked)
  have ext := arenasExtend_of_prefix_wf phys.core out.core state.pref ⟨List.prefix_refl _, List.prefix_refl _⟩
  exact ⟨ext, notFailed, modelOK, out, rows.of_arenasExtend ext rows.envRows, marks', caches', jobs'⟩

theorem quotientFailCore {s out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (ext : ArenasExtend s out) (rep : Rep out k g ctr) : IndFailCore s k g ctr out := by
  obtain ⟨notFailed, _, phys, rows, marks, caches, _⟩ := rep
  exact ⟨notFailed, ext, g.rows, phys.core, rows.complete, marks, caches.baseHolder, caches.constant⟩

theorem quotientCheckerNew {cfg : limits.Config} {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {t : term.Terms} {st : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker}
    (ht : TermsPhysOK t) (hn : TermNamesIn t ev.names) (hrows : EnvRows ev rows)
    (he : EnvNamesIn rows (arenaLen ev.names)) (keys : NameKeysOK ev)
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (ps : ∀ p ∈ params.val, p.val < arenaLen ev.names)
    (run : check.Checker.new cfg t ev (liveContext mask) st params = .ok ck) :
    EnginePhysOK rows ck.en ∧ ck.en.t = t ∧ ck.en.env = ev := by
  have hs : StorePhysOK st t.scope ev.names := storePhysOK_default defaulted
  have context : ContextNamesIn (liveContext mask) ev.names := by
    simp [ContextNamesIn, liveContext, synthetic.Context.LIVE, KnownNamesIn, nbe.Known.NONE, Array.repeat]
  unfold check.Checker.new check.Checker.with_safety at run
  peel run as ⟨st1, locals⟩
  peel run as ⟨en, engine⟩
  cases Result.ok_injective run
  have store1 : StorePhysOK st1 t.scope ev.names := by
    unfold nbe.Store.new_local_context at locals
    unwind locals
    cases Result.ok_injective locals
    exact ⟨⟨hs.termsIn.1, hs.termsIn.2⟩, ⟨hs.names.lvlNames, hs.names.valNames⟩⟩
  have phys := engine_new_phys_ok ht hn hrows he keys context store1 ps
    (fun fz impossible => by cases impossible) engine
  obtain ⟨hT, hE, _⟩ := Layered.Check.engine_new_fields engine
  exact ⟨⟨⟨phys.terms.terms, phys.terms.storeTerms, phys.terms.locals, phys.terms.frozen, phys.terms.failureExpr⟩,
    ⟨phys.names.tNames, phys.names.storeNames, phys.names.envRows, phys.names.envNames, phys.names.keys, phys.names.known,
      phys.names.ctxNames, phys.names.params, phys.names.failureNames⟩⟩, hT, hE⟩

theorem quotientCloneParams {ps ps' : alloc.vec.Vec U32}
    (run : alloc.vec.CloneVec.clone core.clone.CloneU32 ps = .ok ps') : ps'.val = ps.val := by
  unfold alloc.vec.CloneVec.clone at run
  obtain ⟨slice, call, run⟩ := bind_eq_ok run
  cases Result.ok_injective run
  have spec := Slice.clone_spec (s := ps.slice) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [call, WP.spec_ok] at spec
  exact (congrArg Slice.val spec).symm

private theorem quotientLevelMonotone {s : parse.Input} {t₀ t₁ : term.Terms}
    {l : U32} {level : Model.ULevel} (old : TermsPhysOK t₀) (new : TermsPhysOK t₁)
    (pref : TermsPrefix t₀ t₁) (read : DenotesLevel { s with t := t₀ } l level) :
    DenotesLevel { s with t := t₁ } l level := by
  have cells : ArenaExtends t₀.u.levels t₁.u.levels := by
    intro j value hit
    rw [arenaCell_eq_vals old.levels.mem] at hit
    rw [arenaCell_eq_vals new.levels.mem]
    obtain ⟨suffix, same⟩ := pref.levels
    rw [← same, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
    exact hit
  induction read with
  | zero cell => exact .zero (cells _ _ cell)
  | param cell denName => exact .param (cells _ _ cell) denName
  | succ cell _ ih => exact .succ (cells _ _ cell) ih
  | max cell _ _ ihL ihR => exact .max (cells _ _ cell) ihL ihR
  | imax cell _ _ ihL ihR => exact .imax (cells _ _ cell) ihL ihR

private theorem quotientParams {s : parse.Input} {d : env.Decl} {sig : Model.Signature}
    {qk : Model.QuotKind} {count : Usize} {u v first : U32} {t t1 : term.Terms}
    (base : QuotTerms s s.t) (keys : NameKeysOK s.env) (den : DenotesSig s d sig)
    (arity : d.params.val.length = count.val) (countVal : count = if qk = .lift then 2#usize else 1#usize)
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) d.params 0#usize = .ok first)
    (firstRun : term.Terms.level s.t (.Param first) = .ok (u, t))
    (rest : (if count = 2#usize then do
        let second ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) d.params 1#usize
        let (lv, terms) ← term.Terms.level t (.Param second)
        Result.ok (terms, lv)
      else Result.ok (t, 0#u32)) = .ok (t1, v)) :
    QuotTerms s t1 ∧ ∃ uNm vNm, sig.params = (if qk = .lift then [uNm, vNm] else [uNm]) ∧
      DenotesLevel { s with t := t1 } u (.param uNm) ∧
      (qk = .lift → DenotesLevel { s with t := t1 } v (.param vNm)) := by
  have nr : 0 < d.params.val.length := by
    rw [arity, countVal]
    split <;> decide
  have ns : 0 < sig.params.length := by rw [← den.2.1.length_eq]; exact nr
  let uNm := sig.params[0]'ns
  have p := vec_index_usize_val read
  change d.params.val[0]? = some first at p
  have which := (List.forall₂_iff_get.mp den.2.1).2 0 nr ns
  have uName : DenotesName s first uNm := by
    rw [List.getElem?_eq_getElem nr] at p
    cases Option.some.inj p
    exact which
  obtain ⟨afterU, uRead⟩ := base.param keys uName firstRun
  by_cases liftKind : qk = .lift
  · have two : count = 2#usize := by simp only [countVal, liftKind, ↓reduceIte]
    simp only [two, ↓reduceIte] at rest
    obtain ⟨second, readV, rest⟩ := bind_eq_ok rest
    obtain ⟨⟨lv, terms⟩, levelV, rest⟩ := bind_eq_ok rest
    cases Result.ok_injective rest
    have len : sig.params.length = 2 := by rw [← den.2.1.length_eq, arity, two]; rfl
    have nrV : 1 < d.params.val.length := by rw [arity, two]; decide
    have nsV : 1 < sig.params.length := by omega
    let vNm := sig.params[1]'nsV
    have pv := vec_index_usize_val readV
    change d.params.val[1]? = some second at pv
    have which := (List.forall₂_iff_get.mp den.2.1).2 1 nrV nsV
    have vName : DenotesName s second vNm := by
      rw [List.getElem?_eq_getElem nrV] at pv
      cases Option.some.inj pv
      exact which
    obtain ⟨afterV, vRead⟩ := afterU.param keys vName levelV
    have keep := (terms_level_phys_frame afterU.terms afterU.names (u := .Param second) (quotientNameBound keys vName) levelV).2.2.1
    refine ⟨afterV, uNm, vNm, ?_, quotientLevelMonotone afterU.terms afterV.terms keep uRead, fun _ => vRead⟩
    simp only [liftKind, ↓reduceIte]
    apply List.ext_getElem (by simpa using len)
    intro i hi hj
    have index : i = 0 ∨ i = 1 := by omega
    rcases index with rfl | rfl <;> rfl
  · have one : count = 1#usize := by simp only [countVal, liftKind, ↓reduceIte]
    have notTwo : count ≠ 2#usize := by rw [one]; decide
    simp only [notTwo, ↓reduceIte] at rest
    cases Result.ok_injective rest
    have len : sig.params.length = 1 := by rw [← den.2.1.length_eq, arity, one]; rfl
    refine ⟨afterU, uNm, .anonymous, ?_, uRead, fun no => (liftKind no).elim⟩
    simp only [liftKind, ↓reduceIte]
    apply List.ext_getElem (by simpa using len)
    intro i hi hj
    have index : i = 0 := by omega
    subst i
    rfl

private theorem quotientSingletonName {s : parse.Input} {raw : U32} {names : List Model.Name}
    (denotes : List.Forall₂ (DenotesName s) ([raw]) names) :
    ∃ n, names = [n] ∧ DenotesName s raw n := by
  obtain ⟨n, tail, den, rest, rfl⟩ := List.forall₂_cons_left_iff.mp denotes
  cases rest
  exact ⟨n, rfl, den⟩

private theorem quotientLogicalRow {s : parse.Input} {d : env.Decl} {row : Model.Row}
    {before : List Model.Entry} (safe : d.unsafe_ = false ∧ d.«partial» = false)
    (den : DenotesRow s d row) (mem : row ∈ Model.allRows before) : row ∈ Model.logical before :=
  List.mem_filter.mpr ⟨mem, by simp only [← den.unsafeEq, ← den.partialEq, safe.1, safe.2, Bool.not_false,
    Bool.and_self]⟩

private theorem quotientEqRows {s : parse.Input} {k : Model.K} {rows : U32 → Option env.Decl}
    {eq ctor p : U32} {info constructor : env.Decl} {nm : Model.Name}
    {np ni : Usize} {ctors all : alloc.vec.Vec U32} {rec refl : Bool} {nst : Usize} {res idx : U32}
    {pn fields : Usize}
    (inv : Model.Inv k) (table : EnvRows s.env rows) (sound : SafeQuotientRows s rows k.entries)
    (keys : NameKeysOK s.env)
    (eqName : DenotesName s eq nm) (infoGet : rows eq = some info) (ctorGet : rows ctor = some constructor)
    (infoKind : info.kind = .Inductive np ni ctors rec refl nst all res idx)
    (infoShape : np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [ctor] ∧ nst.val = 0 ∧ all.val = [eq])
    (ctorKind : constructor.kind = .Constructor eq pn fields) (ctorShape : pn.val = 2 ∧ fields.val = 0)
    (infoSafe : info.unsafe_ = false ∧ info.«partial» = false)
    (ctorSafe : constructor.unsafe_ = false ∧ constructor.«partial» = false) (param : info.params.val = [p]) :
    ∃ rEq rCtor pNm, DenotesRow s info rEq ∧ DenotesRow s constructor rCtor ∧
      DenotesName s p pNm ∧ rEq ∈ Model.logical k.entries ∧ rCtor ∈ Model.logical k.entries ∧
      rEq.name = nm ∧ rEq.params = [pNm] ∧ rCtor.params = [pNm] ∧ constructor.params.val = [p] ∧
      (∃ rec refl res idx, rEq.kind = .former 2 1 ([rCtor.name]) rec refl 0 ([nm]) res idx) ∧
      rCtor.kind = .ctor nm 2 0 := by
  obtain ⟨rEq, eqMem, dEq⟩ := sound eq info infoGet infoSafe.1
  obtain ⟨rCtor, ctorMem, dCtor⟩ := sound ctor constructor ctorGet ctorSafe.1
  have atEq : DenotesName s eq rEq.name := table.names eq info infoGet ▸ dEq.name
  have atCtor : DenotesName s ctor rCtor.name := table.names ctor constructor ctorGet ▸ dCtor.name
  have named := DenotesName.functional atEq eqName
  have eqShape := dEq.kind
  have ctShape := dCtor.kind
  rw [infoKind] at eqShape
  rw [ctorKind] at ctShape
  have qEq : ∃ rec refl res idx, rEq.kind = .former 2 1 ([rCtor.name]) rec refl 0 ([nm]) res idx := by
    cases kk : rEq.kind <;> simp only [kk, DenotesKind] at eqShape
    rename_i npModel niModel ctorNames recModel reflModel nestedModel allNames resModel idxModel
    obtain ⟨npEq, niEq, ctorReads, _, _, nstEq, allReads, _, _⟩ := eqShape
    obtain ⟨npv, niv, ctorOne, nstZero, allOne⟩ := infoShape
    rw [ctorOne] at ctorReads
    rw [allOne] at allReads
    obtain ⟨cnm, rfl, cn⟩ := quotientSingletonName ctorReads
    obtain ⟨anm, rfl, an⟩ := quotientSingletonName allReads
    have ctorName := DenotesName.functional cn atCtor
    have allName := DenotesName.functional an eqName
    refine ⟨recModel, reflModel, resModel, idxModel, ?_⟩
    simp only [← npEq, ← niEq, ← nstEq, npv, niv, nstZero, ctorName, allName]
  have qCtor : rCtor.kind = .ctor nm 2 0 := by
    cases kk : rCtor.kind <;> simp only [kk, DenotesKind] at ctShape
    obtain ⟨parent, npEq, fieldsEq⟩ := ctShape
    have same := DenotesName.functional parent eqName
    simp only [same, ← npEq, ← fieldsEq, ctorShape.1, ctorShape.2]
  have equalParams : rCtor.params = rEq.params := by
    obtain ⟨r, f, u, v, eq⟩ := qEq
    exact safeFormerCtorParams inv eqMem ctorMem (dEq.unsafeEq.symm.trans infoSafe.1) eq (by simp)
  have rawEq : constructor.params.val = info.params.val :=
    forall₂_functional (R := fun m n => DenotesName s n m) (fun _ _ _ a b => DenotesName.inj keys a b)
      ((List.Forall₂.flip dCtor.params) : List.Forall₂ (fun m n => DenotesName s n m) rCtor.params constructor.params.val)
      (equalParams.symm ▸ List.Forall₂.flip dEq.params)
  have plist := dEq.params
  rw [param] at plist
  obtain ⟨nmP, one, pName⟩ := quotientSingletonName plist
  exact ⟨rEq, rCtor, nmP, dEq, dCtor, pName, quotientLogicalRow infoSafe dEq eqMem,
    quotientLogicalRow ctorSafe dCtor ctorMem, named, one, equalParams.trans one, rawEq.trans param, qEq, qCtor⟩

private theorem quotientEqChecked {cfg : limits.Config} {s : parse.Input} {k : Model.K} {rows : U32 → Option env.Decl}
    {t checkT tArg : term.Terms} {eq ctor p eu : U32} {info constructor : env.Decl} {nm : Model.Name}
    {np ni : Usize} {ctors all : alloc.vec.Vec U32} {refl rec : Bool} {nst : Usize} {res idx : U32}
    {pn fields : Usize} {st : nbe.Store} {ps : alloc.vec.Vec U32} {ck ck' : check.Checker} {r : DeclareVerdict}
    (termsOK : TermsPhysOK s.t) (keys : NameKeysOK s.env) (table : EnvRows s.env rows)
    (envNames : EnvNamesIn rows (arenaLen s.env.names)) (envHandles : EnvHandlesIn s.t rows)
    (sound : SafeQuotientRows s rows k.entries) (inv : Model.Inv k) (current : QuotTerms s t)
    (denName : DenotesName s eq nm) (infoGet : rows eq = some info) (ctorGet : rows ctor = some constructor)
    (infoKind : info.kind = .Inductive np ni ctors rec refl nst all res idx)
    (infoShape : np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [ctor] ∧ nst.val = 0 ∧ all.val = [eq])
    (ctorKind : constructor.kind = .Constructor eq pn fields) (ctorShape : pn.val = 2 ∧ fields.val = 0)
    (infoSafe : info.unsafe_ = false ∧ info.«partial» = false)
    (ctorSafe : constructor.unsafe_ = false ∧ constructor.«partial» = false) (param : info.params.val = [p])
    (levelAdd : term.Terms.level t (.Param p) = .ok (eu, checkT)) (arg : tArg = checkT)
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (cloned : alloc.vec.CloneVec.clone core.clone.CloneU32 info.params = .ok ps)
    (opened : check.Checker.new cfg tArg s.env (liveContext s.views.current_opaque) st ps = .ok ck)
    (run : quotient.check_eq ck eq eu info constructor = .ok (r, ck')) :
    QuotTerms s ck'.en.t ∧ TermsPrefix t ck'.en.t ∧ (r = .Ok () → Model.HasCanonicalEqAt nm (Model.logical k.entries)) := by
  subst tArg
  obtain ⟨rEq, rCtor, pNm, denEq, denCtor, nameP, eqMem, ctorMem, eqName, eqParams, ctorParams,
    rawCtorParams, eqKind, ctorKind⟩ :=
    quotientEqRows inv table sound keys denName infoGet ctorGet infoKind infoShape ctorKind ctorShape infoSafe ctorSafe param
  obtain ⟨stage, denLevel⟩ := current.param keys nameP levelAdd
  have psBound : ∀ p ∈ ps.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact (envNames eq info infoGet).2.1
  obtain ⟨checkPhys, terms, env⟩ := quotientCheckerNew stage.terms stage.names table envNames keys
    defaulted psBound opened
  have grow := arenasExtend_terms_of_prefix termsOK stage.terms stage.pref
  have handles := envHandlesIn_mono_terms termsOK.store.terms.store stage.terms.store.terms.store
    termsOK.levels.mem stage.terms.levels.mem envHandles stage.pref
  have infoHandles : DeclHandlesIn ck.en.t info ∧ DeclNamesIn (arenaLen ck.en.env.names) info :=
    ⟨terms.symm ▸ handles eq info infoGet,
      env.symm ▸ envNames eq info infoGet⟩
  have ctorHandles : DeclHandlesIn ck.en.t constructor ∧ DeclNamesIn (arenaLen ck.en.env.names) constructor :=
    ⟨terms.symm ▸ handles ctor constructor ctorGet,
      env.symm ▸ envNames ctor constructor ctorGet⟩
  have euDen : DenotesLevel { s with t := ck.en.t } eu (.param pNm) := terms.symm ▸ denLevel
  have euCell : arenaCell ck.en.t.u.levels eu.val = some (.Param p) := by
    rw [terms]
    exact (terms_level_ok current.terms.store current.terms.levels current.terms.inst levelAdd).2.2.2.2.2
  have euBound : eu.val < arenaLen ck.en.t.u.levels := checkPhys.terms.terms.levels.mem.some_lt euCell
  have iRead : DenotesTerm { s with t := ck.en.t } info.ty rEq.type := terms.symm ▸ (denEq.mono grow).type
  have cRead : DenotesTerm { s with t := ck.en.t } constructor.ty rCtor.type := terms.symm ▸ (denCtor.mono grow).type
  obtain ⟨_, _, _, sound⟩ := quotient_check_eq_sim checkPhys env denName euDen infoHandles ctorHandles iRead cRead run
  obtain ⟨rawI, infoRead⟩ := checkPhys.terms.terms.store.terms.decodes info.ty infoHandles.1.1
  obtain ⟨rawC, ctorRead⟩ := checkPhys.terms.terms.store.terms.decodes constructor.ty ctorHandles.1.1
  have eqBound : eq.val < arenaLen ck.en.env.names := by rw [env]; exact quotientNameBound keys denName
  obtain ⟨out, pref, outEnv, backing, _⟩ := quotientEqPhysical checkPhys eqBound ctorHandles.1.1 euBound infoRead ctorRead run
  have levelPref := (terms_level_phys_frame current.terms current.names (u := .Param p) (quotientNameBound keys nameP) levelAdd).2.2.1
  refine ⟨stage.advance out.terms.terms ((outEnv.trans env) ▸ out.names.tNames) (terms ▸ pref) (terms ▸ backing),
    levelPref.trans (terms ▸ pref), ?_⟩
  intro accepted
  obtain ⟨infoType, ctorType⟩ := sound accepted
  exact ⟨rEq, rCtor, eqMem, ctorMem, eqName, by simp only [eqParams, List.length_cons, List.length_nil], eqKind,
    by simp only [ctorParams, List.length_cons, List.length_nil], ctorKind, by rw [eqParams]; exact infoType,
    by rw [ctorParams]; exact ctorType p rawCtorParams euCell⟩

private theorem quotientCheckSignature {cfg : limits.Config} {s : parse.Input} {rows : U32 → Option env.Decl}
    {t tArg : term.Terms} {d : env.Decl} {kind : Str} {qk : Model.QuotKind} {sig : Model.Signature}
    {quot mk u v : U32} {eq : Option U32} {quotNm mkNm uNm vNm : Model.Name}
    {st : nbe.Store} {ps : alloc.vec.Vec U32} {ck ck' : check.Checker} {r : DeclareVerdict}
    (termsOK : TermsPhysOK s.t) (keys : NameKeysOK s.env) (table : EnvRows s.env rows)
    (envNames : EnvNamesIn rows (arenaLen s.env.names))
    (current : QuotTerms s t) (den : DenotesSig s d sig)
    (bounds : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (quotName : DenotesName s quot quotNm) (mkName : DenotesName s mk mkNm)
    (eqBound : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (typeU : DenotesLevel { s with t } u (.param uNm))
    (typeV : qk = .lift → DenotesLevel { s with t } v (.param vNm))
    (params : sig.params = (if qk = .lift then [uNm, vNm] else [uNm]))
    (tag : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (arg : tArg = t) (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (cloned : alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = .ok ps)
    (opened : check.Checker.new cfg tArg s.env (liveContext s.views.current_opaque) st ps = .ok ck)
    (run : quotient.check_quotient_type ck d kind quot mk (eq.getD 0#u32) u v = .ok (r, ck')) :
    QuotTerms s ck'.en.t ∧
      (r = .Ok () → ∀ e eqNm, eq = some e → DenotesName s e eqNm →
        sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params) := by
  subst tArg
  have inParams : ∀ p ∈ ps.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact bounds.2.2.1
  obtain ⟨checkPhys, terms, env⟩ := quotientCheckerNew current.terms current.names table envNames
    keys defaulted inParams opened
  have lengths := termLen_le_of_prefix termsOK.store.terms.store current.terms.store.terms.store current.pref
  have tyIn : d.ty.val < termLen ck.en.t.scope := by rw [terms]; exact bounds.1.1.trans_le lengths
  have eqIn : (eq.getD 0#u32).val < arenaLen ck.en.env.names := by
    rw [env]
    cases eq with
    | none => exact quotientNameBound keys (.root keys.tables.2.2.2.1)
    | some e => exact eqBound e rfl
  obtain ⟨out, pref, outEnv, backing⟩ := quotientTypePhysical checkPhys tyIn
    (env.symm ▸ quotientNameBound keys quotName) (env.symm ▸ quotientNameBound keys mkName)
    (fun _ => eqIn) run
  refine ⟨current.advance out.terms.terms ((outEnv.trans env) ▸ out.names.tNames) (terms ▸ pref) (terms ▸ backing), ?_⟩
  intro accepted e eqNm eqAt denName
  subst r
  rw [params]
  have tDen : DenotesTerm { s with t := ck.en.t } d.ty sig.type := terms.symm ▸ den.2.2.mono (arenasExtend_terms_of_prefix termsOK current.terms current.pref)
  exact quotient_type_meaning (s := s) (ck := ck) (ck' := ck') (d := d) (kind := kind)
    (qk := qk) (eq := eq.getD 0#u32) (u := u) (v := v) checkPhys.terms.terms.store tyIn tDen quotName mkName
    (fun _ => by simpa only [eqAt, Option.getD_some] using denName)
    (terms.symm ▸ typeU) (fun h => terms.symm ▸ typeV h) checkPhys.terms.terms.levels.zeroAt0 (by cases qk <;> exact tag) run

private theorem primitive_eq_gate {cfg : limits.Config} {s : parse.Input} {k : Model.K} {rows : U32 → Option env.Decl}
    {eq : Option U32} {t1 : term.Terms} {eqGate}
    (termsOK : TermsPhysOK s.t) (keys : NameKeysOK s.env) (envRows : EnvRows s.env rows)
    (envNames : EnvNamesIn rows (arenaLen s.env.names)) (envHandles : EnvHandlesIn s.t rows)
    (sound : SafeQuotientRows s rows k.entries) (hinv : Model.Inv k)
    (heq : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (universeStage : QuotTerms s t1) (eqRun : QPrim.eqGate cfg s eq t1 = .ok eqGate) :
    match eqGate with
    | .inl (terms, eq') => QuotTerms s terms ∧ TermsPrefix t1 terms ∧ eq' = eq ∧
        (∀ key nm, eq = some key → DenotesName s key nm → Model.HasCanonicalEqAt nm (Model.logical k.entries))
    | .inr (res,out) => ∃ err, res = .Err err ∧ out = { s with t := out.t } ∧ QuotTerms s out.t := by
    unfold QPrim.eqGate at eqRun
    cases eq with
    | none =>
      cases Result.ok_injective eqRun
      exact ⟨universeStage, Layered.Check.TermsPrefix.refl _, rfl, fun _ _ no => by cases no⟩
    | some key =>
      obtain ⟨eqRow, getEq, eqRun⟩ := bind_eq_ok eqRun
      cases eqRow with
      | Err err =>
        cases Result.ok_injective eqRun
        exact ⟨err, rfl, rfl, universeStage⟩
      | Ok info =>
        cases infoKind : info.kind <;> simp only [infoKind] at eqRun
        all_goals try (obtain ⟨err, _, eqRun⟩ := bind_eq_ok eqRun
                       cases Result.ok_injective eqRun
                       exact ⟨err, rfl, rfl, universeStage⟩)
        rename_i np ni ctors recursive reflexive nst all res idx
        split at eqRun
        case h_2 =>
          obtain ⟨err, _, eqRun⟩ := bind_eq_ok eqRun
          cases Result.ok_injective eqRun
          exact ⟨err, rfl, rfl, universeStage⟩
        rename_i nParams
        split at eqRun
        case h_2 =>
          obtain ⟨err, _, eqRun⟩ := bind_eq_ok eqRun
          cases Result.ok_injective eqRun
          exact ⟨err, rfl, rfl, universeStage⟩
        rename_i nIndices
        obtain ⟨allSlice, allRun, eqRun⟩ := bind_eq_ok eqRun
        obtain ⟨wrongFamily, allTest, eqRun⟩ := bind_eq_ok eqRun
        by_cases badFamily : wrongFamily = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true badFamily)] at eqRun
          obtain ⟨err, _, eqRun⟩ := bind_eq_ok eqRun
          cases Result.ok_injective eqRun
          exact ⟨err, rfl, rfl, universeStage⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false badFamily)] at eqRun
        have family : all.val = [key] := by
          unfold alloc.vec.Vec.as_slice at allRun
          cases Result.ok_injective allRun
          unfold Shared0Slice.Insts.CoreCmpPartialEqArray.ne at allTest
          obtain ⟨equal, call, test⟩ := bind_eq_ok allTest
          have isFalse : wrongFamily = false := by
            cases wrongFamily
            · rfl
            · exact (badFamily rfl).elim
          have no : (!equal) = false := (Result.ok_injective test).trans isFalse
          have yes : equal = true := by
            cases equal
            · cases no
            · rfl
          subst equal
          exact sliceEq_u32_true call
        by_cases badNest : (nst != 0#usize) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true badNest)] at eqRun
          obtain ⟨err, _, eqRun⟩ := bind_eq_ok eqRun
          cases Result.ok_injective eqRun
          exact ⟨err, rfl, rfl, universeStage⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false badNest)] at eqRun
        by_cases badParams : (alloc.vec.Vec.len info.params != 1#usize) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true badParams)] at eqRun
          obtain ⟨err, _, eqRun⟩ := bind_eq_ok eqRun
          cases Result.ok_injective eqRun
          exact ⟨err, rfl, rfl, universeStage⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false badParams)] at eqRun
        by_cases badCtors : (alloc.vec.Vec.len ctors != 1#usize) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true badCtors)] at eqRun
          obtain ⟨err, _, eqRun⟩ := bind_eq_ok eqRun
          cases Result.ok_injective eqRun
          exact ⟨err, rfl, rfl, universeStage⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false badCtors)] at eqRun
        obtain ⟨ctorKey, ctorIndex, eqRun⟩ := bind_eq_ok eqRun
        obtain ⟨ctorRow, ctorGet, eqRun⟩ := bind_eq_ok eqRun
        cases ctorRow with
        | Err err =>
          cases Result.ok_injective eqRun
          exact ⟨err, rfl, rfl, universeStage⟩
        | Ok constructor =>
          obtain ⟨⟨checkedCtor, shapeBool⟩, shapeRun, eqCont⟩ := bind_eq_ok eqRun
          clear eqRun
          cases shapeBool with
          | false =>
            obtain ⟨err, _, eqCont⟩ := bind_eq_ok eqCont
            cases Result.ok_injective eqCont
            exact ⟨err, rfl, rfl, universeStage⟩
          | true =>
            have shape : checkedCtor = constructor ∧ ∃ np fields : Usize,
                constructor.kind = .Constructor key np fields ∧ np.val = 2 ∧ fields.val = 0 := by
              cases knd : constructor.kind <;> simp only [knd] at shapeRun
              all_goals try (cases Result.ok_injective shapeRun)
              rename_i parent cParams fields
              split at shapeRun
              case h_2 => cases Result.ok_injective shapeRun
              rename_i two
              split at shapeRun
              case h_2 => cases Result.ok_injective shapeRun
              rename_i nilFields
              split at shapeRun
              · rename_i same
                cases Result.ok_injective shapeRun
                subst parent
                exact ⟨rfl, _, _, rfl, two, nilFields⟩
              · cases Result.ok_injective shapeRun
            obtain ⟨ctorSame, ctorParams, ctorFields, ctorKind, two, noFields⟩ := shape
            rw [ctorSame] at eqCont
            change (if info.unsafe_ = true then _ else _) = Result.ok eqGate at eqCont
            by_cases unsafeInfo : info.unsafe_ = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true unsafeInfo)] at eqCont
              obtain ⟨err, _, eqCont⟩ := bind_eq_ok eqCont
              cases Result.ok_injective eqCont
              exact ⟨err, rfl, rfl, universeStage⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false unsafeInfo)] at eqCont
            by_cases partialInfo : info.«partial» = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true partialInfo)] at eqCont
              obtain ⟨err, _, eqCont⟩ := bind_eq_ok eqCont
              cases Result.ok_injective eqCont
              exact ⟨err, rfl, rfl, universeStage⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false partialInfo)] at eqCont
            by_cases unsafeCtor : constructor.unsafe_ = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true unsafeCtor)] at eqCont
              obtain ⟨err, _, eqCont⟩ := bind_eq_ok eqCont
              cases Result.ok_injective eqCont
              exact ⟨err, rfl, rfl, universeStage⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false unsafeCtor)] at eqCont
            by_cases partialCtor : constructor.«partial» = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true partialCtor)] at eqCont
              obtain ⟨err, _, eqCont⟩ := bind_eq_ok eqCont
              cases Result.ok_injective eqCont
              exact ⟨err, rfl, rfl, universeStage⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false partialCtor)] at eqCont
            obtain ⟨param, paramIndex, eqCont⟩ := bind_eq_ok eqCont
            obtain ⟨⟨eu,eqT⟩, levelAdd, eqCont⟩ := bind_eq_ok eqCont
            simp only [input_live_context, bind_ok] at eqCont
            obtain ⟨⟨arg,discard⟩, take, eqCont⟩ := bind_eq_ok eqCont
            obtain ⟨st, initial, eqCont⟩ := bind_eq_ok eqCont
            obtain ⟨ps, clone, eqCont⟩ := bind_eq_ok eqCont
            obtain ⟨opened, openedRun, eqCont⟩ := bind_eq_ok eqCont
            obtain ⟨⟨verdict, checked⟩, eqCheck, eqCont⟩ := bind_eq_ok eqCont
            obtain ⟨⟨tEq, _⟩, parts, eqCont⟩ := bind_eq_ok eqCont
            have rawInfo := (env_get_rows envRows key info).mp getEq
            have rawCtor := (env_get_rows envRows ctorKey constructor).mp ctorGet
            have named : ∃ nm, DenotesName s key nm := by
              apply denotesName_total_of_wf keys
              rw [← keys.tables.2.2.1]
              exact heq key rfl
            obtain ⟨eqNm, eqDen⟩ := named
            have ctorLen : ctors.val.length = 1 := by simpa using badCtors
            have paramLen : info.params.val.length = 1 := by simpa using badParams
            have oneOf {xs : List U32} {x : U32} (len : xs.length = 1) (head : xs[0]? = some x) : xs = [x] := by
              obtain ⟨it, singleton⟩ := List.length_eq_one_iff.mp len
              rw [singleton, List.getElem?_cons_zero] at head
              rw [singleton, Option.some.inj head]
            obtain ⟨grown, pref, canonical⟩ := quotientEqChecked termsOK keys envRows envNames envHandles sound hinv universeStage eqDen rawInfo rawCtor infoKind
              ⟨nParams, nIndices, oneOf ctorLen (by simpa using vec_index_usize_val ctorIndex), by simpa using badNest, family⟩
              ctorKind ⟨two, noFields⟩ ⟨Bool.eq_false_of_not_eq_true unsafeInfo, Bool.eq_false_of_not_eq_true partialInfo⟩ ⟨Bool.eq_false_of_not_eq_true unsafeCtor, Bool.eq_false_of_not_eq_true partialCtor⟩
              (oneOf paramLen (by simpa using vec_index_usize_val paramIndex)) levelAdd (Layered.Session.mem_take_terms take)
              initial clone openedRun eqCheck
            have tEqEq := Layered.Session.into_parts_terms parts
            subst tEq
            cases verdict with
            | Err err =>
              cases Result.ok_injective eqCont
              exact ⟨err, rfl, rfl, grown⟩
            | Ok done =>
              cases done
              cases Result.ok_injective eqCont
              refine ⟨grown, pref, rfl, ?_⟩
              intro n nm hn dn
              cases Option.some.inj hn
              rw [← DenotesName.functional eqDen dn]
              exact canonical rfl

private theorem primitive_arity {kind : Str} {qk : Model.QuotKind} {liftFlag : Bool} {count : Usize}
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (liftCall : Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "lift") = .ok liftFlag)
    (countCall : (if liftFlag then Result.ok 2#usize else Result.ok 1#usize) = .ok count) :
    count = if qk = .lift then 2#usize else 1#usize := by
  have liftTest : liftFlag = decide (qk = .lift) := by
    obtain ⟨ty, ct, lf, ind⟩ := quotientWireStrings
    have read := str_eq_ok liftCall
    cases qk
    case' type => have known := strToUTF8?_inj hkind ty
    case' ctor => have known := strToUTF8?_inj hkind ct
    case' lift => have known := strToUTF8?_inj hkind lf
    case' ind => have known := strToUTF8?_inj hkind ind
    all_goals
      rw [read, known]
      simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]
  rw [liftTest] at countCall
  by_cases isLift : qk = .lift
  · simpa only [isLift, decide_true, ↓reduceIte] using (Result.ok_injective (by simpa only [isLift, decide_true, ↓reduceIte] using countCall)).symm
  · simp only [isLift, decide_false, Bool.false_eq_true, ↓reduceIte] at countCall ⊢
    exact (Result.ok_injective countCall).symm

/-- The quotient checker grows the term arenas and validates a canonical primitive signature. -/
theorem quotient_check_primitive_facts {cfg : limits.Config} {s s' : parse.Input} {k : Model.K} {rows : U32 → Option env.Decl}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {sig : Model.Signature} {qk : Model.QuotKind} {quotNm mkNm : Model.Name}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (termsOK : TermsPhysOK s.t) (termNames : TermNamesIn s.t s.env.names)
    (keys : NameKeysOK s.env) (envRows : EnvRows s.env rows)
    (envNames : EnvNamesIn rows (arenaLen s.env.names)) (envHandles : EnvHandlesIn s.t rows)
    (sound : SafeQuotientRows s rows k.entries) (hinv : Model.Inv k)
    (hsig : DenotesSig s d sig)
    (hdH : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hcall : quotient.check_primitive cfg s d kind quot mk eq = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ QuotTerms s s'.t ∧
    (r = .Ok () →
      sig.params.length = Model.quotArity qk ∧
      ∀ e eqNm, eq = some e → DenotesName s e eqNm →
        Model.HasCanonicalEqAt eqNm (Model.logical k.entries) ∧
        sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params) := by
  have start := QuotTerms.start termsOK termNames
  have rejected {t : term.Terms} (state : QuotTerms s t) (err : error_ast.Error error.Diagnostic) :
      ({ s with t } : parse.Input) = { s with t := ({ s with t } : parse.Input).t } ∧ QuotTerms s t ∧
      ((.Err err : DeclareVerdict) = .Ok () →
        sig.params.length = Model.quotArity qk ∧
        ∀ e eqNm, eq = some e → DenotesName s e eqNm →
          Model.HasCanonicalEqAt eqNm (Model.logical k.entries) ∧
          sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params) :=
    ⟨rfl, state, fun impossible => by cases impossible⟩
  unfold quotient.check_primitive at hcall
  obtain ⟨liftFlag, liftCall, hcall⟩ := bind_eq_ok hcall
  obtain ⟨count, countCall, hcall⟩ := bind_eq_ok hcall
  have lengthCount := primitive_arity (qk := qk) hkind liftCall countCall
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at hcall
    obtain ⟨err, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact rejected start err
  rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at hcall
  have arity : d.params.val.length = count.val := by simpa using wrong
  obtain ⟨p, readP, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨u,t⟩, levelP, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨t1,v⟩, paramsCall, hcall⟩ := bind_eq_ok hcall
  obtain ⟨universeStage, uNm, vNm, params, uRead, vRead⟩ := quotientParams start keys hsig arity lengthCount
    readP levelP paramsCall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨familyGate, familyRun, hcall⟩ := bind_eq_ok hcall
  cases familyGate with
  | inr _ =>
    cases Result.ok_injective hcall
    repeat' unwind_quotient_guard familyRun
    all_goals cases Result.ok_injective familyRun
    all_goals exact rejected universeStage _
  | inl _ =>
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨ctorGate, ctorRun, hcall⟩ := bind_eq_ok hcall
  cases ctorGate with
  | inr _ =>
    cases Result.ok_injective hcall
    repeat' unwind_quotient_guard ctorRun
    all_goals cases Result.ok_injective ctorRun
    all_goals exact rejected universeStage _
  | inl _ =>
  obtain ⟨eqGate, eqRun, continuation⟩ := bind_eq_ok hcall
  clear hcall
  have afterEq := primitive_eq_gate termsOK keys envRows envNames envHandles sound hinv heq universeStage eqRun
  cases eqGate with
  | inr rejectedPair =>
    cases Result.ok_injective continuation
    obtain ⟨err, rfl, out, kept⟩ := afterEq
    rw [out]
    exact rejected kept err
  | inl acceptedPair =>
    obtain ⟨tEq, chosen⟩ := acceptedPair
    obtain ⟨grown, pref, eqSame, canonical⟩ := afterEq
    simp only [input_live_context, bind_ok] at continuation
    change (do
      let (arg, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault tEq
      let store ← nbe.Store.Insts.CoreDefaultDefault.default
      let ps ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
      let ck ← check.Checker.new cfg arg s.env (liveContext s.views.current_opaque) store ps
      let eqKey ← lift (core.option.Option.unwrap_or chosen 0#u32)
      let (verdict, checked) ← quotient.check_quotient_type ck d kind quot mk eqKey u v
      let (tOut, _) ← check.Checker.into_parts checked
      Result.ok (verdict, { s with t := tOut })) = .ok (r, s') at continuation
    subst chosen
    simp only [lift] at continuation
    obtain ⟨⟨arg, discard⟩, take, cont⟩ := bind_eq_ok continuation
    obtain ⟨st, store, cont⟩ := bind_eq_ok cont
    obtain ⟨ps, clone, cont⟩ := bind_eq_ok cont
    obtain ⟨ck, opened, cont⟩ := bind_eq_ok cont
    simp only [bind_tc_ok] at cont
    obtain ⟨⟨ans, ck'⟩, signature, cont⟩ := bind_eq_ok cont
    obtain ⟨⟨tOut, _⟩, parts, cont⟩ := bind_eq_ok cont
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective cont)
    obtain ⟨checked, meaning⟩ := quotientCheckSignature (qk := qk) termsOK keys envRows envNames grown hsig hdH hquot hmk heq
      (quotientLevelMonotone universeStage.terms grown.terms pref uRead)
      (fun h => quotientLevelMonotone universeStage.terms grown.terms pref (vRead h)) params
      (by cases qk <;> exact hkind) (Layered.Session.mem_take_terms take) store clone opened (by cases eq <;> exact signature)
    have termEq := Layered.Session.into_parts_terms parts
    cases termEq
    refine ⟨rfl, checked, ?_⟩
    intro accepted
    refine ⟨?_, fun e nm chosen den => ⟨canonical e nm chosen den, meaning accepted e nm chosen den⟩⟩
    rw [params]
    cases qk <;> rfl

/-- Quotient helper 3 (`quotient.check_primitive` in `quotient.rs`): verifies universe arity, prerequisite
`Quot`/`Quot.mk` kinds, canonical `Eq` shape (via `quotient_check_eq_sim`, using `hinv : Model.Inv k`
to align the safe inductive former/constructor universe parameters so `instantiate_levels` takes its
identity fast path), and `d.ty` (via `quotient_check_quotient_type_sim`) on a local default store with
live spellings and the current visibility mask, preserving `Rep` on `Ok` and `IndFailCore` on `Err` with `s'.env = s.env` and
`ArenasExtend s s'`. -/
theorem quotient_check_primitive_sim {cfg : limits.Config} {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {sig : Model.Signature} {qk : Model.QuotKind} {quotNm mkNm : Model.Name}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hsig : DenotesSig s d sig)
    (hdH : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hquot : DenotesName s quot quotNm) (hmk : DenotesName s mk mkNm)
    (heq : ∀ e, eq = some e → e.val < arenaLen s.env.names)
    (hkind : strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hcall : quotient.check_primitive cfg s d kind quot mk eq = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    (r = .Ok () →
      Rep s' k g ctr ∧
      sig.params.length = Model.quotArity qk ∧
      (∀ e eqNm, eq = some e → DenotesName s e eqNm →
        Model.HasCanonicalEqAt eqNm (Model.logical k.entries) ∧
        sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params)) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  have phys := hrep.2.2.1.core
  obtain ⟨shape, state, accepted⟩ := quotient_check_primitive_facts
    phys.terms phys.termNames phys.keys phys.envRows phys.envNames phys.envHandles
    (fun key row found _ => hrep.2.2.2.1.sound key row found) hinv hsig hdH hquot hmk heq hkind hcall
  obtain ⟨grow, kept⟩ := state.rep hrep
  exact ⟨shape.symm ▸ grow, congrArg (·.env) shape,
    fun success => ⟨shape.symm ▸ kept, accepted success⟩,
    fun _ _ => shape.symm ▸ quotientFailCore grow kept⟩

private theorem quotMkBytes :
    toStr "Quot.mk" = (Slice.from [81#u8, 117#u8, 111#u8, 116#u8, 46#u8, 109#u8, 107#u8] (by scalar_tac) : Slice U8) := by
  apply Slice.ext
  apply (List.map_injective_iff (f := fun b : U8 => b.val)).mpr (fun _ _ => UScalar.eq_of_val_eq)
  rw [Slice.from_val, toStr_ascii (lit_fits _ (by decide))]
  · rfl
  · intro c mem
    exact List.all_eq_true.mp (show "Quot.mk".toList.all (fun c => decide (c.toNat < 128)) = true by decide) c mem |> of_decide_eq_true

private theorem quotBytes :
    toStr "Quot" = (Slice.from [81#u8, 117#u8, 111#u8, 116#u8] (by scalar_tac) : Slice U8) := by
  apply Slice.ext
  apply (List.map_injective_iff (f := fun b : U8 => b.val)).mpr (fun _ _ => UScalar.eq_of_val_eq)
  rw [Slice.from_val, toStr_ascii (lit_fits _ (by decide))]
  · rfl
  · intro c mem
    exact List.all_eq_true.mp (show "Quot".toList.all (fun c => decide (c.toNat < 128)) = true by decide) c mem |> of_decide_eq_true

private theorem mkBytes :
    toStr "mk" = (Slice.from [109#u8, 107#u8] (by scalar_tac) : Slice U8) := by
  apply Slice.ext
  apply (List.map_injective_iff (f := fun b : U8 => b.val)).mpr (fun _ _ => UScalar.eq_of_val_eq)
  rw [Slice.from_val, toStr_ascii (lit_fits _ (by decide))]
  · rfl
  · intro c mem
    exact List.all_eq_true.mp (show "mk".toList.all (fun c => decide (c.toNat < 128)) = true by decide) c mem |> of_decide_eq_true

private theorem quotMk_len : Slice.len (toStr "Quot.mk") = 7#usize := by rw [quotMkBytes]; rfl

private theorem quotMk_at0 : Slice.index_usize (toStr "Quot.mk") 0#usize = .ok 81#u8 := by rw [quotMkBytes]; rfl

private theorem quotMk_at1 : Slice.index_usize (toStr "Quot.mk") 1#usize = .ok 117#u8 := by rw [quotMkBytes]; rfl

private theorem quotMk_at2 : Slice.index_usize (toStr "Quot.mk") 2#usize = .ok 111#u8 := by rw [quotMkBytes]; rfl

private theorem quotMk_at3 : Slice.index_usize (toStr "Quot.mk") 3#usize = .ok 116#u8 := by rw [quotMkBytes]; rfl

private theorem quotMk_at4 : Slice.index_usize (toStr "Quot.mk") 4#usize = .ok 46#u8 := by rw [quotMkBytes]; rfl

private theorem quotMk_at5 : Slice.index_usize (toStr "Quot.mk") 5#usize = .ok 109#u8 := by rw [quotMkBytes]; rfl

private theorem quotMk_at6 : Slice.index_usize (toStr "Quot.mk") 6#usize = .ok 107#u8 := by rw [quotMkBytes]; rfl

private theorem quotMk_first : Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr
    (toStr "Quot.mk") { start := 0#usize, «end» := 4#usize } = .ok (toStr "Quot") := by
      rw [quotMkBytes, quotBytes]
      simp (disch := decide) [Str.Insts.CoreOpsIndexIndex.index,
        core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, StdModel.strGet,
        StdModel.charBoundary, Slice.from_val]

private theorem quotMk_second : Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr
    (toStr "Quot.mk") { start := 5#usize, «end» := 7#usize } = .ok (toStr "mk") := by
      rw [quotMkBytes, mkBytes]
      simp (disch := decide) [Str.Insts.CoreOpsIndexIndex.index,
        core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index, StdModel.strGet,
        StdModel.charBoundary, Slice.from_val]

private theorem quotMk_step0 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (0#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_step1 : Usize.wrapping_add 1#usize 1#usize = 2#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (1#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_step2 : Usize.wrapping_add 2#usize 1#usize = 3#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (2#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_step3 : Usize.wrapping_add 3#usize 1#usize = 4#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (3#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_step4 : Usize.wrapping_add 4#usize 1#usize = 5#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (4#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_step5 : Usize.wrapping_add 5#usize 1#usize = 6#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (5#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_step6 : Usize.wrapping_add 6#usize 1#usize = 7#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (6#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_step7 : Usize.wrapping_add 7#usize 1#usize = 8#usize := by
  apply UScalar.eq_of_val_eq
  exact Leap.Refinement.Models.usize_wrapping_succ_val (7#usize) (len := 8) (by decide) (by scalar_tac)

private theorem quotMk_suffix {mid ev' : env.Environment} {pre n : U32}
    (h : env.Environment.name_loop (toStr "Quot.mk") mid (toStr "Quot.mk") pre 5#usize 5#usize = .ok (n, ev')) :
    env.Environment.str_name mid pre (toStr "mk") = .ok (n, ev') := by
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_at5, bind_ok,
    lift, ite_eq_left, ite_eq_right, quotMk_step5] at h
  change env.Environment.name_loop (toStr "Quot.mk") mid (toStr "Quot.mk") pre 5#usize 6#usize = .ok (n, ev') at h
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_at6, bind_ok,
    lift, ite_eq_left, ite_eq_right, quotMk_step6] at h
  change env.Environment.name_loop (toStr "Quot.mk") mid (toStr "Quot.mk") pre 5#usize 7#usize = .ok (n, ev') at h
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_second, bind_ok,
    lift, ite_eq_left, quotMk_step7] at h
  simp only [Aeneas.Std.bind_assoc] at h
  obtain ⟨⟨key, after⟩, secondName, h⟩ := bind_eq_ok h
  unwind h
  change env.Environment.name_loop (toStr "Quot.mk") after (toStr "Quot.mk") key 8#usize 8#usize = .ok (n, ev') at h
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, ite_eq_left, ite_eq_right] at h
  cases Result.ok_injective h
  exact secondName

theorem quotient_mk_name_loop {ev ev' : env.Environment} {n : U32}
    (h : env.Environment.name_loop (toStr "Quot.mk") ev (toStr "Quot.mk") 0#u32 0#usize 0#usize = .ok (n, ev')) :
    ∃ pre mid, env.Environment.str_name ev 0#u32 (toStr "Quot") = .ok (pre, mid) ∧
      env.Environment.str_name mid pre (toStr "mk") = .ok (n, ev') := by
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_at0, bind_ok,
    lift, ite_eq_left, ite_eq_right, quotMk_step0] at h
  change env.Environment.name_loop (toStr "Quot.mk") ev (toStr "Quot.mk") 0#u32 0#usize 1#usize = .ok (n, ev') at h
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_at1, bind_ok,
    lift, ite_eq_left, ite_eq_right, quotMk_step1] at h
  change env.Environment.name_loop (toStr "Quot.mk") ev (toStr "Quot.mk") 0#u32 0#usize 2#usize = .ok (n, ev') at h
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_at2, bind_ok,
    lift, ite_eq_left, ite_eq_right, quotMk_step2] at h
  change env.Environment.name_loop (toStr "Quot.mk") ev (toStr "Quot.mk") 0#u32 0#usize 3#usize = .ok (n, ev') at h
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_at3, bind_ok,
    lift, ite_eq_left, ite_eq_right, quotMk_step3] at h
  change env.Environment.name_loop (toStr "Quot.mk") ev (toStr "Quot.mk") 0#u32 0#usize 4#usize = .ok (n, ev') at h
  erw [env.Environment.name_loop.eq_def] at h
  simp (disch := (first | decide | scalar_tac)) only [quotMk_len, quotMk_at4, quotMk_first, bind_ok,
    lift, ite_eq_left, ite_eq_right, quotMk_step4] at h
  simp only [Aeneas.Std.bind_assoc] at h
  obtain ⟨⟨pre, mid⟩, firstName, h⟩ := bind_eq_ok h
  unwind h
  exact ⟨pre, mid, firstName, quotMk_suffix h⟩

theorem quotient_ascii_decode {s : String} (short : s.length ≤ 1000)
    (ascii : s.toList.all (fun c => decide (c.toNat < 128)) = true) : strToUTF8? (toStr s) = some s := by
  have each : ∀ c ∈ s.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  apply strToUTF8_of_bytes
  exact (toStr_ascii (lit_fits s short) each).trans (sbv_ascii each).symm

private theorem quotient_name_hit {s : parse.Input} {text : String} {nm : Model.Name} {key : U32}
    (keys : NameKeysOK s.env) (fixed : nm ∈ fixedSpellings)
    (short : text.length ≤ 1000)
    (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
    (chars : text.toList.map Char.toNat = joinBytes nm)
    (hit : nameGet s.env (toStr text) = .ok (some key)) : DenotesName s key nm := by
  obtain ⟨plain, nonempty⟩ := fixed_plain _ fixed
  have display := keys.tables.2.2.2.2.2.1 _ _ hit
  have each : ∀ c ∈ text.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  exact display_denotes keys.tables plain nonempty display ((toStr_ascii (lit_fits _ short) each).trans chars)

theorem quotient_plain_name_loop {s : parse.Input} {ev : env.Environment} {key : U32} {text : String}
    (short : text.length ≤ 1000)
    (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
    (chars : (text.toList.map Char.toNat).all (fun n => decide (n ≠ 46)) = true)
    (nonempty : text.length > 0)
    (run : env.Environment.name_loop (toStr text) s.env (toStr text) 0#u32 0#usize 0#usize = .ok (key, ev)) :
    env.Environment.str_name s.env 0#u32 (toStr text) = .ok (key, ev) := by
  have each : ∀ c ∈ text.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  have bytes := toStr_ascii (lit_fits _ short) each
  have noDot : ∀ x ∈ (toStr text).val, x.val ≠ 46 := by
    intro b mem
    have inside : b.val ∈ text.toList.map Char.toNat := bytes ▸ List.mem_map_of_mem mem
    exact of_decide_eq_true (List.all_eq_true.mp chars _ inside)
  have len := congrArg List.length bytes
  simp only [List.length_map, String.length_toList] at len
  have pos : 0 < (toStr text).val.length := by omega
  exact (name_loop_plain _ _ _ _ _ _ _ run rfl noDot pos).2 (by scalar_tac) rfl rfl

theorem quotient_plain_name {s : parse.Input} {ev : env.Environment} {key : U32}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {text : String}
    (rep : Rep s k g ctr) (fixed : Lean.Name.str .anonymous text ∈ fixedSpellings)
    (short : text.length ≤ 1000)
    (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
    (chars : (text.toList.map Char.toNat).all (fun n => decide (n ≠ 46)) = true)
    (nonempty : text.length > 0)
    (bytes : text.toList.map Char.toNat = joinBytes (.str .anonymous text))
    (run : env.Environment.name s.env (toStr text) = .ok (key, ev)) :
    ArenasExtend s { s with env := ev } ∧ Rep { s with env := ev } k g ctr ∧
      DenotesName { s with env := ev } key (.str .anonymous text) := by
  unfold env.Environment.name at run
  simp only [lift, bind_ok] at run
  change (do
    let answer ← nameGet s.env (toStr text)
    match answer with
    | none => do
      let bytes ← core.str.Str.as_bytes (toStr text)
      env.Environment.name_loop (toStr text) s.env bytes 0#u32 0#usize 0#usize
    | some n => Result.ok (n, s.env)) = _ at run
  obtain ⟨answer, lookup, rest⟩ := bind_eq_ok run
  cases answer with
  | some found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
    exact ⟨ArenasExtend.refl _, rep, quotient_name_hit rep.2.2.1.core.keys fixed short ascii bytes lookup⟩
  | none =>
    obtain ⟨bytes, asBytes, rest⟩ := bind_eq_ok rest
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    exact env_str_name_rep_frame (pre := 0#u32) rep (.root rep.2.2.1.core.keys.tables.2.2.2.1)
      (quotient_ascii_decode short ascii) (quotient_plain_name_loop short ascii chars nonempty rest)

theorem quotient_mk_name {s : parse.Input} {ev : env.Environment} {key : U32}
    {k : Model.K} {g : RepGhost} {ctr : Nat} (rep : Rep s k g ctr)
    (run : env.Environment.name s.env (toStr "Quot.mk") = .ok (key, ev)) :
    ArenasExtend s { s with env := ev } ∧ Rep { s with env := ev } k g ctr ∧
      DenotesName { s with env := ev } key `Quot.mk := by
  unfold env.Environment.name at run
  simp only [lift, bind_ok] at run
  change (do
    let answer ← nameGet s.env (toStr "Quot.mk")
    match answer with
    | none => do
      let bytes ← core.str.Str.as_bytes (toStr "Quot.mk")
      env.Environment.name_loop (toStr "Quot.mk") s.env bytes 0#u32 0#usize 0#usize
    | some n => Result.ok (n, s.env)) = _ at run
  obtain ⟨answer, lookup, rest⟩ := bind_eq_ok run
  cases answer with
  | some found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
    exact ⟨ArenasExtend.refl _, rep,
      quotient_name_hit rep.2.2.1.core.keys (nm := `Quot.mk) (by decide) (by decide) (by decide) rfl lookup⟩
  | none =>
    obtain ⟨bytes, asBytes, rest⟩ := bind_eq_ok rest
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    obtain ⟨pre, mid, quotRun, mkRun⟩ := quotient_mk_name_loop rest
    obtain ⟨growA, repA, quotName⟩ := env_str_name_rep_frame (pre := 0#u32) rep (.root rep.2.2.1.core.keys.tables.2.2.2.1)
      (quotient_ascii_decode (s := "Quot") (by decide) (by decide)) quotRun
    obtain ⟨growB, repB, keyName⟩ := env_str_name_rep_frame repA quotName
      (quotient_ascii_decode (s := "mk") (by decide) (by decide)) mkRun
    exact ⟨growA.trans growB, repB, keyName⟩

open Metalean Metalean.Checker CategoryTheory Leap.SessionTheory in
private theorem canonical_quot_no_proj (qk : Model.QuotKind) (fam mk eqName : Model.Name) (ps : List Model.Name) :
    (Model.canonicalQuotTypeAt qk fam mk eqName ps).NoProj := by
  cases qk <;> rcases ps with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
    simp [Model.canonicalQuotTypeAt, Model.Term.NoProj]

open Metalean Metalean.Checker CategoryTheory Leap.SessionTheory in
/-- The family, constructor and equality rows in the cone supply the quotient check in every host. -/
theorem quotient_rows_checks {before : List Model.Entry} {sig : Model.Signature}
    {qk : Model.QuotKind} {rows : List Model.Row} {sp : List Model.Name}
    (layout : Model.RowsOfQuot before sig qk rows) :
    Model.Checks sp before (.quotient sig qk) rows := by
  obtain ⟨fam, mk, eqName, arity, nodup, _, _, canonEq, _, _, parent, constructorRow, schema, rfl⟩ := layout
  intro _ P ν hosts _
  let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩
  let seed := (Model.Decl.quotient sig qk).mentions ++ sp ++ ([row] : List Model.Row).flatMap Model.Row.refs
  have refs : ∀ n, n = fam ∨ n = eqName → n ∈ seed := by
    rintro n (rfl | rfl) <;> exact List.mem_append_right _ (by simp [row, Model.Row.refs, Model.Kind.refs])
  have transported (r : Model.Row) (mem : r ∈ Model.logical before) (inSeed : r.name ∈ seed) :
      r.rename ν ∈ P.rows :=
    hosts r (Model.mem_cone_of_seed mem inSeed)
  have qRole (other : qk ≠ .type) :
      ∃ η, P.ρ.coord (ν.f fam) = some (.quotTy η) := by
    obtain ⟨r, mem, named, shape⟩ := (parent other).1
    have hosted := transported r mem (named.symm ▸ refs _ (.inl rfl))
    have renamed : (r.rename ν).kind = .quotient .type (ν.f fam) (ν.f eqName) := by
      simp [Model.Row.rename, Model.Kind.rename, shape]
    obtain ⟨rc, _, _, _, coordinate, _, _, _, _, _, _, _, _, roles⟩ := P.denotes.reads _ hosted
    obtain ⟨η, type, _, _, _⟩ := roles _ _ _ renamed
    have renName : (r.rename ν).name = ν.f fam := congrArg ν.f named
    exact ⟨η, renName ▸ (type rfl ▸ coordinate)⟩
  have qEq (hit : qk = .lift) {η : Head P.ζ .quot} (q : P.ρ.coord (ν.f fam) = some (.quotTy η)) :
      ∃ ηEq : Head P.ζ (.inductive Eq.sig),
        P.ρ.coord (ν.f eqName) = some (.ind ηEq ⟨0, by decide⟩) ∧
        (P.E.get ηEq).block = Eq.block ∧ (P.E.get η).eqHead = ηEq := by
    have renamedEq : Model.HasCanonicalEqAt (ν.f eqName) P.rows := by
      refine Model.hasCanonicalEqAt_rename canonEq ?_
      intro r mem eligible
      rcases eligible with direct | ⟨rEq, eqMem, named, ref⟩
      · exact transported r mem (direct.symm ▸ refs _ (.inr rfl))
      · exact hosts r (Model.cone_closed_refs
          (Model.mem_cone_of_seed eqMem (named.symm ▸ refs _ (.inr rfl))) ref mem)
    obtain ⟨ηEq, eqCoord, block⟩ := P.denotes.canonicalEq _ renamedEq
    obtain ⟨r, mem, named, shape⟩ := (parent (by rw [hit]; decide)).1
    have hosted := transported r mem (named.symm ▸ refs _ (.inl rfl))
    have renamed : (r.rename ν).kind = .quotient .type (ν.f fam) (ν.f eqName) := by
      simp [Model.Row.rename, Model.Kind.rename, shape]
    have renName : (r.rename ν).name = ν.f fam := congrArg ν.f named
    exact ⟨ηEq, eqCoord, block, P.denotes.quotEq_head hosted renamed (renName.symm ▸ q) eqCoord⟩
  have tyRename : (sig.rename ν).type = Model.canonicalQuotTypeAt qk (ν.f fam) (ν.f mk) (ν.f eqName) sig.params := by
    change sig.type.rename ν = _
    rw [schema, Model.canonicalQuotTypeAt_rename]

  change Nonempty (Model.ConstCheckEv P (sig.rename ν) none false)
  have assemble {A : Expr P.ζ sig.params.length 0} {u : Level sig.params.length}
      (read : Model.Reads P.E .all P.ρ sig.params nodup .nil (fun _ => none)
        (Model.canonicalQuotTypeAt qk (ν.f fam) (ν.f mk) (ν.f eqName) sig.params) A)
      (ty : P.E[.nil] ⊢ A : .sort u) : Nonempty (Model.ConstCheckEv P (sig.rename ν) none false) := by
    refine ⟨⟨nodup, A, u, ?_, ?_, ?_⟩⟩
    · rw [tyRename]
      exact Model.TypedReads.of_noProj (canonical_quot_no_proj qk _ _ _ sig.params) read ty
    · intro bad
      cases bad
    · intro _ h
      cases h
  cases qk with
  | type =>
    obtain ⟨p, one⟩ := List.length_eq_one_iff.mp arity
    revert assemble
    cases sig
    dsimp only at one ⊢
    subst one
    intro assemble
    exact assemble (Model.reads_quotType (ν.f fam) (ν.f mk) (ν.f eqName) p nodup) (quotTypeA_typed (.param 0))
  | ctor =>
    obtain ⟨η, q⟩ := qRole (by decide)
    obtain ⟨p, one⟩ := List.length_eq_one_iff.mp arity
    revert assemble
    cases sig
    dsimp only at one ⊢
    subst one
    intro assemble
    obtain ⟨_, _, conv⟩ := quotMk_converts P.wf η (.param (0 : Param 1))
    obtain ⟨_, typed⟩ := conv.left
    exact assemble (Model.reads_quotMk (ν.f mk) (ν.f eqName) p nodup q) typed
  | lift =>
    obtain ⟨η, q⟩ := qRole (by decide)
    obtain ⟨ηEq, eqCoord, block, head⟩ := qEq rfl q
    have pair : ∃ u v, sig.params = [u, v] := by
      cases h : sig.params with
      | nil => simp [h, Model.quotArity] at arity
      | cons u tail =>
        have arity' : tail.length = 1 := by simp [h, Model.quotArity] at arity; omega
        obtain ⟨v, one⟩ := List.length_eq_one_iff.mp arity'
        exact ⟨u, v, by rw [one]⟩
    obtain ⟨u, v, pair⟩ := pair
    revert assemble
    cases sig
    dsimp only at pair ⊢
    subst pair
    intro assemble
    obtain ⟨_, _, conv⟩ := quotLift_converts P.wf η ηEq block head
    obtain ⟨_, typed⟩ := conv.left
    exact assemble (Model.reads_quotLift (ν.f mk) u v nodup q eqCoord) typed
  | ind =>
    obtain ⟨p, one⟩ := List.length_eq_one_iff.mp arity
    have seeded : mk ∈ sig.type.mentions := by
      rw [schema, one]
      simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
    obtain ⟨r, mem, named, kind⟩ := constructorRow rfl
    have hosted := transported r mem (named.symm ▸ List.mem_append_left _ (List.mem_append_left _ seeded))
    have renKind : (r.rename ν).kind = .quotient .ctor (ν.f fam) (ν.f eqName) := by
      simp [Model.Row.rename, kind, Model.Kind.rename]
    obtain ⟨rc, _, _, _, coord, _, _, _, _, _, _, _, _, roles⟩ := P.denotes.reads _ hosted
    obtain ⟨η, _, isMk, _, _⟩ := roles _ _ _ renKind
    have renName : (r.rename ν).name = ν.f mk := congrArg ν.f named
    have atMk : P.ρ.coord (r.rename ν).name = some (.quotMk η) := (isMk rfl) ▸ coord
    obtain ⟨f, e, shape, atQ⟩ := (P.denotes.quotName _ hosted η).2.1 atMk
    have routes := Model.Kind.quotient.inj (shape.symm.trans renKind)
    have mkCoord : P.ρ.coord (ν.f mk) = some (.quotMk η) := renName ▸ atMk
    have q : P.ρ.coord (ν.f fam) = some (.quotTy η) := routes.2.1 ▸ atQ
    revert assemble
    cases sig
    dsimp only at one ⊢
    subst one
    intro assemble
    obtain ⟨_, _, conv⟩ := quotInd_converts P.wf η (.param (0 : Param 1))
    obtain ⟨_, typed⟩ := conv.left
    exact assemble (Model.reads_quotInd (ν.f eqName) p nodup q mkCoord) typed

private theorem standardQuotRow {k : Model.K} (inv : Model.Inv k)
    (standard : Leap.Statement.StandardQuots k.entries)
    {row : Model.Row} {qk : Model.QuotKind} {fam eq : Model.Name}
    (mem : row ∈ Model.allRows k.entries) (kind : row.kind = .quotient qk fam eq) :
    row.name = Model.quotName qk ∧ fam = `Quot ∧ eq = `Eq := by
  obtain ⟨entry, present, found⟩ := List.mem_flatMap.mp mem
  obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp present
  have layout := inv.rows i entry index
  cases declaration : entry.decl with
  | «axiom» sig u =>
    rw [declaration] at layout
    cases u
    · obtain ⟨_, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at found
      rw [found] at kind
      cases kind
    · obtain ⟨_, _, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at found
      rw [found] at kind
      cases kind
  | definition sig v h sf =>
    rw [declaration] at layout
    cases sf
    case safe =>
      obtain ⟨_, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at found
      rw [found] at kind
      cases kind
    all_goals
      obtain ⟨_, _, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at found
      rw [found] at kind
      cases kind
  | «theorem» sig v =>
    rw [declaration] at layout
    obtain ⟨_, _, _, same⟩ := layout
    rw [same, List.mem_singleton] at found
    rw [found] at kind
    cases kind
  | «opaque» sig v u =>
    rw [declaration] at layout
    cases u
    · obtain ⟨_, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at found
      rw [found] at kind
      cases kind
    · obtain ⟨_, _, _, _, same⟩ := layout
      rw [same, List.mem_singleton] at found
      rw [found] at kind
      cases kind
  | quotient sig primitive =>
    rw [declaration] at layout
    obtain ⟨fam', _, eq', _, _, _, _, _, fixed, _, _, _, _, same⟩ := layout
    rw [same, List.mem_singleton] at found
    subst row
    simp only at kind
    cases kind
    have named := standard entry present _ _ declaration
    have royal : sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind := by
      rw [named]
      cases qk <;> simp [Model.quotName]
    exact fixed royal
  | «inductive» np types =>
    rw [declaration] at layout
    exact (layout.not_quotient row found qk fam eq kind).elim
  | mutualDefs defs sf =>
    rw [declaration] at layout
    obtain ⟨_, _, _, _, same⟩ := layout
    rw [same] at found
    obtain ⟨_, _, denotes⟩ := List.mem_map.mp found
    rw [← denotes] at kind
    cases kind

private def quotientBuiltinDisplay : Model.QuotKind → String
  | .type => "Quot"
  | .ctor => "Quot.mk"
  | .lift => "Quot.lift"
  | .ind => "Quot.ind"

private theorem quotientBuiltinDenotes {s : parse.Input} {key : U32}
    (tables : NameTablesOK s.env) (qk : Model.QuotKind)
    (read : arenaCell s.env.names key.val = some (toStr (quotientBuiltinDisplay qk))) :
    DenotesName s key (Model.quotName qk) := by
  obtain ⟨plain, nonempty⟩ := plainName_of (sp := Model.quotName qk) (by cases qk <;> decide)
  have ascii : (quotientBuiltinDisplay qk).toList.all (fun c => decide (c.toNat < 128)) = true := by
    cases qk <;> decide
  have chars : ∀ c ∈ (quotientBuiltinDisplay qk).toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  have bytes : bv (toStr (quotientBuiltinDisplay qk)) = joinBytes (Model.quotName qk) := by
    rw [bv, toStr_ascii (lit_fits _ (by cases qk <;> decide)) chars]
    cases qk <;> rfl
  exact display_denotes tables plain nonempty read bytes

private def quotTermNoLit : Model.Term → Prop
  | .natLit _ | .strLit _ => False
  | .app f a | .lam f a | .pi f a => quotTermNoLit f ∧ quotTermNoLit a
  | .letE t v b => quotTermNoLit t ∧ quotTermNoLit v ∧ quotTermNoLit b
  | .proj _ _ a => quotTermNoLit a
  | _ => True

/-- `quotient.declare` (`quotient.rs:44-70`) with the primitive check `prim` in place of `quotient.check_primitive` and
the membership check `member` in place of `parse.views.Input.check_quotient_member`. -/
noncomputable def quotientDeclareWith
  (prim : parse.Input → env.Decl → Str → Std.U32 → Std.U32 → Option Std.U32 →
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input))
  (member : parse.Input → Std.U32 → Str → Std.U32 →
    Result (core.result.Result Unit (error_ast.Error error.Diagnostic)))
  (input : parse.Input) (d : env.Decl) (kind : Str) :
  Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
    parse.Input)
  := do
  let r ← parse.Input.check_closed input d.name d.ty
  match r with
  | core.result.Result.Ok _ =>
    let r1 ← quotient.primitive_name kind
    match r1 with
    | core.result.Result.Ok val =>
      let b ← parse.Input.is_root input
      let (input1, display) ←
        if b
        then
          do
          let (display1, input2) ← parse.views.Input.display_name input d.name
          Result.ok (input2, display1)
        else Result.ok (input, d.name)
      let a ← env.Environment.impl.names input1.env
      let i ← lift (UScalar.cast .Usize display)
      let a1 ←
        verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
      let s ← lift (alloc.sync.Arc.as_ref a1)
      let b1 ←
        core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr s val
      if b1
      then
        let e ←
          core.convert.IntoFrom.into
            error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str (toStr
            "invalid quotient name")
        Result.ok (core.result.Result.Err e, input1)
      else
        let b2 ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "type")
        let (input2, quot) ←
          if b2
          then Result.ok (input1, d.name)
          else
            do
            let (quot1, input3) ← quotient.prerequisite input1 (toStr "Quot")
            Result.ok (input3, quot1)
        let (mk, input3) ← quotient.prerequisite input2 (toStr "Quot.mk")
        let b3 ←
          core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr kind
            (toStr "type")
        let s1 ←
          if b3
          then
            do
            let r2 ← parse.views.Input.check_dependency_visibility input3 quot
            match r2 with
            | core.result.Result.Ok _ => Result.ok (Sum.inl input3)
            | core.result.Result.Err _ => Result.ok (Sum.inr (r2, input3))
          else Result.ok (Sum.inl input3)
        match s1 with
        | Sum.inl input4 =>
          let b4 ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "lift")
          let b5 ←
            if b4
            then Result.ok true
            else
              do
              let b6 ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "ind")
              if b6
              then Result.ok true
              else Result.ok false
          let s2 ←
            if b5
            then
              do
              let r2 ← parse.views.Input.check_dependency_visibility input4 mk
              match r2 with
              | core.result.Result.Ok _ => Result.ok (Sum.inl ())
              | core.result.Result.Err _ => Result.ok (Sum.inr (r2, input4))
            else Result.ok (Sum.inl ())
          match s2 with
          | Sum.inl _ =>
            let (eq, input5) ← quotient.prerequisite input4 (toStr "Eq")
            let r2 ← parse.views.Input.check_dependency_visibility input5 eq
            match r2 with
            | core.result.Result.Ok _ =>
              let o ← quotient.first_constructor input5 eq
              let s3 ←
                match o with
                | none => Result.ok (Sum.inl ())
                | some ctor =>
                  do
                  let r3 ←
                    parse.views.Input.check_dependency_visibility input5 ctor
                  match r3 with
                  | core.result.Result.Ok _ => Result.ok (Sum.inl ())
                  | core.result.Result.Err _ => Result.ok (Sum.inr (r3, input5))
              match s3 with
              | Sum.inl _ =>
                let (r3, input6) ←
                  prim input5 d kind quot mk (some eq)
                match r3 with
                | core.result.Result.Ok _ =>
                  let b6 ←
                    core.cmp.impls.PartialEqShared.ne
                      Str.Insts.CoreCmpPartialEqStr kind (toStr "type")
                  let s4 ←
                    if b6
                    then
                      do
                      let b7 ← quotient.member_rule
                      if b7
                      then
                        let r4 ←
                          member input6 quot kind display
                        match r4 with
                        | core.result.Result.Ok _ => Result.ok (Sum.inl input6)
                        | core.result.Result.Err _ => Result.ok (Sum.inr (r4, input6))
                      else Result.ok (Sum.inl input6)
                    else Result.ok (Sum.inl input6)
                  match s4 with
                  | Sum.inl input7 =>
                    let live ← parse.views.Input.live_context input7
                    let (r4, t) ← builtins.validate input7.t input7.env live d
                    match r4 with
                    | core.result.Result.Ok _ =>
                      parse.Input.insert_decl { input7 with t } d
                    | core.result.Result.Err _ => Result.ok (r4, { input7 with t })
                  | Sum.inr refused => Result.ok refused
                | core.result.Result.Err _ => Result.ok (r3, input6)
              | Sum.inr refused => Result.ok refused
            | core.result.Result.Err _ => Result.ok (r2, input5)
          | Sum.inr refused => Result.ok refused
        | Sum.inr refused => Result.ok refused
    | core.result.Result.Err refusal => Result.ok (core.result.Result.Err refusal, input)
  | core.result.Result.Err _ => Result.ok (r, input)

/-- The conclusion of `quotient_check_primitive_sim` and `quotient_primitive_prerequisites` for a primitive check
`prim` on every input it covers. -/
def QuotientPrimitiveSound
    (prim : parse.Input → env.Decl → Str → U32 → U32 → Option U32 →
      Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)) : Prop :=
  ∀ {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32}
    {sig : Model.Signature} {qk : Model.QuotKind} {quotNm mkNm : Model.Name}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    Rep s k g ctr → Model.Inv k → DenotesSig s d sig →
    (DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d) →
    DenotesName s quot quotNm → DenotesName s mk mkNm →
    (∀ e, eq = some e → e.val < arenaLen s.env.names) →
    strToUTF8? kind = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind") →
    prim s d kind quot mk eq = .ok (r, s') →
    ArenasExtend s s' ∧ s'.env = s.env ∧
    (r = .Ok () →
      Rep s' k g ctr ∧
      sig.params.length = Model.quotArity qk ∧
      (∀ e eqNm, eq = some e → DenotesName s e eqNm →
        Model.HasCanonicalEqAt eqNm (Model.logical k.entries) ∧
        sig.type = Model.canonicalQuotTypeAt qk quotNm mkNm eqNm sig.params) ∧
      (kind ≠ toStr "type" → ∃ q, g.rows quot = some q ∧ q.kind = .Quot "type" ∧
        q.unsafe_ = false ∧ q.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ q, g.rows mk = some q ∧ q.kind = .Quot "ctor" ∧
        q.unsafe_ = false ∧ q.«partial» = false)) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s')

private theorem quotient_subterm {checked : parse.Input} : ∀ (tm : Model.Term) {u e : U32}, DenotesTerm checked u tm →
    NodeBelow (termCell checked.t.scope) u e →
    ∃ sub, DenotesTerm checked e sub ∧
      (∀ nm ∈ sub.mentions, nm ∈ tm.mentions) ∧ (quotTermNoLit tm → quotTermNoLit sub) := by
  intro tm u e hden hb
  induction hb with
  | root => exact ⟨tm, hden, fun _ h => h, id⟩
  | child _ hcell hch ih =>
    obtain ⟨sub, hsub, hm, hnl⟩ := ih
    cases hsub with
    | bound hx | free hx | sort hx _ | const hx _ _ | natLit hx | strLit hx =>
      rw [hcell] at hx; cases hx; simp [nodeChildren] at hch
    | app hx hf ha =>
      rw [hcell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl
      · exact ⟨_, hf, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).1⟩
      · exact ⟨_, ha, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).2⟩
    | lam hx hf ha =>
      rw [hcell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl
      · exact ⟨_, hf, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).1⟩
      · exact ⟨_, ha, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).2⟩
    | pi hx hf ha =>
      rw [hcell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl
      · exact ⟨_, hf, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).1⟩
      · exact ⟨_, ha, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).2⟩
    | letE hx ht hv hb' =>
      rw [hcell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl | rfl
      · exact ⟨_, ht, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).1⟩
      · exact ⟨_, hv, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).2.1⟩
      · exact ⟨_, hb', fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => (hnl h).2.2⟩
    | proj hx _ ha =>
      rw [hcell] at hx; cases hx
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at hch
      subst hch
      exact ⟨_, ha, fun n hn => hm n (by simp [Model.Term.mentions, hn]), fun h => hnl h⟩

private theorem quotient_mention {k : Model.K} {qk : Model.QuotKind} {sig : Model.Signature}
    (schema : sig.type = Model.canonicalQuotTypeAt qk `Quot `Quot.mk `Eq sig.params)
    (canonicalEq : Model.HasCanonicalEqAt `Eq (Model.logical k.entries))
    (family : qk ≠ .type →
      ∃ row ∈ Model.logical k.entries, row.name = `Quot ∧ row.kind = .quotient .type `Quot `Eq)
    (ctor : qk = .ind →
      ∃ row ∈ Model.logical k.entries, row.name = `Quot.mk ∧ row.kind = .quotient .ctor `Quot `Eq)
    {nm : Model.Name} (hnm : nm ∈ sig.type.mentions) :
    ∃ r0 ∈ Model.allRows k.entries, r0.name = nm := by
  rw [schema] at hnm
  cases qk with
  | type =>
    cases ps : sig.params with
    | nil => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
    | cons u tl => cases tl <;> simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
  | ctor =>
    cases ps : sig.params with
    | nil => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
    | cons u tl =>
      cases tl with
      | nil =>
        simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
        subst hnm
        obtain ⟨r0, hr0, hr0n, _⟩ := family (by decide)
        exact ⟨r0, (List.mem_filter.mp hr0).1, hr0n⟩
      | cons _ _ => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
  | lift =>
    cases ps : sig.params with
    | nil => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
    | cons u tl =>
      cases tl with
      | nil => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
      | cons v tl2 =>
        cases tl2 with
        | nil =>
          simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
          rcases hnm with hEq | hEq
          · rw [hEq]
            obtain ⟨r0, _, hr0, _, hr0n, _⟩ := canonicalEq
            exact ⟨r0, (List.mem_filter.mp hr0).1, hr0n⟩
          · rw [hEq]
            obtain ⟨r0, hr0, hr0n, _⟩ := family (by decide)
            exact ⟨r0, (List.mem_filter.mp hr0).1, hr0n⟩
        | cons _ _ => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
  | ind =>
    cases ps : sig.params with
    | nil => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
    | cons u tl =>
      cases tl with
      | nil =>
        simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm
        rcases hnm with hEq | hEq | hEq
        · rw [hEq]
          obtain ⟨r0, hr0, hr0n, _⟩ := family (by decide)
          exact ⟨r0, (List.mem_filter.mp hr0).1, hr0n⟩
        · rw [hEq]
          obtain ⟨r0, hr0, hr0n, _⟩ := ctor rfl
          exact ⟨r0, (List.mem_filter.mp hr0).1, hr0n⟩
        · rw [hEq]
          obtain ⟨r0, hr0, hr0n, _⟩ := family (by decide)
          exact ⟨r0, (List.mem_filter.mp hr0).1, hr0n⟩
      | cons _ _ => simp [ps, Model.canonicalQuotTypeAt, Model.Term.mentions] at hnm

private theorem quotient_closed {checked s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {qk : Model.QuotKind} {sig : Model.Signature} {tag : String}
    (checkedRep : Rep checked k g ctr) (denSigChecked : DenotesSig checked rawRow sig)
    (hrowKind : rawRow.kind = .Quot tag) (total : rawRow.«partial» = false)
    (schema : sig.type = Model.canonicalQuotTypeAt qk `Quot `Quot.mk `Eq sig.params)
    (canonicalEq : Model.HasCanonicalEqAt `Eq (Model.logical k.entries))
    (family : qk ≠ .type →
      ∃ row ∈ Model.logical k.entries, row.name = `Quot ∧ row.kind = .quotient .type `Quot `Eq)
    (ctor : qk = .ind →
      ∃ row ∈ Model.logical k.entries, row.name = `Quot.mk ∧ row.kind = .quotient .ctor `Quot `Eq)
    (hcall : checked.insert_decl rawRow = .ok (.Ok (), s')) : DeclsClosed s'.t s'.env := by
  have checkedPhys := checkedRep.2.2.1.core
  have htyConst : ∀ n, ConstReach (termCell checked.t.scope) rawRow.ty n → ∃ x, g.rows n = some x := by
    intro n hr
    have nbTrans : ∀ {a b c : U32}, NodeBelow (termCell checked.t.scope) a b →
        NodeBelow (termCell checked.t.scope) b c → NodeBelow (termCell checked.t.scope) a c := by
      intro a b c hab hbc
      induction hbc with
      | root => exact hab
      | child _ h1 h2 ih => exact .child ih h1 h2
    have path : ∀ {u : U32}, ConstReach (termCell checked.t.scope) u n →
        ∃ e x, NodeBelow (termCell checked.t.scope) u e ∧
          termCell checked.t.scope e.val = some x ∧ n ∈ nodeConsts x := by
      intro u hru
      clear hr
      induction hru with
      | here hc hm => exact ⟨_, _, .root, hc, hm⟩
      | child hc hch _ ih =>
        obtain ⟨e, x, hb, hx, hm⟩ := ih
        exact ⟨e, x, nbTrans (.child .root hc hch) hb, hx, hm⟩
    obtain ⟨e, x, hb, hx, hmem⟩ := path hr
    obtain ⟨sub, hsub, hmentions, _⟩ := quotient_subterm sig.type denSigChecked.2.2 hb
    have ⟨nm, hdn, hnm⟩ : ∃ nm, DenotesName checked n nm ∧ nm ∈ sig.type.mentions := by
      cases hsub with
      | const hc hdn _ =>
        rw [hx] at hc; cases hc
        simp only [nodeConsts, List.mem_singleton] at hmem
        subst hmem
        exact ⟨_, hdn, hmentions _ (by simp [Model.Term.mentions])⟩
      | proj hc hdn _ =>
        rw [hx] at hc; cases hc
        simp only [nodeConsts, List.mem_singleton] at hmem
        subst hmem
        exact ⟨_, hdn, hmentions _ (by simp [Model.Term.mentions])⟩
      | bound hc | free hc | sort hc _ | app hc _ _ | lam hc _ _ | pi hc _ _ | letE hc _ _ _ | natLit hc | strLit hc =>
        rw [hx] at hc; cases hc; simp [nodeConsts] at hmem
    obtain ⟨r0, hr0In, hr0Nm⟩ := quotient_mention schema canonicalEq family ctor hnm
    obtain ⟨n0, raw0, hrow0, hden0⟩ := checkedRep.2.2.2.1.complete r0 hr0In
    have heqN : n = n0 := DenotesName.inj checkedPhys.keys hdn
      (hr0Nm.symm ▸ (checkedPhys.envRows.names n0 raw0 hrow0 ▸ hden0.name))
    exact ⟨raw0, heqN ▸ hrow0⟩
  have htyNoLit : ∀ nm, LiteralAt (termCell checked.t.scope) rawRow.ty nm → False := by
    rintro nm ⟨e, hb, needs⟩
    obtain ⟨sub, hsub, _, hnl⟩ := quotient_subterm sig.type denSigChecked.2.2 hb
    have hno : quotTermNoLit sig.type := by
      rw [schema]
      cases qk <;> cases ps : sig.params with
      | nil => simp [quotTermNoLit, Model.canonicalQuotTypeAt]
      | cons u tl =>
        cases tl with
        | nil => simp [quotTermNoLit, Model.canonicalQuotTypeAt]
        | cons v tl2 => cases tl2 <;> simp [quotTermNoLit, Model.canonicalQuotTypeAt]
    have hsubNL := hnl hno
    rcases needs with ⟨⟨k0, hk0⟩, _⟩ | ⟨⟨s0, hs0⟩, _⟩
    · cases hsub with
      | natLit _ => exact hsubNL
      | bound hc | free hc | sort hc _ | const hc _ _ | app hc _ _ | lam hc _ _ | pi hc _ _
        | letE hc _ _ _ | proj hc _ _ | strLit hc => rw [hk0] at hc; cases hc
    · cases hsub with
      | strLit _ => exact hsubNL
      | bound hc | free hc | sort hc _ | const hc _ _ | app hc _ _ | lam hc _ _ | pi hc _ _
        | letE hc _ _ _ | proj hc _ _ | natLit hc => rw [hs0] at hc; cases hc
  have ins := insert_decl_env hcall
  obtain ⟨record, _⟩ := insert_decl_frame hcall
  obtain ⟨fresh0, outRows, _, nameMap, keys, _⟩ := env_insert_rows checkedPhys.envRows ins
  have ht : s'.t = checked.t := by rw [record]
  rw [ht]
  refine DeclsClosed.insert_row checkedRep.2.2.2.2.2.1.declsClosed checkedPhys.envRows outRows
    fresh0 nameMap keys (fun imp => by rw [total] at imp; cases imp) (by simp only [declMeta, hrowKind])
    (fun root mem n hr => by
      simp only [declRoots, hrowKind, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact .inl (htyConst n hr))
    (fun root mem nm hl => by
      simp only [declRoots, hrowKind, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      exact (htyNoLit nm hl).elim)

private theorem quotient_no_str {qk : Model.QuotKind} {params : List Model.Name} :
    ¬ Model.TermHasStrTree (Model.canonicalQuotTypeAt qk `Quot `Quot.mk `Eq params) := by
  intro htyStr
  cases qk <;> cases ps : params with
  | nil => simp [ps, Model.canonicalQuotTypeAt, Model.TermHasStrTree] at htyStr
  | cons u tl =>
    cases tl with
    | nil => simp [ps, Model.canonicalQuotTypeAt, Model.TermHasStrTree] at htyStr
    | cons v tl2 => cases tl2 <;> simp [ps, Model.canonicalQuotTypeAt, Model.TermHasStrTree] at htyStr

/-- Immediate quotient declaration (`quotient.declare`, all four kinds `.type`, `.ctor`, `.lift`,
`.ind`): with a primitive check `prim` satisfying `QuotientPrimitiveSound` and any membership check `member`: chains `check_closed`, `primitive_name`, `prerequisite`, `prim`,
`check_quotient_member`, `builtins::validate`, and `insert_decl` to establish `Model.RowsOf` and
`Model.Checks` (`Model.Step.declareNow`) on `Ok`, and `IndFailCore` on `Err`. The checked primitive supplies the canonical signature and
its prerequisite rows. The quotient typing rules establish `Model.Checks` in each host. -/
theorem quotient_declare_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {prim : parse.Input → env.Decl → Str → U32 → U32 → Option U32 →
      Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input)}
    {member : parse.Input → U32 → Str → U32 → Result (core.result.Result Unit (error_ast.Error error.Diagnostic))}
    {rawRow : env.Decl} {kindStr : Str} {sig : Model.Signature} {qk : Model.QuotKind}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hsig : DenotesSig s rawRow sig)
    (hnodup : rawRow.params.val.Nodup)
    (hrowKind : rawRow.kind = .Quot (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hrowSafe : rawRow.unsafe_ = false ∧ rawRow.«partial» = false)
    (hkind : strToUTF8? kindStr = some (match qk with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
    (hidentity : rawRow.identity = none)
    (hprim : QuotientPrimitiveSound prim)
    (hcall : quotientDeclareWith prim member s rawRow kindStr = .ok (r, s')) :
    ArenasExtend s s' ∧
    (r = .Ok () →
      sig.name = Model.quotName qk ∧
      ∃ sp rs g',
        sp ⊆ Model.spelledNames ∧
        Model.RowsOf k.entries (.quotient sig qk) rs ∧
        Model.Checks sp k.entries (.quotient sig qk) rs ∧
        g'.marks = g.marks ∧
        Rep s' { k with entries := k.entries ++ [⟨.quotient sig qk, rs, true, sp⟩] } g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s') := by
  have phys := hrep.2.2.1.core
  have root := hrep.2.2.2.2.1.views.root
  -- The early rejection paths carry the representation up to the operation that refused the row.
  have rejected {x : parse.Input} {err} (ext : ArenasExtend s x) (fail : IndFailCore s k g ctr x) :
      ArenasExtend s x ∧
        ((.Err err : DeclareVerdict) = .Ok () →
          sig.name = Model.quotName qk ∧ ∃ sp rs g',
            sp ⊆ Model.spelledNames ∧
            Model.RowsOf k.entries (.quotient sig qk) rs ∧
            Model.Checks sp k.entries (.quotient sig qk) rs ∧
            g'.marks = g.marks ∧
            Rep x { k with entries := k.entries ++ [⟨.quotient sig qk, rs, true, sp⟩] } g' ctr) ∧
        (∀ e, (.Err err : DeclareVerdict) = .Err e → IndFailCore s k g ctr x) :=
    ⟨ext, (fun impossible => by cases impossible), fun _ _ => fail⟩
  have reject {x : parse.Input} {err} (ext : ArenasExtend s x) (rep : Rep x k g ctr) :=
    rejected (err := err) ext (quotientFailCore ext rep)
  unfold quotientDeclareWith at hcall
  obtain ⟨verdict, closedCall, hcall⟩ := bind_eq_ok hcall
  cases verdict with
  | Err err =>
    cases Result.ok_injective hcall
    exact reject (ArenasExtend.refl _) hrep
  | Ok _ =>
  have closed := check_closed_sound phys closedCall
  obtain ⟨verdict, primName, hcall⟩ := bind_eq_ok hcall
  cases verdict with
  | Err err =>
    cases Result.ok_injective hcall
    exact reject (ArenasExtend.refl _) hrep
  | Ok display =>
  simp only [parse.Input.is_root, root, Bool.false_eq_true, ↓reduceIte,
    env.Environment.impl.names, lift, alloc.sync.Arc.as_ref, bind_ok] at hcall
  obtain ⟨spelled, nameRead, hcall⟩ := bind_eq_ok hcall
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok, bind_ok] at hcall
  split at hcall
  · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact reject (ArenasExtend.refl _) hrep
  rename_i valid
  have same : spelled = display := by simpa using valid
  subst spelled
  have displayCell := arenaCell_of_index nameRead
  rw [cast_usize_val] at displayCell
  have tagStrings := quotientWireStrings
  have chosen : display = toStr (quotientBuiltinDisplay qk) := by
    have choices := primitive_name_text primName
    obtain ⟨kindTy, kindCtor, kindLift, kindInd⟩ := tagStrings
    have which : kindStr = toStr (match qk with
        | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind") := by
      apply strToUTF8_inj hkind
      cases qk <;> assumption
    rw [which] at choices
    cases qk <;>
      simpa (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff, quotientBuiltinDisplay] using choices
  have canonicalName : sig.name = Model.quotName qk :=
    DenotesName.functional hsig.1 (quotientBuiltinDenotes phys.keys.tables qk (chosen ▸ displayCell))
  have displaySpelling : display = toStr "Quot" ∨ display = toStr "Quot.mk" ∨
      display = toStr "Quot.lift" ∨ display = toStr "Quot.ind" := by
    rw [chosen]
    cases qk <;> simp [quotientBuiltinDisplay]
  have typeTag : kindStr = toStr "type" ↔ qk = .type := by
    constructor
    · intro isType
      rw [isType, tagStrings.1] at hkind
      cases qk <;> first | rfl | simp only [Option.some.injEq, String.reduceEq] at hkind
    · intro same
      subst qk
      exact strToUTF8_inj hkind tagStrings.1
  obtain ⟨⟨selected, quot⟩, choose, hcall⟩ := bind_eq_ok hcall
  have selectedRep : ArenasExtend s selected ∧ Rep selected k g ctr ∧
      DenotesName selected quot `Quot := by
    by_cases ty : kindStr = toStr "type"
    · simp [ty] at choose
      obtain ⟨rfl, rfl⟩ := choose
      have qType := typeTag.mp ty
      refine ⟨ArenasExtend.refl _, hrep, ?_⟩
      have canonical : sig.name = `Quot := by rw [canonicalName, qType]; rfl
      exact canonical ▸ hsig.1
    · simp [ty] at choose
      obtain ⟨⟨_, _⟩, take, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      obtain ⟨ev, named, rfl⟩ := quotient_prerequisite_nonroot root take
      obtain ⟨grow, rep, den⟩ := quotient_plain_name hrep (text := "Quot")
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl named
      exact ⟨grow, rep, den⟩
  obtain ⟨growQ, repQ, denQ⟩ := selectedRep
  obtain ⟨⟨mk, atMk⟩, mkCall, hcall⟩ := bind_eq_ok hcall
  obtain ⟨evMk, namedMk, rfl⟩ := quotient_prerequisite_nonroot repQ.2.2.2.2.1.views.root mkCall
  obtain ⟨growMk, repMk, denMk⟩ := quotient_mk_name repQ namedMk
  obtain ⟨stage, gate, hcall⟩ := bind_eq_ok hcall
  cases stage with
  | inr out =>
    cases Result.ok_injective hcall
    unwind gate
    all_goals cases Result.ok_injective gate
    exact reject (growQ.trans growMk) repMk
  | inl atMk =>
  have sameMk : atMk = { selected with env := evMk } := by
    unwind gate
    all_goals cases Result.ok_injective gate
    all_goals rfl
  subst atMk
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨stage, gate, hcall⟩ := bind_eq_ok hcall
  cases stage with
  | inr out =>
    cases Result.ok_injective hcall
    unwind gate
    all_goals cases Result.ok_injective gate
    exact reject (growQ.trans growMk) repMk
  | inl _ =>
  obtain ⟨⟨eq, atEq⟩, eqCall, hcall⟩ := bind_eq_ok hcall
  obtain ⟨evEq, namedEq, rfl⟩ := quotient_prerequisite_nonroot repMk.2.2.2.2.1.views.root eqCall
  obtain ⟨growEq, repEq, denEq⟩ := quotient_plain_name repMk (text := "Eq")
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl namedEq
  have growNames := (growQ.trans growMk).trans growEq
  obtain ⟨eqVis, _, hcall⟩ := bind_eq_ok hcall
  cases eqVis with
  | Err err =>
    cases Result.ok_injective hcall
    exact reject growNames repEq
  | Ok _ =>
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨stage, gate, hcall⟩ := bind_eq_ok hcall
  cases stage with
  | inr out =>
    cases Result.ok_injective hcall
    unwind gate
    all_goals cases Result.ok_injective gate
    exact reject growNames repEq
  | inl _ =>
  let before := { selected with env := evEq }
  change Rep before k g ctr at repEq
  change DenotesName before eq `Eq at denEq
  change ArenasExtend s before at growNames
  have keys := repEq.2.2.1.core.keys
  have denSig := hsig.mono growNames
  have nameBounds : DeclNamesIn (arenaLen before.env.names) rawRow := by
    refine ⟨quotientNameBound keys denSig.1, ?_, ?_⟩
    · intro p present
      obtain ⟨_, _, den⟩ := List.Forall₂.mem_left denSig.2.1 present
      exact quotientNameBound keys den
    · rw [hrowKind]
      trivial
  have exprAt : rawRow.ty.val < termLen before.t.scope :=
    closed.1.lt growNames.2.2.1 repEq.2.2.1.core.terms.store.terms.store
  have handles : DeclHandlesIn before.t rawRow := by
    refine ⟨exprAt, ?_⟩
    rw [hrowKind]
    trivial
  obtain ⟨⟨result, checked⟩, primitive, hcall⟩ := bind_eq_ok hcall
  change prim before rawRow kindStr quot mk (some eq) = .ok (result, checked) at primitive
  obtain ⟨growCheck, envCheck, accepted, refused⟩ :=
    hprim (qk := qk) repEq hinv denSig ⟨handles, nameBounds⟩
      (denQ.mono (growMk.trans growEq)) (denMk.mono growEq)
      (by rintro _ ⟨⟩; exact quotientNameBound keys denEq) (by cases qk <;> exact hkind) primitive
  have growth := growNames.trans growCheck
  cases result with
  | Err err =>
    cases Result.ok_injective hcall
    obtain ⟨no, _, core⟩ := refused err rfl
    exact rejected growth ⟨no, growth, core⟩
  | Ok done =>
  cases done
  obtain ⟨checkedRep, arity, signatureInfo, existsQ, existsMk⟩ := accepted rfl
  obtain ⟨canonicalEq, schema⟩ := signatureInfo eq `Eq rfl denEq
  simp only [quotient.member_rule, bind_ok, ↓reduceIte] at hcall
  obtain ⟨stage, gate, hcall⟩ := bind_eq_ok hcall
  cases stage with
  | inr out =>
    cases Result.ok_injective hcall
    unwind gate
    all_goals cases Result.ok_injective gate
    exact reject growth checkedRep
  | inl ready =>
  have sameReady : ready = checked := by
    unwind gate
    all_goals cases Result.ok_injective gate
    all_goals rfl
  subst ready
  have keptDisplay := growth.2.2.2.2.1 _ _ displayCell
  have checkedPhys := checkedRep.2.2.1.core
  have readChecked : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord checked.env.names
      (UScalar.cast .Usize rawRow.name) = .ok display :=
    arena_index_of_cell (by rw [cast_usize_val]; exact keptDisplay)
  have validated := builtins_validate_quotient (t := checked.t) (ctx := liveContext checked.views.current_opaque)
    readChecked displaySpelling hrowKind hrowSafe
  simp only [input_live_context, validated, bind_ok] at hcall
  change parse.Input.insert_decl checked rawRow = .ok (r, s') at hcall
  cases r with
  | Err err =>
    have same := insert_decl_refused hcall
    subst s'
    exact reject growth checkedRep
  | Ok done =>
    cases done
    have hks : ∀ q, rawRow.kind = .Quot q → ∃ bytes, StdModel.strOfString q = .ok bytes := by
      intro q kind
      rw [hrowKind] at kind
      cases kind
      cases qk <;> exact ⟨_, strOfString_toStr (lit_fits _ (by decide))⟩
    have logicalQuot {raw : env.Decl} {key : U32} {nm : Model.Name} {tag : String} {kind : Model.QuotKind}
        (read : g.rows key = some raw) (text : raw.kind = .Quot tag) (code : quotKindOfStr? tag = some kind)
        (safe : raw.unsafe_ = false ∧ raw.«partial» = false) (nameDen : DenotesName before key nm) :
        ∃ row ∈ Model.logical k.entries, row.name = nm ∧ row.kind = .quotient kind `Quot `Eq := by
      obtain ⟨row, member, denotes⟩ := repEq.2.2.2.1.sound key raw read
      have named := DenotesName.functional ((repEq.2.2.1.core.envRows.names key raw read) ▸ denotes.name) nameDen
      have rowKind := denotes.kind
      rw [text] at rowKind
      cases shape : row.kind <;> simp only [shape, DenotesKind] at rowKind
      rename_i actual fam eq
      rw [code] at rowKind
      cases rowKind
      obtain ⟨_, rfl, rfl⟩ := standardQuotRow hinv hstdQuot member shape
      exact ⟨row, quotientLogicalRow safe denotes member, named, shape⟩
    -- Every prior quotient row in a session has the standard family and equality references.
    have family : qk ≠ .type →
        ∃ row ∈ Model.logical k.entries, row.name = `Quot ∧ row.kind = .quotient .type `Quot `Eq := by
      intro other
      obtain ⟨raw, present, kind, safe, total⟩ := existsQ (fun h => other (typeTag.mp h))
      exact logicalQuot present kind rfl ⟨safe, total⟩ (denQ.mono (growMk.trans growEq))
    have ctor : qk = .ind →
        ∃ row ∈ Model.logical k.entries, row.name = `Quot.mk ∧ row.kind = .quotient .ctor `Quot `Eq := by
      intro isInd
      have tag : kindStr = toStr "ind" := by
        subst qk
        exact strToUTF8_inj hkind tagStrings.2.2.2
      obtain ⟨raw, present, kind, safe, total⟩ := existsMk (.inr tag)
      exact logicalQuot present kind rfl ⟨safe, total⟩ (denMk.mono growEq)
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient qk `Quot `Eq, false, false⟩
    let entry : Model.Entry := ⟨.quotient sig qk, [row], true, Model.spelledNames⟩
    have denSigChecked := hsig.mono growth
    have code : ∀ q, rawRow.kind = .Quot q → quotKindOfStr? q = some qk := by
      intro q kind
      rw [hrowKind] at kind
      cases kind
      cases qk <;> rfl
    have rowDen : DenotesRow checked rawRow row := by
      refine ⟨denSigChecked.1, denSigChecked.2.1, denSigChecked.2.2, ?_, hrowSafe.1, hrowSafe.2⟩
      rw [hrowKind]
      exact code _ hrowKind
    have noBlock : ¬ (isInductiveKind rawRow.kind ∨ isConstructorKind rawRow.kind) := by
      rw [hrowKind]
      simp only [isInductiveKind, isConstructorKind, or_false, not_false_eq_true]
    have closedChecked := termClosed_mono closed.1 growth.2.2.1
    have goodNames : DeclNamesIn (arenaLen checked.env.names) rawRow := by
      rw [envCheck]
      exact nameBounds
    have goodHandles : DeclHandlesIn checked.t rawRow := by
      refine ⟨closedChecked.lt (TermArenasExtend.refl _) checkedPhys.terms.store.terms.store, ?_⟩
      rw [hrowKind]
      trivial
    have acceptedRow : RowOK checked.t checked.env rawRow := by
      refine ⟨closedChecked, ?_, ?_, ?_, ?_, fun _ _ _ => hrowSafe, goodNames.1, hks⟩
      all_goals intro allArgs
      all_goals simp [hrowKind]
    have identity : DeclIdentityOK checked (k.entries ++ [entry])
        (Function.update (fun _ => none) rawRow.name (some rawRow)) := by
      intro key found lookup
      by_cases named : key = rawRow.name
      · subst key
        rw [Function.update_self] at lookup
        cases Option.some.inj lookup
        simp [hidentity]
      · rw [Function.update_of_ne named] at lookup
        cases lookup
    have fresh := install_fresh_name checkedPhys checkedRep.2.2.2.1.complete hinv rowDen.name (insert_decl_env hcall)
    have params := install_params_nodup checkedPhys.keys denSigChecked hnodup
    have reserved : Model.ReservedOK (Model.allRows k.entries) row := by
      cases qk <;> simp [row, canonicalName, Model.ReservedOK, Model.quotName, Model.Kind.quotient.injEq]
    have layout : Model.RowsOf k.entries (.quotient sig qk) (List.singleton row) := by
      refine ⟨`Quot, `Quot.mk, `Eq, arity, params, fresh, reserved, canonicalEq,
        fun _ => ⟨canonicalName, rfl, rfl⟩, ?_, ?_, ctor, schema, rfl⟩
      · intro sameKind
        rw [canonicalName, sameKind]
        rfl
      · intro other
        refine ⟨family other, ?_⟩
        rintro ⟨prior, member, eq, knd⟩
        have inAll : prior ∈ Model.allRows k.entries := (List.mem_filter.mp member).1
        obtain ⟨named, _, _⟩ := standardQuotRow hinv hstdQuot inAll knd
        exact fresh.2.1 (List.mem_map.mpr ⟨prior, inAll, named.trans canonicalName.symm⟩)
    have checks : Model.Checks Model.spelledNames k.entries (.quotient sig qk) (List.singleton row) :=
      quotient_rows_checks layout
    have hdcOut := quotient_closed checkedRep denSigChecked hrowKind hrowSafe.2 schema canonicalEq family ctor hcall
    obtain ⟨outGrow, post⟩ := install_checked_row (entry := entry) checkedRep hcall goodNames goodHandles
      (fun impossible => by rw [hrowSafe.2] at impossible; cases impossible)
      (fun q knd => Option.isSome_iff_exists.mpr ⟨qk, code q knd⟩)
      noBlock acceptedRow rowDen rfl rfl identity
      (fun _ hstr => by
        rcases hstr with htyStr | hkdStr
        · exact (quotient_no_str (qk := qk) (params := sig.params)
            (schema ▸ (show Model.TermHasStrTree sig.type from htyStr))).elim
        · simp [row] at hkdStr) hdcOut
    exact ⟨growth.trans outGrow, fun _ => ⟨canonicalName, _, _,
      { g with rows := Function.update g.rows rawRow.name (some rawRow) }, fun _ a => a, layout, checks, rfl, post⟩,
      fun _ impossible => by cases impossible⟩

end Layered.Stateful

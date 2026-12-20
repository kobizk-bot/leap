import Layered.Stateful.ModuleImport
import SessionTheory.ListLemmas
import Layered.Stateful.ModuleBegin
import Layered.Stateful.DeclareP
import Layered.Stateful.DeclareMutualP
import Layered.Stateful.DeclareInstallP
import Layered.Check.QuotientIndFamily
import Layered.Stateful.BlockFootprint
import Layered.Stateful.CheckedBlock
import Layered.Stateful.ModuleDeclareTransfer
import LeapRefinement.Transfer.Twin.Declaration

/-! # Declaration simulation for inputs with module views -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Sim Layered.Session Layered.Check Layered.Check.ModuleCodec Layered.Terms
open Leap.Host.Transfer (ArcReplyOK)

namespace Layered.Stateful

private theorem lowered_mutual_members {s : parse.Input}
    {defs : List declaration.MutualDefinition} {built : List (env.Decl × U32)}
    {values : List Model.MutualDef} {u p : Bool}
    (keys : NameKeysOK s.env) (terms : TermsPhysOK s.t)
    (len : built.length = values.length)
    (lowered : List.Forall₂ (fun d q => MutualRow s u p d q.1 q.2) defs (built.zip values)) :
    ∀ q ∈ built, PackedDeclOK s q.1 ∧ ∃ hints, q.1.kind = .Definition q.2 hints := by
  have nameBound {key nm} (denoted : DenotesName s key nm) : key.val < arenaLen s.env.names := by
    rw [keys.tables.2.2.1]
    cases denoted <;> exact keys.tables.2.1.some_lt ‹_›
  have termBound {key tm} (denoted : DenotesTerm s key tm) : key.val < termLen s.t.scope := by
    cases denoted <;> exact termCell_some_lt terms.store.terms.store.packed ‹_›
  intro q present
  obtain ⟨i, bounded, atQ⟩ := List.mem_iff_getElem.mp present
  have valueBound : i < values.length := len ▸ bounded
  let value := values[i]'valueBound
  have member : (q, value) ∈ built.zip values := by
    refine List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip, lt_min_iff]; exact ⟨bounded, valueBound⟩, ?_⟩
    rw [List.getElem_zip, atQ]
  obtain ⟨raw, _, _, denoted, kind, _, _, _, _⟩ := List.Forall₂.mem_right lowered _ member
  have valueDenoted : DenotesTerm s q.2 value.value := by
    have denKind := denoted.kind
    rw [kind] at denKind
    exact denKind.1
  refine ⟨⟨⟨nameBound denoted.name, ?_, by rw [kind]; trivial⟩,
    ⟨termBound denoted.type, by rw [kind]; exact termBound valueDenoted⟩,
    fun _ eq => by rw [kind] at eq; cases eq⟩, raw.hints, kind⟩
  intro key found
  obtain ⟨_, _, denoted⟩ := List.Forall₂.mem_left denoted.params found
  exact nameBound denoted

private theorem mutual_declaration_inner_refusal
    {s before : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    {err : error_ast.Error error.Diagnostic}
    (rep : RepM s k g ctr)
    (inner : declaration.Input.mutual_definition_block s defs safety = .ok (.Err err, before)) :
    ∃ g', g'.marks = g.marks ∧ ArenasExtend s before ∧
      RepMFailed { before with transaction_failed := true } { k with failed := true } g' ctr := by
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases mutual_build_decls arenas inner with ⟨kept, _⟩ | ⟨built, values, u, p, _, _, _, _, len, lowered, install⟩
  · rw [kept]
    exact ⟨g, rfl, ArenasExtend.refl s, poisonRepM rep s.string_package⟩
  have members := lowered_mutual_members arenas.keys arenas.terms len lowered
  exact mutual_definitions_refused_repM rep
    (fun p mem => (members p mem).1) (fun p mem => (members p mem).2) install

private theorem packed_quotient_row {s : parse.Input} {d : env.Decl} {sig : Model.Signature}
    {tag : String} (arenas : DenotationArenasOK s) (denoted : DenotesSig s d sig)
    (kind : d.kind = .Quot tag)
    (validTag : (quotKindOfStr? tag).isSome) :
    PackedDeclOK s d := by
  have nameBound {key nm} (denoted : DenotesName s key nm) : key.val < arenaLen s.env.names := by
    rw [arenas.keys.tables.2.2.1]
    cases denoted <;> exact arenas.keys.tables.2.1.some_lt ‹_›
  have termBound {key tm} (read : DenotesTerm s key tm) : key.val < termLen s.t.scope := by
    cases read <;> exact termCell_some_lt arenas.terms.store.terms.store.packed ‹_›
  refine ⟨⟨nameBound denoted.1, ?_, by rw [kind]; trivial⟩, ⟨termBound denoted.2.2, by rw [kind]; trivial⟩, ?_⟩
  · intro key found
    obtain ⟨_, _, decoded⟩ := List.Forall₂.mem_left denoted.2.1 found
    exact nameBound decoded
  · intro text eq
    rw [kind] at eq
    cases eq
    exact validTag

/-- An accepting quotient arm of `declare_inner`: the lowered signature, and the source `quotient::declare` at the
configuration its `Limits::declaring()` read returned, followed by the package count. -/
private def QuotientInnerAccepted (s : parse.Input) (raw : declaration.Signature) (qk : declaration.QuotientKind)
    (out : parse.Input) : Prop :=
  ∃ (d : env.Decl) (sig : Model.Signature) (spelling : Str) (tag : String) (checked : parse.Input)
    (cfg : limits.Config),
    DenotesDeclSig s raw sig ∧ DenotesSig s d sig ∧ d.params.val.Nodup ∧
    d.name = raw.name ∧ d.kind = .Quot tag ∧ d.unsafe_ = false ∧ d.«partial» = false ∧ d.identity = none ∧
    declaration.QuotientKind.as_str qk = .ok spelling ∧
    core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag ∧
    quotientDeclareAt cfg s d spelling = .ok (.Ok (), checked) ∧
    out = { checked with count := out.count }

private theorem packed_quotient_name_hit {s : parse.Input} {text : String} {nm : Model.Name} {key : U32}
    (keys : NameKeysOK s.env)
    (plain : plainNameB nm = true)
    (short : text.length ≤ 1000)
    (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
    (chars : text.toList.map Char.toNat = joinBytes nm)
    (hit : nameGet s.env (toStr text) = .ok (some key)) : DenotesName s key nm := by
  obtain ⟨plain, nonempty⟩ := plainName_of plain
  have display := keys.tables.2.2.2.2.2.1 _ _ hit
  have each : ∀ c ∈ text.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  exact display_denotes keys.tables plain nonempty display ((toStr_ascii (lit_fits _ short) each).trans chars)

private theorem packed_str_name_rep {s : parse.Input} {env' : env.Environment}
    {rows : U32 → Option env.Decl} {pre key : U32} {nm : Model.Name} {text : Str} {part : String}
    (packed : RepPacked s rows) (parent : DenotesName s pre nm) (utf : strToUTF8? text = some part)
    (call : s.env.str_name pre text = .ok (key, env')) :
    ArenasExtend s { s with env := env' } ∧ RepPacked { s with env := env' } rows ∧
      DenotesName { s with env := env' } key (.str nm part) := by
  obtain ⟨grows, new⟩ := RegisterInstalledProof.str_name_packed packed ⟨part, utf⟩ call
  have preIn : pre.val < arenaLen s.env.names := by
    rw [packed.keys.keys.tables.2.2.1]
    cases parent <;> exact packed.keys.keys.tables.2.1.some_lt ‹_›
  obtain ⟨_, _, _, atKey, _, _⟩ := str_name_keys packed.keys.keys packed.compactNone preIn ⟨part, utf⟩ call
  exact ⟨grows, new, .str atKey utf (parent.mono grows)⟩

private theorem quotient_builtin_name {s : parse.Input} {env' : env.Environment} {key : U32}
    {rows : U32 → Option env.Decl} {text : String} {nm : Model.Name}
    (packed : RepPacked s rows)
    (literal : (text = "Eq" ∧ nm = `Eq) ∨ (text = "Quot" ∧ nm = `Quot) ∨
      (text = "Quot.mk" ∧ nm = `Quot.mk))
    (call : s.env.name (toStr text) = .ok (key, env')) :
    DecoderNameSteps s.env env' ∧ DenotesName { s with env := env' } key nm := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  change (do
    let answer ← nameGet s.env (toStr text)
    match answer with
    | none => do
      let bytes ← core.str.Str.as_bytes (toStr text)
      env.Environment.name_loop (toStr text) s.env bytes 0#u32 0#usize 0#usize
    | some key => Result.ok (key, s.env)) = _ at call
  obtain ⟨hit, lookup, call⟩ := bind_eq_ok call
  cases hit with
  | some present =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    refine ⟨.refl _, ?_⟩
    rcases literal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact packed_quotient_name_hit packed.keys.keys (by decide) (by decide) (by decide) rfl lookup
  | none =>
    obtain ⟨bytes, asBytes, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    have root : DenotesName s 0#u32 .anonymous := .root packed.keys.keys.tables.2.2.2.1
    have plain (short : text.length ≤ 1000) (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true)
        (noDots : (text.toList.map Char.toNat).all (fun n => decide (n ≠ 46)) = true)
        (nonempty : text.length > 0) (named : nm = .str .anonymous text) :
        DecoderNameSteps s.env env' ∧ DenotesName { s with env := env' } key nm := by
      have interned := quotient_plain_name_loop short ascii noDots nonempty call
      have utf := quotient_ascii_decode short ascii
      exact ⟨.str (.refl _) (.decoded utf) interned, named.symm ▸ (packed_str_name_rep packed root utf interned).2.2⟩
    rcases literal with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact plain (by decide) (by decide) (by decide) (by decide) rfl
    · exact plain (by decide) (by decide) (by decide) (by decide) rfl
    · obtain ⟨parent, middle, quot, mk⟩ := quotient_mk_name_loop call
      have uq := quotient_ascii_decode (s := "Quot") (by decide) (by decide)
      have um := quotient_ascii_decode (s := "mk") (by decide) (by decide)
      obtain ⟨_, prepared, denoted⟩ := packed_str_name_rep packed root uq quot
      exact ⟨.str (.str (.refl _) (.decoded uq) quot) (.decoded um) mk,
        (packed_str_name_rep prepared denoted um mk).2.2⟩

private theorem validation_branch {α : Type} {p : Prop} [Decidable p] {l r : Result α} {x : α}
    (h : (if p then l else r) = .ok x) : l = .ok x ∨ r = .ok x := by
  split at h
  · exact .inl h
  · exact .inr h

private theorem builtins_validate_quotient_terms {t out : term.Terms} {ctx : synthetic.Context}
    {ev : env.Environment} {d : env.Decl} {kind : String} {res : DeclareVerdict}
    (kindEq : d.kind = .Quot kind)
    (call : builtins.validate t ev ctx d = .ok (res, out)) : out = t := by
  unfold builtins.validate at call
  simp only [env.Environment.impl.names, lift, alloc.sync.Arc.as_ref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨quot, _, call⟩ := bind_eq_ok call
  obtain ⟨shape, _, call⟩ := bind_eq_ok call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inr result =>
    cases Result.ok_injective call
    cases quot <;> cases shape <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair] at routed
    all_goals cases Result.ok_injective routed
    rfl
  | inl selected =>
    rcases validation_branch call with call | call
    · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
      exact (Prod.mk.inj (Result.ok_injective call)).2.symm
    rcases validation_branch call with call | call
    · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
      exact (Prod.mk.inj (Result.ok_injective call)).2.symm
    cases selected with
    | none =>
      simp only [kindEq, bind_ok, ↓reduceIte] at call
      exact (Prod.mk.inj (Result.ok_injective call)).2.symm
    | some pair =>
      rcases pair with ⟨arity, shape⟩
      rcases validation_branch call with call | call
      · iterate 5 obtain ⟨_, _, call⟩ := bind_eq_ok call
        exact (Prod.mk.inj (Result.ok_injective call)).2.symm
      obtain ⟨result, branch, call⟩ := bind_eq_ok call
      cases shape <;> simp only [kindEq] at branch
      all_goals
        iterate 5 obtain ⟨_, _, branch⟩ := bind_eq_ok branch
        cases Result.ok_injective branch
        exact (Prod.mk.inj (Result.ok_injective call)).2.symm

private inductive QuotientNameTrace (s : parse.Input) (key0 : U32) : parse.Input → List U32 → Prop
  | start : QuotientNameTrace s key0 s (List.singleton key0)
  | display {before after : parse.Input} {keys : List U32} {display : U32} :
      QuotientNameTrace s key0 before keys →
      parse.views.Input.display_name before key0 = .ok (display, after) →
      QuotientNameTrace s key0 after keys
  | prerequisite {before after : parse.Input} {keys : List U32} {text : Str} {key : U32} :
      QuotientNameTrace s key0 before keys →
      (text = toStr "Quot" ∨ text = toStr "Quot.mk" ∨ text = toStr "Eq") →
      quotient.prerequisite before text = .ok (key, after) →
      QuotientNameTrace s key0 after (key :: keys)

open Leap.Statement Leap.Host Leap.Host.PureRun in
/-- The inputs a refused generated run of `quotient::declare` can return: a quotient name trace, possibly followed by
the generated primitive check run, whatever its verdict. -/
private inductive QuotientRefusalTrace (s : parse.Input) (d : env.Decl) (tag : Str) :
    parse.Input → Prop
  | names {out : parse.Input} {keys : List U32} :
      QuotientNameTrace s d.name out keys → QuotientRefusalTrace s d tag out
  | checked {cfg : limits.Config} {atNames out : parse.Input} {keys : List U32} {q mk eq : U32} {res : DeclareVerdict}
      {owner : Option InputId} {c rest : Cursor pureSignature} :
      QuotientNameTrace s d.name atNames keys →
      q ∈ keys → mk ∈ keys → eq ∈ keys →
      AllReplies (LegalReply pureClosures owner) c →
      (Twin.Body.Kernel.quotient.check_primitive cfg atNames d tag q mk (.some eq)).eval
        (Twin.Body.Kernel.quotient.check_primitive cfg atNames d tag q mk (.some eq)).entry c = .ok ((res, out), rest) →
      QuotientRefusalTrace s d tag out

private theorem quotient_prerequisite_repM {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {text : Str} {key : U32}
    (rep : RepM s k g ctr)
    (literal : text = toStr "Quot" ∨ text = toStr "Quot.mk" ∨ text = toStr "Eq")
    (call : quotient.prerequisite s text = .ok (key, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ key.val < arenaLen s'.env.names := by
  unfold quotient.prerequisite at call
  obtain ⟨⟨display, e⟩, interned, call⟩ := bind_eq_ok call
  let next : parse.Input := { s with env := e }
  have decoded : ∃ nm, DecoderNameSteps s.env e ∧ DenotesName next display nm := by
    rcases literal with rfl | rfl | rfl
    · exact ⟨`Quot, quotient_builtin_name rep.packed (.inr (.inl ⟨rfl, rfl⟩)) interned⟩
    · exact ⟨`Quot.mk, quotient_builtin_name rep.packed (.inr (.inr ⟨rfl, rfl⟩)) interned⟩
    · exact ⟨`Eq, quotient_builtin_name rep.packed (.inl ⟨rfl, rfl⟩) interned⟩
  obtain ⟨_, steps, denoted⟩ := decoded
  have ⟨nextRep, growth⟩ :=
    DisplayNameProof.repM_decoder_names_step (s' := next) (k := k) (g := g) (ctr := ctr)
      (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep)
      rfl steps (name_kept interned)
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at nextRep
  have denotedBound : display.val < arenaLen next.env.names := by
    rw [nextRep.packed.keys.keys.tables.2.2.1]
    cases denoted <;> exact nextRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  simp only [parse.Input.is_root, bind_ok] at call
  split at call
  · obtain ⟨_, routed, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    have mode : if k.failed then RepMFailed next k g ctr else RepM next k g ctr := by
      simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using nextRep
    exact ⟨nextRep, growth, (view_queries_repM_sim mode).1 _ _ routed denotedBound⟩
  · cases Result.ok_injective call
    exact ⟨nextRep, growth, denotedBound⟩

private theorem quotient_name_trace_repM {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {key : U32} {keys : List U32}
    (rep : RepM s k g ctr) (bounded : key.val < arenaLen s.env.names)
    (trace : QuotientNameTrace s key s' keys) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ ∀ h ∈ keys, h.val < arenaLen s'.env.names := by
  have namesGrow {a b : parse.Input} (ra : RepPacked a g.rows) (rb : RepPacked b g.rows)
      (grow : ArenasExtend a b) : arenaLen a.env.names ≤ arenaLen b.env.names := by
    have le := grow.2.1.1.length_le
    rwa [arenaVals_length ra.keys.keys.tables.1, arenaVals_length rb.keys.keys.tables.1] at le
  induction trace with
  | start =>
    exact ⟨rep, .refl _, fun h mem => by simpa only [List.mem_singleton.mp mem] using bounded⟩
  | display _ call ih =>
    obtain ⟨before, prior, bounds⟩ := ih
    obtain ⟨after, grow⟩ := display_name_repM_sim (k := k)
      (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using before) call
    simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at after
    exact ⟨after, prior.trans grow, fun h mem => (bounds h mem).trans_le (namesGrow before.packed after.packed grow)⟩
  | prerequisite _ literal call ih =>
    obtain ⟨before, prior, bounds⟩ := ih
    obtain ⟨after, grow, newBound⟩ := quotient_prerequisite_repM before literal call
    refine ⟨after, prior.trans grow, fun h mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact newBound
    · exact (bounds h mem).trans_le (namesGrow before.packed after.packed grow)

private theorem lowered_quotient_tag {qk : declaration.QuotientKind} {spelling : Str} {tag : String}
    (spelled : declaration.QuotientKind.as_str qk = .ok spelling)
    (converted : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str spelling = .ok tag) :
    quotKindOfStr? tag = some (quotKindOfRaw qk) := by
  cases qk <;> cases Result.ok_injective spelled
  all_goals
    change StdModel.stringOfStr (toStr _) = .ok tag at converted
    rw [stringOfStr_toStr (lit_fits _ (by decide)) converted]
    rfl


/-- Storage-base backing invariants required to transfer `parse.views.Input.register_installed`
from the generated Twin body back to the extracted source function. -/
structure RegisterBacking (s : parse.Input) : Prop where
  names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base
  keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base
  intern : ∀ fm, s.env.name_intern.flat = some fm →
    FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
    FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  decls : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries
  copyOf : s.views.copy_of.flat = none
  minted : s.views.minted.flat = none
  localNone : s.views.«local».flat = none
  closures : FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures
  identities : FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord s.views.identities

private theorem root_declaration_in_module {s : parse.Input} {names : Slice U32} {fresh : Bool}
    (call : declaration.Input.root_declaration s names fresh = .ok (.Ok ())) :
    s.views.current.isSome = true := by
  unfold declaration.Input.root_declaration at call
  obtain ⟨b, hb, call⟩ := bind_eq_ok call
  unfold parse.views.Input.in_module core.option.Option.is_some at hb
  cases hcur : s.views.current with
  | none =>
    rw [hcur] at hb
    have hbf : b = false := (Result.ok_injective hb).symm
    subst hbf
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  | some _ => rfl

private theorem RegisterBacking.of_repM_unchanged {s s₁ : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {rows' : U32 → Option env.Decl}
    (hrep : RepM s k g ctr) (hpacked : RepPacked s₁ rows') (hviews : s₁.views = s.views) :
    RegisterBacking s₁ where
  names := hpacked.keys.keys.tables.1.base
  keys := hpacked.keys.keys.tables.2.1.base
  intern := fun fm hf => (hpacked.nameInternFlat.flatOK fm hf).1
  nameMap := fun fm hf => (hpacked.nameMapFlat.flatOK fm hf).1
  decls := fun fm hf => (hpacked.declsFlat.flatOK fm hf).1
  copyOf := hviews ▸ hrep.views.copyMapsUnpacked.2
  minted := hviews ▸ hrep.views.copyMapsUnpacked.1
  localNone := hviews ▸ hrep.views.localFlatNone
  closures := hviews ▸ hrep.views.viewsBases.2
  identities := hviews ▸ hrep.views.identitiesFlatOK

private theorem rows_none_of_lookup {ev : env.Environment} {rows : U32 → Option env.Decl} {key : U32}
    (envRows : EnvRows ev rows) (vacant : lookupDeclInMap ev.decls key = .ok none) : rows key = none :=
  Result.ok_injective ((envRows.map key).symm.trans vacant)

section QuotientTwinRun

open Leap.Statement Leap.Host Leap.Host.PureRun QuotientReplay
open scoped Model.ProofParts

/-- An accepting source bind whose head also yields a fact for its continuation. -/
private theorem accepting_bind_post {α β : Type} {x : Result α} {f : α → Result β} {a : α} {out : β}
    {settledDecls P Q : Prop} (head : x = .ok a ∧ Q) (tail : Q → (settledDecls → f a = .ok out) ∧ P) :
    (settledDecls → Aeneas.Std.bind x f = .ok out) ∧ P :=
  replay_source_accepting_bind head.1 (tail head.2)

private theorem accepting_ite_pos {β : Type} {c : Prop} [Decidable c] {t e : Result β} {out : β}
    {settledDecls P : Prop} (holds : c) (tail : (settledDecls → t = .ok out) ∧ P) :
    (settledDecls → (if c then t else e) = .ok out) ∧ P := by
  rw [ite_eq_left holds]
  exact tail

private theorem accepting_ite_neg {β : Type} {c : Prop} [Decidable c] {t e : Result β} {out : β}
    {settledDecls P : Prop} (fails : ¬c) (tail : (settledDecls → e = .ok out) ∧ P) :
    (settledDecls → (if c then t else e) = .ok out) ∧ P := by
  rw [ite_eq_right fails]
  exact tail

/-- `replay_source_accepting_bind` before the configuration of the source run is chosen. -/
private theorem replay_source_accepting_bind_ex {γ α β : Type} {x : Result α} {f : γ → α → Result β}
    {a : α} {out : β} {accepted P : Prop}
    (head : x = .ok a) (tail : (accepted → ∃ c, f c a = .ok out) ∧ P) :
    (accepted → ∃ c, Aeneas.Std.bind x (f c) = .ok out) ∧ P :=
  ⟨fun yes => let ⟨c, run⟩ := tail.1 yes; ⟨c, Layered.Check.bind_ok_of head run⟩, tail.2⟩

/-- `accepting_bind_post` before the configuration of the source run is chosen. -/
private theorem accepting_bind_post_ex {γ α β : Type} {x : Result α} {f : γ → α → Result β} {a : α} {out : β}
    {settledDecls P Q : Prop} (head : x = .ok a ∧ Q) (tail : Q → (settledDecls → ∃ c, f c a = .ok out) ∧ P) :
    (settledDecls → ∃ c, Aeneas.Std.bind x (f c) = .ok out) ∧ P :=
  replay_source_accepting_bind_ex head.1 (tail head.2)

private theorem accepting_ite_pos_ex {γ β : Type} {c : Prop} [Decidable c] {t e : γ → Result β} {out : β}
    {settledDecls P : Prop} (holds : c) (tail : (settledDecls → ∃ x, t x = .ok out) ∧ P) :
    (settledDecls → ∃ x, (if c then t x else e x) = .ok out) ∧ P := by
  simp only [ite_eq_left holds]
  exact tail

private theorem accepting_ite_neg_ex {γ β : Type} {c : Prop} [Decidable c] {t e : γ → Result β} {out : β}
    {settledDecls P : Prop} (fails : ¬c) (tail : (settledDecls → ∃ x, e x = .ok out) ∧ P) :
    (settledDecls → ∃ x, (if c then t x else e x) = .ok out) ∧ P := by
  simp only [ite_eq_right fails]
  exact tail

/-- The configuration of the source run, once its read returned. -/
private theorem accepting_pick {γ β : Type} {g : γ → Result β} {out : β} {settledDecls P : Prop} (c : γ)
    (tail : (settledDecls → g c = .ok out) ∧ P) : (settledDecls → ∃ c, g c = .ok out) ∧ P :=
  ⟨fun yes => ⟨c, tail.1 yes⟩, tail.2⟩

private theorem RepM.quotientNameBases {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (rep : RepM s k g ctr) : Leap.Host.Transfer.NameBasesOK s.env :=
  ⟨rep.packed.keys.keys.tables.1.base, rep.packed.keys.keys.tables.2.1.base,
    fun fm hf => (rep.packed.nameInternFlat.flatOK fm hf).1, fun fm hf => (rep.packed.nameMapFlat.flatOK fm hf).1⟩

/-- A generated prerequisite lookup on a module input, at the root or not, is the source lookup. -/
private theorem quotient_prerequisite_twin_src {owner : Option InputId} {s : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {text : Str} {q rest : Cursor pureSignature} {key : U32} {out : parse.Input}
    (rep : RepM s k g ctr) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.prerequisite s text).eval
      (Twin.Body.Kernel.quotient.prerequisite s text).entry q = .ok ((key, out), rest)) :
    quotient.prerequisite s text = .ok (key, out) := by
  rw [Twin.Body.Kernel.quotient.prerequisite.eq_body] at run
  unfold quotient.prerequisite
  obtain ⟨⟨named, ev⟩, cursor, nameRun, run⟩ := body_bind_ok run
  have hb := rep.quotientNameBases
  rw [(Leap.Host.Transfer.env.Environment.name_src hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 legal nameRun).1, bind_ok]
  have legal := quotientSourceRest legal nameRun
  obtain ⟨isRoot, rootAt, run⟩ := body_bind_lift_ok run
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [rootAt, bind_ok]
  by_cases root : isRoot = true
  · rw [ite_eq_left root]
    replace run := (body_dite_pos root).symm.trans run
    obtain ⟨shown, cursor, shownRun, run⟩ := body_bind_ok run
    rw [Leap.Host.Transfer.parse.views.Input.visible_constant_src legal shownRun, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right root]
    exact (body_lift_ok ((body_dite_neg root).symm.trans run)).1

set_option hygiene false in
/-- Close a refusal of the generated quotient run: the source agrees on the returned pair, and the trace `t`
reaches the returned input. -/
local macro "quotient_refused " t:term : tactic => `(tactic| (
  have returned := (body_lift_ok run).1
  refine ⟨fun _ => returned, fun _ _ => ?_⟩
  first
    | obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    | (obtain ⟨_, _, returned⟩ := bind_eq_ok returned
       obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective returned))
  exact $t))

set_option hygiene false in
/-- `quotient_refused` before the configuration of the source run is chosen: the refusal is the same at every
configuration. -/
local macro "quotient_refused_ex " t:term : tactic => `(tactic| (
  have returned := (body_lift_ok run).1
  refine ⟨fun _ => ⟨(⟨0#u64, ()⟩ : limits.Config), returned⟩, fun _ _ => ?_⟩
  first
    | obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    | (obtain ⟨_, _, returned⟩ := bind_eq_ok returned
       obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective returned))
  exact $t))

/- A generated run of `quotient::declare` on a module input replays the source when it accepts; a refusal follows a
quotient refusal trace whose primitive check is the generated run. -/
start_proof quotient_declare_twin_repM {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {sig : Model.Signature} {tag : String} {spelling : Str} {r : DeclareVerdict}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (rep : RepM s k g ctr) (denoted : DenotesSig s d sig) (kindEq : d.kind = .Quot tag)
    (valid : (quotKindOfStr? tag).isSome)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.declare s d spelling).eval
      (Twin.Body.Kernel.quotient.declare s d spelling).entry q = .ok ((r, out), rest)) :
    (r = .Ok () → ∃ cfg, quotientDeclareAt cfg s d spelling = .ok (r, out)) ∧
      (∀ err, r = .Err err → QuotientRefusalTrace s d spelling out) := by
  have startBound : d.name.val < arenaLen s.env.names :=
    (packed_quotient_row ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
      denoted kindEq valid).names.1
  rw [Twin.Body.Kernel.quotient.declare.eq_body] at run
  unfold quotientDeclareAt
  obtain ⟨closed, cursor, closedRun, run⟩ := body_bind_ok run
  refine replay_source_accepting_bind_ex (Leap.Host.Transfer.parse.Input.check_closed_src
    rep.packed.keys.keys.tables.1 rep.packed.terms.phys.store.terms.store.packed legal closedRun) ?_
  have legal := quotientSourceRest legal closedRun
  cases closed
  case Err => quotient_refused_ex .names .start
  obtain ⟨named, namedAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex namedAt ?_
  cases named
  case Err => quotient_refused_ex .names .start
  obtain ⟨isRoot, rootAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex rootAt ?_
  obtain ⟨⟨input₁, display⟩, cursor, displayRun, run⟩ := body_bind_ok run
  have legal₁ := quotientSourceRest legal displayRun
  refine accepting_bind_post_ex (a := (input₁, display)) (Q := QuotientNameTrace s d.name input₁ (List.singleton d.name)) ?_ ?_
  · by_cases root : isRoot = true
    · rw [ite_eq_left root]
      replace displayRun := (body_dite_pos root).symm.trans displayRun
      obtain ⟨⟨shown, after⟩, cursor, nameRun, finish⟩ := body_bind_ok displayRun
      have nameAt := Leap.Host.Transfer.parse.views.Input.display_name_src
        rep.packed.keys.keys.tables.1.base rep.packed.keys.keys.tables.2.1.base
        (fun fm hf => (rep.packed.nameInternFlat.flatOK fm hf).1)
        (fun fm hf => (rep.packed.nameMapFlat.flatOK fm hf).1) legal nameRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok finish).1).symm
      rw [nameAt]
      exact ⟨by simp only [bind_ok]; rfl, .display .start nameAt⟩
    · rw [ite_eq_right root]
      obtain ⟨same, -⟩ := body_lift_ok ((body_dite_neg root).symm.trans displayRun)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same).symm
      exact ⟨rfl, .start⟩
  intro displayTrace
  have rep₁ := (quotient_name_trace_repM rep startBound displayTrace).1
  obtain ⟨names, namesAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex namesAt ?_
  have namesEq : names = input₁.env.names := (Result.ok_injective namesAt).symm
  subst namesEq
  obtain ⟨index, indexAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex indexAt ?_
  obtain ⟨cell, cursor, cellRun, run⟩ := body_bind_ok run
  refine replay_source_accepting_bind_ex (quotient_name_cell_src rep₁.packed.keys.keys.tables.1.base legal₁ cellRun) ?_
  have legal₂ := quotientSourceRest legal₁ cellRun
  obtain ⟨spelled, spelledAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex spelledAt ?_
  obtain ⟨mismatch, mismatchAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex mismatchAt ?_
  by_cases wrongName : mismatch = true
  · replace run := (body_dite_pos wrongName).symm.trans run
    refine accepting_ite_pos_ex wrongName ?_
    quotient_refused_ex .names displayTrace
  replace run := (body_dite_neg wrongName).symm.trans run
  refine accepting_ite_neg_ex wrongName ?_
  clear * - rep startBound denoted kindEq valid display displayTrace rep₁ legal₂ run

resume_proof quotient_declare_twin_repM := by
  obtain ⟨isType, typeAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex typeAt ?_
  obtain ⟨⟨input₂, quot⟩, cursor, quotRun, run⟩ := body_bind_ok run
  have legal₃ := quotientSourceRest legal₂ quotRun
  refine accepting_bind_post_ex (a := (input₂, quot))
    (Q := ∃ keys, QuotientNameTrace s d.name input₂ keys ∧ quot ∈ keys) ?_ ?_
  · by_cases ty : isType = true
    · rw [ite_eq_left ty]
      obtain ⟨same, -⟩ := body_lift_ok ((body_dite_pos ty).symm.trans quotRun)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same).symm
      exact ⟨rfl, _, displayTrace, List.mem_singleton_self _⟩
    · rw [ite_eq_right ty]
      replace quotRun := (body_dite_neg ty).symm.trans quotRun
      obtain ⟨⟨key, after⟩, cursor, prereqRun, finish⟩ := body_bind_ok quotRun
      have prereqAt := quotient_prerequisite_twin_src rep₁ legal₂ prereqRun
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok finish).1).symm
      rw [prereqAt]
      exact ⟨by simp only [bind_ok]; rfl, _, .prerequisite displayTrace (.inl rfl) prereqAt, List.mem_cons_self⟩
  rintro ⟨keys, quotTrace, quotMem⟩
  have rep₂ := (quotient_name_trace_repM rep startBound quotTrace).1
  obtain ⟨⟨mk, input₃⟩, cursor, mkRun, run⟩ := body_bind_ok run
  have mkAt := quotient_prerequisite_twin_src rep₂ legal₃ mkRun
  have legal₄ := quotientSourceRest legal₃ mkRun
  refine replay_source_accepting_bind_ex mkAt ?_
  have mkTrace := quotTrace.prerequisite (.inr (.inl rfl)) mkAt
  have rep₃ := (quotient_name_trace_repM rep startBound mkTrace).1
  have names₃ := rep₃.packed.keys.keys.tables.1
  have closures₃ : ∀ current, input₃.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input₃.views.closures :=
    fun _ _ => rep₃.views.viewsBases.2
  obtain ⟨notType, notTypeAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex notTypeAt ?_
  obtain ⟨gate₁, cursor, gate₁Run, run⟩ := body_bind_ok run
  have legal₅ := quotientSourceRest legal₄ gate₁Run
  refine accepting_bind_post_ex (a := gate₁)
    (Q := (∀ x, gate₁ = .inl x → x = input₃) ∧ ∀ p, gate₁ = .inr p → p.2 = input₃) ?_ ?_
  · by_cases other : notType = true
    · rw [ite_eq_left other]
      replace gate₁Run := (body_dite_pos other).symm.trans gate₁Run
      obtain ⟨visible, cursor, visRun, finish⟩ := body_bind_ok gate₁Run
      rw [quotient_visibility_src names₃ closures₃ legal₄ visRun, bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      cases visible <;> cases Result.ok_injective returned
      · exact ⟨fun _ h => by cases h; rfl, fun _ h => by cases h⟩
      · exact ⟨(fun _ h => nomatch h), fun _ h => by cases h; rfl⟩
    · rw [ite_eq_right other]
      have returned := (body_lift_ok ((body_dite_neg other).symm.trans gate₁Run)).1
      cases Result.ok_injective returned
      exact ⟨rfl, fun _ h => by cases h; rfl, fun _ h => by cases h⟩
  rintro ⟨passed₁, refused₁⟩
  cases gate₁
  case inr refusal =>
    obtain ⟨verdict, after⟩ := refusal
    cases refused₁ _ rfl
    quotient_refused_ex .names mkTrace
  rename_i input₄
  cases passed₁ input₄ rfl
  obtain ⟨isLift, liftAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex liftAt ?_
  obtain ⟨needsMk, needsMkAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex needsMkAt ?_
  obtain ⟨gate₂, cursor, gate₂Run, run⟩ := body_bind_ok run
  have legal₆ := quotientSourceRest legal₅ gate₂Run
  refine accepting_bind_post_ex (a := gate₂) (Q := ∀ p, gate₂ = .inr p → p.2 = input₃) ?_ ?_
  · by_cases eliminator : needsMk = true
    · rw [ite_eq_left eliminator]
      replace gate₂Run := (body_dite_pos eliminator).symm.trans gate₂Run
      obtain ⟨visible, cursor, visRun, finish⟩ := body_bind_ok gate₂Run
      rw [quotient_visibility_src names₃ closures₃ legal₅ visRun, bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      cases visible <;> cases Result.ok_injective returned
      · exact fun _ h => by cases h
      · exact fun _ h => by cases h; rfl
    · rw [ite_eq_right eliminator]
      have returned := (body_lift_ok ((body_dite_neg eliminator).symm.trans gate₂Run)).1
      cases Result.ok_injective returned
      exact ⟨rfl, fun _ h => by cases h⟩
  intro refused₂
  cases gate₂
  case inr refusal =>
    obtain ⟨verdict, after⟩ := refusal
    cases refused₂ _ rfl
    quotient_refused_ex .names mkTrace
  rename_i passed₂
  cases passed₂
  clear * - rep startBound denoted kindEq valid display quotMem mkTrace legal₆ run

resume_proof quotient_declare_twin_repM := by
  obtain ⟨⟨eq, input₅⟩, cursor, eqRun, run⟩ := body_bind_ok run
  have rep₃ := (quotient_name_trace_repM rep startBound mkTrace).1
  have eqAt := quotient_prerequisite_twin_src rep₃ legal₆ eqRun
  have legal₇ := quotientSourceRest legal₆ eqRun
  refine replay_source_accepting_bind_ex eqAt ?_
  have eqTrace := mkTrace.prerequisite (.inr (.inr rfl)) eqAt
  have rep₅ := (quotient_name_trace_repM rep startBound eqTrace).1
  have names₅ := rep₅.packed.keys.keys.tables.1
  have closures₅ : ∀ current, input₅.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record input₅.views.closures :=
    fun _ _ => rep₅.views.viewsBases.2
  obtain ⟨eqVisible, cursor, eqVisRun, run⟩ := body_bind_ok run
  refine replay_source_accepting_bind_ex (quotient_visibility_src names₅ closures₅ legal₇ eqVisRun) ?_
  have legal₈ := quotientSourceRest legal₇ eqVisRun
  cases eqVisible
  case Err => quotient_refused_ex .names eqTrace
  obtain ⟨ctor, cursor, ctorRun, run⟩ := body_bind_ok run
  refine replay_source_accepting_bind_ex (quotient_first_constructor_src
    (fun fm hf => (rep₅.packed.declsFlat.flatOK fm hf).1) names₅ legal₈ ctorRun) ?_
  have legal₉ := quotientSourceRest legal₈ ctorRun
  obtain ⟨gate₃, cursor, gate₃Run, run⟩ := body_bind_ok run
  have legal₁₀ := quotientSourceRest legal₉ gate₃Run
  refine accepting_bind_post_ex (a := gate₃) (Q := ∀ p, gate₃ = .inr p → p.2 = input₅) ?_ ?_
  · cases ctor with
    | none =>
      have returned := (body_lift_ok gate₃Run).1
      cases Result.ok_injective returned
      exact ⟨rfl, fun _ h => by cases h⟩
    | some first =>
      obtain ⟨visible, cursor, visRun, finish⟩ := body_bind_ok gate₃Run
      simp only [quotient_visibility_src names₅ closures₅ legal₉ visRun, bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      cases visible <;> cases Result.ok_injective returned
      · exact fun _ h => by cases h
      · exact fun _ h => by cases h; rfl
  intro refused₃
  cases gate₃
  case inr refusal =>
    obtain ⟨verdict, after⟩ := refusal
    cases refused₃ _ rfl
    quotient_refused_ex .names eqTrace
  rename_i passed₃
  cases passed₃
  obtain ⟨lim, cursor₆', limRun, runL⟩ := body_bind_ok run
  obtain ⟨_, rfl⟩ := body_read_ok limRun
  replace legal₁₀ := allReplies_suffix (u := [_]) legal₁₀
  refine accepting_pick lim.config ?_
  clear run
  obtain ⟨⟨checked, input₆⟩, cursor₆, primRun, run⟩ := body_bind_ok runL
  have legal₁₁ := quotientSourceRest legal₁₀ primRun
  obtain ⟨-, grow₅, bounds₅⟩ := quotient_name_trace_repM rep startBound eqTrace
  have rowOK₅ := packed_quotient_row
    ⟨rep₅.packed.keys.keys, rep₅.packed.terms.phys, rep₅.packed.termNames⟩ (denoted.mono grow₅) kindEq valid
  have quotBound := bounds₅ quot (.tail _ (.tail _ quotMem))
  have mkBound := bounds₅ mk (.tail _ List.mem_cons_self)
  have eqBound := bounds₅ eq List.mem_cons_self
  obtain ⟨settledDecls, -, packed₆, -, shape₆⟩ := replayQuotientPrimitiveRunPacked rep₅.packed rowOK₅ quotBound mkBound
    (by rintro _ ⟨⟩; exact eqBound) legal₁₀ primRun
  have checkedTrace : QuotientRefusalTrace s d spelling input₆ :=
    .checked eqTrace (.tail _ (.tail _ quotMem)) (.tail _ List.mem_cons_self) List.mem_cons_self legal₁₀ primRun
  cases checked
  case Err =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨(fun refused => nomatch refused), fun _ _ => checkedTrace⟩
  refine replay_source_accepting_bind (settledDecls rfl) ?_
  clear * - kindEq display checkedTrace packed₆ shape₆ rep₅ legal₁₁ run

finish_proof quotient_declare_twin_repM := by
  generalize terms₆ : input₆.t = t₆ at shape₆
  subst shape₆
  obtain ⟨notType, notTypeAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind notTypeAt ?_
  obtain ⟨gate₄, cursor, gate₄Run, run⟩ := body_bind_ok run
  have legal₁₂ := quotientSourceRest legal₁₁ gate₄Run
  refine accepting_bind_post (a := gate₄)
    (Q := (∀ x, gate₄ = .inl x → x = { input₅ with t := t₆ }) ∧
      ∀ p, gate₄ = .inr p → p.2 = { input₅ with t := t₆ }) ?_ ?_
  · by_cases member : notType = true
    · rw [ite_eq_left member]
      replace gate₄Run := (body_dite_pos member).symm.trans gate₄Run
      obtain ⟨rule, ruleAt, gate₄Run⟩ := body_bind_lift_ok gate₄Run
      have ruleOn : rule = true := (Result.ok_injective ruleAt).symm
      subst ruleOn
      simp only [ruleAt, bind_ok, ↓reduceIte]
      replace gate₄Run := (body_dite_pos rfl).symm.trans gate₄Run
      obtain ⟨verdict, cursor, memberRun, finish⟩ := body_bind_ok gate₄Run
      rw [ImportAccess.replay_check_member_src packed₆.terms.phys.store.terms.store
        (fun fm hf => (packed₆.declsFlat.flatOK fm hf).1) _ _ _ legal₁₁ memberRun, bind_ok]
      have returned := (body_lift_ok finish).1
      refine ⟨returned, ?_⟩
      cases verdict <;> cases Result.ok_injective returned
      · exact ⟨fun _ h => by cases h; rfl, fun _ h => by cases h⟩
      · exact ⟨(fun _ h => nomatch h), fun _ h => by cases h; rfl⟩
    · rw [ite_eq_right member]
      have returned := (body_lift_ok ((body_dite_neg member).symm.trans gate₄Run)).1
      cases Result.ok_injective returned
      exact ⟨rfl, fun _ h => by cases h; rfl, fun _ h => by cases h⟩
  rintro ⟨passed₄, refused₄⟩
  cases gate₄ with
  | inr refusal =>
    obtain ⟨verdict, after⟩ := refusal
    cases refused₄ _ rfl
    quotient_refused checkedTrace
  | inl input₇ =>
  cases passed₄ input₇ rfl
  obtain ⟨live, liveAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind liveAt ?_
  obtain ⟨⟨validated, t₇⟩, cursor, validateRun, run⟩ := body_bind_ok run
  have validateAt := builtins.validate_quot_src kindEq rep₅.packed.keys.keys.tables.1 legal₁₂ validateRun
  have legal₁₃ := quotientSourceRest legal₁₂ validateRun
  refine replay_source_accepting_bind validateAt ?_
  cases builtins_validate_quotient_terms kindEq validateAt
  cases validated with
  | Err _ => quotient_refused checkedTrace
  | Ok _ =>
  have insertAt := Leap.Host.Transfer.parse.Input.insert_decl_src (s := { input₅ with t := t₆ })
    rep₅.packed.keys.keys.tables.1
    (fun fm hf => (rep₅.packed.nameMapFlat.flatOK fm hf).1)
    (fun fm hf => (rep₅.packed.declsFlat.flatOK fm hf).1)
    (fun _ _ => rep₅.views.viewsBases.2) legal₁₃ run
  refine ⟨fun _ => insertAt, fun _ refused => ?_⟩
  subst refused
  exact (insert_decl_refused insertAt) ▸ checkedTrace

end QuotientTwinRun

/-- A refused quotient arm of `declare_inner` on a module input poisons the representation at the input it returns. -/
private theorem quotient_declaration_inner_refusal {s before : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} (rep : RepM s k g ctr)
    (refused : before = s ∨ ∃ (d : env.Decl) (sig : Model.Signature) (tag : String) (spelling : Str),
      DenotesSig s d sig ∧ d.kind = .Quot tag ∧ (quotKindOfStr? tag).isSome ∧
      QuotientRefusalTrace s d spelling before) :
    ArenasExtend s before ∧
      RepMFailed { before with transaction_failed := true } { k with failed := true } g ctr := by
  rcases refused with rfl | ⟨d, sig, tag, spelling, denoted, kind, valid, trace⟩
  · exact ⟨ArenasExtend.refl _, poisonRepM rep _⟩
  have startBound := (packed_quotient_row ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
    denoted kind valid).names.1
  cases trace with
  | names trace =>
    obtain ⟨after, grow, _⟩ := quotient_name_trace_repM rep startBound trace
    exact ⟨grow, poisonRepM after before.string_package⟩
  | checked trace qMem mkMem eqMem legal primitive =>
    obtain ⟨atNames, grow, bounds⟩ := quotient_name_trace_repM rep startBound trace
    have rowOK := packed_quotient_row
      ⟨atNames.packed.keys.keys, atNames.packed.terms.phys, atNames.packed.termNames⟩ (denoted.mono grow) kind valid
    obtain ⟨checkGrow, failed⟩ := quotient_primitive_poisoned_repM atNames rowOK
      (bounds _ qMem) (bounds _ mkMem) (bounds _ eqMem) legal primitive
    exact ⟨grow.trans checkGrow, failed⟩

private theorem quotient_prerequisite_exact {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {text : String} {nm : Model.Name} {key : U32}
    (rep : RepM s k g ctr) (root : s.root = false)
    (literal : (text = "Eq" ∧ nm = `Eq) ∨ (text = "Quot" ∧ nm = `Quot) ∨
      (text = "Quot.mk" ∧ nm = `Quot.mk))
    (call : quotient.prerequisite s (toStr text) = .ok (key, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ DenotesName s' key nm ∧
      s' = { s with env := s'.env } ∧ DeclsKept s.env s'.env := by
  obtain ⟨env', named, rfl⟩ := quotient_prerequisite_nonroot root call
  obtain ⟨steps, meaning⟩ := quotient_builtin_name rep.packed literal named
  have mode : if k.failed then RepMFailed s k g ctr else RepM s k g ctr := by
    simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep
  obtain ⟨next, grow⟩ :=
    DisplayNameProof.repM_decoder_names_step (s' := { s with env := env' }) mode rfl steps (name_kept named)
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at next
  exact ⟨next, grow, meaning, rfl, name_kept named⟩

private theorem type_name_from_display {s : parse.Input} {d : env.Decl} {sig : Model.Signature}
    {spelling : Str}
    (keys : NameKeysOK s.env) (denoted : DenotesSig s d sig)
    (prim : quotient.primitive_name (toStr "type") = .ok (.Ok spelling))
    (read : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names (UScalar.cast .Usize d.name) = .ok spelling) :
    sig.name = `Quot := by
  have text : spelling = toStr "Quot" := by
    unfold quotient.primitive_name at prim
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_true, ↓reduceIte] at prim
    exact (core.result.Result.Ok.inj (Result.ok_injective prim)).symm
  have atCell := arenaCell_of_index read
  rw [cast_usize_val, text] at atCell
  have spelled : DenotesName s d.name `Quot :=
    quotient_display_denotes keys.tables .type atCell
  exact denoted.1.functional spelled

/-- A non-root quotient type uses the exact builtin names. The primitive check establishes its schema
and adds only term cells before the final declaration-table insertion. -/
private theorem quotient_type_checked_nonroot {cfg : limits.Config} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (root : s.root = false)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot "type")
    (call : quotientDeclareAt cfg s d (toStr "type") = .ok (.Ok (), out)) :
    ∃ checked, RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧ sig.name = `Quot ∧
      TermClosed checked.t d.ty ∧ sig.params.length = 1 ∧
      Model.HasCanonicalEqAt `Eq (Model.logical k.toK.entries) ∧ Model.Visible k `Eq ∧
      sig.type = Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, quot, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, family, nameMk, _, _, nameEq, visibleEq, _, _, primitive,
    _, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨firstEq, shownEq⟩ : first = s ∧ shown = d.name := by
    rcases displayed with ⟨_, same, named⟩ | ⟨isRoot, _⟩
    · exact ⟨same, named⟩
    · rw [root] at isRoot
      cases isRoot
  subst first
  subst shown
  obtain ⟨quotEq, selectedEq⟩ : quot = d.name ∧ selected = s := by
    rcases family with ⟨_, q, sel⟩ | ⟨contradiction, _⟩
    · exact ⟨q, sel⟩
    · exact (contradiction rfl).elim
  subst quot
  subst selected
  have canonicalName := type_name_from_display rep.packed.keys.keys denoted primName text
  obtain ⟨mkRep, mkGrow, mkDen, mkShape, keptMk⟩ := quotient_prerequisite_exact rep root
    (nm := `Quot.mk) (.inr (.inr ⟨rfl, rfl⟩)) nameMk
  obtain ⟨eqRep, eqGrow, eqDen, eqShape, keptEq⟩ := quotient_prerequisite_exact mkRep
    (by rw [mkShape]; exact root) (nm := `Eq) (.inl ⟨rfl, rfl⟩) nameEq
  have namesGrow := mkGrow.trans eqGrow
  have sigAt := denoted.mono namesGrow
  have quotDen : DenotesName atEq d.name `Quot := canonicalName ▸ sigAt.1
  have mkDen' := mkDen.mono eqGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind (by decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have sound : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have facts := quotient_check_primitive_facts (qk := .type) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    sound inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ quotDen mkDen'
    (by rintro _ ⟨⟩; exact bound eqDen) (by exact quotient_ascii_decode (by decide) (by decide)) primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq `Eq rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound quotDen) (bound mkDen') (bound eqDen) primitive
  have eqInstalled : (g.rows eq).isSome := by
    obtain ⟨rEq, _, mem, _, same, _⟩ := canonicalEq
    have effective : Model.maskRow k.masked rEq ∈ k.effectiveRows :=
      List.mem_map_of_mem (List.mem_filter.mp mem).1
    obtain ⟨key, raw, found, den⟩ := eqRep.views.effectiveForward _ effective
    have namePreserved : (Model.maskRow k.masked rEq).name = rEq.name := by
      unfold Model.maskRow
      split <;> rfl
    have id := DenotesName.inj eqRep.packed.keys.keys eqDen
      ((namePreserved.trans same) ▸ (eqRep.packed.envRows.names key raw found ▸ den.name))
    rw [id, found]
    rfl
  have visible : parse.views.ModuleViews.visible atEq.views eq = .ok true := by
    unfold parse.views.Input.check_dependency_visibility at visibleEq
    obtain ⟨b, seen, outcome⟩ := bind_eq_ok visibleEq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at outcome
      obtain ⟨_, _, outcome⟩ := bind_eq_ok outcome
      cases Result.ok_injective outcome
    · exact seen
  have modelVisibility := (eqRep.views.viewMatch.2.2.2 _ _ eqInstalled eqDen).mp visible
  have grown := namesGrow.trans checkGrow
  have same := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [same, eqShape, mkShape]
  have declsEq : checked.env.decls = s.env.decls := (congrArg (·.env.decls) same).trans (keptEq.1.trans keptMk.1)
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := (check_closed_ok rep.packed.terms.phys.store closed).toTermClosed
  exact ⟨checked, checkedRep, grown, viewEq, declsEq, denoted.mono grown, canonicalName,
    termClosed_mono tyClosed grown.2.2.1, arity, canonicalEq, modelVisibility, schema, final⟩

private theorem quotient_mentions
    (q : Model.QuotKind) (fam mk eq : Model.Name) (ps : List Model.Name) :
    ∀ n ∈ (Model.canonicalQuotTypeAt q fam mk eq ps).mentions,
      (q ≠ .type ∧ n = fam) ∨ (q = .ind ∧ n = mk) ∨ (q = .lift ∧ n = eq) := by
  cases ps with
  | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
  | cons u ps =>
    cases ps with
    | nil =>
      cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
    | cons v ps =>
      cases ps with
      | nil =>
        cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]
      | cons w ps => cases q <;> simp [Model.canonicalQuotTypeAt, Model.Term.mentions]

private theorem canonical_quotient_no_literals
    (q : Model.QuotKind) (fam mk eq : Model.Name) (ps : List Model.Name) :
    ¬ Model.TermHasNatTree (Model.canonicalQuotTypeAt q fam mk eq ps) ∧
    ¬ Model.TermHasStrTree (Model.canonicalQuotTypeAt q fam mk eq ps) := by
  cases ps with
  | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]
  | cons u ps =>
    cases ps with
    | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]
    | cons v ps =>
      cases ps with
      | nil => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]
      | cons w ps => cases q <;> simp [Model.canonicalQuotTypeAt, Model.TermHasNatTree, Model.TermHasStrTree]

private theorem quotient_declare_view {k : Model.KM} {sig : Model.Signature}
    {q : Model.QuotKind} {fam mk eq : Model.Name}
    (rootView : k.isRoot = true → k.view.isSome)
    (schema : sig.type = Model.canonicalQuotTypeAt q fam mk eq sig.params)
    (familyName : q = .type → fam = sig.name)
    (familyOwner : q ≠ .type → k.ownerOf fam = k.view.map (·.module))
    (family : q ≠ .type → fam ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k fam)
    (ctor : q = .ind → mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k mk)
    (equality : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k eq) :
    Model.DeclareViewOK k (.quotient sig q) (List.nil : List Model.Name)
      (List.singleton ⟨sig.name, sig.params, sig.type, .quotient q fam eq, false, false⟩) := by
  refine ⟨rootView, by simp, ?_, ?_, ?_, ?_⟩
  · intro n read
    change n ∈ sig.type.mentions ++ ((sig.type.mentions ++ fam :: eq :: List.nil) ++ List.nil) at read
    have familyRef : (fam ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k fam) ∨
        fam ∈ List.singleton sig.name := by
      by_cases qType : q = .type
      · exact .inr (List.mem_singleton.mpr (familyName qType))
      · exact .inl (family qType)
    simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at read
    change (n ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k n) ∨
        n ∈ List.singleton sig.name
    rcases read with mentions | mentions | rfl | rfl
    · rw [schema] at mentions
      rcases quotient_mentions q fam mk eq sig.params n mentions with ⟨member, rfl⟩ | ⟨ind, rfl⟩ | ⟨lift, rfl⟩
      · exact .inl (family member)
      · exact .inl (ctor ind)
      · exact .inl equality
    · rw [schema] at mentions
      rcases quotient_mentions q fam mk eq sig.params n mentions with ⟨member, rfl⟩ | ⟨ind, rfl⟩ | ⟨lift, rfl⟩
      · exact .inl (family member)
      · exact .inl (ctor ind)
      · exact .inl equality
    · exact familyRef
    · exact .inl equality
  · intro r hr other family equality rel neq
    cases List.mem_singleton.mp hr
    obtain ⟨rfl, rfl, _⟩ := Model.Kind.quotient.inj rel
    exact familyOwner neq
  · rintro ⟨r, mem, _, literal⟩
    cases List.mem_singleton.mp mem
    exact ((canonical_quotient_no_literals q fam mk eq sig.params).1 (by
      simpa only [Model.RowHasNatTree, schema, or_false] using literal)).elim
  · rintro ⟨r, mem, _, literal⟩
    cases List.mem_singleton.mp mem
    exact ((canonical_quotient_no_literals q fam mk eq sig.params).2 (by
      simpa only [Model.RowHasStrTree, schema, or_false] using literal)).elim

private theorem quotient_type_model_step {blake3 : List UInt8 → Model.Digest}
    {k : Model.KM} {sig : Model.Signature} {eq : Model.Name}
    (healthy : k.failed = false) (rootView : k.isRoot = true → k.view.isSome)
    (arity : sig.params.length = 1) (distinct : sig.params.Nodup)
    (fresh : Model.FreshName k.toK.entries sig.name)
    (canonicalEq : Model.HasCanonicalEqAt eq (Model.logical k.toK.entries))
    (eqVisible : Model.Visible k eq)
    (reserved : Model.ReservedOK (Model.allRows k.toK.entries)
      ⟨sig.name, sig.params, sig.type, .quotient .type sig.name eq, false, false⟩)
    (exactName : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = `Quot ∧ eq = `Eq)
    (schema : sig.type = Model.canonicalQuotTypeAt .type sig.name `Quot.mk eq sig.params) :
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient .type sig.name eq, false, false⟩
    let entry : Model.MEntry := ⟨⟨.quotient sig .type, [row], true, []⟩, k.view.map (·.module), false⟩
    Model.KM.Step blake3 k (.session (.declare (.quotient sig .type))) .ok
      { k with entries := k.entries ++ [entry] } := by
  intro row entry
  have standard : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = Model.quotName .type ∧ sig.name = `Quot ∧ eq = `Eq := by
    intro fixed
    obtain ⟨named, eqName⟩ := exactName fixed
    exact ⟨named, named, eqName⟩
  have layout : Model.RowsOf k.toK.entries (.quotient sig .type) (List.singleton row) := by
    change Model.RowsOfQuot k.toK.entries sig .type (List.singleton row)
    refine ⟨sig.name, `Quot.mk, eq, arity, distinct, fresh, reserved, canonicalEq, standard,
      fun _ => rfl, fun no => (no rfl).elim, ?_, schema, rfl⟩
    intro no
    cases no
  obtain ⟨eqRow, _, member, _, named, _⟩ := canonicalEq
  have eqInstalled : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name :=
    List.mem_map.mpr ⟨eqRow, (List.mem_filter.mp member).1, named⟩
  have checks := quotient_rows_checks (sp := []) (show Model.RowsOfQuot k.toK.entries sig .type (List.singleton row) from layout)
  apply Model.KM.Step.declareNow healthy (by trivial) layout checks
  · intro _ _ impossible
    cases impossible
  · exact quotient_declare_view rootView schema (fun _ => rfl)
      (fun impossible => (impossible rfl).elim) (fun impossible => (impossible rfl).elim)
      (fun impossible => by cases impossible) ⟨eqInstalled, eqVisible⟩

private def QuotientSignature : Model.Term → Prop
  | .bound _ | .sort _ | .const _ _ => True
  | .pi a b | .app a b => QuotientSignature a ∧ QuotientSignature b
  | _ => False

private theorem quotient_signature_child {s : parse.Input} {root child : U32}
    {tm : Model.Term} {node : expr_ast.Node}
    (denotes : DenotesTerm s root tm) (fragment : QuotientSignature tm)
    (read : termCell s.t.scope root.val = some node) (inside : child ∈ nodeChildren node) :
    ∃ sub, DenotesTerm s child sub ∧ QuotientSignature sub := by
  cases denotes <;> simp only [QuotientSignature] at fragment
  case bound found | const _ _ found | sort _ found =>
    rw [read] at found
    cases found
    simp [nodeChildren] at inside
  case pi left right found | app left right found =>
    rw [read] at found
    cases found
    simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact ⟨_, left, fragment.1⟩
    · exact ⟨_, right, fragment.2⟩

private theorem quotient_signature_fragment (q : Model.QuotKind) (fam mk eq : Model.Name)
    (ps : List Model.Name) : QuotientSignature (Model.canonicalQuotTypeAt q fam mk eq ps) := by
  cases ps with
  | nil => cases q <;> trivial
  | cons u rest =>
    cases rest with
    | nil => cases q <;> simp [QuotientSignature, Model.canonicalQuotTypeAt]
    | cons v rest =>
      cases rest with
      | nil => cases q <;> simp [QuotientSignature, Model.canonicalQuotTypeAt]
      | cons w rest => cases q <;> trivial

private theorem reach_denotes_mention {s : parse.Input} {root : U32} {tm : Model.Term}
    (denotes : DenotesTerm s root tm) {n : U32}
    (reach : ConstReach (termCell s.t.scope) root n) :
    ∃ nm, DenotesName s n nm ∧ nm ∈ tm.mentions := by
  induction denotes with
  | @const e k us nm ls cell named levels =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeConsts, List.mem_singleton] at mem
      exact ⟨nm, mem.symm ▸ named, by simp [Model.Term.mentions]⟩
    | child found mem _ =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeChildren] at mem
  | @proj e k i a nm ta cell named sub ih =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeConsts, List.mem_singleton] at mem
      exact ⟨nm, mem.symm ▸ named, by simp [Model.Term.mentions]⟩
    | child found mem reach =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeChildren, List.mem_singleton] at mem
      subst mem
      obtain ⟨n, den, member⟩ := ih reach
      exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
  | app cell _ _ ihL ihR | pi cell _ _ ihL ihR | lam cell _ _ ihL ihR =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeConsts] at mem
    | child found mem reach =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · obtain ⟨n, den, member⟩ := ihL reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
      · obtain ⟨n, den, member⟩ := ihR reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
  | letE cell _ _ _ ihTy ihVal ihBody =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeConsts] at mem
    | child found mem reach =>
      rw [cell] at found
      cases Option.some.inj found
      simp only [nodeChildren, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · obtain ⟨n, den, member⟩ := ihTy reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
      · obtain ⟨n, den, member⟩ := ihVal reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
      · obtain ⟨n, den, member⟩ := ihBody reach
        exact ⟨n, den, by simp [Model.Term.mentions, member]⟩
  | bound cell | free cell | sort cell _ | natLit cell | strLit cell =>
    cases reach with
    | here found mem =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeConsts] at mem
    | child found mem _ =>
      rw [cell] at found
      cases Option.some.inj found
      simp [nodeChildren] at mem

private theorem quotient_signature_no_literal {s : parse.Input} {root : U32} {tm : Model.Term}
    (denotes : DenotesTerm s root tm) (fragment : QuotientSignature tm)
    {nm : Model.Name} (occurred : LiteralAt (termCell s.t.scope) root nm) : False := by
  have subterm {key} (below : NodeBelow (termCell s.t.scope) root key) :
      ∃ sub, DenotesTerm s key sub ∧ QuotientSignature sub := by
    induction below with
    | root => exact ⟨_, denotes, fragment⟩
    | child _ cell mem ih =>
      obtain ⟨_, den, part⟩ := ih
      exact quotient_signature_child den part cell mem
  rcases occurred with ⟨key, below, ⟨⟨n, cell⟩, _⟩ | ⟨⟨str, cell⟩, _⟩⟩
  all_goals
    obtain ⟨tm, den, good⟩ := subterm below
    cases den <;> simp only [QuotientSignature] at good
    all_goals
      rename_i found
      rw [cell] at found
      cases found

private theorem quotient_type_root_ok {s : parse.Input} {root self : U32}
    {sig : Model.Signature}
    (denotes : DenotesTerm s root sig.type)
    (schema : sig.type = Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params) :
    RootOK s self root := by
  refine ⟨?_, ?_⟩
  · intro _ reaches
    obtain ⟨_, _, mention⟩ := reach_denotes_mention denotes reaches
    rw [schema] at mention
    have empty : (Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params).mentions = [] := by
      cases sig.params with
      | nil => rfl
      | cons u tail => cases tail <;> rfl
    rw [empty] at mention
    cases mention
  · intro _ literal
    have fragment : QuotientSignature sig.type :=
      schema.symm ▸ quotient_signature_fragment .type `Quot `Quot.mk `Eq sig.params
    exact (quotient_signature_no_literal denotes fragment literal).elim

private theorem maskRow_of_fresh_name {k : Model.KM} {v : Model.View} {model : Model.Row}
    (inv : Model.KM.Inv k) (view : k.view = some v)
    (fresh : model.name ∉ (Model.allRows k.toK.entries).map Model.Row.name) :
    Model.maskRow k.masked model = model := by
  unfold Model.maskRow
  split
  · rename_i someMask
    obtain ⟨mask, member, same⟩ := List.any_eq_true.mp someMask
    have viewOK := inv.viewOK
    rw [Model.ViewOK.eq_def, view] at viewOK
    obtain ⟨former, found, _, _, _⟩ := viewOK.2.2.2.2 mask member
    rw [List.take_length] at found
    change Model.findRow k.toK.entries mask.actualName = some former at found
    unfold Model.findRow at found
    have formerMem := List.mem_of_find?_eq_some found
    have formerName := beq_iff_eq.mp (List.find?_some (p := fun r : Model.Row => r.name == mask.actualName) found)
    exact (fresh (List.mem_map.mpr ⟨former, formerMem, formerName.trans (beq_iff_eq.mp same)⟩)).elim
  · rfl

private theorem protected_name_grown {s out : parse.Input} {key : U32} {nm : Model.Name}
    (namesOK : NameTablesOK s.env) (outNamesWF : ArenaWF out.env.names) (denoted : DenotesName s key nm)
    (growth : ArenasExtend s out) :
    synthetic.is_protected out.env key = synthetic.is_protected s.env key := by
  have lt : key.val < arenaLen s.env.names := by
    rw [namesOK.2.2.1]
    cases denoted <;> exact namesOK.2.1.some_lt ‹_›
  obtain ⟨text, atName⟩ := namesOK.1.cells _ lt
  have hcast : (UScalar.cast .Usize key : Usize).val = key.val := cast_usize_val key
  have atName' : arenaCell out.env.names key.val = some text := growth.2.2.2.2.1 _ _ atName
  have ltOut : key.val < arenaLen out.env.names := outNamesWF.some_lt atName'
  obtain ⟨er1, her1, hasRef1⟩ := namesOK.1.get_uncached_of_arenaCell (i := UScalar.cast .Usize key) (by rwa [hcast])
  obtain ⟨er2, her2, hasRef2⟩ := outNamesWF.get_uncached_of_arenaCell (i := UScalar.cast .Usize key) (by rwa [hcast])
  let nlen1 : Usize := s.env.names.base.len.wrapping_add s.env.names.tail.len
  have hnlen1 : verified_arena.Arena.len s.env.names = .ok nlen1 := by
    simp [nlen1, verified_arena.Arena.len, storage.Base.impl.len, alloc.sync.Arc.deref, lift, bind_ok]
  have hnlenVal1 : nlen1.val = arenaLen s.env.names := arena_len_of_bounded namesOK.1.bounded hnlen1
  let nlen2 : Usize := out.env.names.base.len.wrapping_add out.env.names.tail.len
  have hnlen2 : verified_arena.Arena.len out.env.names = .ok nlen2 := by
    simp [nlen2, verified_arena.Arena.len, storage.Base.impl.len, alloc.sync.Arc.deref, lift, bind_ok]
  have hnlenVal2 : nlen2.val = arenaLen out.env.names := arena_len_of_bounded outNamesWF.bounded hnlen2
  have hnotGe1 : ¬ (UScalar.cast .Usize key ≥ nlen1) := by
    rw [ge_iff_le, UScalar.le_equiv, hnlenVal1, hcast]; omega
  have hnotGe2 : ¬ (UScalar.cast .Usize key ≥ nlen2) := by
    rw [ge_iff_le, UScalar.le_equiv, hnlenVal2, hcast]; omega
  unfold synthetic.is_protected env.Environment.impl.names
  simp only [lift, bind_ok, hnlen1, hnlen2, hnotGe1, hnotGe2, ↓reduceIte]
  erw [her1, her2]
  simp only [bind_ok, hasRef1, hasRef2]

private theorem quotient_type_nonroot_inner_success {blake3 : List UInt8 → Model.Digest}
    {s before out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature}
    {names types : alloc.vec.Vec U32} {taken : Bool}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (nonRoot : s.root = false)
    (named : declaration.Declaration.names (.Quotient raw .«Type») = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, g.rows key = none)
    (inner : QuotientInnerAccepted s raw .«Type» before)
    (hregOk : taken = false → before.views.current.isSome → RegisterBacking before →
      parse.views.Input.register_installed before (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref types) = .ok out)
    (hregSkip : (taken = true ∨ before.views.current = none) → out = before) :
    ∃ k' g' d, g'.marks = g.marks ∧ DenotesDeclaration s (.Quotient raw .«Type») d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  obtain ⟨row, sig, spelling, tag, inserted, cfg, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
    converted, ran, counted⟩ := inner
  change before = { inserted with count := before.count } at counted
  have spellingEq : toStr "type" = spelling := Result.ok_injective spelled
  subst spelling
  have tagEq := lowered_quotient_tag spelled converted
  have tagIsType : tag = "type" := stringOfStr_toStr (lit_fits _ (by decide)) converted
  subst tag
  obtain ⟨checked, checkedRep, grows, viewsEq, declsEq, checkedSig, canonicalName,
    closed, arity, eq, eqVisible, schema, installed⟩ :=
    quotient_type_checked_nonroot rep inv nonRoot sigAt rawKind ran
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv checkedSig.1 envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient .type sig.name `Eq, false, false⟩
  let d : Model.Decl := .quotient sig .type
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have modelRow : DenotesRow checked row model := by
    refine ⟨checkedSig.1, checkedSig.2.1, checkedSig.2.2, ?_, safe, total⟩
    rw [rawKind]
    rfl
  have paramsDistinct : sig.params.Nodup := by
    have bi : Relator.BiUnique (DenotesName checked) :=
      ⟨fun _ _ _ a b => DenotesName.inj checkedRep.packed.keys.keys a b,
        fun _ _ _ a b => DenotesName.functional a b⟩
    exact (List.rel_nodup bi checkedSig.2.1).mp nodup
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) model := by
    simp [model, canonicalName, Model.ReservedOK]
  have step : Model.KM.Step blake3 k (.session (.declare d)) .ok k' :=
    quotient_type_model_step rep.notFailed.2 (fun r => by rw [← rep.views.rootEq, nonRoot] at r; cases r)
      arity paramsDistinct actualFresh eq eqVisible reserved (fun _ => ⟨canonicalName, rfl⟩)
      (by simpa only [canonicalName] using schema)
  have noMember : ∀ (input : parse.Input) q fam eq', DenotesKind input row.kind (.quotient q fam eq') → q = .type := by
    intro input q fam eq' den
    rw [rawKind] at den
    cases Option.some.inj den
    rfl
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind (by decide)
  have canEncode : StdModel.strOfString "type" = .ok (toStr "type") := strOfString_toStr (lit_fits _ (by decide))
  have settledDecls : RowOK checked.t checked.env row := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), packedRow.names.1, ?_⟩
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · intro q hq
      rw [rawKind] at hq
      cases hq
      exact ⟨toStr "type", canEncode⟩
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have typeRoot := quotient_type_root_ok (self := row.name) checkedSig.2.2 schema
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow settledDecls
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  have postQuot : QuotEqNameM6 k' := by
    intro e mem r atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior r atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      have modelNonRoot : k.isRoot = false := rep.views.rootEq.symm.trans nonRoot
      simp only [k', modelNonRoot, Bool.false_eq_true, ↓reduceIte, canonicalName, and_self]
  cases view : k.view with
  | none =>
    have inactive : k.view = none := view
    have idle := rep.views.viewMatch.1.mpr inactive
    have inactiveHere : before.views.current = none := by rw [viewBefore, viewsEq]; exact idle
    have final : out = before := hregSkip (.inr inactiveHere)
    have views : RepViews before k' g'.rows := by
      apply append_inactive_views checkedRep.views checkedRep.packed.envRows checkedRep.packed.keys.keys inv inactive
        viewBefore (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted]; exact namesKept) (by rw [counted]; exact keysKept) vacant
        (modelRow.mono nextGrow) (fun _ _ _ kind other => (other (noMember before _ _ _ kind)).elim)
        (entry := entry) rfl (by simp [entry, inactive])
        (checkedRep.views.rootEq.trans (rep.views.rootEq.symm.trans nonRoot))
      obtain ⟨nd, no, rd, ro, count, bound⟩ := checkedRep.views.declarationCounts
      have lookupVacant : lookupDeclInMap checked.env.decls row.name = .ok none := by
        rw [checkedRep.packed.envRows.map, vacant]
      obtain ⟨next, nextRead, nextCount⟩ := env_insert_count rd lookupVacant
        (count.symm ▸ effectiveRows_room_at_fresh_key checkedRep inv vacant packedRow.names.1) envCall
      exact ⟨next, no, by rwa [counted], viewBefore.symm ▸ ro,
        nextCount.trans (congrArg (· + 1) count), by omega⟩
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    rw [final]
    exact ⟨k', g', d, rfl, ⟨rawSig, rfl⟩, step, grows.trans nextGrow, postQuot,
      (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, partialShape, live, views, marks, caches, jobs, identityPost,
        by simpa [k', Model.KM.toK] using hprefixSafe⟩⟩
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : before.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have takenFalse : taken = false := htaken.mpr (by
      intro key member
      have same : key = row.name := by
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      exact rows_none_of_lookup rep.packed.envRows (by rw [← declsEq, checkedRep.packed.envRows.map, vacant]))
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out :=
      hregOk takenFalse (by rw [current]; rfl) (RegisterBacking.of_repM_unchanged checkedRep packed viewBefore)
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have screenAt : parse.views.Input.screen_copy_name checked row.name = .ok (.Ok ()) := by
      have named : DenotesName checked row.name `Quot := canonicalName ▸ checkedSig.1
      have unmarked := has_copy_component_of_denotes named
      change parse.views.has_copy_component checked.env row.name = .ok false at unmarked
      obtain ⟨node, atNode⟩ : ∃ node, arenaCell checked.env.name_keys row.name.val = some node := by
        cases named; exact ⟨_, ‹_›⟩
      have indexed : checked.env.name_key row.name = .ok node := name_key_of_cell atNode
      unfold env.Environment.name_key verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        verified_arena.Arena.get at indexed
      simp only [lift, bind_ok] at indexed
      obtain ⟨result, read, indexed⟩ := bind_eq_ok indexed
      cases result with
      | none => exact (vis_not_ok indexed).elim
      | some found =>
        have get : verified_arena.Arena.try_get env.NameKey.Insts.Leap_kernelStoragePageRecord
            checked.env.name_keys (UScalar.cast .Usize row.name) = .ok (some found) := by
          simpa only [verified_arena.Arena.try_get, lift, bind_ok] using read
        simp only [parse.views.Input.screen_copy_name, env.Environment.impl.name_keys, lift, bind_ok,
          get, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, unmarked]
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow
      (fun _ _ _ _ _ kind other => (other (noMember out _ _ _ kind)).elim) noRec noMask
      rfl rfl owned (SPOnly.refl checked) installed (by rw [counted]) screenAt
      (fun hr => by rw [checkedRep.views.rootEq, ← rep.views.rootEq, nonRoot] at hr; cases hr)
      (fun _ _ _ hr => by rw [checkedRep.views.rootEq, ← rep.views.rootEq, nonRoot] at hr; cases hr)
      namesEq typesEq register hprefixSafe installFactsFull
    refine ⟨k', g', d, rfl, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)

private theorem mutual_insert_members_vacant {names : alloc.vec.Vec U32}
    {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter input result (rows : U32 → Option env.Decl),
      EnvRows input.env rows →
      parse.Input.mutual_definitions_loop0_loop0 iter input names scope = .ok result →
      match result with
      | .inl _ => ∀ pair ∈ iter.val, rows pair.1.name = none ∧ pair.1.name ≠ 0#u32
      | .inr _ => True := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter input result rows table call
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, value⟩, rfl, order⟩
  · cases Result.ok_injective call
    simp [empty]
  · obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      trivial
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      have envCall := insert_decl_env inserted
      obtain ⟨vacant, table', _⟩ := env_insert_rows table envCall
      have named : row.name ≠ 0#u32 := by
        intro anon
        unfold env.Environment.insert env.Environment.insert_arc at envCall
        simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok, anon, ↓reduceIte] at envCall
        obtain ⟨_, _, envCall⟩ := bind_eq_ok envCall
        cases (Prod.mk.inj (Result.ok_injective envCall)).1
      have newer := ih rest { next with count := next.count.wrapping_add 1#usize } result _ table' call
      cases result with
      | inr _ => trivial
      | inl _ =>
        intro pair mem
        rw [order] at mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact ⟨vacant, named⟩
        obtain ⟨empty, named⟩ := newer pair inRest
        refine ⟨?_, named⟩
        by_cases hit : pair.1.name = row.name
        · rw [hit, Function.update_self] at empty
          cases empty
        · rwa [Function.update_of_ne hit] at empty

private theorem mutual_definitions_validation {base out : parse.Input} {rs : alloc.vec.Vec (env.Decl × U32)}
    {rows : U32 → Option env.Decl} (table : EnvRows base.env rows)
    (terms : TermsPhysOK base.t) (keys : NameTablesOK base.env)
    (flaggedRows : ∀ q ∈ rs.val, q.1.unsafe_ = true ∨ q.1.«partial» = true)
    (call : parse.Input.mutual_definitions base rs = .ok (.Ok (), out)) :
    (rs.val.map fun q => q.1.name).Nodup ∧
    ∀ q ∈ rs.val, rows q.1.name = none ∧ q.1.name ≠ 0#u32 ∧ MutualMemberChecked base q := by
  rcases mutual_scan_start terms keys flaggedRows call with ⟨_, impossible, _⟩ |
    ⟨_, _, mid, iter, outcome, unique, checked, frame, members, insert, final⟩
  · cases impossible
  · rcases outcome with ⟨ready⟩ | ⟨⟨res, refused⟩⟩
    · have vacant := mutual_insert_members_vacant _ _ _ rows (frame.fields.env.symm ▸ table) insert
      exact ⟨unique, fun q mem => ⟨(vacant q (members.symm ▸ mem)).1, (vacant q (members.symm ▸ mem)).2, checked q mem⟩⟩
    · have status := congrArg Prod.fst final
      change .Ok () = res at status
      subst res
      exact (mutual_insert_loop_err _ _ _ _ _ insert _ rfl).elim

private theorem fresh_name_from_vacant {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {key : U32} {n : Model.Name}
    (views : RepViews s k rows) (keys : NameKeysOK s.env) (table : EnvRows s.env rows)
    (inv : Model.KM.Inv k) (den : DenotesName s key n) (named : key ≠ 0#u32) (fresh : rows key = none) :
    Model.FreshName k.toK.entries n := by
  have missing : n ∉ (Model.allRows k.toK.entries).map (·.name) := by
    intro present
    obtain ⟨row, member, nameEq⟩ := List.mem_map.mp present
    have effective : Model.maskRow k.masked row ∈ k.effectiveRows :=
      List.mem_map_of_mem member
    have oldName : (Model.maskRow k.masked row).name = row.name := by
      unfold Model.maskRow
      split <;> rfl
    obtain ⟨key, raw, found, read⟩ := views.effectiveForward _ effective
    have rowKey := table.names key raw found
    have same := DenotesName.inj keys den ((oldName.trans nameEq) ▸ (rowKey ▸ read.name))
    rw [← same, fresh] at found
    cases found
  refine ⟨?_, missing, ?_⟩
  · intro anon
    have root : DenotesName s 0#u32 .anonymous := .root keys.tables.2.2.2.1
    exact named (DenotesName.inj keys (anon ▸ den) root)
  · rintro ⟨former, member, np, ni, ctor, rec, refl, nst, all, res, idx, kind, generated⟩
    obtain ⟨e, inEntries, row⟩ := List.mem_flatMap.mp member
    obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp inEntries
    obtain ⟨recRow, recMem, recName⟩ := Model.rowsOf_former_recRows (inv.base.rows i e index) row kind generated
    exact missing (List.mem_map.mpr ⟨recRow, List.mem_flatMap.mpr ⟨e, inEntries, recMem⟩, recName⟩)

private theorem mutual_definitions_model_rows {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : List declaration.MutualDefinition} {built : alloc.vec.Vec (env.Decl × U32)}
    {values : List Model.MutualDef} {u p : Bool} {sf : Model.Safety}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (flags : u = true ∨ p = true)
    (uf : u = (sf == .unsafe)) (pf : p = (sf == .partial))
    (nonempty : defs ≠ [])
    (len : built.val.length = values.length)
    (lowered : List.Forall₂ (fun d q => MutualRow s u p d q.1 q.2) defs (built.val.zip values))
    (installed : s.mutual_definitions built = .ok (.Ok (), out)) :
    ∃ model : List Model.Row, List.Forall₂ (DenotesMutualDef s) defs values ∧
      List.Forall₂ (fun q r => DenotesRow s q.1 r) built.val model ∧
      Model.RowsOf k.toK.entries (.mutualDefs values sf) model := by
  have flagged (q) (mem : q ∈ built.val) : q.1.unsafe_ = true ∨ q.1.«partial» = true :=
    mutual_aligned_flags flags len lowered q mem
  obtain ⟨unique, valid⟩ := mutual_definitions_validation rep.packed.envRows rep.packed.terms.phys
    rep.packed.keys.keys.tables flagged installed
  obtain ⟨denoted, ready, names⟩ := mutual_alignment len lowered (fun q mem => (valid q mem).2.2)
  have bi : Relator.BiUnique (DenotesName s) :=
    ⟨fun _ _ _ a b => DenotesName.inj rep.packed.keys.keys a b, fun _ _ _ a b => DenotesName.functional a b⟩
  have uniqueNames := (List.rel_nodup bi names).mp unique
  have modelNonempty : values ≠ [] := by
    intro empty
    have eq := denoted.length_eq
    rw [empty, List.length_nil] at eq
    exact nonempty (List.length_eq_zero_iff.mp eq)
  have sfOk : sf = .unsafe ∨ sf = .partial := by
    cases sf with
    | safe => rw [uf, pf] at flags; cases flags <;> contradiction
    | «unsafe» => exact .inl rfl
    | «partial» => exact .inr rfl
  let row (v : Model.MutualDef) : Model.Row :=
    ⟨v.sig.name, v.sig.params, v.sig.type, .definition v.value v.hints, u, p⟩
  have relation : List.Forall₂ (fun q r => DenotesRow s q.1 r) built.val (values.map row) := by
    rw [List.forall₂_map_right_iff]
    exact ready.imp fun _ _ h => by
      obtain ⟨⟨_, _, den, _, _, _, _, _⟩, _⟩ := h
      exact den
  refine ⟨values.map row, denoted, relation, modelNonempty, sfOk, uniqueNames, ?_, ?_⟩
  · intro v mem
    obtain ⟨q, inBuilt, paired⟩ := List.Forall₂.mem_right ready _ mem
    obtain ⟨⟨_, _, den, _, _, _, _, nodup⟩, checked⟩ := paired
    obtain ⟨vacant, named, _⟩ := valid q inBuilt
    have fresh := fresh_name_from_vacant rep.views rep.packed.keys.keys rep.packed.envRows inv den.name named vacant
    obtain ⟨ctx, checkedBuiltin⟩ := checked.2.2
    have reserved := flagged_model_reserved (before := Model.allRows k.toK.entries)
      rep.packed.keys.keys.tables den.name (flagged q inBuilt) checkedBuiltin
    have params := (List.rel_nodup bi den.params).mp nodup
    simpa only [row, ← uf, ← pf] using And.intro params (And.intro fresh reserved)
  · simp only [row, uf, pf]

private theorem mutual_member_model_refs {s : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {raw : List (env.Decl × U32)} {values : List Model.MutualDef}
    (rep : RepM s k g ctr)
    (aligned : List.Forall₂ (fun q v => DenotesSig s q.1 v.sig ∧ DenotesTerm s q.2 v.value) raw values)
    (roots : ∀ q ∈ raw, MemberRoots s (raw.map fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) q) :
    ∀ v ∈ values, ∀ n ∈ v.sig.type.mentions ++ v.value.mentions,
      (n ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k n) ∨
      n ∈ values.map (·.sig.name) := by
  intro v mem n mentions
  obtain ⟨q, rawMem, den, val⟩ := List.Forall₂.mem_right aligned _ mem
  obtain ⟨tyRoots, valRoots, _, _⟩ := roots q rawMem
  rcases List.mem_append.mp mentions with ty | value
  · obtain ⟨key, named, read⟩ := denotes_mentions_reach den.2.2 ty
    exact .inl (RepViews.visibleModelRow rep.views rep.packed.envRows named (tyRoots key read))
  · obtain ⟨key, named, read⟩ := denotes_mentions_reach val value
    rcases valRoots key read with declared | ⟨pair, inScope, keyEq⟩
    · exact .inl (RepViews.visibleModelRow rep.views rep.packed.envRows named declared)
    · obtain ⟨other, inRaw, pairEq⟩ := List.mem_map.mp inScope
      have actual : other.1.name = key := (congrArg Prod.fst pairEq).trans keyEq
      obtain ⟨peer, inValues, peerDen, _⟩ := List.Forall₂.mem_left aligned inRaw
      have same := (actual ▸ peerDen.1 : DenotesName s key peer.sig.name).functional named
      exact .inr (List.mem_map.mpr ⟨peer, inValues, same⟩)

private theorem mutual_declare_view_ok {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : List (env.Decl × U32)} {values : List Model.MutualDef} {safety : Model.Safety}
    {rs : List Model.Row}
    (rep : RepM s k g ctr) (rootView : k.isRoot = true → k.view.isSome)
    (layout : Model.RowsOf k.toK.entries (.mutualDefs values safety) rs)
    (aligned : List.Forall₂ (fun q v => DenotesSig s q.1 v.sig ∧ DenotesTerm s q.2 v.value) raw values)
    (roots : ∀ q ∈ raw, MemberRoots s (raw.map fun q => (q.1.name, alloc.vec.Vec.len q.1.params)) q) :
    Model.DeclareViewOK k (.mutualDefs values safety) (List.nil : List Model.Name) rs := by
  change Model.RowsOfMutualFlagged k.toK.entries values safety rs at layout
  obtain ⟨_, flagged, _, _, shape⟩ := layout
  subst rs
  have noSafe {r : Model.Row} (mem : r ∈ values.map fun m =>
      ⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
        safety == .«unsafe», safety == .«partial»⟩) : r.safe = false := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    rcases flagged with rfl | rfl <;> rfl
  refine ⟨rootView, by simp, ?_, ?_, ?_, ?_⟩
  · intro n refs
    simp only [Model.Decl.mentions, List.flatMap_map, Function.comp_def, Model.Row.refs, Model.Kind.refs,
      List.mem_append, or_self, List.mem_flatMap, List.map_map] at refs ⊢
    obtain ⟨v, atValue, referred⟩ := refs
    exact mutual_member_model_refs rep aligned roots v atValue n (List.mem_append.mpr referred)
  · intro r found _ _ _ kind _
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
    cases kind
  · rintro ⟨r, mem, safe, _⟩
    rw [noSafe mem] at safe
    cases safe
  · rintro ⟨r, mem, safe, _⟩
    rw [noSafe mem] at safe
    cases safe

private theorem mutual_insert_decl_count {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter inp answer,
      parse.Input.mutual_definitions_loop0_loop0 iter inp names scope = .ok answer →
      ∀ rows, EnvRows inp.env rows →
      ∀ size, mapLen inp.env.decls = .ok size →
      size.val + iter.val.length ≤ Usize.max →
      ∀ out, answer = .inl out →
        ∃ sz, mapLen out.env.decls = .ok sz ∧ sz.val = size.val + iter.val.length := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter inp answer call rows tables size counted room out done
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, value⟩, rfl, order⟩
  · cases Result.ok_injective call
    cases done
    exact ⟨size, counted, by simp [empty]⟩
  · obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      cases done
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      have envCall := insert_decl_env inserted
      obtain ⟨absent, table, _⟩ := env_insert_rows tables envCall
      have fresh : lookupDeclInMap inp.env.decls row.name = .ok none := by rw [tables.map, absent]
      have less : size.val < Usize.max := by rw [order, List.length_cons] at room; omega
      obtain ⟨middle, nextCount, one⟩ := env_insert_count counted fresh less envCall
      obtain ⟨final, finalCount, count⟩ := ih rest _ answer call _ table middle nextCount
        (by rw [one]; rw [order, List.length_cons] at room; omega) out done
      exact ⟨final, finalCount, by rw [count, one, order, List.length_cons]; omega⟩

private theorem mutual_declaration_names {defs : alloc.vec.Vec declaration.MutualDefinition}
    {sf : declaration.Safety} {names types : alloc.vec.Vec U32}
    (call : declaration.Declaration.names (.MutualDefinitions defs sf) = .ok (names, types)) :
    names.val = defs.val.map (·.signature.name) ∧ types.val = [] := by
  unfold declaration.Declaration.names at call
  dsimp only at call
  obtain ⟨it, start, call⟩ := bind_eq_ok call
  obtain ⟨ns, listed, finish⟩ := bind_eq_ok call
  have keys := mutual_names_list it _ ns listed
  unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    core.slice.Slice.iter at start
  cases Result.ok_injective start
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  exact ⟨by simpa only [sliceRest, List.drop_zero, show (alloc.vec.Vec.new U32).slice.val = [] from rfl,
    List.nil_append, alloc.vec.Vec.val] using keys, rfl⟩

private theorem mutual_lowered_names {s : parse.Input} {u p : Bool}
    (keys : NameKeysOK s.env) {defs : List declaration.MutualDefinition}
    {built : List (env.Decl × U32)} {values : List Model.MutualDef}
    (len : built.length = values.length)
    (lowered : List.Forall₂ (fun d q => MutualRow s u p d q.1 q.2) defs (built.zip values)) :
    defs.map (·.signature.name) = built.map (·.1.name) := by
  induction defs generalizing built values with
  | nil =>
    cases built with
    | nil => rfl
    | cons h t =>
      cases values with
      | nil => simp at len
      | cons h t => cases lowered
  | cons d defs ih =>
    cases built with
    | nil => cases lowered
    | cons row built =>
      cases values with
      | nil => cases lowered
      | cons value values =>
        cases lowered with
        | cons here rest =>
          exact congrArg₂ List.cons (DenotesName.inj keys here.1.1.1 here.2.1.name)
            (ih (by simpa using len) rest)

private theorem screen_copy_members {s : parse.Input} {names : Slice U32}
    (call : parse.views.Input.screen_copy_names s names = .ok (.Ok ())) :
    ∀ h ∈ names.val, parse.views.Input.screen_copy_name s h = .ok (.Ok ()) := by
  have loop : ∀ i, parse.views.Input.screen_copy_names_loop names s i = .ok (.Ok ()) →
      ∀ h ∈ names.val.drop i.val, parse.views.Input.screen_copy_name s h = .ok (.Ok ()) := by
    partial_induct parse.views.Input.screen_copy_names_loop
    intro loop ih i call
    dsimp only at call
    by_cases more : i < Slice.len names
    · simp only [more, ↓reduceIte] at call
      obtain ⟨key, index, call⟩ := bind_eq_ok call
      obtain ⟨within, lookup⟩ := Leap.Refinement.Models.slice_index_val index
      obtain ⟨status, checked, call⟩ := bind_eq_ok call
      cases status with
      | Err => cases Result.ok_injective call
      | Ok u =>
        cases u
        simp only [lift, bind_ok] at call
        have advance := Leap.Refinement.Models.usize_wrapping_succ_val i within (Slice.length_ineq names)
        rw [List.drop_eq_getElem_cons within, ← lookup, ← advance]
        intro h mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact checked
        · exact ih _ call h tail
    · have stopped : names.val.length ≤ i.val := by
        have tested : ¬ i.val < (Slice.len names).val := more
        simpa only [Slice.len_val, Nat.not_lt] using tested
      rw [List.drop_eq_nil_of_le stopped]
      intro h mem
      cases mem
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using loop _ call

private theorem mutual_declaration_inner_success {blake3 : List UInt8 → Model.Digest}
    {s before out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : alloc.vec.Vec declaration.MutualDefinition} {safety : declaration.Safety}
    {names types : alloc.vec.Vec U32}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (named : declaration.Declaration.names (.MutualDefinitions raw safety) = .ok (names, types))
    (hroot : s.root = true → (∀ key ∈ names.val, g.rows key = none) →
      declaration.Input.root_declaration s (alloc.vec.Vec.deref names) true = .ok (.Ok ()))
    (hscreen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (inner : declaration.Input.mutual_definition_block s raw safety = .ok (.Ok (), before))
    (hregActive : before.views.current.isSome → (∀ key ∈ names.val, g.rows key = none) →
      (∀ rows', RepPacked before rows' → before.views = s.views →
        parse.views.Input.register_installed before (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref types) = .ok out))
    (hregInactive : before.views.current = none → out = before) :
    ∃ k' g' d, g'.marks = g.marks ∧ DenotesDeclaration s (.MutualDefinitions raw safety) d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  rcases mutual_build_decls arenas inner with ⟨_, impossible⟩ |
    ⟨built, values, u, p, flags, uf, pf, nonempty, lengths, lowered, inserted⟩
  · exact (impossible rfl).elim
  have flagged (q) (mem : q ∈ built.val) : q.1.unsafe_ = true ∨ q.1.«partial» = true :=
    mutual_aligned_flags flags lengths lowered q mem
  obtain ⟨unique, valid⟩ := mutual_definitions_validation rep.packed.envRows arenas.terms arenas.keys.tables flagged inserted
  obtain ⟨decoded, ready, keyNames⟩ := mutual_alignment lengths lowered
    (fun q mem => (valid q mem).2.2)
  obtain ⟨modelRows, _, denotedRows, layout⟩ := mutual_definitions_model_rows rep inv flags uf pf nonempty lengths lowered inserted
  let d : Model.Decl := .mutualDefs values (safetyOfRaw safety)
  let entry : Model.MEntry := ⟨⟨d, modelRows, true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let rows := built.val.foldl (fun (rows : U32 → Option env.Decl) q => Function.update rows q.1.name (some q.1)) g.rows
  let g' : RepGhost := { g with rows }
  let raws := built.val.map Prod.fst
  obtain ⟨declNames, noTypes⟩ := mutual_declaration_names named
  have registeredNames : (alloc.vec.Vec.deref names).val = raws.map env.Decl.name := by
    rw [vec_deref_val, declNames, mutual_lowered_names arenas.keys lengths lowered, List.map_map]
    rfl
  have rowFresh (d : env.Decl) (mem : d ∈ raws) : g.rows d.name = none := by
    obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem
    exact (valid q found).1
  have hallFresh : ∀ key ∈ names.val, g.rows key = none := by
    intro key mem
    have hit : key ∈ raws.map env.Decl.name := registeredNames ▸ (vec_deref_val names).symm ▸ mem
    obtain ⟨rawRow, found, rfl⟩ := List.mem_map.mp hit
    exact rowFresh rawRow found
  have rootActive : s.root = true → s.views.current.isSome = true := by
    intro hr
    have hrc := hroot hr hallFresh
    unfold declaration.Input.root_declaration at hrc
    obtain ⟨b, hb, hrc⟩ := bind_eq_ok hrc
    unfold parse.views.Input.in_module core.option.Option.is_some at hb
    cases hcur : s.views.current with
    | none =>
      simp only [hcur] at hb
      have hbf : b = false := (Result.ok_injective hb).symm
      subst hbf; simp only [Bool.false_eq_true, ↓reduceIte] at hrc
      obtain ⟨_, _, hrc⟩ := bind_eq_ok hrc; cases Result.ok_injective hrc
    | some _ => rfl
  have aligned : List.Forall₂ (fun q v => DenotesSig s q.1 v.sig ∧ DenotesTerm s q.2 v.value) built.val values := by
    apply ready.imp
    intro q v h
    obtain ⟨⟨_, _, den, kind, _, _, _, _⟩, _⟩ := h
    refine ⟨⟨den.name, den.params, den.type⟩, ?_⟩
    have rhs := den.kind
    rw [kind] at rhs
    exact rhs.1
  have roots := (mutual_definitions_roots arenas.keys.tables arenas.terms.store.terms.store
    rep.caches.literals.cached flagged inserted).1
  have rootView : k.isRoot = true → k.view.isSome := by
    intro root
    have active := rootActive (rep.views.rootEq.trans root)
    cases view : k.view with
    | none => rw [rep.views.viewMatch.1.mpr view] at active; cases active
    | some => rfl
  have viewOK := mutual_declare_view_ok rep rootView layout aligned roots
  have checks : Model.Checks (List.nil : List Model.Name) k.toK.entries d modelRows :=
    fun _ _ _ _ _ => ⟨⟨⟩⟩
  have step : Model.KM.Step blake3 k (.session (.declare d)) .ok k' := by
    apply Model.KM.Step.declareNow rep.notFailed.2 (by trivial) layout checks
    · intro _ _ impossible
      cases impossible
    · exact viewOK
  have members := lowered_mutual_members arenas.keys arenas.terms lengths lowered
  have identity (q) (mem : q ∈ built.val) : q.1.identity = none := by
    obtain ⟨_, _, rel⟩ := List.Forall₂.mem_left ready mem
    obtain ⟨⟨_, _, _, _, _, _, none, _⟩, _⟩ := rel
    exact none
  obtain ⟨growth, healthy, viewsEq, rootEq, termEq, namesEq, keysEq, packed, live, marks, identities, lookups⟩ :=
    mutual_definitions_packed_frame entry rep (fun q mem => (members q mem).1) (fun q mem => (members q mem).2)
      identity inserted
  have closed := (mutual_definition_block_facts arenas.keys.tables arenas.terms.store rep.live
    rep.caches.declsClosed rep.caches.literals inner).1
  let extra := values.map (fun v => mutualSingleton (safetyOfRaw safety) u p v)
  have extras : List.Forall₂ (fun q e => RowOK s.t s.env q.1 ∧ e.checked = true) built.val extra := by
    change List.Forall₂ _ _ (values.map _)
    rw [List.forall₂_map_right_iff]
    apply ready.imp
    intro q v related
    obtain ⟨⟨_, _, den, kind, unsafeEq, partialEq, _, _⟩, ty, value, ctx, validated⟩ := related
    have ordinary : plainKind q.1.kind := by rw [kind]; trivial
    have valueClosed (val : U32) (hints : env.Hints) (eq : q.1.kind = .Definition val hints) : ValueClosed s.t val := by
      rw [kind] at eq
      cases eq
      exact value
    have safe (text : Str) (named : arenaCell s.env.names q.1.name.val = some text) (mem : text ∈ reservedTexts) :
        q.1.unsafe_ = false ∧ q.1.«partial» = false := by
      have rowFlag : q.1.unsafe_ = true ∨ q.1.«partial» = true := by rw [unsafeEq, partialEq]; exact flags
      obtain ⟨spelling, shown, _, ordinaryShape⟩ := flagged_validation_name rowFlag validated
      cases Option.some.inj (named.symm.trans shown)
      obtain ⟨_, reservedShape⟩ := reserved_shape_reserved mem
      cases Result.ok_injective (ordinaryShape.symm.trans reservedShape)
    exact ⟨(plain_row_admissible_of_arenas arenas.keys arenas.terms den ordinary ty valueClosed safe).2.2, rfl⟩
  have totals : NameMapTotal s.env := fun text => rep.packed.nameMapFlat.total text trivial
  obtain ⟨caches, jobs⟩ := mutual_definitions_caches_jobs rep.live arenas.terms arenas.keys.tables
    (repM_active_route_total rep inv) totals rep.caches rep.jobs flagged extras inserted closed
  have allChecked : SingletonDefs extra := by
    intro e mem
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, _, _, _, rfl, rfl⟩
  have jobs' : RepJobs before k'.toK g' := by
    have shape : k'.toK = { k.toK with entries := k.toK.entries ++ [entry.toEntry] } := by simp [k', Model.KM.toK]
    rw [shape]
    exact regroup_jobs allChecked rfl jobs
  have modelLayout : Model.RowsOfMutualFlagged k.toK.entries values (safetyOfRaw safety) modelRows := layout
  have postQuot : QuotEqNameM6 k' := by
    intro e mem r atRow q fam equality kind
    rcases List.mem_append.mp mem with old | new
    · exact quot e old r atRow q fam equality kind
    · cases List.mem_singleton.mp new
      change r ∈ modelRows at atRow
      rw [modelLayout.2.2.2.2] at atRow
      obtain ⟨value, atValue, rfl⟩ := List.mem_map.mp atRow
      cases kind
  have rowOrder : List.Forall₂ (DenotesRow s) raws entry.rows := by
    rw [List.forall₂_map_left_iff]
    exact denotedRows
  have definitions (d : env.Decl) (mem : d ∈ raws) : ∃ v hints, d.kind = .Definition v hints := by
    obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem
    obtain ⟨hint, kind⟩ := (members q found).2
    exact ⟨q.2, hint, kind⟩
  have noQuotient (d : env.Decl) (mem : d ∈ raws) (input : parse.Input) (q : Model.QuotKind) (fam eq : Model.Name)
      (den : DenotesKind input d.kind (.quotient q fam eq)) : False := by
    obtain ⟨_, _, kind⟩ := definitions d mem
    rw [kind] at den
    exact den
  have rowLookup (key : U32) (row : env.Decl) :
      rows key = some row ↔ g.rows key = some row ∨ (row ∈ raws ∧ row.name = key) := by
    rw [lookups key row]
    constructor
    · rintro (old | ⟨q, mem, named, keyEq⟩)
      · exact .inl old
      · exact .inr ⟨List.mem_map.mpr ⟨q, mem, named⟩, keyEq⟩
    · rintro (old | ⟨member, keyEq⟩)
      · exact .inl old
      · obtain ⟨q, mem, named⟩ := List.mem_map.mp member
        exact .inr ⟨q, mem, named, keyEq⟩
  obtain ⟨nd, no, rd, ro, count, bound⟩ := rep.views.declarationCounts
  obtain ⟨next, nextCount, length⟩ : ∃ next, mapLen before.env.decls = .ok next ∧
        next.val = k.effectiveRows.length + modelRows.length := by
    have fits := effectiveRows_room_at_fresh_keys rep (Model.KM.allRows_names_nodup inv) unique
      (fun key mem => by obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem; exact (valid q found).1)
      le_rfl rep.packed.bounded.names
      (fun key mem => by obtain ⟨q, found, rfl⟩ := List.mem_map.mp mem; exact (members q found).1.names.1)
    rcases mutual_scan_start arenas.terms arenas.keys.tables flagged inserted with ⟨_, impossible, _⟩ |
      ⟨names0, scope, mid, iter, outcome, _, _, frame, atMembers, insertion, returned⟩
    · cases impossible
    · rcases outcome with ⟨ready⟩ | ⟨⟨res, refused⟩⟩
      · have same := congrArg Prod.snd returned
        change before = ready at same
        subst ready
        obtain ⟨next, nextCount, length⟩ := mutual_insert_decl_count iter mid _ insertion _
          (frame.fields.env.symm ▸ rep.packed.envRows) nd (frame.fields.env.symm ▸ rd)
          (by rwa [count, atMembers, ← List.length_map (f := fun q : env.Decl × U32 => q.1.name)]) before rfl
        have rowLength := denotedRows.length_eq
        rw [atMembers, rowLength] at length
        exact ⟨next, nextCount, by rw [length, count]⟩
      · have impossible := congrArg Prod.fst returned
        change .Ok () = res at impossible
        subst res
        exact (mutual_insert_loop_err _ _ _ _ _ insertion _ rfl).elim
  cases view : k.view with
  | none =>
    have idle := rep.views.viewMatch.1.mpr view
    have noCurrent : before.views.current = none := by rwa [viewsEq]
    have final : out = before := hregInactive noCurrent
    have positive : 0 < modelRows.length := by
      have len := decoded.length_eq
      have fromValues := keyNames.length_eq
      simp only [List.length_map] at fromValues
      have n : 0 < raw.val.length := List.length_pos_iff.mpr nonempty
      have builtLength := denotedRows.length_eq
      omega
    have views : RepViews before k' rows :=
      append_inactive_block_views rep.views rep.packed.envRows arenas.keys inv view
        viewsEq rootEq termEq namesEq keysEq rowFresh
        (rowOrder.imp (fun _ _ den => den.mono growth))
        (fun d mem _ _ _ kind _ => (noQuotient d mem before _ _ _ kind).elim)
        rowLookup (by simp [entry, view]) (by
          cases hr : s.root
          · rfl
          · have active := rootActive hr
            rw [idle] at active
            cases active)
        ⟨next, no, nextCount, viewsEq.symm ▸ ro, length, by omega⟩
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      rep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        obtain ⟨rawRow, rawMem, den⟩ := List.Forall₂.mem_right rowOrder _ hr
        obtain ⟨_, _, hk⟩ := definitions rawRow rawMem
        have hdk := den.kind; rw [hk] at hdk
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · cases rk : r.kind <;> rw [rk] at hdk hf <;> simp [DenotesKind, Model.Kind.isFormer] at hdk hf
        · rw [hc] at hdk; cases hdk
    rw [final]
    exact ⟨k', g', d, rfl, ⟨decoded, rfl⟩, step, growth, postQuot, (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, closed.partialShape, live, views, marks, caches, jobs', identities,
        by simpa [k', Model.KM.toK] using hprefixSafe⟩⟩
  | some v =>
    obtain ⟨ordinal, _, active, _⟩ := rep.views.viewMatch.2.2.1 v view
    have beforeActive : before.views.current = some ordinal := viewsEq.symm ▸ active
    have register : parse.views.Input.register_installed before (alloc.vec.Vec.deref names)
        (alloc.vec.Vec.deref types) = .ok out :=
      hregActive (by rw [beforeActive]; rfl) hallFresh g'.rows packed viewsEq
    have modelFresh (r : Model.Row) (mem : r ∈ entry.rows) : Model.FreshName k.toK.entries r.name := by
      change r ∈ modelRows at mem
      rw [modelLayout.2.2.2.2] at mem
      obtain ⟨value, atValue, rfl⟩ := List.mem_map.mp mem
      exact (modelLayout.2.2.2.1 value atValue).2.1
    have noRecursor (row : env.Decl) (mem : row ∈ raws) :
        ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      obtain ⟨value, hint, kind⟩ := definitions row mem
      intro _ _ _ _ _ _ _ impossible
      rw [kind] at impossible
      cases impossible
    obtain ⟨middle, capture, beforeShape, _, _, _, nameMap, _, _, _⟩ := mutual_definitions_ok
      arenas.terms.store rep.live (fun q mem => ⟨(members q mem).2, (members q mem).1.names.1⟩) inserted
    obtain ⟨sp, cx, gen, captured⟩ := capture
    have rootViewEq : before.root_view = s.root_view := by
      rw [beforeShape, captured]
    have fpEq : before.fingerprints = s.fingerprints := by
      rw [beforeShape, captured]
    have distinct : (alloc.vec.Vec.deref names).val.Nodup := by
      rw [registeredNames]
      simpa only [raws, List.map_map, Function.comp_def] using unique
    have typesEq : (alloc.vec.Vec.deref types).val = [] := (vec_deref_val types).trans noTypes
    have owned : entry.owner = some v.module := by simp [entry, view]
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      rep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        obtain ⟨rawRow, rawMem, den⟩ := List.Forall₂.mem_right rowOrder _ hr
        obtain ⟨_, _, hk⟩ := definitions rawRow rawMem
        have hdk := den.kind; rw [hk] at hdk
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · cases rk : r.kind <;> rw [rk] at hdk hf <;> simp [DenotesKind, Model.Kind.isFormer] at hdk hf
        · rw [hc] at hdk; cases hdk
    obtain ⟨growth, eqRoute, post⟩ :=
      register_checked_block entry rep inv view viewsEq rootEq rootViewEq termEq namesEq keysEq nameMap fpEq
        rowFresh rowOrder rowLookup noQuotient noRecursor
        (fun r mem => maskRow_of_fresh_name inv view (modelFresh r mem).2.1)
        modelFresh rfl owned registeredNames typesEq distinct
        (fun key mem => hscreen key ((vec_deref_val names).symm ▸ mem))
        (fun hr => hroot hr hallFresh) nextCount length register hprefixSafe
        ⟨healthy, packed, closed.partialShape, live, marks, caches, jobs', identities⟩
    exact ⟨k', g', d, rfl, ⟨decoded, rfl⟩, step, growth, postQuot, eqRoute, post⟩

/-! ## Quotient checker readback

The checker finds a family by traversing the declaration's type and testing the installed
constants it encounters. Relate the first successful test to the family in the model signature.
-/

private abbrev FamilyPredicate :=
  quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool

private abbrev FamilySeen :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private def nodeFamily (node : expr_ast.Node) (key : U32) : Prop :=
  ∃ ls, node = .Const key ls

private theorem quotient_family_test {s : parse.Input} {rows : U32 → Option env.Decl} {key : U32}
    {candidate : Option (alloc.sync.Arc env.Decl)} {flag : Bool}
    (table : EnvRows s.env rows)
    (read : memberRow s key = .ok candidate)
    (test : core.option.Option.is_some_and
      (quotient.single_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcDeclBool FamilyPredicate)
      candidate () = .ok flag) :
    flag = true ↔ ∃ d, rows key = some d ∧ d.kind = .Quot "type" := by
  have candidateEq : rows key = candidate := Result.ok_injective ((table.map key).symm.trans read)
  rw [candidateEq]
  cases candidate with
  | none =>
    simp [core.option.Option.is_some_and] at test
    simp [← test]
  | some d =>
    change (quotient.single_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcDeclBool.call_once
      FamilyPredicate () d) = .ok flag at test
    unfold quotient.single_constant.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArcDeclBool.call_once at test
    simp only [lift, bind_ok] at test
    change quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool.call () d.kind = .ok flag at test
    unfold quotient.family.closure.Insts.CoreOpsFunctionFnTupleShared0KindBool.call at test
    cases kind : d.kind <;> simp only [kind] at test ⊢
    all_goals try (cases Result.ok_injective test; simp [kind])
    rename_i tag
    obtain ⟨b, compared, finished⟩ := bind_eq_ok test
    unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at compared
    obtain ⟨encoded, codec, compared⟩ := bind_eq_ok compared
    have readback : tag = "type" ↔ encoded = toStr "type" :=
      (strOfString_eq_toStr codec (lit_fits "type" (by decide))).symm
    by_cases same : encoded = toStr "type"
    · simp [same] at compared
      subst b
      simp only [↓reduceIte] at finished
      cases Result.ok_injective finished
      simp [kind, readback.mpr same]
    · simp [same] at compared
      subst b
      simp only [Bool.false_eq_true, ↓reduceIte] at finished
      cases Result.ok_injective finished
      have neq : tag ≠ "type" := fun h => same (readback.mp h)
      simp [kind, neq]

private def FamilyWalkOK (s : parse.Input) (family : U32) (found : Option U32)
    (seen : FamilySeen) (todo : List U32) : Prop :=
  ∀ e, SetMem seen e →
    ∃ node, termCell s.t.scope e.val = some node ∧
      (nodeFamily node family → found = some family) ∧
      ∀ c ∈ nodeChildren node, SetMem seen c ∨ c ∈ todo

private theorem quotient_family_walk {s : parse.Input} {rows : U32 → Option env.Decl} {family : U32}
    (packed : RepPacked s rows)
    (within : U32 → Prop)
    (closed : ∀ e node, within e → termCell s.t.scope e.val = some node → ∀ c ∈ nodeChildren node, within c)
    (unique : ∀ e n ls, within e → termCell s.t.scope e.val = some (.Const n ls) →
      ((∃ d, rows n = some d ∧ d.kind = .Quot "type") ↔ n = family)) :
    ∀ todo found seen out,
      quotient.single_constant_loop FamilyPredicate todo s () found seen = .ok out →
      (found = none ∨ found = some family) →
      FamilyWalkOK s family found seen todo.val →
      (∀ e ∈ todo.val, within e) →
      out = some family ∨ (found = none ∧
        ∃ done : U32 → Prop,
          (∀ e, SetMem seen e → done e) ∧ (∀ e ∈ todo.val, done e) ∧
          ∀ e, done e → ∃ node, termCell s.t.scope e.val = some node ∧
            ¬ nodeFamily node family ∧ ∀ c ∈ nodeChildren node, done c) := by
  partial_induct quotient.single_constant_loop
  intro loop ih todo found seen out call tracked walk bounded
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  rcases vec_pop_spec popped with ⟨rfl, empty⟩ | ⟨e, rfl, contents⟩
  · have output := Result.ok_injective call
    rcases tracked with none | detected
    · refine .inr ⟨none, SetMem seen, fun _ mem => mem, by simp [empty], ?_⟩
      intro e visited
      obtain ⟨node, read, hits, after⟩ := walk e visited
      refine ⟨node, read, ?_, ?_⟩
      · intro hit
        rw [none] at hits
        cases hits hit
      · intro c mem
        exact (after c mem).resolve_right (by simp [empty])
    · exact .inl (output.symm.trans detected)
  · have withinHead : within e := bounded _ (contents.symm ▸ List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨⟨fresh, seen'⟩, inserted, call⟩ := bind_eq_ok call
    obtain ⟨_, already, relation⟩ := hashset_insert_mem _ _ _ lawfulEq_u32 inserted
    have poppedSeen := (relation e).mpr (.inl rfl)
    have retained (h : U32) (mem : SetMem seen h) : SetMem seen' h := (relation h).mpr (.inr mem)
    have finish (extra : List U32) (next : alloc.vec.Vec U32) (updated : Option U32)
        (nextEq : next.val = rest.val ++ extra)
        (tracked' : updated = none ∨ updated = some family)
        (sameFound : found = some family → updated = some family)
        (atNew : ∃ node, termCell s.t.scope e.val = some node ∧
          (nodeFamily node family → updated = some family) ∧
          (∀ c ∈ extra, c ∈ nodeChildren node) ∧
          ∀ c ∈ nodeChildren node, SetMem seen' c ∨ c ∈ next.val)
        (recur : loop next updated seen' = .ok out) :
        out = some family ∨ (found = none ∧
          ∃ done : U32 → Prop,
            (∀ h, SetMem seen h → done h) ∧ (∀ h ∈ todo.val, done h) ∧
            ∀ h, done h → ∃ node, termCell s.t.scope h.val = some node ∧
              ¬ nodeFamily node family ∧ ∀ c ∈ nodeChildren node, done c) := by
      have prior : FamilyWalkOK s family updated seen' next.val := by
        intro h visited
        rcases (relation h).mp visited with rfl | earlier
        · obtain ⟨node, read, hit, _, children⟩ := atNew
          exact ⟨node, read, hit, children⟩
        · obtain ⟨node, read, hit, children⟩ := walk h earlier
          refine ⟨node, read, fun atFamily => sameFound (hit atFamily), ?_⟩
          intro c child
          rcases children c child with visited | pending
          · exact .inl (retained c visited)
          · rw [contents] at pending
            rcases List.mem_append.mp pending with prior | justPopped
            · exact .inr (nextEq.symm ▸ List.mem_append_left _ prior)
            · exact .inl (List.mem_singleton.mp justPopped ▸ poppedSeen)
      have withinNext : ∀ c ∈ next.val, within c := by
        intro c mem
        rw [nextEq] at mem
        rcases List.mem_append.mp mem with pending | pushed
        · exact bounded _ (contents.symm ▸ List.mem_append_left _ pending)
        · obtain ⟨node, read, _, children, _⟩ := atNew
          exact closed _ node withinHead read c (children c pushed)
      rcases ih next updated seen' out recur tracked' prior withinNext with done | ⟨miss, closure, seenAll, nextAll, closed⟩
      · exact .inl done
      · have old : found = none := by
          refine tracked.resolve_right ?_
          intro was
          rw [sameFound was] at miss
          cases miss
        refine .inr ⟨old, closure, fun h mem => seenAll h (retained h mem), ?_, closed⟩
        intro h mem
        rw [contents] at mem
        rcases List.mem_append.mp mem with pending | wasPopped
        · exact nextAll h (nextEq.symm ▸ List.mem_append_left _ pending)
        · exact seenAll h (List.mem_singleton.mp wasPopped ▸ poppedSeen)
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    cases decision : fresh
    · simp only [decision, Bool.false_eq_true, ↓reduceIte] at call
      apply finish (List.nil : List U32) rest found (by simp) tracked id ?_ call
      obtain ⟨node, read, hit, children⟩ := walk e (already decision)
      refine ⟨node, read, hit, by simp, ?_⟩
      intro c child
      rcases children c child with visited | pending
      · exact .inl (retained c visited)
      · rw [contents] at pending
        rcases List.mem_append.mp pending with prior | justPopped
        · exact .inr prior
        · have eq : c = e := List.mem_singleton.mp justPopped
          exact .inl (eq.symm ▸ poppedSeen)
    · simp only [decision, ↓reduceIte] at call
      obtain ⟨store, deref, call⟩ := bind_eq_ok call
      have actualStore : store = s.t.scope := (Result.ok_injective deref).symm
      subst store
      obtain ⟨view, atView, call⟩ := bind_eq_ok call
      have stored : e.val < termLen s.t.scope := by
        have run := atView
        unfold scope_backend.Storage.view_node at run
        simp only [lift, bind_ok] at run
        obtain ⟨p, read, _⟩ := bind_eq_ok run
        have hc := packed.terms.phys.store.terms.store.packed.arenaCell_of_packed_uncached read
        rw [cast_usize_val] at hc
        exact packed.terms.phys.store.terms.store.packed.some_lt hc
      obtain ⟨raw, decoded⟩ := packed.terms.phys.store.terms.decodes e stored
      obtain ⟨node, cell⟩ : ∃ node, termCell s.t.scope e.val = some node := by
        cases decoded <;> exact ⟨_, ‹_›⟩
      have decoded := view_node_cell packed.terms.phys.store.terms.store.packed
        packed.terms.phys.store.terms.store.extra atView cell
      cases view
      case Const n ls =>
        obtain ⟨_, _, us, _, _, _, rfl, _⟩ := decoded
        obtain ⟨selection, selected, call⟩ := bind_eq_ok call
        obtain ⟨map, mapAt, selected⟩ := bind_eq_ok selected
        unfold env.Environment.impl.decls at mapAt
        cases Result.ok_injective mapAt
        obtain ⟨candidate, lookedUp, selected⟩ := bind_eq_ok selected
        obtain ⟨settledDecls, test, selected⟩ := bind_eq_ok selected
        have hit := (quotient_family_test packed.envRows lookedUp test).trans (unique e n us withinHead cell)
        cases settledDecls with
        | false =>
          have different : n ≠ family := fun same => Bool.noConfusion (hit.mpr same)
          simp only [Bool.false_eq_true, ↓reduceIte] at selected
          cases Result.ok_injective selected
          simp only [bind_ok] at call
          apply finish (List.nil : List U32) rest found (by simp) tracked id ?_ call
          refine ⟨.Const n us, cell, ?_, by simp, by simp [nodeChildren]⟩
          rintro ⟨_, eq⟩
          exact (different (expr_ast.Node.Const.inj eq).1).elim
        | true =>
          have same := hit.mp rfl
          subst n
          simp only [↓reduceIte] at selected
          obtain ⟨conflict, conflictAt, selected⟩ := bind_eq_ok selected
          have noConflict : conflict = false := by
            rcases tracked with rfl | rfl
            · exact (Result.ok_injective conflictAt).symm
            · change Result.ok (family != family) = .ok conflict at conflictAt
              simpa using (Result.ok_injective conflictAt).symm
          rw [noConflict] at selected
          simp only [Bool.false_eq_true, ↓reduceIte] at selected
          cases Result.ok_injective selected
          simp only [bind_ok] at call
          exact finish (List.nil : List U32) rest (some family) (by simp) (.inr rfl) (fun _ => rfl)
            ⟨.Const family us, cell, fun _ => rfl, by simp, by simp [nodeChildren]⟩ call
      case App a b | Lam a b | Pi a b =>
        subst node
        obtain ⟨shape, tagged, call⟩ := bind_eq_ok call
        cases Result.ok_injective tagged
        obtain ⟨returned, pushed, call⟩ := bind_eq_ok call
        obtain ⟨todoA, pushA, pushed⟩ := bind_eq_ok pushed
        obtain ⟨todoB, pushB, pushed⟩ := bind_eq_ok pushed
        cases Result.ok_injective pushed
        simp only at call
        have order : todoB.val = rest.val ++ [a, b] := by
          rw [Layered.Check.vec_push_val pushB, Layered.Check.vec_push_val pushA, List.append_assoc]
          rfl
        apply finish [a, b] todoB found order tracked id ?_ call
        refine ⟨_, cell, by simp [nodeFamily], (fun _ mem => mem), ?_⟩
        intro c mem
        exact .inr (order.symm ▸ List.mem_append_right _ mem)
      case Let a b c =>
        subst node
        obtain ⟨returned, moved, call⟩ := bind_eq_ok call
        obtain ⟨todoA, pushA, moved⟩ := bind_eq_ok moved
        obtain ⟨todoB, pushB, moved⟩ := bind_eq_ok moved
        obtain ⟨todoC, pushC, moved⟩ := bind_eq_ok moved
        cases Result.ok_injective moved
        simp only [bind_ok] at call
        have order : todoC.val = rest.val ++ [a, b, c] := by
          rw [Layered.Check.vec_push_val pushC, Layered.Check.vec_push_val pushB, Layered.Check.vec_push_val pushA]
          simp [List.append_assoc]
        apply finish [a, b, c] todoC found order tracked id ?_ call
        refine ⟨_, cell, by simp [nodeFamily], (fun _ mem => mem), ?_⟩
        intro h mem
        exact .inr (order.symm ▸ List.mem_append_right _ mem)
      case Proj n i a =>
        subst node
        obtain ⟨returned, moved, call⟩ := bind_eq_ok call
        obtain ⟨todoA, pushA, moved⟩ := bind_eq_ok moved
        cases Result.ok_injective moved
        simp only [bind_ok] at call
        have order := Layered.Check.vec_push_val pushA
        apply finish (List.singleton a) todoA found order tracked id ?_ call
        refine ⟨_, cell, by simp [nodeFamily], (fun _ mem => mem), ?_⟩
        intro h mem
        exact .inr (order.symm ▸ List.mem_append_right _ mem)
      case Nat | Str =>
        obtain ⟨_, rfl⟩ := decoded
        simp only [bind_ok] at call
        exact finish (List.nil : List U32) rest found (by simp) tracked id
          ⟨_, cell, by simp [nodeFamily], by simp, by simp [nodeChildren]⟩ call
      all_goals
        subst node
        simp only [bind_ok] at call
        exact finish (List.nil : List U32) rest found (by simp) tracked id
          ⟨_, cell, by simp [nodeFamily], by simp, by simp [nodeChildren]⟩ call

private theorem quotient_family_readback {s : parse.Input} {rows : U32 → Option env.Decl}
    {d : env.Decl} {family : U32} {out : Option U32} {tm : Model.Term} {tag : String}
    (packed : RepPacked s rows)
    (unique : ∀ n, ConstReach (termCell s.t.scope) d.ty n →
      ((∃ d, rows n = some d ∧ d.kind = .Quot "type") ↔ n = family))
    (rawKind : d.kind = .Quot tag) (member : tag ≠ "type")
    (denoted : DenotesTerm s d.ty tm) (fragment : QuotientSignature tm)
    (inType : ConstReach (termCell s.t.scope) d.ty family)
    (call : quotient.family s d = .ok out) :
    out = some family := by
  unfold quotient.family at call
  simp only [rawKind] at call
  obtain ⟨isType, checked, call⟩ := bind_eq_ok call
  have asMember : isType = false := by
    unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at checked
    obtain ⟨encoded, codec, checked⟩ := bind_eq_ok checked
    have ne : encoded ≠ toStr "type" := fun h =>
      member ((strOfString_eq_toStr codec (lit_fits "type" (by decide))).mp h)
    simpa [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, ne] using (Result.ok_injective checked).symm
  rw [asMember] at call
  simp only [Bool.false_eq_true, ↓reduceIte] at call
  unfold quotient.single_constant at call
  simp only [lift, bind_ok] at call
  obtain ⟨seen, initialized, call⟩ := bind_eq_ok call
  have empty : ∀ h, ¬ SetMem seen h := by
    obtain ⟨set, created, empty⟩ := Leap.Refinement.Models.hashSet_default_spec
      (T := U32) rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (by rfl)
    cases Result.ok_injective (initialized.symm.trans created)
    intro h mem
    apply empty h
    simpa [SetMem, Leap.Refinement.Models.hashSetMem, KernelModel.FiniteMap.lookup, List.find?_isSome] using mem
  let within := fun e => ∀ n, ConstReach (termCell s.t.scope) e n →
    ConstReach (termCell s.t.scope) d.ty n
  have closedWithin : ∀ e node, within e → termCell s.t.scope e.val = some node →
      ∀ c ∈ nodeChildren node, within c := by
    intro e node allowed cell c child n hit
    exact allowed n (.child cell child hit)
  have uniqueWithin : ∀ e n ls, within e → termCell s.t.scope e.val = some (.Const n ls) →
      ((∃ d, rows n = some d ∧ d.kind = .Quot "type") ↔ n = family) := by
    intro e n ls allowed cell
    exact unique n (allowed n (.here cell (by simp [nodeConsts])))
  rcases quotient_family_walk packed within closedWithin uniqueWithin _ none seen out call (.inl rfl)
      (fun h seen => (empty h seen).elim) (by intro e mem; rw [List.mem_singleton.mp mem]; exact fun _ h => h)
    with yes | ⟨_, closed, _, start, step⟩
  · exact yes
  have root : closed d.ty := start _ (List.mem_singleton_self _)
  have impossible {e} (reaches : ConstReach (termCell s.t.scope) e family) :
      ∀ sub, DenotesTerm s e sub → QuotientSignature sub → closed e → False := by
    clear uniqueWithin unique inType
    induction reaches with
    | here cell mem =>
      intro eTm den good visited
      obtain ⟨node, read, notHit, _⟩ := step _ visited
      rw [cell] at read
      cases Option.some.inj read
      cases den <;> simp only [QuotientSignature] at good
      all_goals
        rename_i found
        rw [cell] at found
        cases Option.some.inj found
        simp [nodeConsts] at mem
      exact notHit ⟨_, by rw [mem]⟩
    | child cell member below ih =>
      intro eTm den good visited
      obtain ⟨node, read, _, children⟩ := step _ visited
      rw [cell] at read
      cases Option.some.inj read
      obtain ⟨sub, subDen, subGood⟩ := quotient_signature_child den good cell member
      exact ih step sub subDen subGood (children _ member)
  exact (impossible inType tm denoted fragment root).elim

private def quotientTag : Model.QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

private theorem quotient_wire_tag (q : Model.QuotKind) :
    strToUTF8? (toStr (quotientTag q)) = some (quotientTag q) := by
  cases q <;> exact quotient_ascii_decode (by decide) (by decide)

private theorem quotient_kind_readback {tag : String} {q : Model.QuotKind}
    (read : quotKindOfStr? tag = some q) : tag = quotientTag q := by
  by_cases ty : tag = "type"
  · subst tag
    cases Option.some.inj read
    rfl
  by_cases ct : tag = "ctor"
  · subst tag
    cases Option.some.inj read
    rfl
  by_cases lf : tag = "lift"
  · subst tag
    cases Option.some.inj read
    rfl
  by_cases ind : tag = "ind"
  · subst tag
    cases Option.some.inj read
    rfl
  simp [quotKindOfStr?] at read

private theorem quotient_row_schema {before : List Model.Entry} {d : Model.Decl} {rs : List Model.Row} (h : Model.RowsOf before d rs)
    {r : Model.Row} {qk : Model.QuotKind} {fam eqName : Model.Name} (hr : r ∈ rs)
    (hk : r.kind = .quotient qk fam eqName) :
    (qk = .type → fam = r.name) ∧
    ∃ mk, r.params.length = Model.quotArity qk ∧
      r.type = Model.canonicalQuotTypeAt qk fam mk eqName r.params ∧
      Model.HasCanonicalEqAt eqName (Model.logical before) ∧
      (qk = .ind → ∃ ctor ∈ Model.logical before,
        ctor.name = mk ∧ ctor.kind = .quotient .ctor fam eqName) ∧
      (qk ≠ .type → ∃ family ∈ Model.logical before,
        family.name = fam ∧ family.kind = .quotient .type fam eqName) := by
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
    obtain ⟨fam', mk', eq', arity, _, _, _, canonicalEq, _, self, family, ctor, schema, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    simp only [Model.Kind.quotient.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    exact ⟨self, mk', arity, schema, canonicalEq, ctor, fun member => (family member).1⟩
  | «inductive» np types => exact absurd hk (Model.BlockRows.not_quotient h r hr qk fam eqName)
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hr
    cases hk

private theorem quotient_type_mentions_family {q : Model.QuotKind} {fam mk eq : Model.Name}
    {params : List Model.Name} (member : q ≠ .type) (arity : params.length = Model.quotArity q) :
    fam ∈ (Model.canonicalQuotTypeAt q fam mk eq params).mentions := by
  cases params with
  | nil => cases q <;> simp [Model.quotArity] at arity
  | cons u tail =>
    cases tail with
    | nil =>
      cases q <;> simp_all [Model.quotArity, Model.canonicalQuotTypeAt, Model.Term.mentions]
    | cons v tail =>
      cases tail with
      | nil =>
        cases q <;> simp_all [Model.quotArity, Model.canonicalQuotTypeAt, Model.Term.mentions]
      | cons w tail =>
        cases q <;> simp [Model.quotArity] at arity

private def exportedQuotientKind : Model.QuotKind → Metalean.Export.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

private theorem quotient_name_from_primitive {s : parse.Input} {key : U32}
    {q : Model.QuotKind} {spelling : Str}
    (keys : NameKeysOK s.env)
    (prim : quotient.primitive_name (toStr (quotientTag q)) = .ok (.Ok spelling))
    (read : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names (UScalar.cast .Usize key) = .ok spelling) :
    DenotesName s key (Model.quotName q) := by
  have tagInj : ∀ {a b : Model.QuotKind}, toStr (quotientTag a) = toStr (quotientTag b) → a = b := by
    intro a b same
    have contents := Option.some.inj ((quotient_wire_tag a).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag b)))
    cases a <;> cases b <;> simp [quotientTag] at contents ⊢
  have ct : toStr "ctor" ≠ toStr "type" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ctor) (b := .type) h)
  have lt : toStr "lift" ≠ toStr "type" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .lift) (b := .type) h)
  have it : toStr "ind" ≠ toStr "type" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ind) (b := .type) h)
  have lc : toStr "lift" ≠ toStr "ctor" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .lift) (b := .ctor) h)
  have ic : toStr "ind" ≠ toStr "ctor" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ind) (b := .ctor) h)
  have il : toStr "ind" ≠ toStr "lift" := fun h =>
    Model.QuotKind.noConfusion (tagInj (a := .ind) (b := .lift) h)
  have actual : quotient.primitive_name (toStr (quotientTag q)) =
      .ok (.Ok (toStr (quotientDisplayText (exportedQuotientKind q)))) := by
    cases q <;> simp only [quotientTag, exportedQuotientKind, quotient.primitive_name, quotientDisplayText,
      Str.Insts.CoreCmpPartialEqStr.eq, bind_ok, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ct, lt, it, lc, ic, il]
  have text := core.result.Result.Ok.inj (Result.ok_injective (prim.symm.trans actual))
  have atCell := arenaCell_of_index read
  rw [cast_usize_val, text] at atCell
  cases q <;> exact quotient_display_denotes keys.tables _ atCell

private theorem quotient_prerequisites_nonroot_member {s beforeFamily afterFamily afterCtor afterEq : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {q : Model.QuotKind}
    {raw : env.Decl} {family ctor eq : U32}
    (rep : RepM s k g ctr) (nonRoot : s.root = false) (member : q ≠ .type)
    (first : beforeFamily = s)
    (familyStage : ((toStr (quotientTag q) = toStr "type" ∧ family = raw.name ∧ afterFamily = beforeFamily) ∨
      (toStr (quotientTag q) ≠ toStr "type" ∧ quotient.prerequisite beforeFamily (toStr "Quot") = .ok (family, afterFamily))))
    (ctorStage : quotient.prerequisite afterFamily (toStr "Quot.mk") = .ok (ctor, afterCtor))
    (eqStage : quotient.prerequisite afterCtor (toStr "Eq") = .ok (eq, afterEq)) :
    RepM afterEq k g ctr ∧ ArenasExtend s afterEq ∧
    DenotesName afterEq family `Quot ∧ DenotesName afterEq ctor `Quot.mk ∧ DenotesName afterEq eq `Eq ∧
    afterEq = { s with env := afterEq.env } ∧ DeclsKept s.env afterEq.env := by
  subst beforeFamily
  have notType : toStr (quotientTag q) ≠ toStr "type" := by
    intro same
    have contents := (quotient_wire_tag q).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag .type))
    cases q <;> simp [quotientTag] at contents member ⊢
  obtain ⟨_, familyStage⟩ := familyStage.resolve_left (fun h => notType h.1)
  obtain ⟨familyRep, familyGrow, familyDen, familyShape, familyKept⟩ :=
    quotient_prerequisite_exact rep nonRoot (.inr (.inl ⟨rfl, show `Quot = `Quot from rfl⟩)) familyStage
  obtain ⟨ctorRep, ctorGrow, ctorDen, ctorShape, ctorKept⟩ :=
    quotient_prerequisite_exact familyRep (by rw [familyShape]; exact nonRoot)
      (.inr (.inr ⟨rfl, show `Quot.mk = `Quot.mk from rfl⟩)) ctorStage
  obtain ⟨eqRep, eqGrow, eqDen, eqShape, eqKept⟩ :=
    quotient_prerequisite_exact ctorRep (by rw [ctorShape, familyShape]; exact nonRoot)
      (.inl ⟨rfl, show `Eq = `Eq from rfl⟩) eqStage
  exact ⟨eqRep, familyGrow.trans (ctorGrow.trans eqGrow), familyDen.mono (ctorGrow.trans eqGrow),
    ctorDen.mono eqGrow, eqDen, by rw [eqShape, ctorShape, familyShape],
    (familyKept.trans ctorKept).trans eqKept⟩

private theorem nonroot_installed_quotient {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : env.Decl} {key : U32}
    {q : Model.QuotKind} {nm : Model.Name}
    (rep : RepM s k g ctr) (quot : QuotEqNameM6 k) (nonRoot : k.isRoot = false)
    (read : g.rows key = some raw) (named : DenotesName s key nm)
    (tag : raw.kind = .Quot (quotientTag q))
    (safe : raw.unsafe_ = false) (total : raw.«partial» = false) :
    ∃ r ∈ Model.logical k.toK.entries, r.name = nm ∧ r.kind = .quotient q `Quot `Eq ∧
      DenotesRow s raw r := by
  obtain ⟨_, member, denoted⟩ := rep.views.effectiveBackward key raw read
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  unfold Model.maskRow at denoted
  split at denoted
  · have impossible := denoted.unsafeEq
    simp [safe] at impossible
  · have names := (rep.packed.envRows.names key raw read ▸ denoted.name).functional named
    have form : ∃ fam eq, old.kind = .quotient q fam eq := by
      have meaning := denoted.kind
      rw [tag] at meaning
      cases kind : old.kind <;> rw [kind] at meaning <;> try exact meaning.elim
      rename_i actual fam eq
      have same : q = actual := by
        have rel : quotKindOfStr? (quotientTag q) = some actual := meaning
        have tagged : quotKindOfStr? (quotientTag q) = some q := by cases q <;> rfl
        exact Option.some.inj (tagged.symm.trans rel)
      exact ⟨fam, eq, by rw [same]⟩
    obtain ⟨fam, eq, kind⟩ := form
    have inM := oldMember
    rw [Model.allRows_toK] at inM
    obtain ⟨e, inModel, inRow⟩ := List.mem_flatMap.mp inM
    obtain ⟨rfl, rfl⟩ : fam = `Quot ∧ eq = `Eq := by
      simpa only [nonRoot, Bool.false_eq_true, ↓reduceIte] using quot e inModel old inRow q fam eq kind
    exact ⟨old, List.mem_filter.mpr ⟨oldMember, by simp [← denoted.unsafeEq, ← denoted.partialEq, safe, total]⟩,
      names, kind, denoted⟩

private theorem visible_of_dependency_check {s : parse.Input} {h : U32}
    (call : parse.views.Input.check_dependency_visibility s h = .ok (.Ok ())) :
    s.views.visible h = .ok true := by
  unfold parse.views.Input.check_dependency_visibility at call
  obtain ⟨b, seen, outcome⟩ := bind_eq_ok call
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at outcome
    obtain ⟨_, _, outcome⟩ := bind_eq_ok outcome
    cases Result.ok_injective outcome
  · exact seen

private theorem model_quotient_dependency {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {key : U32} {nm : Model.Name}
    (rep : RepM s k g ctr) (named : DenotesName s key nm)
    (existsRow : nm ∈ (Model.allRows k.toK.entries).map Model.Row.name)
    (visible : s.views.visible key = .ok true) :
    nm ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k nm := by
  obtain ⟨r, mem, isName⟩ := List.mem_map.mp existsRow
  have effective : Model.maskRow k.masked r ∈ k.effectiveRows := List.mem_map_of_mem mem
  obtain ⟨h, raw, found, den⟩ := rep.views.effectiveForward _ effective
  have namePreserved : (Model.maskRow k.masked r).name = r.name := by
    unfold Model.maskRow
    split <;> rfl
  have same := DenotesName.inj rep.packed.keys.keys named
    ((namePreserved.trans isName) ▸ (rep.packed.envRows.names h raw found ▸ den.name))
  have installed : (g.rows key).isSome := Option.isSome_iff_exists.mpr ⟨raw, same.symm ▸ found⟩
  exact ⟨existsRow, (rep.views.viewMatch.2.2.2 _ _ installed named).mp visible⟩

private theorem nonroot_quotient_family_owner {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {key : U32} {raw : env.Decl} {r : Model.Row}
    (rep : RepM s k g ctr) (read : g.rows key = some raw) (denoted : DenotesRow s raw r)
    (owner : s.views.owners.owner key = .ok s.views.current) :
    k.ownerOf r.name = k.view.map (·.module) := by
  obtain ⟨o, oAt, missing, source⟩ := rep.views.ownersMatch.2 key raw r read denoted
  have same : o = s.views.current := Result.ok_injective (oAt.symm.trans owner)
  cases view : k.view with
  | none =>
    have current := rep.views.viewMatch.1.mpr view
    exact missing.mp (same.trans current)
  | some v =>
    obtain ⟨ord, idx, current, moduleAt, mapped, incl, _⟩ := rep.views.viewMatch.2.2.1 v view
    obtain ⟨otherIdx, otherMap, otherModule⟩ := source _ (same.trans current)
    have exactIndex : otherIdx = idx :=
      ((rep.views.registryMatch.2.2.2.2.2.2.1 otherIdx idx ord ord otherMap mapped).1).mp rfl
    subst otherIdx
    exact otherModule.trans (congrArg some moduleAt)

private theorem quotient_member_checked_nonroot {cfg : limits.Config} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = false) (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot (quotientTag q))
    (call : quotientDeclareAt cfg s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    ∃ checked, RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧ sig.name = Model.quotName q ∧
      TermClosed checked.t d.ty ∧ sig.params.length = Model.quotArity q ∧
      Model.HasCanonicalEqAt `Eq (Model.logical k.toK.entries) ∧ Model.Visible k `Eq ∧
      sig.type = Model.canonicalQuotTypeAt q `Quot `Quot.mk `Eq sig.params ∧
      (∃ r ∈ Model.logical k.toK.entries, r.name = `Quot ∧ r.kind = .quotient .type `Quot `Eq) ∧
      Model.Visible k `Quot ∧ k.ownerOf `Quot = k.view.map (·.module) ∧
      (q = .ind → (∃ r ∈ Model.logical k.toK.entries, r.name = `Quot.mk ∧ r.kind = .quotient .ctor `Quot `Eq)
        ∧ Model.Visible k `Quot.mk) ∧
      (∃ family familyRaw, DenotesName checked family `Quot ∧ g.rows family = some familyRaw ∧
        familyRaw.kind = .Quot "type" ∧
        parse.views.Input.check_quotient_member checked family (toStr (quotientTag q)) d.name = .ok (.Ok ())) ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, family, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, familyStage, nameMk, visibleFamily, visibleMk, nameEq,
    visibleEq, _, _, primitive, memberCheck, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨firstEq, shownEq⟩ : first = s ∧ shown = d.name := by
    rcases displayed with ⟨_, same, named⟩ | ⟨isRoot, _⟩
    · exact ⟨same, named⟩
    · rw [root] at isRoot
      cases isRoot
  subst first
  subst shown
  have canonicalName := denoted.1.functional (quotient_name_from_primitive rep.packed.keys.keys primName text)
  have notType : toStr (quotientTag q) ≠ toStr "type" := by
    intro same
    have contents := (quotient_wire_tag q).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag .type))
    cases q <;> simp [quotientTag] at contents isMember ⊢
  obtain ⟨_, nameFamily⟩ := familyStage.resolve_left (fun h => notType h.1)
  have memberAt := memberCheck notType
  obtain ⟨eqRep, namesGrow, familyDen, mkDen, eqDen, eqShape, kept⟩ :=
    quotient_prerequisites_nonroot_member rep root isMember rfl familyStage nameMk nameEq
  obtain ⟨familyEnv, _, selectedShape⟩ := quotient_prerequisite_nonroot root nameFamily
  obtain ⟨ctorEnv, _, ctorShape⟩ := quotient_prerequisite_nonroot
    (inp := selected) (by rw [selectedShape]; exact root) nameMk
  have ctorNonroot : atMk.root = false := by rw [ctorShape, selectedShape]; exact root
  have sigAt := denoted.mono namesGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind
    (by cases q <;> decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have sound : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have tagEq := quotient_wire_tag q
  have facts := quotient_check_primitive_facts (qk := q) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    sound inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ familyDen mkDen
    (by rintro _ ⟨⟩; exact bound eqDen) tagEq primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq `Eq rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound familyDen) (bound mkDen) (bound eqDen) primitive
  have eqInstalled : `Eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, same, _⟩ := canonicalEq
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, same⟩
  have eqVis : Model.Visible k `Eq :=
    (model_quotient_dependency eqRep eqDen eqInstalled (visible_of_dependency_check visibleEq)).2
  obtain ⟨requiredFamily, requiredMk⟩ := quotient_primitive_prerequisites eqRep.packed.envRows primitive
  obtain ⟨rawFamily, familyAt, rawFamilyKind, familySafe, familyTotal⟩ := requiredFamily notType
  have nonRoot : k.isRoot = false := eqRep.views.rootEq ▸ (by rw [eqShape]; exact root)
  obtain ⟨modelFamily, inFamily, familyName, familyKind, familyRow⟩ :=
    nonroot_installed_quotient (q := .type) eqRep quot nonRoot familyAt familyDen rawFamilyKind familySafe familyTotal
  have shape := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [shape, eqShape]
  have atMkEq : atEq.views = atMk.views := by
    obtain ⟨_, _, atEqShape⟩ := quotient_prerequisite_nonroot (inp := atMk)
      ctorNonroot nameEq
    rw [atEqShape]
  have familyVisible := visible_of_dependency_check (visibleFamily notType)
  rw [← atMkEq] at familyVisible
  have familyVis : Model.Visible k `Quot :=
    (eqRep.views.viewMatch.2.2.2 family `Quot (Option.isSome_iff_exists.mpr ⟨_, familyAt⟩) familyDen).mp familyVisible
  have familyOwner : k.ownerOf `Quot = k.view.map (·.module) := by
    rw [← familyName]
    have owner := (check_quotient_member_ok memberAt).1
    rw [shape] at owner
    exact nonroot_quotient_family_owner eqRep familyAt familyRow owner
  have mkFacts (ind : q = .ind) :
      (∃ r ∈ Model.logical k.toK.entries, r.name = `Quot.mk ∧
        r.kind = .quotient .ctor `Quot `Eq) ∧ Model.Visible k `Quot.mk := by
    have tag : toStr (quotientTag q) = toStr "lift" ∨ toStr (quotientTag q) = toStr "ind" :=
      .inr (by rw [ind]; rfl)
    obtain ⟨raw, atRow, isCtor, safe, total⟩ := requiredMk tag
    obtain ⟨r, mem, ctorName, ctorKind, _⟩ := nonroot_installed_quotient (q := .ctor) eqRep quot nonRoot atRow mkDen isCtor safe total
    have visible := visible_of_dependency_check (visibleMk tag)
    rw [← atMkEq] at visible
    exact ⟨⟨r, mem, ctorName, ctorKind⟩, (eqRep.views.viewMatch.2.2.2 mk `Quot.mk
      (Option.isSome_iff_exists.mpr ⟨raw, atRow⟩) mkDen).mp visible⟩
  have grown := namesGrow.trans checkGrow
  have declsEq : checked.env.decls = s.env.decls := (congrArg (·.env.decls) shape).trans kept.1
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := (check_closed_ok rep.packed.terms.phys.store closed).toTermClosed
  exact ⟨checked, checkedRep, grown, viewEq, declsEq, denoted.mono grown, canonicalName,
    termClosed_mono tyClosed grown.2.2.1, arity, canonicalEq, eqVis, schema,
    ⟨modelFamily, inFamily, familyName, familyKind⟩, familyVis, familyOwner, mkFacts,
    ⟨family, rawFamily, familyDen.mono checkGrow, familyAt, rawFamilyKind, memberAt⟩, final⟩

private theorem quotient_member_model_step {blake3 : List UInt8 → Model.Digest}
    {k : Model.KM} {sig : Model.Signature} {q : Model.QuotKind}
    (member : q ≠ .type)
    (healthy : k.failed = false)
    (rootView : k.isRoot = true → k.view.isSome)
    (named : sig.name = Model.quotName q)
    (arity : sig.params.length = Model.quotArity q) (distinct : sig.params.Nodup)
    (fresh : Model.FreshName k.toK.entries sig.name)
    (canonicalEq : Model.HasCanonicalEqAt `Eq (Model.logical k.toK.entries))
    (eqVisible : Model.Visible k `Eq)
    (schema : sig.type = Model.canonicalQuotTypeAt q `Quot `Quot.mk `Eq sig.params)
    (family : ∃ r ∈ Model.logical k.toK.entries, r.name = `Quot ∧ r.kind = .quotient .type `Quot `Eq)
    (familyVisible : Model.Visible k `Quot)
    (familyOwner : k.ownerOf `Quot = k.view.map (·.module))
    (ctor : q = .ind → (∃ r ∈ Model.logical k.toK.entries,
      r.name = `Quot.mk ∧ r.kind = .quotient .ctor `Quot `Eq) ∧ Model.Visible k `Quot.mk)
    (excluded : ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq, old.kind = .quotient q `Quot eq) :
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q `Quot `Eq, false, false⟩
    let entry : Model.MEntry := ⟨⟨.quotient sig q, [row], true, []⟩, k.view.map (·.module), false⟩
    Model.KM.Step blake3 k (.session (.declare (.quotient sig q))) .ok
      { k with entries := k.entries ++ [entry] } := by
  intro row entry
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) row := by
    cases q <;> simp [row, named, Model.quotName, Model.ReservedOK] at member ⊢
  have layout : Model.RowsOfQuot k.toK.entries sig q (List.singleton row) :=
    ⟨`Quot, `Quot.mk, `Eq, arity, distinct, fresh, reserved, canonicalEq, fun _ => ⟨named, rfl, rfl⟩,
      (fun impossible => (member impossible).elim), (fun _ => ⟨family, excluded⟩),
      (fun ind => (ctor ind).1), schema, rfl⟩
  have eqInstalled : `Eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨eqRow, _, mem, _, same, _⟩ := canonicalEq
    exact List.mem_map.mpr ⟨eqRow, (List.mem_filter.mp mem).1, same⟩
  have familyInstalled : `Quot ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named, _⟩ := family
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩
  have ctorInstalled (ind : q = .ind) : `Quot.mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧
      Model.Visible k `Quot.mk := by
    obtain ⟨⟨r, mem, named, _⟩, seen⟩ := ctor ind
    exact ⟨List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩, seen⟩
  have checks := quotient_rows_checks (sp := []) layout
  apply Model.KM.Step.declareNow healthy (by trivial)
    (show Model.RowsOf k.toK.entries (.quotient sig q) (List.singleton row) from layout) checks
  · intro _ _ impossible
    cases impossible
  · exact quotient_declare_view rootView schema (fun impossible => (member impossible).elim)
      (fun _ => familyOwner) (fun _ => ⟨familyInstalled, familyVisible⟩) ctorInstalled ⟨eqInstalled, eqVisible⟩

private theorem quotient_family_row_matches {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : env.Decl} {key : U32}
    {old : Model.Row}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (logical : old ∈ Model.logical k.toK.entries) (named : DenotesName s key old.name)
    (hit : g.rows key = some raw) : DenotesRow s raw old := by
  have effective := logical
  rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
  obtain ⟨h, r, found, related⟩ := rep.views.effectiveForward old (List.mem_filter.mp effective).1
  have same := DenotesName.inj rep.packed.keys.keys named (rep.packed.envRows.names h r found ▸ related.name)
  subst h
  cases Option.some.inj (hit.symm.trans found)
  exact related

private theorem quotient_member_family_readback {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw familyRaw : env.Decl} {family : U32}
    {r : Model.Row} {q : Model.QuotKind} {fam eq : Model.Name} {out : Option U32}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (familyName : DenotesName s family fam)
    (familyRead : g.rows family = some familyRaw) (familyTag : familyRaw.kind = .Quot "type")
    (logical : r ∈ Model.logical k.toK.entries)
    (denotes : DenotesRow s raw r) (kind : r.kind = .quotient q fam eq)
    (member : q ≠ .type)
    (read : quotient.family s raw = .ok out) :
    out = some family := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK logical
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  have layout := inv.base.rows i _ (Model.KM.toK_getElem? atEntry)
  obtain ⟨mk, arity, schema, canonicalEq, constructor, _⟩ := (quotient_row_schema layout inEntry kind).2
  have rawKind : raw.kind = .Quot (quotientTag q) := by
    have read := denotes.kind
    rw [kind] at read
    cases t : raw.kind <;> rw [t] at read <;> try exact read.elim
    exact congrArg env.Kind.Quot (quotient_kind_readback read)
  have notType : quotientTag q ≠ "type" := by cases q <;> simp_all [quotientTag]
  have fragment : QuotientSignature r.type :=
    schema.symm ▸ quotient_signature_fragment q fam mk eq r.params
  have mentions : fam ∈ r.type.mentions := schema.symm ▸ quotient_type_mentions_family member arity
  obtain ⟨h, nameAt, hit⟩ := denotes_mentions_reach denotes.type mentions
  have same := DenotesName.inj rep.packed.keys.keys nameAt familyName
  apply quotient_family_readback rep.packed ?_ rawKind notType denotes.type fragment (same ▸ hit) read
  intro n reach
  refine ⟨?_, fun equal => equal.symm ▸ ⟨familyRaw, familyRead, familyTag⟩⟩
  rintro ⟨candidate, atKey, tagged⟩
  obtain ⟨nm, named, inType⟩ := reach_denotes_mention denotes.type reach
  rw [schema] at inType
  have liftLogical {r₀ : Model.Row} (prior : r₀ ∈ Model.logical (k.toK.entries.take i)) :
      r₀ ∈ Model.logical k.toK.entries := by
    obtain ⟨all, safe⟩ := List.mem_filter.mp prior
    obtain ⟨e, inPrefix, hasRow⟩ := List.mem_flatMap.mp all
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, (List.take_sublist _ _).subset inPrefix, hasRow⟩, safe⟩
  rcases quotient_mentions q fam mk eq r.params nm inType with ⟨_, rfl⟩ | ⟨ind, rfl⟩ | ⟨_, rfl⟩
  · exact DenotesName.inj rep.packed.keys.keys named familyName
  · obtain ⟨ctor, earlier, isName, isCtor⟩ := constructor ind
    have den := (quotient_family_row_matches rep inv (liftLogical earlier) (isName.symm ▸ named) atKey).kind
    rw [tagged, isCtor] at den
    cases den
  · obtain ⟨eqRow, _, earlier, _, isName, _, ⟨_, _, _, _, isFormer⟩, _⟩ := canonicalEq
    have den := (quotient_family_row_matches rep inv (liftLogical earlier) (isName.symm ▸ named) atKey).kind
    rw [tagged, isFormer] at den
    exact den.elim

private theorem declared_of_model_visible {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {n : U32} {nm : Model.Name}
    (rep : RepM s k g ctr) (named : DenotesName s n nm)
    (declared : nm ∈ (Model.allRows k.toK.entries).map Model.Row.name)
    (visible : Model.Visible k nm) : Declared s n := by
  obtain ⟨r, mem, isName⟩ := List.mem_map.mp declared
  have effective : Model.maskRow k.masked r ∈ k.effectiveRows := List.mem_map_of_mem mem
  obtain ⟨h, raw, found, den⟩ := rep.views.effectiveForward _ effective
  have namePreserved : (Model.maskRow k.masked r).name = r.name := by
    unfold Model.maskRow
    split <;> rfl
  have same := DenotesName.inj rep.packed.keys.keys named
    ((namePreserved.trans isName) ▸ (rep.packed.envRows.names h raw found ▸ den.name))
  subst h
  have visible := (rep.views.viewMatch.2.2.2 _ _ (Option.isSome_iff_exists.mpr ⟨raw, found⟩) named).mpr visible
  refine ⟨raw, ?_⟩
  unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
  rw [visible]
  simpa only [bind_ok, ↓reduceIte] using (env_get_rows rep.packed.envRows _ _).mpr found

private theorem quotient_root_ok {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {root self : U32} {sig : Model.Signature} {q : Model.QuotKind} {fam mk eq : Model.Name}
    (rep : RepM s k g ctr) (denotes : DenotesTerm s root sig.type)
    (schema : sig.type = Model.canonicalQuotTypeAt q fam mk eq sig.params)
    (family : q ≠ .type → fam ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k fam)
    (ctor : q = .ind → mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k mk)
    (equality : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k eq) :
    RootOK s self root := by
  refine ⟨?_, fun _ literal => ?_⟩
  · intro n read
    obtain ⟨nm, named, mentions⟩ := reach_denotes_mention denotes read
    rw [schema] at mentions
    rcases quotient_mentions q fam mk eq sig.params nm mentions with ⟨member, rfl⟩ | ⟨ind, rfl⟩ | ⟨lift, rfl⟩
    · exact .inl (declared_of_model_visible rep named (family member).1 (family member).2)
    · exact .inl (declared_of_model_visible rep named (ctor ind).1 (ctor ind).2)
    · exact .inl (declared_of_model_visible rep named equality.1 equality.2)
  · have fragment : QuotientSignature sig.type := schema.symm ▸ quotient_signature_fragment q fam mk eq sig.params
    exact (quotient_signature_no_literal denotes fragment literal).elim

private theorem quotient_bucket_scan_reads_families
    (inp : parse.Input) (quot : U32) (kind : Str) (xs : Slice U32) :
    ∀ i out,
      parse.views.Input.quotient_member_among_loop xs kind inp quot i = .ok out →
      out = none →
      ∀ n ∈ xs.val.drop i.val, ∀ d text,
        memberRow inp n = .ok (some d) →
        d.kind = .Quot text →
        alloc.string.String.Insts.CoreCmpPartialEqStr.eq text kind = .ok true →
        ∃ family, quotient.family inp d = .ok family ∧ family ≠ some quot := by
  partial_induct parse.views.Input.quotient_member_among_loop
  intro loop ih i out call noMatch
  subst out
  dsimp only at call
  split at call
  · next bound =>
    simp only [env.Environment.impl.decls, bind_ok] at call
    obtain ⟨cand, indexed, call⟩ := bind_eq_ok call
    simp only [indexed, bind_ok] at call
    obtain ⟨row, found, call⟩ := bind_eq_ok call
    change memberRow inp cand = .ok row at found
    obtain ⟨choice, selected, call⟩ := bind_eq_ok call
    have result :
        choice = .inl () ∧
        ∀ d text, memberRow inp cand = .ok (some d) → d.kind = .Quot text →
          alloc.string.String.Insts.CoreCmpPartialEqStr.eq text kind = .ok true →
          ∃ family, quotient.family inp d = .ok family ∧ family ≠ some quot := by
      cases row with
      | none =>
        refine ⟨(Result.ok_injective selected).symm, ?_⟩
        intro d text occupied
        rw [found] at occupied
        cases Result.ok_injective occupied
      | some d =>
        simp only [alloc.sync.Arc.deref, lift, bind_ok] at selected
        obtain ⟨isKind, checked, selected⟩ := bind_eq_ok selected
        cases hk : d.kind with
        | Quot tag =>
          simp only [hk] at checked
          obtain ⟨same, hs, checked⟩ := bind_eq_ok checked
          cases same <;> cases Result.ok_injective checked
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at selected
            refine ⟨(Result.ok_injective selected).symm, ?_⟩
            intro dd text read kindEq comparison
            rw [found] at read
            cases Option.some.inj (Result.ok_injective read)
            cases env.Kind.Quot.inj (hk.symm.trans kindEq)
            rw [hs] at comparison
            cases Result.ok_injective comparison
          · simp only [↓reduceIte] at selected
            obtain ⟨branch, hb, selected⟩ := bind_eq_ok selected
            obtain ⟨family, familyRead, hb⟩ := bind_eq_ok hb
            simp only [Leap.Refinement.Models.option_eq_u32_spec, bind_ok] at hb
            by_cases yes : family = some quot
            · subst family
              simp only [decide_true, ↓reduceIte, Result.ok.injEq] at hb
              subst branch
              cases Result.ok_injective selected
              cases Result.ok_injective call
            · simp only [decide_eq_false yes, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hb
              subst branch
              refine ⟨(Result.ok_injective selected).symm, ?_⟩
              intro dd text read _ _
              rw [found] at read
              cases Option.some.inj (Result.ok_injective read)
              exact ⟨family, familyRead, yes⟩
        | _ =>
          simp only [hk] at checked
          cases Result.ok_injective checked
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at selected
          refine ⟨(Result.ok_injective selected).symm, ?_⟩
          intro dd text read kindEq comparison
          rw [found] at read
          cases Option.some.inj (Result.ok_injective read)
          rw [hk] at kindEq
          cases kindEq
    rw [result.1] at call
    simp only [lift, bind_ok] at call
    obtain ⟨lt, eq⟩ := Leap.Refinement.Models.slice_index_val indexed
    rw [List.drop_eq_getElem_cons lt, ← eq]
    intro n mem d text occupied isQuot comparison
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact result.2 d text occupied isQuot comparison
    · have step := Leap.Refinement.Models.usize_wrapping_succ_val i lt xs.property
      rw [← step] at earlier
      exact ih _ _ call rfl n earlier d text occupied isQuot comparison
  · next done =>
    have bound : xs.val.length ≤ i.val := Nat.le_of_not_gt done
    rw [List.drop_eq_nil_of_le bound]
    intro n mem
    cases mem

private theorem quotient_member_model_excluded_of_readback {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {family display : U32}
    {q : Model.QuotKind} {fam : Model.Name}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (member : q ≠ .type)
    (guarded : parse.views.Input.check_quotient_member s family (toStr (quotientTag q)) display = .ok (.Ok ()))
    (displayName : DenotesName s display (Model.quotName q))
    (exactBucket : ∀ h raw r eq, g.rows h = some raw → DenotesRow s raw r →
      r.kind = .quotient q fam eq →
      (DenotesName s h (Model.quotName q) ∧ ∀ cs, lookupCopiesMap s.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName s disp (Model.quotName q) ∧
        lookupCopiesMap s.views.copies disp = .ok (some cs) ∧ h ∈ cs.val)
    (familyRead : ∀ h raw r eq result, r ∈ Model.logical k.toK.entries → g.rows h = some raw → DenotesRow s raw r →
      r.kind = .quotient q fam eq → quotient.family s raw = .ok result → result = some family) :
    ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq, old.kind = .quotient q fam eq := by
  rintro ⟨old, logical, eq, oldKind⟩
  have effective := logical
  rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
  obtain ⟨h, raw, found, related⟩ := rep.views.effectiveForward old (List.mem_filter.mp effective).1
  have rawKind : raw.kind = .Quot (quotientTag q) := by
    have proof := related.kind
    rw [oldKind] at proof
    cases kind : raw.kind <;> rw [kind] at proof <;> try exact proof.elim
    exact congrArg env.Kind.Quot (quotient_kind_readback proof)
  have occupied : memberRow s h = .ok (some raw) := by
    change lookupDeclInMap s.env.decls h = .ok (some raw)
    rw [rep.packed.envRows.map, found]
  have tested : alloc.string.String.Insts.CoreCmpPartialEqStr.eq (quotientTag q) (toStr (quotientTag q)) = .ok true := by
    unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq
    rw [strOfString_toStr (lit_fits _ (by cases q <;> decide)), bind_ok]
    simp only [decide_true]
  have candidates :
      (∀ cs, copyBucket s display ≠ .ok (some cs)) ∧ h = display ∨
        ∃ copies, copyBucket s display = .ok (some copies) ∧ h ∈ copies.val := by
    rcases exactBucket h raw old eq found related oldKind with ⟨named, none⟩ | ⟨disp, cs, named, read, mem⟩
    · have hEq := DenotesName.inj rep.packed.keys.keys named displayName
      exact .inl ⟨hEq ▸ none, hEq⟩
    · have dispEq := DenotesName.inj rep.packed.keys.keys named displayName
      exact .inr ⟨cs, dispEq ▸ read, mem⟩
  obtain ⟨selected, shape, scan⟩ := quotient_member_slice (check_quotient_member_ok guarded).2
  have candidate : h ∈ selected.val := by
    rcases shape with ⟨empty, keys⟩ | ⟨cs, filled, keys⟩
    · rcases candidates with ⟨_, rfl⟩ | ⟨_, old, _⟩
      · simp [keys]
      · rw [empty] at old
        cases Result.ok_injective old
    · rcases candidates with ⟨empty, _⟩ | ⟨other, old, mem⟩
      · exact (empty cs filled).elim
      · rw [filled] at old
        cases Option.some.inj (Result.ok_injective old)
        rwa [keys]
  have atZero : h ∈ selected.val.drop (0#usize).val := by simpa using candidate
  obtain ⟨result, readback, different⟩ := quotient_bucket_scan_reads_families
    s family (toStr (quotientTag q)) selected _ _ scan rfl h atZero raw _ occupied rawKind tested
  exact different (familyRead h raw old eq result logical found related oldKind readback)

private theorem quotient_nonroot_member_prepared {cfg : limits.Config} {blake3 : List UInt8 → Model.Digest}
    {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {sig : Model.Signature} {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = false) (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (distinct : d.params.val.Nodup)
    (kind : d.kind = .Quot (quotientTag q)) (safe : d.unsafe_ = false) (total : d.«partial» = false)
    (buckets : ∀ checked, RepM checked k g ctr →
      ∀ h raw r eq, g.rows h = some raw → DenotesRow checked raw r →
      r.kind = .quotient q `Quot eq →
      (DenotesName checked h (Model.quotName q) ∧ ∀ cs, lookupCopiesMap checked.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName checked disp (Model.quotName q) ∧
        lookupCopiesMap checked.views.copies disp = .ok (some cs) ∧ h ∈ cs.val)
    (call : quotientDeclareAt cfg s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q `Quot `Eq, false, false⟩
    let decl : Model.Decl := .quotient sig q
    let entry : Model.MEntry := ⟨⟨decl, [row], true, []⟩, k.view.map (·.module), false⟩
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    ∃ checked, RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesRow checked d row ∧ sig.name = Model.quotName q ∧
      RowOK checked.t checked.env d ∧ RootOK checked d.name d.ty ∧ k.ownerOf `Quot = k.view.map (·.module) ∧
      Model.KM.Step blake3 k (.session (.declare decl)) .ok k' ∧ QuotEqNameM6 k' ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  intro row decl entry k'
  obtain ⟨checked, ready, grown, viewsEq, declsEq, sigAt, named, closed, arity, canonicalEq, eqVisible,
    schema, family, familyVisible, owner, ctor, ⟨key, familyRaw, familyName, familyAt, familyTag, guarded⟩, installed⟩ :=
    quotient_member_checked_nonroot rep inv quot root isMember denoted kind call
  have bi : Relator.BiUnique (DenotesName checked) :=
    ⟨fun _ _ _ a b => DenotesName.inj ready.packed.keys.keys a b, fun _ _ _ a b => a.functional b⟩
  have params : sig.params.Nodup := (List.rel_nodup bi sigAt.2.1).mp distinct
  have envCall := insert_decl_env installed
  have fresh := install_fresh_name_repM ready.views ready.packed.keys.keys ready.packed.envRows inv sigAt.1 envCall
  have modelRoot : k.isRoot = false := rep.views.rootEq.symm.trans root
  have guard : ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq, old.kind = .quotient q `Quot eq := by
    refine quotient_member_model_excluded_of_readback ready inv isMember guarded
      (named ▸ sigAt.1) (buckets checked ready) ?_
    intro h raw model eq result logical hit denoted tagged found
    exact quotient_member_family_readback ready inv familyName familyAt familyTag
      logical denoted tagged isMember found
  have step : Model.KM.Step blake3 k (.session (.declare decl)) .ok k' :=
    quotient_member_model_step isMember rep.notFailed.2 (fun r => by rw [modelRoot] at r; cases r)
      named arity params fresh canonicalEq eqVisible schema family familyVisible owner ctor guard
  have rowDen : DenotesRow checked d row := by
    refine ⟨sigAt.1, sigAt.2.1, sigAt.2.2, ?_, safe, total⟩
    rw [kind]
    cases q <;> rfl
  have nameOK := packed_quotient_row
    ⟨ready.packed.keys.keys, ready.packed.terms.phys, ready.packed.termNames⟩ sigAt kind (by cases q <;> decide)
  have rowOK : RowOK checked.t checked.env d := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), nameOK.names.1, ?_⟩
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · intro text hq
      rw [kind] at hq
      cases hq
      exact ⟨toStr (quotientTag q), strOfString_toStr (lit_fits _ (by cases q <;> decide))⟩
  have logicalName {nm : Model.Name} (atRow : ∃ r ∈ Model.logical k.toK.entries, r.name = nm) :
      nm ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named⟩ := atRow
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩
  have familyInstalled : `Quot ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named, _⟩ := family
    exact logicalName ⟨r, mem, named⟩
  have ctorInstalled (ind : q = .ind) :
      `Quot.mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k `Quot.mk := by
    obtain ⟨⟨r, mem, named, _⟩, visible⟩ := ctor ind
    exact ⟨logicalName ⟨r, mem, named⟩, visible⟩
  have eqInstalled : `Eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, named, _⟩ := canonicalEq
    exact logicalName ⟨r, mem, named⟩
  have rootOK : RootOK checked d.name d.ty :=
    quotient_root_ok ready sigAt.2.2 schema (fun _ => ⟨familyInstalled, familyVisible⟩) ctorInstalled ⟨eqInstalled, eqVisible⟩
  have postQuot : QuotEqNameM6 k' := by
    intro e mem row atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior row atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      simp only [k', modelRoot, Bool.false_eq_true, ↓reduceIte, and_self]
  exact ⟨checked, ready, grown, viewsEq, declsEq, rowDen, named, rowOK, rootOK, owner, step, postQuot, installed⟩

private theorem quotient_member_nonroot_inner_success {blake3 : List UInt8 → Model.Digest}
    {s before out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature}
    {qk : declaration.QuotientKind} {names types : alloc.vec.Vec U32} {taken : Bool}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (nonRoot : s.root = false) (isMember : quotKindOfRaw qk ≠ .type)
    (named : declaration.Declaration.names (.Quotient raw qk) = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, g.rows key = none)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (inner : QuotientInnerAccepted s raw qk before)
    (hregOk : taken = false → before.views.current.isSome → RegisterBacking before →
      parse.views.Input.register_installed before (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref types) = .ok out)
    (hregSkip : (taken = true ∨ before.views.current = none) → out = before) :
    ∃ k' g' d, g'.marks = g.marks ∧ DenotesDeclaration s (.Quotient raw qk) d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  obtain ⟨row, sig, spelling, tag, inserted, cfg, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
    converted, ran, counted⟩ := inner
  change before = { inserted with count := before.count } at counted
  let q := quotKindOfRaw qk
  have asStr : declaration.QuotientKind.as_str qk = .ok (toStr (quotientTag q)) := by
    cases qk <;> rfl
  have spellingEq := Result.ok_injective (asStr.symm.trans spelled)
  subst spelling
  have tagEq : tag = quotientTag q :=
    stringOfStr_toStr (lit_fits _ (by cases qk <;> decide)) converted
  subst tag
  have buckets (checked : parse.Input) (ready : RepM checked k g ctr) h raw r eq
      (atRow : g.rows h = some raw) (denoted : DenotesRow checked raw r)
      (kind : r.kind = .quotient (quotKindOfRaw qk) `Quot eq) :=
    ready.views.quotientDisplay h raw r (quotKindOfRaw qk) `Quot eq atRow denoted kind isMember
  obtain ⟨checked, checkedRep, grows, viewsEq, declsEq, modelRow, canonicalName,
    settledDecls, typeRoot, familyOwner, step, postQuot, installed⟩ :=
    quotient_nonroot_member_prepared (blake3 := blake3) rep inv quot nonRoot isMember sigAt nodup rawKind safe total buckets ran
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv modelRow.name envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q `Quot `Eq, false, false⟩
  let d : Model.Decl := .quotient sig q
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have checkedSig : DenotesSig checked row sig := sigAt.mono grows
  have kind_unique {inp : parse.Input} {q' : Model.QuotKind} {fam eq : Model.Name}
      (read : DenotesKind inp row.kind (.quotient q' fam eq)) : q' = q := by
    rw [rawKind] at read
    have parsed : quotKindOfStr? (quotientTag q) = some q := by cases qk <;> rfl
    exact Option.some.inj (read.symm.trans parsed)
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind
    (by cases qk <;> decide)
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow settledDecls
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  cases view : k.view with
  | none =>
    have inactive : k.view = none := view
    have idle := rep.views.viewMatch.1.mpr inactive
    have inactiveHere : before.views.current = none := by rw [viewBefore, viewsEq]; exact idle
    have final : out = before := hregSkip (.inr inactiveHere)
    have views : RepViews before k' g'.rows := by
      apply append_inactive_views checkedRep.views checkedRep.packed.envRows checkedRep.packed.keys.keys inv inactive
        viewBefore (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted, (insert_decl_frame installed).1])
        (by rw [counted]; exact namesKept) (by rw [counted]; exact keysKept) vacant
        (modelRow.mono nextGrow) ?_ (entry := entry) rfl (by simp [entry, inactive])
        (checkedRep.views.rootEq.trans (rep.views.rootEq.symm.trans nonRoot)) ?_
      · intro q' fam eq tagged _
        rw [kind_unique tagged]
        have shown : DenotesName checked row.name (Model.quotName q) := canonicalName ▸ checkedSig.1
        exact ⟨shown.mono nextGrow, .inl ⟨rfl,
          by
            rw [viewBefore]
            intro cs found
            obtain ⟨_, dn, nameAt, needed⟩ := checkedRep.views.quotientCopyOwners.1 row.name cs found
            have checkedNonRoot := checkedRep.views.rootEq.trans (rep.views.rootEq.symm.trans nonRoot)
            have ownerNone : k.ownerOf `Quot = none := by simpa only [inactive, Option.map_none] using familyOwner
            rcases needed checkedNonRoot q isMember (nameAt.functional shown) with present | owned
            · simp [vacant] at present
            · exact owned ownerNone⟩⟩
      · obtain ⟨nd, no, rd, ro, count, bound⟩ := checkedRep.views.declarationCounts
        have lookupVacant : lookupDeclInMap checked.env.decls row.name = .ok none := by
          rw [checkedRep.packed.envRows.map, vacant]
        obtain ⟨next, nextRead, nextCount⟩ := env_insert_count rd lookupVacant
          (count.symm ▸ effectiveRows_room_at_fresh_key checkedRep inv vacant packedRow.names.1) envCall
        exact ⟨next, no, by rwa [counted], viewBefore.symm ▸ ro,
          nextCount.trans (congrArg (· + 1) count), by omega⟩
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    rw [final]
    exact ⟨k', g', d, rfl, ⟨rawSig, rfl⟩, step, grows.trans nextGrow, postQuot,
      (fun active => by simp [idle] at active),
      ⟨⟨healthy, rep.notFailed.2⟩, packed, partialShape, live, views, marks, caches, jobs, identityPost,
        by simpa [k', Model.KM.toK] using hprefixSafe⟩⟩
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : before.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have takenFalse : taken = false := htaken.mpr (by
      intro key member
      have same : key = row.name := by
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      exact rows_none_of_lookup rep.packed.envRows (by rw [← declsEq, checkedRep.packed.envRows.map, vacant]))
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out :=
      hregOk takenFalse (by rw [current]; rfl) (RegisterBacking.of_repM_unchanged checkedRep packed viewBefore)
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have screenAt : parse.views.Input.screen_copy_name checked row.name = .ok (.Ok ()) := by
      have shown : DenotesName checked row.name (Model.quotName q) := canonicalName ▸ checkedSig.1
      have unmarked : parse.views.has_copy_component checked.env row.name = .ok false := by
        cases qk <;> exact has_copy_component_of_denotes shown
      obtain ⟨node, atNode⟩ : ∃ node, arenaCell checked.env.name_keys row.name.val = some node := by
        cases qk <;> cases shown <;> exact ⟨_, ‹_›⟩
      have indexed : checked.env.name_key row.name = .ok node := name_key_of_cell atNode
      unfold env.Environment.name_key verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        verified_arena.Arena.get at indexed
      simp only [lift, bind_ok] at indexed
      obtain ⟨result, read, indexed⟩ := bind_eq_ok indexed
      cases result with
      | none => exact (vis_not_ok indexed).elim
      | some found =>
        have get : verified_arena.Arena.try_get env.NameKey.Insts.Leap_kernelStoragePageRecord
            checked.env.name_keys (UScalar.cast .Usize row.name) = .ok (some found) := by
          simpa only [verified_arena.Arena.try_get, lift, bind_ok] using read
        simp only [parse.views.Input.screen_copy_name, env.Environment.impl.name_keys, lift, bind_ok,
          get, core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, unmarked]
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have memberDisplay : ∀ display,
        parse.views.Input.display_name before row.name = .ok (display, before) →
        ∀ q' fam eq, DenotesKind out row.kind (.quotient q' fam eq) → q' ≠ .type →
          DenotesName out display (Model.quotName q') := by
      intro display selected q' fam eq tagged _
      rw [kind_unique tagged]
      have shown : DenotesName checked row.name (Model.quotName q) := canonicalName ▸ checkedSig.1
      have beforeKeys : before.env.name_keys = checked.env.name_keys := by rw [counted]; exact keysKept
      have unchanged := display_name_plain_same checkedRep.packed checkedRep.views viewBefore beforeKeys
        (shown.mono nextGrow) (by cases qk <;> rfl) selected
      rw [unchanged.1]
      exact shown.mono (nextGrow.trans (register_installed_sim packed register).1)
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow memberDisplay
      noRec noMask rfl rfl owned (SPOnly.refl checked) installed (by rw [counted]) screenAt
      (fun hr => by rw [checkedRep.views.rootEq, ← rep.views.rootEq, nonRoot] at hr; cases hr)
      (fun _ _ kind _ => (isMember (Model.Kind.quotient.inj kind).1).elim)
      namesEq typesEq register hprefixSafe installFactsFull
    refine ⟨k', g', d, rfl, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)

private theorem quotient_prerequisite_root_route {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {text : String} {displayName : Model.Name} {key : U32}
    (rep : RepM s k g ctr) (root : s.root = true)
    (literal : (text = "Eq" ∧ displayName = `Eq) ∨ (text = "Quot" ∧ displayName = `Quot) ∨
      (text = "Quot.mk" ∧ displayName = `Quot.mk))
    (call : quotient.prerequisite s (toStr text) = .ok (key, s')) :
    RepM s' k g ctr ∧ ArenasExtend s s' ∧ s' = { s with env := s'.env } ∧
    DeclsKept s.env s'.env ∧
    ∃ disp, DenotesName s' disp displayName ∧
      parse.views.Input.visible_constant s' disp = .ok key ∧
      ∃ actualName, DenotesName s' key actualName ∧ ViewNamePlacement displayName actualName := by
  unfold quotient.prerequisite at call
  obtain ⟨⟨display, e⟩, interned, call⟩ := bind_eq_ok call
  have ⟨steps, denotes⟩ := quotient_builtin_name rep.packed literal interned
  let next : parse.Input := { s with env := e }
  obtain ⟨nextRep, growth⟩ := DisplayNameProof.repM_decoder_names_step (s' := next) (k := k) (g := g)
    (ctr := ctr) (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep)
    rfl steps (name_kept interned)
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at nextRep
  change (do
    let isRoot ← next.is_root
    if isRoot then do
      let routed ← parse.views.Input.visible_constant next display
      Result.ok (routed, next)
    else Result.ok (display, next)) = .ok (key, s') at call
  have isRoot : next.is_root = .ok true := congrArg Result.ok root
  rw [isRoot] at call
  obtain ⟨b, test, call⟩ := bind_eq_ok call
  have asRoot := (Result.ok_injective test).symm
  subst b
  simp only [↓reduceIte] at call
  obtain ⟨actual, routed, call⟩ := bind_eq_ok call
  obtain ⟨keyEq, outputEq⟩ := Prod.mk.inj (Result.ok_injective call)
  subst key
  subst s'
  refine ⟨nextRep, growth, rfl, name_kept interned, display, denotes, routed, ?_⟩
  rcases visible_constant_val routed with exact | ⟨h, read, same⟩
  · exact ⟨displayName, exact.symm ▸ denotes, .same _⟩
  · subst actual
    have path := (nextRep.views.displayRouting.2.1 display h read).2.1
    rcases path with same | proper | minted
    · exact ⟨displayName, same.symm ▸ denotes, .same _⟩
    · obtain ⟨_, _, cn, dn, denC, denD, place⟩ := nextRep.views.displayRouting.1 h display proper
      exact ⟨cn, denC, denD.functional denotes ▸ place⟩
    · obtain ⟨_, _, cn, dn, denC, denD, place⟩ := nextRep.views.displayRouting.2.2.1 h display minted
      exact ⟨cn, denC, denD.functional denotes ▸ place⟩

private theorem installed_quotient_row {s : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : env.Decl} {key : U32}
    {q : Model.QuotKind} {nm : Model.Name}
    (rep : RepM s k g ctr) (read : g.rows key = some raw) (named : DenotesName s key nm)
    (tag : raw.kind = .Quot (quotientTag q)) (safe : raw.unsafe_ = false) (total : raw.«partial» = false) :
    ∃ r ∈ Model.logical k.toK.entries, ∃ fam eq,
      r.name = nm ∧ r.kind = .quotient q fam eq ∧ DenotesRow s raw r := by
  obtain ⟨_, member, denoted⟩ := rep.views.effectiveBackward key raw read
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  unfold Model.maskRow at denoted
  split at denoted
  · have impossible := denoted.unsafeEq
    simp [safe] at impossible
  · have names := (rep.packed.envRows.names key raw read ▸ denoted.name).functional named
    have form : ∃ fam eq, old.kind = .quotient q fam eq := by
      have meaning := denoted.kind
      rw [tag] at meaning
      cases kind : old.kind <;> rw [kind] at meaning <;> try exact meaning.elim
      rename_i actual fam eq
      have parsed : quotKindOfStr? (quotientTag q) = some q := by cases q <;> rfl
      have same := Option.some.inj (parsed.symm.trans meaning)
      exact ⟨fam, eq, by rw [same]⟩
    obtain ⟨fam, eq, kind⟩ := form
    exact ⟨old, List.mem_filter.mpr ⟨oldMember, by simp [← denoted.unsafeEq, ← denoted.partialEq, safe, total]⟩,
      fam, eq, names, kind, denoted⟩

private theorem quotient_type_raw_of_model {s : parse.Input}
    {k : Model.KM} {d : env.Decl} {r : Model.Row} {fam eq : Model.Name}
    (inv : Model.KM.Inv k) (logical : r ∈ Model.logical k.toK.entries)
    (meaning : DenotesRow s d r) (kind : r.kind = .quotient .type fam eq) :
    ∃ A B u, RawTermDenotes (termCell s.t.scope) d.ty (.pi A (.pi B (.sort u))) := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK logical
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨mk, arity, schema, _, _, _⟩ :=
    (quotient_row_schema (inv.base.rows i _ (Model.KM.toK_getElem? atEntry)) inEntry kind).2
  obtain ⟨param, params⟩ := List.length_eq_one_iff.mp arity
  have raw := meaning.type
  simp only [schema, params, Model.canonicalQuotTypeAt] at raw
  cases raw with
  | pi outer alpha first =>
    obtain ⟨A, atA⟩ := denotesTerm_raw alpha
    cases first with
    | pi inner relation final =>
      obtain ⟨B, atB⟩ := denotesTerm_raw relation
      cases final with
      | sort atSort _ =>
        exact ⟨A, B, _, .pi outer atA (.pi inner atB (.sort atSort))⟩

private theorem quotient_constructor_raw_of_model {s : parse.Input}
    {k : Model.KM} {d : env.Decl} {r : Model.Row} {fam eq : Model.Name}
    (inv : Model.KM.Inv k) (logical : r ∈ Model.logical k.toK.entries)
    (meaning : DenotesRow s d r) (kind : r.kind = .quotient .ctor fam eq) :
    ∃ key A B C levels arg1 arg2, DenotesName s key fam ∧
      RawTermDenotes (termCell s.t.scope) d.ty (.pi A (.pi B (.pi C (.app (.app (.const key levels) arg1) arg2)))) ∧
      ∃ old ∈ Model.logical k.toK.entries, old.name = fam ∧ old.kind = .quotient .type fam eq := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK logical
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨mk, arity, schema, _, _, earlier⟩ :=
    (quotient_row_schema (inv.base.rows i _ (Model.KM.toK_getElem? atEntry)) inEntry kind).2
  obtain ⟨old, logicalBefore, named, tag⟩ := earlier (by decide)
  have oldLogical : old ∈ Model.logical k.toK.entries := by
    obtain ⟨all, safe⟩ := List.mem_filter.mp logicalBefore
    obtain ⟨e, inPrefix, hasRow⟩ := List.mem_flatMap.mp all
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨e, (List.take_sublist _ _).subset inPrefix, hasRow⟩, safe⟩
  obtain ⟨param, params⟩ := List.length_eq_one_iff.mp arity
  have raw := meaning.type
  simp only [schema, params, Model.canonicalQuotTypeAt] at raw
  cases raw with
  | pi outer alpha first =>
    obtain ⟨A, atA⟩ := denotesTerm_raw alpha
    cases first with
    | pi inner relation second =>
      obtain ⟨B, atB⟩ := denotesTerm_raw relation
      cases second with
      | pi third arg body =>
        obtain ⟨C, atC⟩ := denotesTerm_raw arg
        cases body with
        | app final lhs relationArg =>
          obtain ⟨arg2, atArg2⟩ := denotesTerm_raw relationArg
          cases lhs with
          | app mid head alphaArg =>
            obtain ⟨arg1, atArg1⟩ := denotesTerm_raw alphaArg
            cases head with
            | const atHead familyName _ =>
              exact ⟨_, A, B, C, _, arg1, arg2, familyName,
                .pi outer atA (.pi inner atB (.pi third atC (.app final (.app mid (.const atHead) atArg1) atArg2))),
                old, oldLogical, named, tag⟩

private theorem quotient_constructor_equality {k : Model.KM} (inv : Model.KM.Inv k)
    {fam eq : Model.Name} {ctor family : Model.Row} {otherEq : Model.Name}
    (isFamily : family ∈ Model.logical k.toK.entries) (named : family.name = fam)
    (kind : family.kind = .quotient .type fam eq)
    (isCtor : ctor ∈ Model.logical k.toK.entries)
    (ctorKind : ctor.kind = .quotient .ctor fam otherEq) :
    otherEq = eq := by
  obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK isCtor
  obtain ⟨idx, found⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨owner, ownerMem, r, rowMem, rName, rKind, _⟩ :=
    (inv.quotUnique idx entry found ctor inEntry .ctor fam otherEq ctorKind (by decide)).1
  have row : r ∈ Model.allRows k.toK.entries := by
    rw [Model.allRows_toK]
    exact List.mem_flatMap.mpr ⟨owner, ownerMem, rowMem⟩
  have same := List.inj_on_of_nodup_map (Model.KM.allRows_names_nodup inv)
    row (List.mem_filter.mp isFamily).1 (rName.trans named.symm)
  exact (Model.Kind.quotient.inj (rKind.symm.trans (same ▸ kind))).2.2
private theorem quotient_root_constructor_matches {cfg : limits.Config} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d familyRaw ctorRaw : env.Decl} {family ctor : U32}
    {eqKey : Option U32} {fam ctorFam familyEq ctorEq : Model.Name} {rFam rCtor : Model.Row}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (call : quotient.check_primitive cfg s d (toStr "ind") family ctor eqKey = .ok (.Ok (), out))
    (closed : TermClosed s.t d.ty)
    (familyName : DenotesName s family fam) (familyAt : g.rows family = some familyRaw)
    (familyTag : familyRaw.kind = .Quot "type")
    (modelFamily : rFam ∈ Model.logical k.toK.entries) (familyNamed : rFam.name = fam)
    (familyDen : DenotesRow s familyRaw rFam) (familyKind : rFam.kind = .quotient .type fam familyEq)
    (ctorAt : g.rows ctor = some ctorRaw)
    (modelCtor : rCtor ∈ Model.logical k.toK.entries) (ctorDen : DenotesRow s ctorRaw rCtor)
    (ctorKind : rCtor.kind = .quotient .ctor ctorFam ctorEq) :
    rCtor.kind = .quotient .ctor fam familyEq := by
  obtain ⟨other, A, B, C, levels, arg1, arg2, otherName, ctorType, otherModel, otherLogical, namedOther, otherKind⟩ :=
    quotient_constructor_raw_of_model inv modelCtor ctorDen ctorKind
  have effective := otherLogical
  rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
  obtain ⟨key, otherRaw, read, meaning⟩ := rep.views.effectiveForward _ (List.mem_filter.mp effective).1
  have atKey : DenotesName s key ctorFam := namedOther ▸ (rep.packed.envRows.names key otherRaw read ▸ meaning.name)
  have otherKey := DenotesName.inj rep.packed.keys.keys atKey otherName
  subst key
  have otherTag : otherRaw.kind = .Quot "type" := by
    have den := meaning.kind
    rw [otherKind] at den
    cases kind : otherRaw.kind <;> rw [kind] at den <;> try exact den.elim
    exact congrArg env.Kind.Quot (quotient_kind_readback den)
  obtain ⟨_, _, _, familyType⟩ := quotient_type_raw_of_model inv modelFamily familyDen familyKind
  obtain ⟨_, _, _, otherType⟩ := quotient_type_raw_of_model inv otherLogical meaning otherKind
  have same := quotient_ind_checked_family call rep.packed.terms.phys.store rep.packed.terms.phys.levels
    rep.packed.terms.phys.inst rep.live closed familyAt familyTag familyType read otherTag otherType ctorAt ctorType
  have sameName := (same ▸ familyName).functional otherName
  have aligned : rCtor.kind = .quotient .ctor fam ctorEq := by rwa [sameName]
  have equality := quotient_constructor_equality inv modelFamily familyNamed familyKind modelCtor aligned
  rwa [← equality]

private theorem quotient_member_checked_root {cfg : limits.Config} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k)
    (root : s.root = true) (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot (quotientTag q))
    (call : quotientDeclareAt cfg s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    ∃ (checked : parse.Input) (familyName mkName eqName familyEq : Model.Name) (shown family famDisp _mk Eq eqDisp : U32)
      (familyRaw : env.Decl),
      RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧
      TermClosed checked.t d.ty ∧ sig.params.length = Model.quotArity q ∧
      Model.HasCanonicalEqAt eqName (Model.logical k.toK.entries) ∧ Model.Visible k eqName ∧
      sig.type = Model.canonicalQuotTypeAt q familyName mkName eqName sig.params ∧
      DenotesName checked shown (Model.quotName q) ∧
      (∃ first, parse.views.Input.display_name s d.name = .ok (shown, first)) ∧
      DenotesName checked famDisp `Quot ∧
      parse.views.Input.visible_constant checked famDisp = .ok family ∧
      DenotesName checked family familyName ∧ g.rows family = some familyRaw ∧ familyRaw.kind = .Quot "type" ∧
      (∃ r ∈ Model.logical k.toK.entries, r.name = familyName ∧
        r.kind = .quotient .type familyName familyEq) ∧
      Model.Visible k familyName ∧ k.ownerOf familyName = k.view.map (·.module) ∧
      (q = .ind → (∃ r ∈ Model.logical k.toK.entries, r.name = mkName ∧
        r.kind = .quotient .ctor familyName familyEq)
        ∧ Model.Visible k mkName) ∧
      DenotesName checked eqDisp `Eq ∧ DenotesName checked Eq eqName ∧
      parse.views.Input.visible_constant checked eqDisp = .ok Eq ∧
      (g.rows Eq).isSome ∧ checked.views.visible Eq = .ok true ∧
      parse.views.Input.check_quotient_member checked family (toStr (quotientTag q)) shown = .ok (.Ok ()) ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, family, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, familyStage, nameMk, visibleFamily, visibleMk, nameEq,
    visibleEq, _, _, primitive, memberCheck, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨_, displayed⟩ := displayed.resolve_left (fun h => by rw [root] at h; cases h.1)
  have displayFrame := RegisterInstalledProof.display_name_onlyEnv displayed
  have displayKept := (display_name_frame displayed).1.1
  obtain ⟨firstRep, firstGrow⟩ := display_name_repM_sim (k := k)
    (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep) displayed
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at firstRep
  have shownName := quotient_name_from_primitive firstRep.packed.keys.keys primName text
  have notType : toStr (quotientTag q) ≠ toStr "type" := by
    intro same
    have contents := (quotient_wire_tag q).symm.trans
      ((congrArg strToUTF8? same).trans (quotient_wire_tag .type))
    cases q <;> simp [quotientTag] at contents isMember ⊢
  obtain ⟨_, nameFamily⟩ := familyStage.resolve_left (fun h => notType h.1)
  have memberAt := memberCheck notType
  obtain ⟨familyRep, familyGrow, shapeFam, keptFam, famDisp, famDisplay, famRoute, familyName, familyDen, _⟩ :=
    quotient_prerequisite_root_route firstRep (by rw [displayFrame]; exact root)
      (displayName := `Quot) (.inr (.inl ⟨rfl, rfl⟩)) nameFamily
  obtain ⟨mkRep, mkGrow, shapeMk, keptMk, mkDisp, mkDisplay, mkRoute, mkName, mkDen, _⟩ :=
    quotient_prerequisite_root_route familyRep (by rw [shapeFam, displayFrame]; exact root)
      (displayName := `Quot.mk) (.inr (.inr ⟨rfl, rfl⟩)) nameMk
  obtain ⟨eqRep, eqGrow, shapeEq, keptEq, eqDisp, eqDisplay, eqRoute, eqName, eqDen, _⟩ :=
    quotient_prerequisite_root_route mkRep (by rw [shapeMk, shapeFam, displayFrame]; exact root)
      (displayName := `Eq) (.inl ⟨rfl, rfl⟩) nameEq
  have namesGrow := firstGrow.trans (familyGrow.trans (mkGrow.trans eqGrow))
  have sigAt := denoted.mono namesGrow
  have familyAtEq := familyDen.mono (mkGrow.trans eqGrow)
  have ctorAtEq := mkDen.mono eqGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind (by cases q <;> decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have sound : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have facts := quotient_check_primitive_facts (qk := q) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    sound inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ familyAtEq ctorAtEq
    (by rintro _ ⟨⟩; exact bound eqDen) (quotient_wire_tag q) primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq eqName rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound familyAtEq) (bound ctorAtEq) (bound eqDen) primitive
  have eqInstalledInModel : eqName ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, same, _⟩ := canonicalEq
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, same⟩
  have eqSeen := visible_of_dependency_check visibleEq
  have eqVis : Model.Visible k eqName := (model_quotient_dependency eqRep eqDen eqInstalledInModel eqSeen).2
  have eqInstalled : (g.rows eq).isSome := by
    obtain ⟨r, _, mem, _, same, _⟩ := canonicalEq
    have effective := mem
    rw [← Model.KM.inv_effectiveRows_safe_eq inv] at effective
    obtain ⟨key, raw, found, related⟩ := eqRep.views.effectiveForward _ (List.mem_filter.mp effective).1
    have id := DenotesName.inj eqRep.packed.keys.keys eqDen
      (same ▸ (eqRep.packed.envRows.names key raw found ▸ related.name))
    rw [id, found]
    rfl
  obtain ⟨requiredFamily, requiredMk⟩ := quotient_primitive_prerequisites eqRep.packed.envRows primitive
  obtain ⟨rawFamily, familyAt, rawFamilyKind, familySafe, familyTotal⟩ := requiredFamily notType
  obtain ⟨modelFamily, inFamily, storedFamily, familyEq, familyNamed, familyKind, familyRow⟩ :=
    installed_quotient_row (q := .type) eqRep familyAt familyAtEq rawFamilyKind familySafe familyTotal
  obtain ⟨familyEntry, familyPresent, inFamilyEntry⟩ := Model.mem_logical_toK inFamily
  obtain ⟨i, familyIndex⟩ := List.mem_iff_getElem?.mp familyPresent
  have fromLayout := (quotient_row_schema (inv.base.rows i _ (Model.KM.toK_getElem? familyIndex))
    inFamilyEntry familyKind).1 rfl
  have modelFamilyKind : modelFamily.kind = .quotient .type familyName familyEq := by
    rwa [← familyNamed, ← fromLayout]
  have shape := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [shape, shapeEq, shapeMk, shapeFam, displayFrame]
  have atMkEq : atEq.views = atMk.views := by rw [shapeEq]
  have familyVisible := visible_of_dependency_check (visibleFamily notType)
  rw [← atMkEq] at familyVisible
  have familyInst : (g.rows family).isSome := Option.isSome_iff_exists.mpr ⟨_, familyAt⟩
  have familyVis : Model.Visible k familyName :=
    (eqRep.views.viewMatch.2.2.2 family familyName familyInst familyAtEq).mp familyVisible
  have familyOwner : k.ownerOf familyName = k.view.map (·.module) := by
    rw [← familyNamed]
    have owner := (check_quotient_member_ok memberAt).1
    rw [shape] at owner
    exact nonroot_quotient_family_owner eqRep familyAt familyRow owner
  have mkFacts (ind : q = .ind) :
      (∃ r ∈ Model.logical k.toK.entries, r.name = mkName ∧
        r.kind = .quotient .ctor familyName familyEq) ∧ Model.Visible k mkName := by
    have tag : toStr (quotientTag q) = toStr "lift" ∨ toStr (quotientTag q) = toStr "ind" :=
      .inr (by rw [ind]; rfl)
    obtain ⟨raw, atRow, isCtor, safe, total⟩ := requiredMk tag
    obtain ⟨r, mem, fam, ctorEq, ctorName, ctorKind, ctorRow⟩ :=
      installed_quotient_row (q := .ctor) eqRep atRow ctorAtEq isCtor safe total
    have indCheck : quotient.check_primitive cfg atEq d (toStr "ind") family mk (.some eq) = .ok (.Ok (), checked) := by
      simpa only [ind, quotientTag] using primitive
    have atType := termClosed_mono (check_closed_ok rep.packed.terms.phys.store closed).toTermClosed namesGrow.2.2.1
    have agrees := quotient_root_constructor_matches eqRep inv indCheck atType familyAtEq familyAt rawFamilyKind
      inFamily familyNamed familyRow modelFamilyKind atRow mem ctorRow ctorKind
    have visible := visible_of_dependency_check (visibleMk tag)
    rw [← atMkEq] at visible
    exact ⟨⟨r, mem, ctorName, agrees⟩, (eqRep.views.viewMatch.2.2.2 mk mkName
      (Option.isSome_iff_exists.mpr ⟨raw, atRow⟩) ctorAtEq).mp visible⟩
  have grown := namesGrow.trans checkGrow
  have declsEq : checked.env.decls = s.env.decls :=
    (congrArg (·.env.decls) shape).trans (keptEq.1.trans (keptMk.1.trans (keptFam.1.trans displayKept.1)))
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := (check_closed_ok rep.packed.terms.phys.store closed).toTermClosed
  have famRouteAt : parse.views.Input.visible_constant checked famDisp = .ok family := by
    have checkedViews : checked.views = selected.views := by rw [shape, shapeEq, shapeMk]
    simpa only [parse.views.Input.visible_constant, checkedViews] using famRoute
  exact ⟨checked, familyName, mkName, eqName, familyEq, shown, family, famDisp, mk, eq, eqDisp, rawFamily,
    checkedRep, grown, viewEq, declsEq, denoted.mono grown, termClosed_mono tyClosed grown.2.2.1,
    arity, canonicalEq, eqVis, schema, shownName.mono (familyGrow.trans (mkGrow.trans (eqGrow.trans checkGrow))),
    ⟨first, displayed⟩, famDisplay.mono (mkGrow.trans (eqGrow.trans checkGrow)), famRouteAt, familyAtEq.mono checkGrow,
    familyAt, rawFamilyKind, ⟨modelFamily, inFamily, familyNamed, modelFamilyKind⟩, familyVis,
    familyOwner, mkFacts, eqDisplay.mono checkGrow, eqDen.mono checkGrow, by rwa [shape], eqInstalled,
    by rwa [shape], memberAt, final⟩

private theorem quotient_root_member_prepared {cfg : limits.Config} {blake3 : List UInt8 → Model.Digest}
    {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {sig : Model.Signature} {q : Model.QuotKind}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = true) (rootView : k.isRoot = true → k.view.isSome)
    (isMember : q ≠ .type)
    (denoted : DenotesSig s d sig) (distinct : d.params.val.Nodup)
    (kind : d.kind = .Quot (quotientTag q)) (safe : d.unsafe_ = false) (total : d.«partial» = false)
    (unprotected : lookupDeclInMap s.env.decls d.name = .ok none → Model.isReservedName sig.name = false)
    (buckets : ∀ checked, RepM checked k g ctr →
      ∀ h raw r fam eq, g.rows h = some raw → DenotesRow checked raw r →
      r.kind = .quotient q fam eq →
      (DenotesName checked h (Model.quotName q) ∧ ∀ cs, lookupCopiesMap checked.views.copies h ≠ .ok (some cs)) ∨
      ∃ disp cs, DenotesName checked disp (Model.quotName q) ∧
        lookupCopiesMap checked.views.copies disp = .ok (some cs) ∧ h ∈ cs.val)
    (tether : ∀ checked, RepM checked k g ctr →
      ∀ fam equality, (∃ r ∈ Model.logical k.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam equality) →
      k.ownerOf fam = k.view.map (·.module) →
      ∃ disp key, DenotesName checked disp `Eq ∧ DenotesName checked key equality ∧
        parse.views.Input.visible_constant checked disp = .ok key)
    (call : quotientDeclareAt cfg s d (toStr (quotientTag q)) = .ok (.Ok (), out)) :
    ∃ checked fam eq shown,
      let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q fam eq, false, false⟩
      let decl : Model.Decl := .quotient sig q
      let entry : Model.MEntry := ⟨⟨decl, [row], true, []⟩, k.view.map (·.module), false⟩
      let k' : Model.KM := { k with entries := k.entries ++ [entry] }
      RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesRow checked d row ∧
      DenotesName checked shown (Model.quotName q) ∧
      (∃ first, parse.views.Input.display_name s d.name = .ok (shown, first)) ∧
      RowOK checked.t checked.env d ∧ RootOK checked d.name d.ty ∧
      Model.KM.Step blake3 k (.session (.declare decl)) .ok k' ∧ QuotEqNameM6 k' ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨checked, fam, mk, eq, storedEq, shown, familyKey, _, ctorKey, eqKey, eqDisp, familyRaw, ready, grown,
    viewsEq, declsEq, sigAt, closed, arity, canonicalEq, eqVisible, schema, shownName, shownAt,
    familyDisplay, familyRoute, familyName, familyAt, familyTag, hasFamily, familyVisible, owner, ctorAligned,
    eqDisplay, eqDenoted, atEq, eqInstalled, eqSeen, guarded, installed⟩ :=
    quotient_member_checked_root rep inv root isMember denoted kind call
  obtain ⟨savedDisp, savedKey, savedDisplay, savedName, savedRoute⟩ := tether checked ready fam storedEq hasFamily owner
  have sameDisplay := DenotesName.inj ready.packed.keys.keys savedDisplay eqDisplay
  have sameKey := Result.ok_injective ((sameDisplay ▸ savedRoute).symm.trans atEq)
  have equality := (sameKey ▸ savedName).functional eqDenoted
  subst storedEq
  let row : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q fam eq, false, false⟩
  let decl : Model.Decl := .quotient sig q
  let entry : Model.MEntry := ⟨⟨decl, [row], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  have bi : Relator.BiUnique (DenotesName checked) :=
    ⟨fun _ _ _ a b => DenotesName.inj ready.packed.keys.keys a b, fun _ _ _ a b => a.functional b⟩
  have params : sig.params.Nodup := (List.rel_nodup bi sigAt.2.1).mp distinct
  have envCall := insert_decl_env installed
  obtain ⟨vacant, _⟩ := env_insert_rows ready.packed.envRows envCall
  have absent : lookupDeclInMap s.env.decls d.name = .ok none := by
    rw [← declsEq, ready.packed.envRows.map, vacant]
  have notReserved := unprotected absent
  have fresh := install_fresh_name_repM ready.views ready.packed.keys.keys ready.packed.envRows inv sigAt.1 envCall
  have guard : ¬ ∃ old ∈ Model.logical k.toK.entries, ∃ eq', old.kind = .quotient q fam eq' := by
    refine quotient_member_model_excluded_of_readback ready inv isMember guarded
      shownName (fun h raw model eq' found rel tagged => buckets checked ready h raw model fam eq' found rel tagged) ?_
    intro h raw model eq' result logical hit denoted tagged found
    exact quotient_member_family_readback ready inv familyName familyAt familyTag logical denoted tagged isMember found
  have noStandard : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) → False := by
    rintro (eq | eq | eq | eq) <;> simp [eq, Model.isReservedName] at notReserved
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) row := by
    have facts := notReserved
    simp only [Model.isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at facts
    simp [row, Model.ReservedOK, facts]
  have layout : Model.RowsOfQuot k.toK.entries sig q (List.singleton row) :=
    ⟨fam, mk, eq, arity, params, fresh, reserved, canonicalEq, fun h => (noStandard h).elim,
      (fun impossible => (isMember impossible).elim), (fun _ => ⟨hasFamily, guard⟩),
      (fun ind => (ctorAligned ind).1), schema, rfl⟩
  have logicalName {nm : Model.Name} (atRow : ∃ r ∈ Model.logical k.toK.entries, r.name = nm) :
      nm ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named⟩ := atRow
    exact List.mem_map.mpr ⟨r, (List.mem_filter.mp mem).1, named⟩
  have familyInstalled : fam ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, mem, named, _⟩ := hasFamily
    exact logicalName ⟨r, mem, named⟩
  have eqInstalledInModel : eq ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    obtain ⟨r, _, mem, _, named, _⟩ := canonicalEq
    exact logicalName ⟨r, mem, named⟩
  have ctorFacts (ind : q = .ind) :
      mk ∈ (Model.allRows k.toK.entries).map Model.Row.name ∧ Model.Visible k mk := by
    obtain ⟨⟨r, mem, named, _⟩, seen⟩ := ctorAligned ind
    exact ⟨logicalName ⟨r, mem, named⟩, seen⟩
  have step : Model.KM.Step blake3 k (.session (.declare decl)) .ok k' := by
    apply Model.KM.Step.declareNow rep.notFailed.2 (by trivial)
      (show Model.RowsOf k.toK.entries (.quotient sig q) (List.singleton row) from layout)
      (quotient_rows_checks (sp := []) layout)
    · intro _ _ impossible
      cases impossible
    · exact quotient_declare_view rootView schema (fun impossible => (isMember impossible).elim)
        (fun _ => owner) (fun _ => ⟨familyInstalled, familyVisible⟩) ctorFacts ⟨eqInstalledInModel, eqVisible⟩
  have rowDen : DenotesRow checked d row := by
    refine ⟨sigAt.1, sigAt.2.1, sigAt.2.2, ?_, safe, total⟩
    rw [kind]
    cases q <;> rfl
  have nameOK := packed_quotient_row
    ⟨ready.packed.keys.keys, ready.packed.terms.phys, ready.packed.termNames⟩ sigAt kind (by cases q <;> decide)
  have rowOK : RowOK checked.t checked.env d := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), nameOK.names.1, ?_⟩
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · simp [kind]
    · intro text hq
      rw [kind] at hq
      cases hq
      exact ⟨toStr (quotientTag q), strOfString_toStr (lit_fits _ (by cases q <;> decide))⟩
  have rootOK : RootOK checked d.name d.ty :=
    quotient_root_ok ready sigAt.2.2 schema (fun _ => ⟨familyInstalled, familyVisible⟩)
      ctorFacts ⟨eqInstalledInModel, eqVisible⟩
  have modelRoot : k.isRoot = true := rep.views.rootEq.symm.trans root
  have eqGood : Leap.Statement.MultiProcess.IsEqName eq := by
    obtain ⟨r, mem, _, related⟩ := hasFamily
    obtain ⟨entry, present, inEntry⟩ := Model.mem_logical_toK mem
    simpa only [modelRoot, ↓reduceIte] using quot entry present r inEntry .type fam eq related
  have postQuot : QuotEqNameM6 k' := by
    intro e mem row atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior row atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      simpa only [k', modelRoot, ↓reduceIte] using eqGood
  exact ⟨checked, fam, eq, shown, ready, grown, viewsEq, declsEq, rowDen, shownName, shownAt,
    rowOK, rootOK, step, postQuot, installed⟩

private theorem quotient_display_key_stable {s checked first before : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {key shown display : U32}
    {nm : Model.Name}
    (rep : RepM s k g ctr) (ready : RepM checked k g ctr)
    (views : checked.views = s.views)
    (beforeViews : before.views = checked.views) (beforeKeys : before.env.name_keys = checked.env.name_keys)
    (denotes : DenotesName s key nm) (checkedName : DenotesName checked key nm)
    (screen : parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (checkedScreen : parse.views.Input.screen_copy_name checked key = .ok (.Ok ()))
    (origin : parse.views.Input.display_name s key = .ok (shown, first))
    (selected : parse.views.Input.display_name before key = .ok (display, before)) :
    display = shown := by
  by_cases shownExact : shown = key
  · subst shown
    by_contra changed
    have route := screened_copy_display_route ready.packed ready.views beforeViews beforeKeys
      checkedName checkedScreen selected changed
    have present : (∃ disp, lookupModU32 s.views.copy_of key = .ok (some disp)) ∨
        (∃ disp, lookupModU32 s.views.minted key = .ok (some disp)) := by
      rw [← views]
      rcases route with copy | ⟨_, minted⟩
      · exact .inl ⟨display, copy⟩
      · exact .inr ⟨display, minted⟩
    exact (display_name_of_copy_route rep.views rfl present origin).2.1 rfl
  · have fromRoute := screened_copy_display_route rep.packed rep.views rfl rfl
      denotes screen origin shownExact
    rw [← views, ← beforeViews] at fromRoute
    have present : (∃ disp, lookupModU32 before.views.copy_of key = .ok (some disp)) ∨
        (∃ disp, lookupModU32 before.views.minted key = .ok (some disp)) := by
      rcases fromRoute with copy | ⟨_, minted⟩
      · exact .inl ⟨shown, copy⟩
      · exact .inr ⟨shown, minted⟩
    have atRoute := (display_name_of_copy_route ready.views beforeViews present selected).2.2
    rcases fromRoute with oldCopy | ⟨oldNone, oldMinted⟩
    · rcases atRoute with newCopy | ⟨newNone, _⟩
      · exact Option.some.inj (Result.ok_injective (newCopy.symm.trans oldCopy))
      · rw [oldCopy] at newNone
        cases Result.ok_injective newNone
    · rcases atRoute with newCopy | ⟨_, newMinted⟩
      · rw [oldNone] at newCopy
        cases Result.ok_injective newCopy
      · exact Option.some.inj (Result.ok_injective (newMinted.symm.trans oldMinted))

private theorem quotient_root_gate_unprotected {s : parse.Input} {rows : U32 → Option env.Decl}
    {raw : declaration.Signature} {q : declaration.QuotientKind} {names types : alloc.vec.Vec U32} {taken : Bool}
    (envRows : EnvRows s.env rows) (root : s.root = true)
    (fresh : lookupDeclInMap s.env.decls raw.name = .ok none)
    (named : declaration.Declaration.names (.Quotient raw q) = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, rows key = none)
    (hroot : s.root = true → declaration.Input.root_declaration s (alloc.vec.Vec.deref names) (!taken) = .ok (.Ok ())) :
    synthetic.is_protected s.env raw.name = .ok false := by
  have contents : names.val = [raw.name] := by
    unfold declaration.Declaration.names at named
    obtain ⟨vec, pushed, named⟩ := bind_eq_ok named
    cases Result.ok_injective named
    exact Layered.Check.vec_push_val pushed
  have takenFalse : taken = false := htaken.mpr (by
    intro key mem
    rw [contents] at mem
    cases List.mem_singleton.mp mem
    exact rows_none_of_lookup envRows fresh)
  have allowed := hroot root
  rw [takenFalse, Bool.not_false] at allowed
  exact root_declaration_unprotected allowed raw.name
    (by rw [Layered.Check.vec_deref_val, contents]; exact List.mem_singleton_self _)

private theorem unprotected_model_name {s : parse.Input} {key : U32} {nm : Model.Name}
    (namesOK : NameTablesOK s.env)
    (denotes : DenotesName s key nm)
    (call : synthetic.is_protected s.env key = .ok false) :
    Model.isReservedName nm = false := by
  cases selected : Model.isReservedName nm
  · rfl
  · obtain ⟨spelling, plain, nonempty, eq, tested⟩ := fixed_reserved_name selected
    obtain ⟨written, atName, bytes⟩ := denotes_display namesOK denotes plain nonempty
    have same : written = spelling :=
      Slice.ext _ _ (List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) (bytes.trans eq.symm))
    subst written
    have hcast : (UScalar.cast .Usize key : Usize).val = key.val := cast_usize_val key
    have hlt : key.val < arenaLen s.env.names := namesOK.1.some_lt atName
    obtain ⟨er, her, hasRef⟩ := namesOK.1.get_uncached_of_arenaCell (i := UScalar.cast .Usize key) (by rwa [hcast])
    let nlen : Usize := s.env.names.base.len.wrapping_add s.env.names.tail.len
    have hnlen : verified_arena.Arena.len s.env.names = .ok nlen := by
      simp [nlen, verified_arena.Arena.len, storage.Base.impl.len, alloc.sync.Arc.deref, lift, bind_ok]
    have hnlenVal : nlen.val = arenaLen s.env.names := arena_len_of_bounded namesOK.1.bounded hnlen
    have hnotGe : ¬ (UScalar.cast .Usize key ≥ nlen) := by
      rw [ge_iff_le, UScalar.le_equiv, hnlenVal, hcast]; omega
    unfold synthetic.is_protected env.Environment.impl.names at call
    simp only [lift, bind_ok, hnlen, hnotGe, ↓reduceIte] at call
    erw [her] at call
    simp only [bind_ok, hasRef, alloc.sync.Arc.as_ref] at call
    obtain ⟨fixed, run, next⟩ := bind_eq_ok call
    cases fixed
    case true =>
      simp only [↓reduceIte] at next
      cases Result.ok_injective next
    unfold builtins.fixed_artifact_name at run
    obtain ⟨shape, read, run⟩ := bind_eq_ok run
    rcases tested with quotient | ⟨expected, atShape⟩
    · simp only [quotient, bind_ok] at run
      cases shape <;> cases Result.ok_injective run
    · have eq := Result.ok_injective (read.symm.trans atShape)
      subst shape
      cases Result.ok_injective run

private theorem screen_copy_name_grown {s out : parse.Input} {key : U32} {nm : Model.Name}
    (views : out.views = s.views)
    (old : DenotesName s key nm) (new : DenotesName out key nm)
    (screen : parse.views.Input.screen_copy_name s key = .ok (.Ok ())) :
    parse.views.Input.screen_copy_name out key = .ok (.Ok ()) := by
  have indexed {inp : parse.Input} (denoted : DenotesName inp key nm) :
      ∃ node, verified_arena.Arena.try_get env.NameKey.Insts.Leap_kernelStoragePageRecord
        inp.env.name_keys (UScalar.cast .Usize key) = .ok (some node) := by
    obtain ⟨node, read⟩ : ∃ node, arenaCell inp.env.name_keys key.val = some node := by
      cases denoted <;> exact ⟨_, ‹_›⟩
    exact ⟨node, (arena_cell_try_get (i := UScalar.cast .Usize key)).mp (by rwa [cast_usize_val])⟩
  obtain ⟨_, readOld⟩ := indexed old
  obtain ⟨_, readNew⟩ := indexed new
  have markOld := has_copy_component_of_denotes old
  have markNew := has_copy_component_of_denotes new
  unfold parse.views.Input.screen_copy_name at screen ⊢
  simp only [env.Environment.impl.name_keys, lift, bind_ok, readOld, core.option.Option.is_none,
    Option.isNone, Bool.false_eq_true, ↓reduceIte, markOld] at screen
  simp only [env.Environment.impl.name_keys, lift, bind_ok, readNew, core.option.Option.is_none,
    Option.isNone, Bool.false_eq_true, ↓reduceIte, markNew, views]
  split at screen
  · rename_i marked
    rw [ite_eq_left marked]
    obtain ⟨seen, mint, screen⟩ := bind_eq_ok screen
    rw [mint, bind_ok]
    cases seen
    · simp only [Bool.false_eq_true, ↓reduceIte] at screen ⊢
      obtain ⟨seen, copy, screen⟩ := bind_eq_ok screen
      rw [copy, bind_ok]
      cases seen
      · simp only [Bool.false_eq_true, ↓reduceIte] at screen
        unwind screen
        cases Result.ok_injective screen
      · rfl
    · rfl
  · rename_i unmarked
    rw [ite_eq_right unmarked]

private theorem quotient_member_root_inner_success {blake3 : List UInt8 → Model.Digest}
    {s before out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature}
    {qk : declaration.QuotientKind} {names types : alloc.vec.Vec U32} {taken : Bool}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = true) (isMember : (quotKindOfRaw qk) ≠ .type)
    (named : declaration.Declaration.names (.Quotient raw qk) = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, g.rows key = none)
    (hroot : s.root = true → declaration.Input.root_declaration s (alloc.vec.Vec.deref names) (!taken) = .ok (.Ok ()))
    (hscreen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (inner : QuotientInnerAccepted s raw qk before)
    (hregOk : taken = false → before.views.current.isSome → RegisterBacking before →
      parse.views.Input.register_installed before (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref types) = .ok out) :
    ∃ k' g' d, g'.marks = g.marks ∧ DenotesDeclaration s (.Quotient raw qk) d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  obtain ⟨row, sig, spelling, tag, inserted, cfg, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
    converted, ran, counted⟩ := inner
  change before = { inserted with count := before.count } at counted
  let q := quotKindOfRaw qk
  have asStr : declaration.QuotientKind.as_str qk = .ok (toStr (quotientTag q)) := by
    cases qk <;> rfl
  have spellingEq := Result.ok_injective (asStr.symm.trans spelled)
  subst spelling
  have tagEq : tag = quotientTag q :=
    stringOfStr_toStr (lit_fits _ (by cases qk <;> decide)) converted
  subst tag
  have rootView : k.isRoot = true → k.view.isSome := by
    intro _
    have active := root_declaration_in_module (hroot root)
    cases view : k.view with
    | none => rw [rep.views.viewMatch.1.mpr view] at active; cases active
    | some => rfl
  have unprotected (absent : lookupDeclInMap s.env.decls row.name = .ok none) :
      Model.isReservedName sig.name = false := by
    rw [rawName] at absent
    exact unprotected_model_name arenas.keys.tables rawSig.1
      (quotient_root_gate_unprotected rep.packed.envRows root absent named htaken hroot)
  have buckets (checked : parse.Input) (ready : RepM checked k g ctr) h raw r fam eq
      (atRow : g.rows h = some raw) (denoted : DenotesRow checked raw r)
      (kind : r.kind = .quotient (quotKindOfRaw qk) fam eq) :=
    ready.views.quotientDisplay h raw r (quotKindOfRaw qk) fam eq atRow denoted kind isMember
  have tether (checked : parse.Input) (ready : RepM checked k g ctr) fam eqName
      (family : ∃ r ∈ Model.logical k.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam eqName)
      (owner : k.ownerOf fam = k.view.map (·.module)) :
      ∃ disp key, DenotesName checked disp `Eq ∧ DenotesName checked key eqName ∧
        parse.views.Input.visible_constant checked disp = .ok key := by
    obtain ⟨disp, key, _, shown, actual, route, _, _, _, _, _⟩ := ready.views.rootQuotEqTether
      (ready.views.rootEq.trans (rep.views.rootEq.symm.trans root)) fam eqName family owner
    exact ⟨disp, key, shown, actual, route⟩
  obtain ⟨checked, fam, equality, shown, checkedRep, grows, viewsEq, declsEq, modelRow, shownName, ⟨first, showed⟩,
    settledDecls, typeRoot, step, postQuot, installed⟩ :=
    quotient_root_member_prepared (blake3 := blake3) rep inv quot root rootView isMember sigAt nodup rawKind
      safe total unprotected buckets tether ran
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv modelRow.name envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient q fam equality, false, false⟩
  let d : Model.Decl := .quotient sig q
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have checkedSig : DenotesSig checked row sig := sigAt.mono grows
  have kind_unique {inp : parse.Input} {q' : Model.QuotKind} {fam eq : Model.Name}
      (read : DenotesKind inp row.kind (.quotient q' fam eq)) : q' = q := by
    rw [rawKind] at read
    have parsed : quotKindOfStr? (quotientTag q) = some q := by cases qk <;> rfl
    exact Option.some.inj (read.symm.trans parsed)
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind
    (by cases qk <;> decide)
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow settledDecls
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  cases view : k.view with
  | none =>
    have active := root_declaration_in_module (hroot root)
    rw [rep.views.viewMatch.1.mpr view] at active
    cases active
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : before.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have takenFalse : taken = false := htaken.mpr (by
      intro key member
      have same : key = row.name := by
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      exact rows_none_of_lookup rep.packed.envRows (by rw [← declsEq, checkedRep.packed.envRows.map, vacant]))
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out :=
      hregOk takenFalse (by rw [current]; rfl) (RegisterBacking.of_repM_unchanged checkedRep packed viewBefore)
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have oldScreen := hscreen row.name (by rw [listNames.1]; exact List.mem_singleton_self _)
    have screenAt := screen_copy_name_grown viewsEq sigAt.1 checkedSig.1 oldScreen
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have memberDisplay : ∀ display,
        parse.views.Input.display_name before row.name = .ok (display, before) →
        ∀ q' fam eq, DenotesKind out row.kind (.quotient q' fam eq) → q' ≠ .type →
          DenotesName out display (Model.quotName q') := by
      intro display selected q' fam eq tagged _
      rw [kind_unique tagged]
      have beforeKeys : before.env.name_keys = checked.env.name_keys := by rw [counted]; exact keysKept
      have stable := quotient_display_key_stable rep checkedRep viewsEq viewBefore beforeKeys
        sigAt.1 checkedSig.1 oldScreen screenAt showed selected
      rw [stable]
      exact shownName.mono (nextGrow.trans (register_installed_sim packed register).1)
    have absent : lookupDeclInMap s.env.decls raw.name = .ok none := by
      rw [← rawName, ← declsEq, checkedRep.packed.envRows.map, vacant]
    have allowedChecked : synthetic.is_protected checked.env row.name = .ok false := by
      rw [protected_name_grown arenas.keys.tables checkedRep.packed.keys.keys.tables.1 sigAt.1 grows, rawName]
      exact quotient_root_gate_unprotected rep.packed.envRows root absent named htaken hroot
    have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) :=
      checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow memberDisplay
      noRec noMask rfl rfl owned (SPOnly.refl checked) installed (by rw [counted]) screenAt (fun _ => allowedChecked)
      (fun _ _ kind _ => (isMember (Model.Kind.quotient.inj kind).1).elim)
      namesEq typesEq register hprefixSafe installFactsFull
    refine ⟨k', g', d, rfl, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)

private theorem quotient_type_checked_root {cfg : limits.Config} {s out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {sig : Model.Signature}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (root : s.root = true)
    (denoted : DenotesSig s d sig) (kind : d.kind = .Quot "type")
    (call : quotientDeclareAt cfg s d (toStr "type") = .ok (.Ok (), out)) :
    ∃ (checked : parse.Input) (eqName : Model.Name) (eqKey eqDisp : U32),
      RepM checked k g ctr ∧ ArenasExtend s checked ∧ checked.views = s.views ∧
      checked.env.decls = s.env.decls ∧ DenotesSig checked d sig ∧
      TermClosed checked.t d.ty ∧ sig.params.length = 1 ∧
      Model.HasCanonicalEqAt eqName (Model.logical k.toK.entries) ∧ Model.Visible k eqName ∧
      sig.type = Model.canonicalQuotTypeAt .type sig.name `Quot.mk eqName sig.params ∧
      DenotesName checked eqDisp `Eq ∧ DenotesName checked eqKey eqName ∧
      parse.views.Input.visible_constant checked eqDisp = .ok eqKey ∧
      (g.rows eqKey).isSome ∧ checked.views.visible eqKey = .ok true ∧
      checked.insert_decl d = .ok (.Ok (), out) := by
  obtain ⟨spelling, shown, first, family, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, displayed, text, familyStage, nameMk, _, _, nameEq,
    visibleEq, _, _, primitive, _, validate, insert⟩ := quotient_declare_calls call
  obtain ⟨_, displayed⟩ := displayed.resolve_left (fun h => by rw [root] at h; cases h.1)
  have displayFrame := RegisterInstalledProof.display_name_onlyEnv displayed
  have displayKept := (display_name_frame displayed).1.1
  obtain ⟨firstRep, firstGrow⟩ := display_name_repM_sim (k := k)
    (by simpa only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] using rep) displayed
  simp only [rep.notFailed.2, Bool.false_eq_true, ↓reduceIte] at firstRep
  obtain ⟨_, famKey, famAt⟩ := familyStage.resolve_right (fun h => h.1 rfl)
  subst family
  subst selected
  obtain ⟨mkRep, mkGrow, shapeMk, keptMk, mkDisp, mkDisplay, mkRoute, mkName, mkDen, _⟩ :=
    quotient_prerequisite_root_route firstRep (by rw [displayFrame]; exact root)
      (displayName := `Quot.mk) (.inr (.inr ⟨rfl, rfl⟩)) nameMk
  obtain ⟨eqRep, eqGrow, shapeEq, keptEq, eqDisp, eqDisplay, eqRoute, eqName, eqDen, _⟩ :=
    quotient_prerequisite_root_route mkRep (by rw [shapeMk, displayFrame]; exact root)
      (displayName := `Eq) (.inl ⟨rfl, rfl⟩) nameEq
  have namesGrow := firstGrow.trans (mkGrow.trans eqGrow)
  have sigAt := denoted.mono namesGrow
  have wellFormed := packed_quotient_row
    ⟨eqRep.packed.keys.keys, eqRep.packed.terms.phys, eqRep.packed.termNames⟩ sigAt kind (by decide)
  have bound {key nm} (den : DenotesName atEq key nm) : key.val < arenaLen atEq.env.names := by
    rw [eqRep.packed.keys.keys.tables.2.2.1]
    cases den <;> exact eqRep.packed.keys.keys.tables.2.1.some_lt ‹_›
  have safe : ∀ key row, g.rows key = some row → row.unsafe_ = false →
      ∃ r ∈ Model.allRows k.toK.entries, DenotesRow atEq row r := by
    intro key row found safe
    obtain ⟨r, mem, den⟩ := eqRep.views.effectiveBackward key row found
    obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
    unfold Model.maskRow at den
    split at den
    · have impossible := den.unsafeEq
      simp [safe] at impossible
    · exact ⟨old, oldMem, den⟩
  have facts := quotient_check_primitive_facts (qk := .type) eqRep.packed.terms.phys eqRep.packed.termNames
    eqRep.packed.keys.keys eqRep.packed.envRows eqRep.packed.envNames eqRep.packed.envHandles
    safe inv.base sigAt ⟨wellFormed.handles, wellFormed.names⟩ sigAt.1 (mkDen.mono eqGrow)
    (by rintro _ ⟨⟩; exact bound eqDen) (quotient_ascii_decode (by decide) (by decide)) primitive
  obtain ⟨arity, all⟩ := facts.2.2 rfl
  obtain ⟨canonicalEq, schema⟩ := all eq eqName rfl eqDen
  obtain ⟨checkGrow, checkedRep⟩ := quotient_primitive_live_repM eqRep wellFormed
    (bound sigAt.1) (bound (mkDen.mono eqGrow)) (bound eqDen) primitive
  have eqInstalled : (g.rows eq).isSome := by
    obtain ⟨rEq, _, mem, _, same, _⟩ := canonicalEq
    have effective : Model.maskRow k.masked rEq ∈ k.effectiveRows :=
      List.mem_map_of_mem (List.mem_filter.mp mem).1
    obtain ⟨key, raw, found, den⟩ := eqRep.views.effectiveForward _ effective
    have namePreserved : (Model.maskRow k.masked rEq).name = rEq.name := by
      unfold Model.maskRow
      split <;> rfl
    have id := DenotesName.inj eqRep.packed.keys.keys eqDen
      ((namePreserved.trans same) ▸ (eqRep.packed.envRows.names key raw found ▸ den.name))
    rw [id, found]
    rfl
  have visible : parse.views.ModuleViews.visible atEq.views eq = .ok true := by
    unfold parse.views.Input.check_dependency_visibility at visibleEq
    obtain ⟨b, seen, outcome⟩ := bind_eq_ok visibleEq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at outcome
      obtain ⟨_, _, outcome⟩ := bind_eq_ok outcome
      cases Result.ok_injective outcome
    · exact seen
  have modelVisibility := (eqRep.views.viewMatch.2.2.2 _ _ eqInstalled eqDen).mp visible
  have grown := namesGrow.trans checkGrow
  have same := quotient_primitive_frame primitive
  have viewEq : checked.views = s.views := by rw [same, shapeEq, shapeMk, displayFrame]
  have declsEq : checked.env.decls = s.env.decls :=
    (congrArg (·.env.decls) same).trans (keptEq.1.trans (keptMk.1.trans displayKept.1))
  have validation := builtins_validate_quotient_terms kind validate
  have final : checked.insert_decl d = .ok (.Ok (), out) := by
    rw [validation] at insert
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok, alloc.sync.Arc.new] using insert
  have tyClosed := (check_closed_ok rep.packed.terms.phys.store closed).toTermClosed
  have shapeEqTy : sig.type = Model.canonicalQuotTypeAt .type sig.name `Quot.mk eqName sig.params :=
    schema.trans (by cases sig.params with | nil => rfl | cons u tail => cases tail <;> rfl)
  exact ⟨checked, eqName, eq, eqDisp, checkedRep, grown, viewEq, declsEq, denoted.mono grown,
    termClosed_mono tyClosed grown.2.2.1, arity, canonicalEq, modelVisibility, shapeEqTy,
    eqDisplay.mono checkGrow, eqDen.mono checkGrow, by rwa [same], eqInstalled, by rwa [same], final⟩

private theorem quotient_type_root_inner_success {blake3 : List UInt8 → Model.Digest}
    {s before out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature}
    {names types : alloc.vec.Vec U32} {taken : Bool}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (root : s.root = true)
    (named : declaration.Declaration.names (.Quotient raw .«Type») = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, g.rows key = none)
    (hroot : s.root = true → declaration.Input.root_declaration s (alloc.vec.Vec.deref names) (!taken) = .ok (.Ok ()))
    (hscreen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (inner : QuotientInnerAccepted s raw .«Type» before)
    (hregOk : taken = false → before.views.current.isSome → RegisterBacking before →
      parse.views.Input.register_installed before (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref types) = .ok out) :
    ∃ k' g' d, g'.marks = g.marks ∧ DenotesDeclaration s (.Quotient raw .«Type») d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  let arenas : DenotationArenasOK s :=
    ⟨rep.packed.keys.keys, rep.packed.terms.phys, rep.packed.termNames⟩
  obtain ⟨row, sig, spelling, tag, inserted, cfg, rawSig, sigAt, nodup, rawName, rawKind, safe, total, noId, spelled,
    converted, ran, counted⟩ := inner
  change before = { inserted with count := before.count } at counted
  have spellingEq : toStr "type" = spelling := Result.ok_injective spelled
  subst spelling
  have tagEq := lowered_quotient_tag spelled converted
  have tagIsType : tag = "type" := stringOfStr_toStr (lit_fits _ (by decide)) converted
  subst tag
  obtain ⟨checked, eqName, eqKey, eqDisp, checkedRep, grows, viewsEq, declsEq, checkedSig,
    closed, arity, eq, eqVisible, schema, eqDisplay, eqDenoted, atEq, eqInstalled, eqSeen, installed⟩ :=
    quotient_type_checked_root rep inv root sigAt rawKind ran
  have eqNameGood : Leap.Statement.MultiProcess.IsEqName eqName := by
    rcases visible_constant_val atEq with same | ⟨key, resolved, rfl⟩
    · exact .inl (DenotesName.functional (same ▸ eqDenoted) eqDisplay)
    · exact checkedRep.views.eqCopyIsEqName eqKey eqDisp eqName (.inr (.inr resolved)) eqDisplay eqDenoted
  have envCall := insert_decl_env installed
  obtain ⟨vacant, table, namesKept, _, keysKept, _⟩ := env_insert_rows checkedRep.packed.envRows envCall
  have actualFresh := install_fresh_name_repM checkedRep.views checkedRep.packed.keys.keys
    checkedRep.packed.envRows inv checkedSig.1 envCall
  let model : Model.Row := ⟨sig.name, sig.params, sig.type, .quotient .type sig.name eqName, false, false⟩
  let d : Model.Decl := .quotient sig .type
  let entry : Model.MEntry := ⟨⟨d, [model], true, []⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows row.name (some row) }
  have modelRow : DenotesRow checked row model := by
    refine ⟨checkedSig.1, checkedSig.2.1, checkedSig.2.2, ?_, safe, total⟩
    rw [rawKind]
    rfl
  have paramsDistinct : sig.params.Nodup := by
    have bi : Relator.BiUnique (DenotesName checked) :=
      ⟨fun _ _ _ a b => DenotesName.inj checkedRep.packed.keys.keys a b,
        fun _ _ _ a b => DenotesName.functional a b⟩
    exact (List.rel_nodup bi checkedSig.2.1).mp nodup
  have absent : lookupDeclInMap s.env.decls raw.name = .ok none := by
    rw [← rawName, ← declsEq, checkedRep.packed.envRows.map, vacant]
  have unprotected := quotient_root_gate_unprotected rep.packed.envRows root absent named htaken hroot
  have notReserved := unprotected_model_name arenas.keys.tables rawSig.1 unprotected
  have absentReserved := notReserved
  simp only [Model.isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at absentReserved
  have reserved : Model.ReservedOK (Model.allRows k.toK.entries) model := by
    simp [model, Model.ReservedOK, absentReserved]
  have noStandard : (sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨ sig.name = `Quot.ind) →
      sig.name = `Quot ∧ eqName = `Eq := by
    rintro (q | mk | lift | ind)
    · simp [q, Model.isReservedName] at notReserved
    · simp [mk, Model.isReservedName] at notReserved
    · simp [lift, Model.isReservedName] at notReserved
    · simp [ind, Model.isReservedName] at notReserved
  have rootView : k.isRoot = true → k.view.isSome := by
    intro _
    have active := root_declaration_in_module (hroot root)
    cases view : k.view with
    | none => rw [rep.views.viewMatch.1.mpr view] at active; cases active
    | some => rfl
  have step : Model.KM.Step blake3 k (.session (.declare d)) .ok k' :=
    quotient_type_model_step rep.notFailed.2 rootView
      arity paramsDistinct actualFresh eq eqVisible reserved noStandard schema
  have noMember : ∀ (input : parse.Input) q fam eq', DenotesKind input row.kind (.quotient q fam eq') → q = .type := by
    intro input q fam eq' den
    rw [rawKind] at den
    cases Option.some.inj den
    rfl
  have packedRow := packed_quotient_row
    ⟨checkedRep.packed.keys.keys, checkedRep.packed.terms.phys, checkedRep.packed.termNames⟩ checkedSig rawKind (by decide)
  have canEncode : StdModel.strOfString "type" = .ok (toStr "type") := strOfString_toStr (lit_fits _ (by decide))
  have settledDecls : RowOK checked.t checked.env row := by
    refine ⟨closed, ?_, ?_, ?_, ?_, (fun _ _ _ => ⟨safe, total⟩), packedRow.names.1, ?_⟩
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · simp [rawKind]
    · intro q hq
      rw [rawKind] at hq
      cases hq
      exact ⟨toStr "type", canEncode⟩
  have identity : DeclIdentityOK checked (k.toK.entries ++ [entry.toEntry])
      (Function.update (fun _ => none) row.name (some row)) := by
    intro h d hd
    by_cases same : h = row.name
    · subst h
      rw [Function.update_self] at hd
      cases Option.some.inj hd
      simp [noId]
    · rw [Function.update_of_ne same] at hd
      cases hd
  have noNamedDeps : sig.type = Model.canonicalQuotTypeAt .type `Quot `Quot.mk `Eq sig.params := by
    rw [schema]
    cases sig.params with
    | nil => rfl
    | cons u tail => cases tail <;> rfl
  have typeRoot : RootOK checked row.name row.ty :=
    quotient_type_root_ok checkedSig.2.2 noNamedDeps
  have rootOK : ∀ e ∈ declRoots row, RootOK checked row.name e := by
    intro e mem
    have same : e = row.ty := by simpa [declRoots, rawKind] using mem
    subst e
    exact typeRoot
  have installFacts := checked_single_install_frame entry checkedRep
    (repM_active_route_total checkedRep inv) packedRow settledDecls
    (by intro impossible; rw [total] at impossible; cases impossible)
    (by simp [declMeta, rawKind]) rootOK rfl identity
    (SPOnly.refl checked) (RepStep.refl checked) installed counted
  have installFactsFull := installFacts
  obtain ⟨nextGrow, healthy, packed, partialShape, live, marks, caches, jobs, identityPost⟩ := installFacts
  have viewBefore : before.views = checked.views := by
    rw [counted, (insert_decl_frame installed).1]
  have postQuot : QuotEqNameM6 k' := by
    intro e mem r atRow q fam equality kind
    rcases List.mem_append.mp mem with prior | this
    · exact quot e prior r atRow q fam equality kind
    · cases List.mem_singleton.mp this
      cases List.mem_singleton.mp atRow
      obtain ⟨rfl, rfl, rfl⟩ := Model.Kind.quotient.inj kind
      have modelRoot : k.isRoot = true := rep.views.rootEq.symm.trans root
      simpa only [k', modelRoot, ↓reduceIte] using eqNameGood
  cases view : k.view with
  | none =>
    have current := root_declaration_in_module (hroot root)
    rw [rep.views.viewMatch.1.mpr view] at current
    cases current
  | some v =>
    obtain ⟨ord, _, active, _⟩ := checkedRep.views.viewMatch.2.2.1 v view
    have current : before.views.current = some ord := viewBefore.symm ▸ active
    have listNames : names.val = List.singleton row.name ∧ types.val = [] := by
      unfold declaration.Declaration.names at named
      obtain ⟨ns, pushed, result⟩ := bind_eq_ok named
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective result)
      exact ⟨by rw [Layered.Check.vec_push_val pushed, rawName]; rfl, rfl⟩
    have takenFalse : taken = false := htaken.mpr (by
      intro key member
      have same : key = row.name := by
        rw [listNames.1] at member
        exact List.mem_singleton.mp member
      subst key
      exact rows_none_of_lookup rep.packed.envRows (by rw [← declsEq, checkedRep.packed.envRows.map, vacant]))
    have register : parse.views.Input.register_installed before names.deref types.deref = .ok out :=
      hregOk takenFalse (by rw [current]; rfl) (RegisterBacking.of_repM_unchanged checkedRep packed viewBefore)
    have namesEq : names.deref.val = [row.name] := by
      rw [Layered.Check.vec_deref_val]
      exact listNames.1
    have typesEq : types.deref.val = [] := by
      simpa only [Layered.Check.vec_deref_val] using listNames.2
    have oldScreen := hscreen row.name (by rw [listNames.1]; exact List.mem_singleton_self _)
    have screenAt := screen_copy_name_grown viewsEq sigAt.1 checkedSig.1 oldScreen
    have noRec : ∀ np ni nm nmin rules kf ind, row.kind ≠ .Recursor np ni nm nmin rules kf ind := by
      intro _ _ _ _ _ _ _ shape
      rw [rawKind] at shape
      cases shape
    have noMask : Model.maskRow k.masked model = model := maskRow_of_fresh_name inv view actualFresh.2.1
    have owned : entry.owner = some v.module := by simp [entry, view]
    have allowedChecked : synthetic.is_protected checked.env row.name = .ok false := by
      rw [protected_name_grown arenas.keys.tables checkedRep.packed.keys.keys.tables.1 sigAt.1 grows, rawName]
      exact unprotected
    obtain ⟨afterGrow, route, post⟩ := register_checked_single entry checkedRep inv view modelRow
      (fun _ _ _ _ _ kind other => (other (noMember out _ _ _ kind)).elim)
      noRec noMask rfl rfl owned (SPOnly.refl checked) installed (by rw [counted]) screenAt (fun _ => allowedChecked)
      (fun _ _ kind _ => by
        obtain ⟨_, _, rfl⟩ := Model.Kind.quotient.inj kind
        obtain ⟨rEq, rRefl, hrEqLog, _, hrEqName, _, ⟨rec_, refl_, res_, idx_, hrEqKind⟩, _⟩ := eq
        have hrEqEff : rEq ∈ k.effectiveRows :=
          (List.mem_filter.mp ((Model.KM.inv_effectiveRows_safe_eq inv).symm ▸ hrEqLog)).1
        obtain ⟨hEq, dEq, hdEq, hdenEq⟩ := checkedRep.views.effectiveForward rEq hrEqEff
        have hEqKey : hEq = eqKey := DenotesName.inj checkedRep.packed.keys.keys
          (checkedRep.packed.envRows.names hEq dEq hdEq ▸ hdenEq.name) (hrEqName ▸ eqDenoted)
        subst hEq
        have hnoAx : NotAxiomOrDefinition dEq.kind := by
          constructor
          · intro hk
            have h := hdenEq.kind; rw [hk, hrEqKind] at h; cases h
          · intro value hints hk
            have h := hdenEq.kind; rw [hk, hrEqKind] at h; cases h
        have hnoOp : dEq.kind ≠ .Opaque := fun hk => by
          have h := hdenEq.kind; rw [hk, hrEqKind] at h; cases h
        have hcoEq : eqKey ≠ eqDisp → lookupModU32 checked.views.copy_of eqKey = .ok (some eqDisp) := by
          intro hne
          rcases visible_constant_val atEq with same | ⟨key, resolved, hkEq⟩
          · exact (hne same).elim
          · subst key
            rcases (checkedRep.views.displayRouting.2.1 eqDisp eqKey resolved).2.1 with same | hco | hmi
            · exact (hne same).elim
            · exact hco
            · exact checkedRep.views.eqMintedInstalledCopyOf eqKey eqDisp hmi eqDisplay eqInstalled
        exact ⟨eqDisp, eqKey, dEq, eqDisplay, eqDenoted, atEq, hdEq, hnoAx, hnoOp, eqSeen, hcoEq⟩)
      namesEq typesEq register
      (checkedRep.prefixSafeRowRefs.append_non_former_ctor fun r hr _ _ hkind => by
        rcases List.mem_singleton.mp hr with rfl
        rcases hkind with hf | ⟨_, _, _, hc⟩
        · simp [model, Model.Kind.isFormer] at hf
        · simp [model] at hc)
      installFactsFull
    refine ⟨k', g', d, rfl, ⟨rawSig, rfl⟩, step, grows.trans afterGrow, postQuot, ?_, post⟩
    intro activeView kept display dest namedEq resolved present visible
    have viewsKeep : out.views.current = checked.views.current := by rw [viewsEq]; exact kept
    have beforeRoute : parse.views.Input.visible_constant checked display = .ok dest := by
      simpa only [parse.views.Input.visible_constant, viewsEq] using resolved
    exact route (viewsEq.symm ▸ activeView) viewsKeep display dest (namedEq.mono grows) beforeRoute present
      (viewsEq.symm ▸ visible)


/-- An accepted quotient arm of `declare_inner` on a module input steps the model and keeps the representation with
the marks of the ghost unchanged. -/
private theorem quotient_declaration_inner_success {blake3 : List UInt8 → Model.Digest}
    {s before out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat} {raw : declaration.Signature}
    {qk : declaration.QuotientKind} {names types : alloc.vec.Vec U32} {taken : Bool}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (quot : QuotEqNameM6 k)
    (named : declaration.Declaration.names (.Quotient raw qk) = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, g.rows key = none)
    (hroot : s.root = true → declaration.Input.root_declaration s (alloc.vec.Vec.deref names) (!taken) = .ok (.Ok ()))
    (hscreen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (inner : QuotientInnerAccepted s raw qk before)
    (hregOk : taken = false → before.views.current.isSome → RegisterBacking before →
      parse.views.Input.register_installed before (alloc.vec.Vec.deref names) (alloc.vec.Vec.deref types) = .ok out)
    (hregSkip : (taken = true ∨ before.views.current = none) → out = before) :
    ∃ k' g' d, g'.marks = g.marks ∧ DenotesDeclaration s (.Quotient raw qk) d ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧ RepM out k' g' ctr := by
  by_cases isType : qk = .«Type»
  · subst qk
    cases root : s.root
    · exact quotient_type_nonroot_inner_success rep inv quot root named htaken inner hregOk hregSkip
    · exact quotient_type_root_inner_success rep inv quot root named htaken hroot hscreen inner hregOk
  · have isMember : quotKindOfRaw qk ≠ .type := by
      cases qk <;> simp_all [quotKindOfRaw]
    cases root : s.root
    · exact quotient_member_nonroot_inner_success rep inv quot root isMember named htaken fresh inner
        hregOk hregSkip
    · exact quotient_member_root_inner_success rep inv quot root isMember named htaken hroot hscreen fresh
        inner hregOk

/-! ## Generated-run module caller connecting `ModuleDeclare` to `inductive_checked_block_runP`

Connects the module declaration path under `RepM` directly to the shared view-neutral checked-block
core `inductive_checked_block_runP` (`CheckedBlock.lean`), handling refusal (`NeutralFailCore` +
`BlockPackedFrame` → `RepMFailed`) and fresh inductive acceptance (rebuilding `RepPacked`, deriving
the output-arena declaration-count room bound via `effectiveRows_room_at_output_names` for the
conditional `mapLen` clause, and closing inactive views via `append_inactive_block_views_grow`).
-/

section InductiveRunM6

open Leap.Statement Leap.Host Leap.Host.PureRun

/-- A packed module input supplies the view-neutral checked-block input `BlockInputNeutral` at its
effective model rows. -/
theorem BlockInputNeutral.of_repM {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) :
    BlockInputNeutral s k.toK g k.effectiveRows := by
  have nameTotal : NameMapTotal s.env := fun text => hrep.packed.nameMapFlat.total text trivial
  have routeTotal : SpellingRouteTotal s := repM_active_route_total hrep hinv
  have maskName (r : Model.Row) : (Model.maskRow k.masked r).name = r.name := by
    unfold Model.maskRow
    split <;> rfl
  refine
    { store := hrep.packed.storeCore
      partialShape := hrep.partialShape
      live := hrep.live
      checkers := EnvOK.of_live_cached hrep.live hrep.caches.cached nameTotal routeTotal
      identity := hrep.identityOK
      unpoisoned := hrep.notFailed.1
      forward := hrep.views.effectiveForward
      backward := hrep.views.effectiveBackward
      rowsSafe := Model.KM.inv_effectiveRows_safe_eq hinv
      rowNames := fun nm => by
        simp only [Model.KM.effectiveRows, List.map_map, Function.comp_def, maskName]
      recursorsEq := fun _ hk => Model.KM.inv_effectiveRows_recursor_iff hinv hk
      predecessorSupport := fun _ sp d rs spelled seeds =>
        module_predecessor_support hrep hinv spelled (by
          intro n hn r hr eq
          obtain ⟨h, den, dec⟩ := seeds n hn r hr eq
          exact (hrep.views.visibleModelRow hrep.packed.envRows den dec).2)
      safeRefs := hrep.safeRowRefs_logical hinv
      strLitSafe := fun r hrLog hstr nm hnm => by
        obtain ⟨hrAll, hsafe⟩ := List.mem_filter.mp hrLog
        obtain ⟨e0, he0, hre0⟩ := List.mem_flatMap.mp hrAll
        obtain ⟨me, hme, rfl⟩ := List.mem_map.mp he0
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hme
        have hall := hinv.strLitSafe j _ (List.getElem?_eq_getElem hj) ⟨r, hre0, hsafe, hstr⟩
        obtain ⟨rx, hrxTake, hrxNm⟩ := List.mem_map.mp (hall nm hnm).1
        obtain ⟨hrxFlat, hrxS⟩ := List.mem_filter.mp hrxTake
        obtain ⟨eT, heT, hrxE⟩ := List.mem_flatMap.mp hrxFlat
        exact List.mem_map.mpr
          ⟨rx, List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨eT, List.mem_of_mem_take heT, hrxE⟩, hrxS⟩, hrxNm⟩
      caches := hrep.caches
      jobs := hrep.jobs
      marks :=
        { holders := hrep.packed.unleased.1
          savedUndo := hrep.packed.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          journaled := hrep.marks.journaled
          readers := hrep.marks.readers
          transaction := hrep.marks.transaction
          depUndo := hrep.marks.depUndo
          outermost := hrep.marks.outermost }
      context := ContextWellFormed.of_cached hrep.caches.cached
      views :=
        { closures := fun _ _ => hrep.views.viewsBases.2 }
      nameMapTotal := nameTotal
      spellingRoute := routeTotal }

/-- A packed module input supplies the reads needed by `identical_redeclaration_reads_src`. -/
theorem IdenticalReads.of_repM {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) : IdenticalReads s where
  levels := hrep.packed.terms.phys.levels.mem
  scope := hrep.packed.terms.phys.store.terms.store
  keys := hrep.packed.keys.keys.tables.2.1
  names := hrep.packed.keys.keys.tables.1
  declMap := fun fm hfm => (hrep.packed.declsFlat.flatOK fm hfm).1

/-- Transport `RepMarksM` across the view-neutral checked-block frame when only `rows` and
`k.failed` change (refusal path). -/
theorem RepMarksM.of_block_frame_fail {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rows' : U32 → Option env.Decl}
    (hmarks : RepMarksM s k g ctr)
    (grow : ArenasExtend s s')
    (bf : BlockFrame s s') (pf : BlockPackedFrame s s')
    (bmr : BlockMarksReads s' g) (bmk : BlockMarksKept s s') :
    RepMarksM s' { k with failed := true } { g with rows := rows' } ctr where
  mark := hmarks.mark
  readers := bmr.readers
  transaction := bmr.transaction
  parents := hmarks.parents
  owners := hmarks.owners
  journaled := bmr.journaled
  modules := by rw [bf.1]; exact hmarks.modules
  ordinals := by rw [bf.1]; exact hmarks.ordinals
  artifacts := by rw [bf.1]; exact hmarks.artifacts
  copies := by rw [bf.1]; exact hmarks.copies
  copyOf := by rw [bf.1]; exact hmarks.copyOf
  ownerUndo := by rw [bf.1]; exact hmarks.ownerUndo
  repeatedWF := by rw [bf.1]; exact hmarks.repeatedWF
  parentsIdentitiesWF := by rw [bf.1]; exact hmarks.parentsIdentitiesWF
  viewChain := by rw [bf.1]; exact hmarks.viewChain
  chain := by
    obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.chain
    refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    exact (related a ha s.t (List.mem_singleton_self _)).trans grow.1
  nameChain := by
    obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.nameChain
    refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    cases List.mem_singleton.mp hb
    have hr := related a ha s.env (List.mem_singleton_self _)
    exact ⟨hr.1.trans grow.2.1.1, hr.2.trans grow.2.1.2⟩
  depUndo := bmr.depUndo
  outermost := bmr.outermost
  depUndoDesc := hmarks.depUndoDesc
  outermostUndo := hmarks.outermostUndo
  constant := fun m hm =>
    let ⟨h1, h2, h3⟩ := hmarks.constant m hm
    ⟨h1.trans bmk.1.symm, h2.trans bf.2.1.symm, h3.trans bmk.2.symm⟩
  natives := fun m hm => by rw [bf.1]; exact hmarks.natives m hm
  savedBaseLen := fun m hm =>
    pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedBaseLen m hm)
  savedPackedHints := fun m hm =>
    pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedPackedHints m hm)
  savedBaseImage := fun m hm img himg =>
    (hmarks.savedBaseImage m hm img himg).of_blockPackedFrame pf
  model := { hmarks.model.of_same_entries_marks (k' := { k with failed := true }) rfl rfl rfl with }
  markViews := fun i m mk hm hmk => by
    obtain ⟨hcur, hrv⟩ := hmarks.markViews i m mk hm hmk
    exact ⟨hcur, { hrv with }⟩
  rootView := fun i m mk hm hmk hvw => bf.2.2.1.trans (hmarks.rootView i m mk hm hmk hvw)

/-- Transport `RepMarksM` across the view-neutral checked-block frame when appending one checked
entry `entry` (acceptance path, before any `register_installed`). -/
theorem RepMarksM.of_block_frame_accept {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rows' : U32 → Option env.Decl} {entry : Model.MEntry}
    (hmarks : RepMarksM s k g ctr)
    (grow : ArenasExtend s s')
    (bf : BlockFrame s s') (pf : BlockPackedFrame s s')
    (bmr : BlockMarksReads s' g) (bmk : BlockMarksKept s s') :
    RepMarksM s' { k with entries := k.entries ++ [entry] } { g with rows := rows' } ctr := by
  have htake : ∀ mk ∈ k.marks, (k.entries ++ [entry]).take mk.len = k.entries.take mk.len :=
    fun mk hmk => List.take_append_of_le_length (hmarks.model.markBounds mk hmk)
  have htakeToK : ∀ mk ∈ k.marks,
      ({ k with entries := k.entries ++ [entry] } : Model.KM).toK.entries.take mk.len =
      k.toK.entries.take mk.len := fun mk hmk => by
    simp only [Model.KM.toK, ← List.map_take, htake mk hmk]
  refine
    { mark := hmarks.mark
      readers := bmr.readers
      transaction := bmr.transaction
      parents := hmarks.parents
      owners := hmarks.owners
      journaled := bmr.journaled
      modules := by rw [bf.1]; exact hmarks.modules
      ordinals := by rw [bf.1]; exact hmarks.ordinals
      artifacts := by rw [bf.1]; exact hmarks.artifacts
      copies := by rw [bf.1]; exact hmarks.copies
      copyOf := by rw [bf.1]; exact hmarks.copyOf
      ownerUndo := by rw [bf.1]; exact hmarks.ownerUndo
      repeatedWF := by rw [bf.1]; exact hmarks.repeatedWF
      parentsIdentitiesWF := by rw [bf.1]; exact hmarks.parentsIdentitiesWF
      viewChain := by rw [bf.1]; exact hmarks.viewChain
      chain := by
        obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.chain
        refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        cases List.mem_singleton.mp hb
        exact (related a ha s.t (List.mem_singleton_self _)).trans grow.1
      nameChain := by
        obtain ⟨earlier, _, related⟩ := List.pairwise_append.mp hmarks.nameChain
        refine List.pairwise_append.mpr ⟨earlier, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        cases List.mem_singleton.mp hb
        have hr := related a ha s.env (List.mem_singleton_self _)
        exact ⟨hr.1.trans grow.2.1.1, hr.2.trans grow.2.1.2⟩
      depUndo := bmr.depUndo
      outermost := bmr.outermost
      depUndoDesc := hmarks.depUndoDesc
      outermostUndo := hmarks.outermostUndo
      constant := fun m hm =>
        let ⟨h1, h2, h3⟩ := hmarks.constant m hm
        ⟨h1.trans bmk.1.symm, h2.trans bf.2.1.symm, h3.trans bmk.2.symm⟩
      natives := fun m hm => by rw [bf.1]; exact hmarks.natives m hm
      savedBaseLen := fun m hm =>
        pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedBaseLen m hm)
      savedPackedHints := fun m hm =>
        pf.terms.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hmarks.savedPackedHints m hm)
      savedBaseImage := fun m hm img himg =>
        (hmarks.savedBaseImage m hm img himg).of_blockPackedFrame pf
      model :=
        { lenEq := hmarks.model.lenEq
          markBounds := fun mk hmk =>
            Nat.le_trans (hmarks.model.markBounds mk hmk) (by simp)
          markDesc := hmarks.model.markDesc
          markArtBounds := hmarks.model.markArtBounds
          markArtDesc := hmarks.model.markArtDesc
          markIdentity := fun i hi => by
            have hmkMem : k.marks[i]'(hmarks.model.lenEq ▸ hi) ∈ k.marks := List.getElem_mem _
            change DeclIdentityOK (g.marks[i]'hi).inpC
              (({ k with entries := k.entries ++ [entry] } : Model.KM).toK.entries.take
                (k.marks[i]'(hmarks.model.lenEq ▸ hi)).len) (g.marks[i]'hi).rowsC
            rw [htakeToK _ hmkMem]
            exact hmarks.model.markIdentity i hi
          markChecked := fun i hi e he => by
            have hmkMem : k.marks[i]'(hmarks.model.lenEq ▸ hi) ∈ k.marks := List.getElem_mem _
            change e ∈ (k.entries ++ [entry]).take (k.marks[i]'(hmarks.model.lenEq ▸ hi)).len at he
            rw [htake _ hmkMem] at he
            exact hmarks.model.markChecked i hi e he }
      markViews := fun i m mk hm hmk => by
        obtain ⟨hcur, hrv⟩ := hmarks.markViews i m mk hm hmk
        refine ⟨hcur, ?_⟩
        have hmkMem : mk ∈ k.marks := List.mem_of_getElem? hmk
        have hteq := htake mk hmkMem
        dsimp only
        rw [hteq]
        exact hrv
      rootView := fun i m mk hm hmk hvw => bf.2.2.1.trans (hmarks.rootView i m mk hm hmk hvw) }

/-- Every row of an accepted inductive block is a former, constructor, or recursor — never a
quotient — and the block is nonempty (`b.types ≠ []`). -/
private theorem inductive_rowsOf_no_quotient_and_nonempty {es : List Model.Entry}
    {b : Model.BlockDecl} {rs : List Model.Row}
    (hrows : Model.RowsOf es (.inductive b.params b.types) rs) :
    0 < rs.length ∧ ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName := by
  have hnonempty_and_kinds :
      ∀ {rs : List Model.Row},
        (∃ syn, Model.BlockLayoutPos (Model.logical es) b syn rs) ∨ Model.BlockUnsafeLayout b rs →
        0 < rs.length ∧ ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName := by
    intro rs' hlay
    have hpos : 0 < rs'.length := by
      rcases hlay with ⟨syn, hbl⟩ | ⟨_, _, _, _, _, _, hne, _, _, _, _, _, hlen, _⟩
      · have hne : 0 < b.types.length := List.length_pos_iff.mpr hbl.1
        have hlen := hbl.2.2.2.2.2.2.2.2.2.1
        omega
      · have hne' : 0 < b.types.length := List.length_pos_iff.mpr hne
        omega
    refine ⟨hpos, fun r hr qk fam eqName hq => ?_⟩
    obtain ⟨idx, hidx, hrAt⟩ := List.getElem_of_mem hr
    rcases hlay with ⟨syn, hbl⟩ | ⟨ps, nst, rec_, refl_, res, idxLs, hne, _, _, _, _, _, hlen, hform, hctors, hprim, haux, _⟩
    · have hlen := hbl.2.2.2.2.2.2.2.2.2.1
      have hform := hbl.2.2.2.2.2.2.2.2.2.2.1
      have hctors := hbl.2.2.2.2.2.2.2.2.2.2.2.1
      have hgen : Model.GenRestoreOK (Model.logical es) b syn rs' :=
        hbl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      by_cases h1 : idx < b.types.length
      · obtain ⟨r0, hr0, _, _, _, hk⟩ := hform ⟨idx, h1⟩
        rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hr0
        rw [← hr0, hrAt, hq] at hk; cases hk
      · by_cases h2 : idx < b.types.length + Model.totalCtorsT b
        · have hsub : idx - b.types.length < ((rs'.drop b.types.length).take (Model.totalCtorsT b)).length := by
            rw [List.length_take, List.length_drop]; omega
          have hmemC : rs'[idx] ∈ (rs'.drop b.types.length).take (Model.totalCtorsT b) := by
            have hget : ((rs'.drop b.types.length).take (Model.totalCtorsT b))[idx - b.types.length]'hsub = rs'[idx] := by
              rw [List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [← hget]; exact List.getElem_mem hsub
          obtain ⟨ic, _, _, hk⟩ := List.Forall₂.mem_right hctors _ hmemC
          rw [hrAt, hq] at hk; cases hk
        · obtain ⟨_, _, _, _, _, _, _, hinst⟩ := hgen
          obtain ⟨hlenG, hrecs⟩ := hinst
          have hsub : idx - (b.types.length + Model.totalCtorsT b) < syn.restored.length := by omega
          obtain ⟨r0, hr0, _, _, _, _, _, _, _, hk, _⟩ := hrecs ⟨idx - (b.types.length + Model.totalCtorsT b), hsub⟩
          have hsum : b.types.length + Model.totalCtorsT b + (idx - (b.types.length + Model.totalCtorsT b)) = idx := by omega
          rw [hsum, List.getElem?_eq_getElem hidx, hrAt, Option.some.injEq] at hr0
          rw [← hr0, hq] at hk; cases hk
    · by_cases h1 : idx < b.types.length
      · obtain ⟨r0, _, hr0, _, _, hk⟩ := hform ⟨idx, h1⟩
        rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hr0
        rw [← hr0, hrAt, hq] at hk; cases hk
      · by_cases h2 : idx < b.types.length + Model.totalCtorsT b
        · have hsub : idx - b.types.length < ((rs'.drop b.types.length).take (Model.totalCtorsT b)).length := by
            rw [List.length_take, List.length_drop]; omega
          have hmemC : rs'[idx] ∈ (rs'.drop b.types.length).take (Model.totalCtorsT b) := by
            have hget : ((rs'.drop b.types.length).take (Model.totalCtorsT b))[idx - b.types.length]'hsub = rs'[idx] := by
              rw [List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [← hget]; exact List.getElem_mem hsub
          obtain ⟨ic, _, _, hk⟩ := List.Forall₂.mem_right hctors _ hmemC
          rw [hrAt, hq] at hk; cases hk
        · by_cases h3 : idx < b.types.length + Model.totalCtorsT b + b.types.length
          · have hsub : idx - (b.types.length + Model.totalCtorsT b) < b.types.length := by omega
            obtain ⟨r0, hr0, _, _, _, _, _, _, _, hk⟩ := hprim ⟨idx - (b.types.length + Model.totalCtorsT b), hsub⟩
            have hsum : b.types.length + Model.totalCtorsT b + (idx - (b.types.length + Model.totalCtorsT b)) = idx := by omega
            rw [hsum, List.getElem?_eq_getElem hidx, hrAt, Option.some.injEq] at hr0
            rw [← hr0, hq] at hk; cases hk
          · have hsub : idx - (b.types.length + Model.totalCtorsT b + b.types.length) < nst := by omega
            obtain ⟨r0, _, _, hr0, _, _, _, _, _, _, _, _, hk⟩ := haux ⟨idx - (b.types.length + Model.totalCtorsT b + b.types.length), hsub⟩
            have hsum : b.types.length + Model.totalCtorsT b + b.types.length +
                (idx - (b.types.length + Model.totalCtorsT b + b.types.length)) = idx := by omega
            rw [hsum, List.getElem?_eq_getElem hidx, hrAt, Option.some.injEq] at hr0
            rw [← hr0, hq] at hk; cases hk
  simp only [Model.RowsOf, Model.BlockRows] at hrows
  obtain ⟨_, _, hlay⟩ := hrows
  split at hlay
  · exact hnonempty_and_kinds (.inr hlay)
  · obtain ⟨syn, hbl⟩ := hlay
    exact hnonempty_and_kinds (.inl ⟨syn, hbl⟩)

/-- Assemble `Model.DeclareViewOK` for an accepted inductive block from `BlockResolutionWitness`. -/
private theorem declareViewOK_of_block_resolution {s out : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {b : Model.BlockDecl} {sp : List Model.Name} {rs : List Model.Row}
    (hrep : RepM s k g ctr) (grow : ArenasExtend s out)
    (hrootView : k.isRoot = true → k.view.isSome)
    (hrows : Model.RowsOf k.toK.entries (.inductive b.params b.types) rs)
    (hw : BlockResolutionWitness s out g.rows b sp rs) :
    Model.DeclareViewOK k (.inductive b.params b.types) sp rs := by
  have visOfDecl : ∀ {h n}, DenotesName out h n → Declared s h →
      n ∈ (Model.allRows k.toK.entries).map (·.name) ∧ Model.Visible k n := by
    intro h n hden hdec
    obtain ⟨raw, hcall⟩ := hdec
    obtain ⟨hvis, hfound⟩ := get_dependency_fields hcall
    have hhit := (env_get_rows hrep.packed.envRows h raw).mp hfound
    obtain ⟨rEff, hrEffMem, hrEffDen⟩ := hrep.views.effectiveBackward h raw hhit
    have hdenS : DenotesName s h rEff.name := (hrep.packed.envRows.names h raw hhit) ▸ hrEffDen.name
    have hsame : rEff.name = n := (hdenS.mono grow).functional hden
    exact hrep.views.visibleModelRow hrep.packed.envRows (hsame ▸ hdenS) ⟨raw, hcall⟩
  have visOfSafeLit : ∀ {h d0 nm}, DenotesName out h nm → g.rows h = some d0 →
      d0.unsafe_ = false → d0.«partial» = false → s.views.visible h = .ok true →
      nm ∈ (Model.logical k.toK.entries).map (·.name) ∧ Model.Visible k nm := by
    intro h d0 nm hden hrow hu hp hvis
    obtain ⟨rEff, hrEffMem, hrEffDen⟩ := hrep.views.effectiveBackward h d0 hrow
    have hdenS : DenotesName s h rEff.name := (hrep.packed.envRows.names h d0 hrow) ▸ hrEffDen.name
    have hsame : rEff.name = nm := (hdenS.mono grow).functional hden
    have hsafeEff : rEff.safe = true := by
      simp [Model.Row.safe, hrEffDen.unsafeEq.symm.trans hu, hrEffDen.partialEq.symm.trans hp]
    obtain ⟨r0, hr0All, hr0Eq⟩ := List.mem_map.mp hrEffMem
    have hsafe0 : r0.safe = true := by
      unfold Model.maskRow at hr0Eq
      split at hr0Eq
      · rw [← hr0Eq] at hsafeEff; simp [Model.Row.safe] at hsafeEff
      · rw [hr0Eq]; exact hsafeEff
    have hr0Nm : r0.name = nm := by
      have hm : (Model.maskRow k.masked r0).name = r0.name := by unfold Model.maskRow; split <;> rfl
      rw [← hm, hr0Eq, hsame]
    refine ⟨List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0All, hsafe0⟩, hr0Nm⟩, ?_⟩
    exact (hrep.views.viewMatch.2.2.2 h nm (by simp [hrow]) (hsame ▸ hdenS)).mp hvis
  refine ⟨hrootView, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hfix, hsp, h, hden, hdec⟩ := hw.spelled n hn
    obtain ⟨hmem, hvis⟩ := visOfDecl hden hdec
    exact ⟨hfix, hsp, hmem, hvis⟩
  · intro n hn
    rcases hw.deps n hn with hmem | ⟨h, hden, hdec⟩
    · exact .inr hmem
    · exact .inl (visOfDecl hden hdec)
  · intro r hr qk fam eqName hq _
    exact ((inductive_rowsOf_no_quotient_and_nonempty hrows).2 r hr qk fam eqName hq).elim
  · intro hnat nm hnm
    obtain ⟨h, d0, hden, hrow, hu, hp, hvis⟩ := hw.natLit hnat nm hnm
    exact visOfSafeLit hden hrow hu hp hvis
  · intro hstr nm hnm
    obtain ⟨h, d0, hden, hrow, hu, hp, hvis⟩ := hw.strLit hstr nm hnm
    exact visOfSafeLit hden hrow hu hp hvis

/-- Extend `PrefixSafeRowRefs` when appending a checked inductive entry whose full logical rows
satisfy `SafeRowRefs`. -/
private theorem prefixSafeRowRefs_append_inductive {es : List Model.Entry} {eNew : Model.Entry}
    (hprev : PrefixSafeRowRefs es)
    (hsafe : SafeRowRefs (Model.logical (es ++ [eNew]))) :
    PrefixSafeRowRefs (es ++ [eNew]) := by
  intro i e hi ⟨e₀, he₀, hfalse⟩ r hr huns hpar hkind ex hex n hn
  by_cases hlt : i < es.length
  · rw [List.getElem?_append_left hlt] at hi
    have htake : (es ++ [eNew]).take (i + 1) = es.take (i + 1) :=
      List.take_append_of_le_length (Nat.succ_le_of_lt hlt)
    rw [htake] at he₀ ⊢
    exact hprev i e hi ⟨e₀, he₀, hfalse⟩ r hr huns hpar hkind ex hex n hn
  · have hge : es.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    cases hsub : i - es.length with
    | zero =>
      rw [hsub] at hi
      cases Option.some.inj hi
      have htake : (es ++ [eNew]).take (i + 1) = es ++ [eNew] := by
        apply List.take_of_length_le
        simp; omega
      rw [htake]
      have hrLog : r ∈ Model.logical (es ++ [eNew]) :=
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨eNew, by simp, hr⟩, by simp [huns, hpar]⟩
      exact hsafe r hrLog huns hkind ex hex n hn
    | succ k =>
      rw [hsub] at hi
      cases hi

/-- Refusal path from `inductive_checked_block_runP` (`NeutralFailCore` + `BlockPackedFrame`)
through `finish_package` and `transaction_result` into `RepMFailed`, exposing `g'.marks = g.marks`. -/
theorem inductive_add_typed_repM_refusal {blake3 : List UInt8 → Model.Digest}
    {s s₁ s₂ s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {err : error_ast.Error error.Diagnostic} {r₂ r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr)
    (hfail : NeutralFailCore s s₁ g k.effectiveRows)
    (hpf : BlockPackedFrame s s₁)
    (hfin : parse.Input.finish_package s₁ (.Err err) = .ok (r₂, s₂))
    (htx : parse.transaction.Input.transaction_result s₂ r₂ = .ok (r', s')) :
    r' = .Err err ∧ ArenasExtend s s' ∧
      ∃ g', g'.marks = g.marks ∧
        Model.KM.Step blake3 k (.session (.declare (.inductive 0 List.nil))) .err { k with failed := true } ∧
        RepMFailed s' { k with failed := true } g' ctr := by
  obtain ⟨r₂Eq, -, s₂Eq, -⟩ := finish_package_frame (s₀ := s) (k := k.toK) (g := g) (ctr := ctr) hfin
  subst r₂Eq
  have hs₂ : s₂ = s₁ := s₂Eq err rfl
  obtain ⟨r'Eq, hs'⟩ := transaction_result_eq htx
  subst r'Eq
  have hs'Eq : s' = { s₁ with transaction_failed := true } := by
    simpa only [hs₂, failOn, Bool.false_eq_true, ↓reduceIte] using hs'
  obtain ⟨rows', hcore', hfwd'⟩ := hfail.table
  have hpacked₁ : RepPacked s₁ rows' := hrep.packed.of_blockPackedFrame hcore' hpf hfail.frame
  have hmarks₁ : RepMarksM s₁ { k with failed := true } { g with rows := rows' } ctr :=
    hrep.marks.of_block_frame_fail hfail.grow hfail.frame hpf hfail.marks hfail.kept
  have hnamesLe : arenaLen s.env.names ≤ arenaLen s₁.env.names := by
    have le := hfail.grow.2.1.1.length_le
    rwa [arenaVals_length hrep.packed.keys.keys.tables.1, arenaVals_length hcore'.keys.tables.1] at le
  have hrouting₁ :
      (∀ n h, lookupModU32 s₁.views.«local» n = .ok (some h) → h.val < arenaLen s₁.env.names) ∧
      (∀ d cs, lookupCopiesMap s₁.views.copies d = .ok (some cs) → ∀ h ∈ cs.val, h.val < arenaLen s₁.env.names) ∧
      (∀ n d, lookupModU32 s₁.views.copy_of n = .ok (some d) → d.val < arenaLen s₁.env.names) ∧
      (∀ n d, lookupModU32 s₁.views.minted n = .ok (some d) → d.val < arenaLen s₁.env.names) := by
    rw [hfail.frame.1]
    exact ⟨fun n h hr => Nat.lt_of_lt_of_le (hrep.views.displayRouting.2.1 n h hr).1 hnamesLe,
      fun d cs hr h hm => Nat.lt_of_lt_of_le (hrep.views.displayRouting.2.2.2 d cs hr h hm).1 hnamesLe,
      fun n d hr => Nat.lt_of_lt_of_le (hrep.views.displayRouting.1 n d hr).2.1 hnamesLe,
      fun n d hr => Nat.lt_of_lt_of_le (hrep.views.displayRouting.2.2.1 n d hr).2.1 hnamesLe⟩
  have hpacked' : RepPacked s' rows' := by
    rw [hs'Eq]
    refine { hpacked₁ with bounded := { hpacked₁.bounded with }, baseCoherence := ?_ }
    obtain ⟨img, paired, base⟩ := hpacked₁.baseCoherence
    refine ⟨img, paired, fun image equal => ?_⟩
    obtain ⟨witness⟩ := base image equal
    exact ⟨{ witness with }⟩
  have hmarks' : RepMarksM s' { k with failed := true } { g with rows := rows' } ctr := by
    rw [hs'Eq]
    exact { hmarks₁ with }
  have hgrow₁ : ArenasExtend s₁ s' := by rw [hs'Eq]; exact ArenasExtend.refl s₁
  have hgrow' : ArenasExtend s s' := hfail.grow.trans hgrow₁
  refine ⟨rfl, hgrow', { g with rows := rows' }, rfl, .declareRefused, ?_⟩
  refine
    { failed := ⟨by rw [hs'Eq], rfl⟩
      packed := hpacked'
      effectiveForward := fun r hr => by
        obtain ⟨h, raw, found, den⟩ := hfwd' r hr
        exact ⟨h, raw, found, den.mono hgrow₁⟩
      routingBounds := by rw [hs'Eq]; exact hrouting₁
      marks := hmarks'
      caches := by
        rw [hs'Eq]
        exact ⟨hfail.caches.baseHolder, hfail.caches.constant⟩
      localFlatNone := by rw [hs'Eq, hfail.frame.1]; exact hrep.views.localFlatNone
      closuresFlatOK := by rw [hs'Eq, hfail.frame.1]; exact hrep.views.viewsBases.2 }

/-! ### Active-view inductive block registration helpers -/

/-- Generated recursor suffix predicate (`"rec"` or `"rec_1"`, `"rec_2"`, …). -/
private def IsRecSuffix (suf : String) : Prop :=
  suf = "rec" ∨ ∃ a : Nat, suf = s!"rec_{a + 1}"

private theorem IsRecSuffix.take3 {suf : String} (h : IsRecSuffix suf) :
    suf.toList.take 3 = ['r', 'e', 'c'] := by
  rcases h with rfl | ⟨a, rfl⟩
  · decide
  · change ("rec_" ++ toString (a + 1)).toList.take 3 = ['r', 'e', 'c']
    rw [String.toList_append]
    rfl

private theorem IsRecSuffix.ne_of_take3 {suf s : String} (h : IsRecSuffix suf)
    (hs : s.toList.take 3 ≠ ['r', 'e', 'c']) : suf ≠ s :=
  fun heq => hs (heq ▸ h.take3)

private theorem IsRecSuffix.ne_copy {suf : String} (h : IsRecSuffix suf) : suf ≠ "_leap_copy" :=
  h.ne_of_take3 (by decide)

private theorem IsRecSuffix.ne_eq {suf : String} (h : IsRecSuffix suf) : suf ≠ "Eq" :=
  h.ne_of_take3 (by decide)

private theorem IsRecSuffix.not_quotName {dn : Model.Name} {suf : String} (h : IsRecSuffix suf)
    (qk : Model.QuotKind) : Lean.Name.str dn suf ≠ Model.quotName qk := by
  cases qk <;> intro heq <;> cases heq <;> exact h.ne_of_take3 (by decide) rfl

private theorem IsRecSuffix.not_fixedSupport {dn : Model.Name} {suf : String} (h : IsRecSuffix suf) :
    Lean.Name.str dn suf ∉ Lean.Name.anonymous :: fixedSupportNames := by
  intro hmem
  simp only [fixedSupportNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq <;>
    (try cases heq) <;>
    (exact h.ne_of_take3 (by decide) rfl)

private theorem IsRecSuffix.not_isCopyOf {cn fn : Model.Name} {suf : String} :
    ¬ Model.IsCopyOf fn (.str cn suf) := by
  rintro ⟨i, heq⟩; cases heq

private theorem block_fresh_all {es : List Model.Entry} {rs : List Model.Row}
    (hfreshB : Model.BlockFresh (Model.logical es) (Model.flaggedNames es) rs) :
    ∀ r ∈ rs, r.name ≠ .anonymous ∧ r.name ∉ (Model.allRows es).map (·.name) := by
  intro r hr
  obtain ⟨hneAnon, hnotLog, hnotFlag, _⟩ := hfreshB.2 r hr
  refine ⟨hneAnon, fun hmem => ?_⟩
  obtain ⟨r0, hr0All, hr0Nm⟩ := List.mem_map.mp hmem
  cases hs : r0.safe with
  | true =>
    exact hnotLog (List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0All, hs⟩, hr0Nm⟩)
  | false =>
    have hfl : r0.name ∈ Model.flaggedNames es := by
      unfold Model.flaggedNames
      refine List.mem_map.mpr ⟨r0, List.mem_filter.mpr ⟨hr0All, ?_⟩, rfl⟩
      unfold Model.Row.safe at hs
      cases hu : r0.unsafeFlag <;> cases hp : r0.partialFlag <;> simp [hu, hp] at hs ⊢
    exact hnotFlag (hr0Nm ▸ hfl)

/-- Unified structural extraction of formers, constructors, primary recursors, and auxiliary
recursors from `Model.RowsOf es (.inductive b.params b.types) rs` (covering both safe
`BlockLayoutPos` and unsafe `BlockUnsafeLayout`). -/
private theorem inductive_rowsOf_structure {es : List Model.Entry} {b : Model.BlockDecl}
    {rs : List Model.Row} (hrows : Model.RowsOf es (.inductive b.params b.types) rs) :
    ∃ nst : Nat,
      b.types ≠ [] ∧
      (rs.map (·.name)).Nodup ∧
      (∀ r ∈ rs, r.name ≠ .anonymous ∧ r.name ∉ (Model.allRows es).map (·.name)) ∧
      rs.length = b.types.length + Model.totalCtorsT b + b.types.length + nst ∧
      (∀ s : Fin b.types.length,
        ∃ r, rs[s.val]? = some r ∧ r.name = (b.types[s]).sig.name ∧
          ∃ ctors rec refl all res idxL,
            r.kind = .former b.params (b.types[s]).indices ctors rec refl nst all res idxL) ∧
      List.Forall₂ (fun (ic : Model.IndDecl × Model.CtorDecl) (r : Model.Row) =>
          r.name = ic.2.sig.name ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields)
        (b.types.flatMap fun i => i.ctors.map (i, ·))
        ((rs.drop b.types.length).take (Model.totalCtorsT b)) ∧
      (∀ s : Fin b.types.length,
        ∃ r, rs[b.types.length + Model.totalCtorsT b + s.val]? = some r ∧
          r.name = .str (b.types[s]).sig.name "rec" ∧
          ∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind) ∧
      (∀ a : Fin nst,
        ∃ r b0, b.types[0]? = some b0 ∧
          rs[b.types.length + Model.totalCtorsT b + b.types.length + a.val]? = some r ∧
          r.name = .str b0.sig.name s!"rec_{a.val + 1}" ∧
          ∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind) := by
  simp only [Model.RowsOf, Model.BlockRows] at hrows
  obtain ⟨hfreshB, _, hlay⟩ := hrows
  have hfresh := block_fresh_all hfreshB
  split at hlay
  · obtain ⟨ps, nst, rec_, refl_, res, idxLs, hne, _, _, _, hnodup, _, hlen, hform, hctors, hprim, haux, _⟩ := hlay
    have hlen' : rs.length = b.types.length + Model.totalCtorsT b + b.types.length + nst := by
      rw [hlen, ← Nat.add_assoc]
    refine ⟨nst, hne, hnodup, hfresh, hlen', ?_, ?_, ?_, haux⟩
    · intro s
      obtain ⟨r, idxL, hr, _, hsig, hk⟩ := hform s
      exact ⟨r, hr, hsig.1.symm, _, _, _, _, _, _, hk⟩
    · exact hctors.imp fun _ _ ⟨hsig, hk⟩ => ⟨hsig.1.symm, hk⟩
    · intro s
      obtain ⟨r, hr, hnm, np, ni, nm, nmin, rules, kf, hk⟩ := hprim s
      exact ⟨r, hr, hnm, np, ni, nm, nmin, rules, kf, _, hk⟩
  · obtain ⟨syn, hbl⟩ := hlay
    have hshape := Model.blockLayoutPos_shape hbl
    have hne : b.types ≠ [] := hshape.ne
    have hpos : 0 < b.types.length := List.length_pos_iff.mpr hne
    have hnodup : (rs.map (·.name)).Nodup := hbl.2.2.2.2.2.2.2.1
    have hlen : rs.length = b.types.length + Model.totalCtorsT b + Model.memberCountT b syn.registry :=
      hbl.2.2.2.2.2.2.2.2.2.1
    have hlen' : rs.length = b.types.length + Model.totalCtorsT b + b.types.length + syn.registry.length := by
      simp [Model.memberCountT] at hlen; omega
    have hrecNames := Model.blockLayoutPos_recNames hbl hpos
    refine ⟨syn.registry.length, hne, hnodup, hfresh, hlen', ?_, ?_, ?_, ?_⟩
    · intro s
      obtain ⟨r, hr, hsig, rec_, refl_, res, idxL, hk⟩ := hshape.formers s
      exact ⟨r, hr, hsig.1.symm, _, _, _, _, _, _, hk⟩
    · exact hshape.ctors.imp fun _ _ ⟨hsig, hk⟩ => ⟨hsig.1.symm, hk⟩
    · intro s
      have hidx : b.types.length + Model.totalCtorsT b + s.val < rs.length := by omega
      refine ⟨rs[b.types.length + Model.totalCtorsT b + s.val]'hidx, List.getElem?_eq_getElem hidx, ?_, ?_⟩
      · have hg := congrArg (·[s.val]?) hrecNames
        have hltL : s.val < (List.ofFn fun s : Fin b.types.length => Lean.Name.str b.types[s].sig.name "rec").length := by
          simpa only [List.length_ofFn] using s.isLt
        rw [List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem hidx, Option.map_some,
          List.getElem?_append_left hltL, List.getElem?_ofFn] at hg
        simp only [s.isLt, ↓reduceDIte] at hg
        exact Option.some.inj hg
      · exact hshape.recKinds _ (Model.mem_drop_iff_getElem.mpr ⟨s.val, hidx, rfl⟩)
    · intro a
      have hidx : b.types.length + Model.totalCtorsT b + b.types.length + a.val < rs.length := by
        have := a.isLt; omega
      have hb0 : b.types[0]? = some (b.types[0]'hpos) := List.getElem?_eq_getElem hpos
      refine ⟨rs[b.types.length + Model.totalCtorsT b + b.types.length + a.val]'hidx,
        b.types[0]'hpos, hb0, List.getElem?_eq_getElem hidx, ?_, ?_⟩
      · have hg := congrArg (·[b.types.length + a.val]?) hrecNames
        have hlenL : (List.ofFn fun s : Fin b.types.length => Lean.Name.str (b.types[s]).sig.name "rec").length =
            b.types.length := by simp
        have hgeL : (List.ofFn fun s : Fin b.types.length => Lean.Name.str (b.types[s]).sig.name "rec").length ≤
            b.types.length + a.val := by rw [hlenL]; omega
        rw [List.getElem?_map, List.getElem?_drop,
          show b.types.length + Model.totalCtorsT b + (b.types.length + a.val) =
            b.types.length + Model.totalCtorsT b + b.types.length + a.val by omega,
          List.getElem?_eq_getElem hidx, Option.map_some,
          List.getElem?_append_right hgeL, hlenL, Nat.add_sub_cancel_left,
          List.getElem?_ofFn] at hg
        simp only [a.isLt, ↓reduceDIte] at hg
        exact Option.some.inj hg
      · exact hshape.recKinds _ (Model.mem_drop_iff_getElem.mpr ⟨b.types.length + a.val,
          by rw [← Nat.add_assoc]; exact hidx, by simp only [Nat.add_assoc]⟩)

private theorem interleaveByCounts_flatMap {α : Type}
    (ts : List Model.IndDecl) (f : Model.IndDecl → α) (g : Model.CtorDecl → α) (tail : List α) :
    Model.interleaveByCounts (ts.map (·.ctors.length)) (ts.map f)
        (ts.flatMap (fun i => i.ctors.map g) ++ tail) =
      ts.flatMap (fun i => f i :: i.ctors.map g) ++ tail := by
  induction ts with
  | nil => simp [Model.interleaveByCounts]
  | cons t ts ih =>
    simp only [List.map_cons, List.flatMap_cons, Model.interleaveByCounts, List.append_assoc,
      List.cons_append]
    rw [List.take_left' (by simp), List.drop_left' (by simp), ih]

private theorem inductive_wireRows_names {b : Model.BlockDecl}
    {rs : List Model.Row} {nst : Nat} {b0 : Model.IndDecl}
    (hlen : rs.length = b.types.length + Model.totalCtorsT b + b.types.length + nst)
    (hform : ∀ s : Fin b.types.length, ∃ r, rs[s.val]? = some r ∧ r.name = (b.types[s]).sig.name)
    (hctors : List.Forall₂ (fun (ic : Model.IndDecl × Model.CtorDecl) (r : Model.Row) =>
        r.name = ic.2.sig.name)
      (b.types.flatMap fun i => i.ctors.map (i, ·))
      ((rs.drop b.types.length).take (Model.totalCtorsT b)))
    (hprim : ∀ s : Fin b.types.length,
      ∃ r, rs[b.types.length + Model.totalCtorsT b + s.val]? = some r ∧
        r.name = .str (b.types[s]).sig.name "rec")
    (haux : ∀ a : Fin nst,
      ∃ r, rs[b.types.length + Model.totalCtorsT b + b.types.length + a.val]? = some r ∧
        r.name = .str b0.sig.name s!"rec_{a.val + 1}") :
    (Model.wireRows (.inductive b.params b.types) rs).map (·.name) =
      b.types.flatMap (fun i => i.sig.name :: i.ctors.map (·.sig.name)) ++
        b.types.map (fun i => .str i.sig.name "rec") ++
        List.ofFn (fun a : Fin nst => .str b0.sig.name s!"rec_{a.val + 1}") := by
  have htakeForm : (rs.take b.types.length).map (·.name) = b.types.map (·.sig.name) := by
    apply List.ext_getElem (by simp only [List.length_map, List.length_take, hlen]; omega)
    intro i hi₁ hi₂
    simp only [List.length_map] at hi₂
    simp only [List.getElem_map, List.getElem_take]
    obtain ⟨r, hr, hnm⟩ := hform ⟨i, hi₂⟩
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hr
    rw [hr, hnm]; rfl
  have hctorsMap : ((rs.drop b.types.length).take (Model.totalCtorsT b)).map (·.name) =
      b.types.flatMap (fun i => i.ctors.map (·.sig.name)) := by
    have h1 : List.Forall₂ (fun (ic : Model.IndDecl × Model.CtorDecl) (nm : Model.Name) =>
        nm = ic.2.sig.name)
        (b.types.flatMap fun i => i.ctors.map (i, ·))
        (((rs.drop b.types.length).take (Model.totalCtorsT b)).map (·.name)) :=
      List.forall₂_map_right_iff.mpr hctors
    have h2 : (((rs.drop b.types.length).take (Model.totalCtorsT b)).map (·.name)) =
        (b.types.flatMap fun i => i.ctors.map (i, ·)).map (·.2.sig.name) := by
      apply List.ext_getElem (by simp [h1.length_eq])
      intro i hi₁ hi₂
      simp only [List.length_map] at hi₂
      simp only [List.getElem_map]
      simpa only [List.get_eq_getElem, List.getElem_map] using (List.forall₂_iff_get.mp h1).2 i hi₂ hi₁
    rw [h2, List.map_flatMap]
    congr 1; funext i; simp [List.map_map, Function.comp_def]
  have hprimMap : ((rs.drop (b.types.length + Model.totalCtorsT b)).take b.types.length).map (·.name) =
      b.types.map (fun i => .str i.sig.name "rec") := by
    apply List.ext_getElem (by simp only [List.length_map, List.length_take, List.length_drop, hlen]; omega)
    intro i hi₁ hi₂
    simp only [List.length_map] at hi₂
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    obtain ⟨r, hr, hnm⟩ := hprim ⟨i, hi₂⟩
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hr
    rw [hr, hnm]; rfl
  have hauxMap : (rs.drop (b.types.length + Model.totalCtorsT b + b.types.length)).map (·.name) =
      List.ofFn (fun a : Fin nst => .str b0.sig.name s!"rec_{a.val + 1}") := by
    apply List.ext_getElem (by simp only [List.length_map, List.length_drop, List.length_ofFn, hlen]; omega)
    intro i hi₁ hi₂
    simp only [List.length_ofFn] at hi₂
    simp only [List.getElem_map, List.getElem_drop, List.getElem_ofFn]
    obtain ⟨r, hr, hnm⟩ := haux ⟨i, hi₂⟩
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hr
    rw [hr, hnm]
  have hdropSplit : rs.drop b.types.length =
      (rs.drop b.types.length).take (Model.totalCtorsT b) ++
        ((rs.drop (b.types.length + Model.totalCtorsT b)).take b.types.length ++
          rs.drop (b.types.length + Model.totalCtorsT b + b.types.length)) := by
    conv_lhs => rw [← List.take_append_drop (Model.totalCtorsT b) (rs.drop b.types.length)]
    congr 1
    rw [List.drop_drop]
    conv_lhs => rw [← List.take_append_drop b.types.length (rs.drop (b.types.length + Model.totalCtorsT b))]
    rw [List.drop_drop]
  rw [Model.wireRows, ← Model.interleaveByCounts_map, htakeForm, hdropSplit,
    List.map_append, List.map_append, hctorsMap, hprimMap, hauxMap,
    interleaveByCounts_flatMap b.types (·.sig.name) (·.sig.name), ← List.append_assoc]

/-- Strip every `_leap_copy.i` marker from a model name, recovering its unique marker-free
display name under `ViewNamePlacement`. -/
private def stripCopy : Model.Name → Model.Name
  | .anonymous => .anonymous
  | .str p s => .str (stripCopy p) s
  | .num .anonymous i => .num .anonymous i
  | .num (.num q j) i => .num (stripCopy (.num q j)) i
  | .num (.str p s) i => if s == "_leap_copy" then stripCopy p else .num (.str (stripCopy p) s) i

private theorem stripCopy_of_noCopy {n : Model.Name} (h : ¬ NameHasCopyComponent n) :
    stripCopy n = n := by
  induction n with
  | anonymous => rfl
  | str p s ih =>
    simp only [NameHasCopyComponent, not_or] at h
    simp [stripCopy, ih h.2]
  | num p i ih =>
    cases p with
    | anonymous => rfl
    | num q j =>
      simp only [NameHasCopyComponent] at h
      simp [stripCopy, ih h]
    | str q s =>
      simp only [NameHasCopyComponent, not_or] at h
      have hne : (s == "_leap_copy") = false := beq_false_of_ne h.1
      have hsub := ih (by simp [NameHasCopyComponent, h.1, h.2])
      simp only [stripCopy] at hsub ⊢
      rw [hne, ite_eq_right Bool.false_ne_true]
      exact congrArg (fun x => Lean.Name.num x i) hsub

private theorem viewNamePlacement_no_leap_copy {d p : Model.Name}
    (hp : ViewNamePlacement d (.str p "_leap_copy")) (hno : ¬ NameHasCopyComponent d) : False := by
  cases hp with
  | same => exact hno (.inl rfl)
  | str _ => exact hno (.inl rfl)

private theorem stripCopy_of_viewNamePlacement {d a : Model.Name}
    (hp : ViewNamePlacement d a) (hno : ¬ NameHasCopyComponent d) :
    stripCopy a = d := by
  induction hp with
  | same n => exact stripCopy_of_noCopy hno
  | copy p i ih =>
    simp only [stripCopy, beq_self_eq_true, ↓reduceIte]
    exact ih hno
  | str p s ih =>
    simp only [NameHasCopyComponent, not_or] at hno
    simp only [stripCopy, ih hno.2]
  | @num d' a' p i ih =>
    simp only [NameHasCopyComponent] at hno
    cases a' with
    | anonymous =>
      have h0 := ih hno; simp only [stripCopy] at h0 ⊢; rw [h0]
    | num q j =>
      have h0 := ih hno; simp only [stripCopy]; rw [h0]
    | str q s =>
      by_cases hs : s = "_leap_copy"
      · subst hs
        exact (viewNamePlacement_no_leap_copy p hno).elim
      · have hih := ih hno
        have hne : (s == "_leap_copy") = false := beq_false_of_ne hs
        simp only [stripCopy] at hih ⊢
        rw [hne, ite_eq_right Bool.false_ne_true]
        exact congrArg (fun x => Lean.Name.num x i) hih

private theorem viewNamePlacement_unique_of_noCopy {d₁ d₂ a : Model.Name}
    (h1 : ViewNamePlacement d₁ a) (h2 : ViewNamePlacement d₂ a)
    (hn1 : ¬ NameHasCopyComponent d₁) (hn2 : ¬ NameHasCopyComponent d₂) : d₁ = d₂ :=
  (stripCopy_of_viewNamePlacement h1 hn1).symm.trans (stripCopy_of_viewNamePlacement h2 hn2)

private theorem RelocatedFrom.noCopy {s : parse.Input} {h : U32} {dn : Model.Name}
    (hr : RelocatedFrom s h dn) : ¬ NameHasCopyComponent dn := by
  induction hr with
  | copy _ _ hno => exact hno
  | minted _ _ hno => exact hno
  | str _ _ hne _ ih =>
    simp only [NameHasCopyComponent, not_or]
    exact ⟨hne, ih⟩
  | num _ _ ih => exact ih

private theorem RelocatedFrom.placement {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (hv : RepViews s k rows) {h : U32} {dn : Model.Name} (hr : RelocatedFrom s h dn) :
    ∀ actual, DenotesName s h actual → ViewNamePlacement dn actual := by
  induction hr with
  | @copy h d nm hco hdn _ =>
    intro actual ha
    obtain ⟨_, _, an, dn0, han, hdn0, hvp⟩ := hv.displayRouting.1 h d hco
    rw [← han.functional ha, ← hdn0.functional hdn]
    exact hvp
  | @minted h d nm hmi hdn _ =>
    intro actual ha
    obtain ⟨_, _, an, dn0, han, hdn0, hvp⟩ := hv.displayRouting.2.2.1 h d hmi
    rw [← han.functional ha, ← hdn0.functional hdn]
    exact hvp
  | @str h par suf sufStr dnPar hcell hsuf _ _ ih =>
    intro actual ha
    cases ha with
    | root hc => rw [hcell] at hc; cases hc
    | num hc _ => rw [hcell] at hc; cases hc
    | str hc hsp hpar =>
      rw [hcell] at hc; cases Option.some.inj hc
      cases Option.some.inj (hsp.symm.trans hsuf)
      exact .str (ih _ hpar) sufStr
  | @num h par idx dnPar hcell _ ih =>
    intro actual ha
    cases ha with
    | root hc => rw [hcell] at hc; cases hc
    | str hc _ _ => rw [hcell] at hc; cases hc
    | num hc hpar =>
      rw [hcell] at hc; cases Option.some.inj hc
      exact .num (ih _ hpar) idx.val

private theorem RelocatedFrom.marked {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (hkeys : NameKeysOK s.env) (hv : RepViews s k rows) {h : U32} {dn : Model.Name}
    (hr : RelocatedFrom s h dn) :
    ∀ actual, DenotesName s h actual → copyMarked actual = true := by
  induction hr with
  | @copy h d nm hco hdn _ =>
    intro actual ha
    cases hm : copyMarked actual
    · exfalso
      have hvp := (RelocatedFrom.copy hco hdn ‹_›).placement hv actual ha
      have heq := placement_eq_of_plain hvp hm
      exact hv.copyRoutesDistinct.1 h d hco (DenotesName.inj hkeys ha (heq ▸ hdn))
    · rfl
  | @minted h d nm hmi hdn _ =>
    intro actual ha
    cases hm : copyMarked actual
    · exfalso
      have hvp := (RelocatedFrom.minted hmi hdn ‹_›).placement hv actual ha
      have heq := placement_eq_of_plain hvp hm
      exact hv.copyRoutesDistinct.2 h d hmi (DenotesName.inj hkeys ha (heq ▸ hdn))
    · rfl
  | @str h par suf sufStr dnPar hcell hsuf _ _ ih =>
    intro actual ha
    cases ha with
    | root hc => rw [hcell] at hc; cases hc
    | num hc _ => rw [hcell] at hc; cases hc
    | str hc _ hpar =>
      obtain ⟨rfl, rfl⟩ := env.NameKey.Str.inj (Option.some.inj (hcell.symm.trans hc))
      simp [copyMarked, ih _ hpar]
  | @num h par idx dnPar hcell _ ih =>
    intro actual ha
    cases ha with
    | root hc => rw [hcell] at hc; cases hc
    | str hc _ _ => rw [hcell] at hc; cases hc
    | num hc hpar =>
      obtain ⟨rfl, rfl⟩ := env.NameKey.Num.inj (Option.some.inj (hcell.symm.trans hc))
      simp [copyMarked, ih _ hpar]

/-- If a fresh recursor `x` (`Str par suf`) was minted in `s.views.minted`, and its screened
former parent `par` is fresh (`g.rows par = none`), then `par` was also minted in `s.views.minted`
and the minted display of `x` equals `.str dnPar sufStr`. -/
private theorem minted_rec_parent_suffix {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {x par dH : U32} {suf : Str} {sufStr : String} {dnH parNm : Model.Name}
    (hrep : RepM s k g ctr)
    (hcell : arenaCell s.env.name_keys x.val = some (.Str par suf))
    (hsuf : strToUTF8? suf = some sufStr)
    (hmiX : lookupModU32 s.views.minted x = .ok (some dH))
    (hdnH : DenotesName s dH dnH)
    (hparFresh : g.rows par = none)
    (hparDen : DenotesName s par parNm)
    (hparScreen : parse.views.Input.screen_copy_name s par = .ok (.Ok ())) :
    ∃ dPar dnPar,
      lookupModU32 s.views.minted par = .ok (some dPar) ∧
      DenotesName s dPar dnPar ∧
      dnH = .str dnPar sufStr := by
  obtain ⟨_, dnPar', hrel, hstrEq⟩ := hrep.views.mintedStrRelocated x par suf sufStr dH dnH hcell hsuf hmiX hdnH
  have hmarked : copyMarked parNm = true := hrel.marked hrep.packed.keys.keys hrep.views parNm hparDen
  have hparMint : ∃ dPar, lookupModU32 s.views.minted par = .ok (some dPar) := by
    rcases screen_copy_name_reads_marked_route hparDen hmarked hparScreen with ⟨d, hco⟩ | ⟨d, hmi⟩
    · have his := hrep.views.copyOfInstalled par d hco
      rw [hparFresh] at his; cases his
    · exact ⟨d, hmi⟩
  obtain ⟨dPar, hmiP⟩ := hparMint
  obtain ⟨_, _, anP, dnPar, hanP, hdnP, hvpP⟩ := hrep.views.displayRouting.2.2.1 par dPar hmiP
  have hvpP' : ViewNamePlacement dnPar parNm := hanP.functional hparDen ▸ hvpP
  have hvpRel : ViewNamePlacement dnPar' parNm := hrel.placement hrep.views parNm hparDen
  have hnoP : ¬ NameHasCopyComponent dnPar := by
    intro hdirty
    obtain ⟨i, hparEq⟩ := hrep.views.mintedDirtyDirect par dPar parNm dnPar hmiP hparDen hdnP hdirty
    cases hrel with
    | copy hco _ _ =>
      have his := hrep.views.copyOfInstalled par _ hco
      rw [hparFresh] at his; cases his
    | minted hmi hdn' hno =>
      have hdEq := Option.some.inj (Result.ok_injective (hmi.symm.trans hmiP))
      subst hdEq
      exact hno (hdn'.functional hdnP ▸ hdirty)
    | str hc _ _ _ =>
      cases hparDen with
      | root h => rw [hc] at h; cases h
      | str h _ _ => cases hparEq
      | num h _ => rw [hc] at h; cases h
    | @num _ parAnc idx _ hc hrelAnc =>
      cases hparDen with
      | root h => rw [hc] at h; cases h
      | str h _ _ => rw [hc] at h; cases h
      | num h hancDen =>
        rw [hc] at h; cases Option.some.inj h
        cases hparEq
        exact viewNamePlacement_no_leap_copy (hrelAnc.placement hrep.views _ hancDen) hrelAnc.noCopy
  have hsame : dnPar' = dnPar := viewNamePlacement_unique_of_noCopy hvpRel hvpP' hrel.noCopy hnoP
  exact ⟨dPar, dnPar, hmiP, hdnP, hsame ▸ hstrEq⟩

private theorem primaryRecursorNames_facts {parents keys : List U32} {input after : parse.Input}
    (trace : Layered.Check.PrimaryRecursorNames parents input keys after) :
    ∀ {rows : U32 → Option env.Decl} {parNms : List Model.Name},
      RepPacked input rows →
      List.Forall₂ (DenotesName input) parents parNms →
      after = { input with env := after.env } ∧
      ArenasExtend input after ∧
      RepPacked after rows ∧
      List.Forall₂ (fun pk nm => DenotesName after pk (.str nm "rec")) keys parNms ∧
      (∀ pk ∈ keys, ∃ par ∈ parents, ∃ suf,
        arenaCell after.env.name_keys pk.val = some (.Str par suf) ∧ strToUTF8? suf = some "rec") := by
  induction trace with
  | nil =>
    intro rows parNms hp hpar
    cases hpar
    exact ⟨rfl, ArenasExtend.refl _, hp, .nil, fun _ h => by cases h⟩
  | @cons ps inp gen aft par key env' alloc rest ih =>
    intro rows parNms hp hpar
    cases hpar with
    | cons hparDen hpsDen =>
      obtain ⟨grow₁, hp₁⟩ := RegisterInstalledProof.str_name_packed hp ⟨"rec", rec_utf8⟩ alloc
      have hpreLt : par.val < arenaLen inp.env.names := display_parent_bound hp.keys.keys hparDen
      obtain ⟨_, _, _, hcell, _, _⟩ := str_name_keys hp.keys.keys hp.compactNone hpreLt ⟨"rec", rec_utf8⟩ alloc
      obtain ⟨hshape, grow₂, hp₂, hfor2, hrec⟩ :=
        ih hp₁ (hpsDen.imp fun _ _ h => h.mono grow₁)
      have hkeyDen1 : DenotesName { inp with env := env' } key (.str _ "rec") :=
        .str hcell rec_utf8 (hparDen.mono grow₁)
      refine ⟨by rw [hshape], grow₁.trans grow₂, hp₂, .cons (hkeyDen1.mono grow₂) hfor2, ?_⟩
      intro pk hpk
      rcases List.mem_cons.mp hpk with rfl | htail
      · exact ⟨par, List.mem_cons_self, toStr "rec", grow₂.2.2.2.2.2 pk.val _ hcell, rec_utf8⟩
      · obtain ⟨p', hp', suf, hc', hs'⟩ := hrec pk htail
        exact ⟨p', List.mem_cons_of_mem _ hp', suf, hc', hs'⟩

private theorem auxiliaryRecursorNames_facts {parent : U32} {start : Nat} {keys : List U32}
    {input after : parse.Input}
    (trace : Layered.Check.AuxiliaryRecursorNames parent start input keys after) :
    ∀ {rows : U32 → Option env.Decl} {parNm : Model.Name},
      RepPacked input rows →
      DenotesName input parent parNm →
      after = { input with env := after.env } ∧
      ArenasExtend input after ∧
      RepPacked after rows ∧
      (∀ idx : Fin keys.length,
        DenotesName after keys[idx] (.str parNm s!"rec_{start + idx.val + 1}") ∧
        ∃ suf, arenaCell after.env.name_keys keys[idx].val = some (.Str parent suf) ∧
          strToUTF8? suf = some s!"rec_{start + idx.val + 1}") := by
  induction trace with
  | nil =>
    intro rows parNm hp _
    exact ⟨rfl, ArenasExtend.refl _, hp, fun idx => (Nat.not_lt_zero _ idx.isLt).elim⟩
  | @cons k inp gen aft init suf text key env' digits seed num dec deref alloc rest ih =>
    intro rows parNm hp hparDen
    have htext : strToUTF8? text = some s!"rec_{k + 1}" := aux_recursor_str_eq seed num dec deref
    obtain ⟨grow₁, hp₁⟩ := RegisterInstalledProof.str_name_packed hp ⟨_, htext⟩ alloc
    have hpreLt : parent.val < arenaLen inp.env.names := display_parent_bound hp.keys.keys hparDen
    obtain ⟨_, _, _, hcell, _, _⟩ := str_name_keys hp.keys.keys hp.compactNone hpreLt ⟨_, htext⟩ alloc
    obtain ⟨hshape, grow₂, hp₂, haux⟩ := ih hp₁ (hparDen.mono grow₁)
    refine ⟨by rw [hshape], grow₁.trans grow₂, hp₂, ?_⟩
    rintro ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [Nat.add_zero, Fin.getElem_fin, List.getElem_cons_zero]
      exact ⟨(NameKeyDenotes.str hcell htext (hparDen.mono grow₁)).mono grow₂.2.2.2.2.2,
        text, grow₂.2.2.2.2.2 key.val _ hcell, htext⟩
    | succ j =>
      have hjLt : j < gen.length := by simp only [List.length_cons] at hi; omega
      obtain ⟨hden, suf', hc', hs'⟩ := haux ⟨j, hjLt⟩
      have hidxEq : k + 1 + j + 1 = k + (j + 1) + 1 := by omega
      simp only [Fin.getElem_fin, List.getElem_cons_succ]
      rw [← hidxEq]
      exact ⟨hden, suf', hc', hs'⟩

/-- Unpack `parse.views.Input.register_installed` for an accepted inductive block, matching the
full installed key vector `names.val ++ primKeys ++ auxKeys` to `Model.wireRows` and `raws`. -/
private theorem inductive_register_installed_trace {before out : parse.Input}
    {rows' : U32 → Option env.Decl} {block : declaration.InductiveBlock}
    {b : Model.BlockDecl} {es : List Model.Entry} {rs : List Model.Row} {raws : List env.Decl}
    {names types : alloc.vec.Vec U32} {ord : U32}
    (hp : RepPacked before rows')
    (hactive : before.views.current = some ord)
    (hden : DenotesInductiveBlock before block b)
    (hrowsOf : Model.RowsOf es (.inductive b.params b.types) rs)
    (hfor2 : List.Forall₂ (DenotesRow before) raws rs)
    (htable : ∀ raw ∈ raws, rows' raw.name = some raw)
    (hnamesCall : declaration.Declaration.names (.Inductive block) = .ok (names, types))
    (hcall : parse.views.Input.register_installed before names.deref types.deref = .ok out) :
    ∃ (primKeys auxKeys : List U32) (prepared registered ready : parse.Input)
      (installed : alloc.vec.Vec U32) (changed : Bool),
      installed.val = names.val ++ primKeys ++ auxKeys ∧
      prepared = { before with env := prepared.env } ∧
      ArenasExtend before prepared ∧
      RepPacked prepared rows' ∧
      List.Forall₂ (fun h r => DenotesName prepared h r.name) installed.val
        (Model.wireRows (.inductive b.params b.types) rs) ∧
      installed.val.Perm (raws.map env.Decl.name) ∧
      installed.val.Nodup ∧
      (∀ pk ∈ primKeys ++ auxKeys, ∃ par ∈ types.val, ∃ suf sufStr,
        arenaCell prepared.env.name_keys pk.val = some (.Str par suf) ∧
        strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr) ∧
      Layered.Check.RegisterBlockRows installed.val prepared registered ∧
      (changed = false → registered.views.«local» = before.views.«local») ∧
      (if changed then parse.views.Input.refresh_context registered false = .ok ready else ready = registered) ∧
      out = { ready with views := { ready.views with installed_blocks := out.views.installed_blocks } } ∧
      (∃ record : Bool,
        out.views.installed_blocks.val =
          if record then ready.views.installed_blocks.val ++ [installed]
          else ready.views.installed_blocks.val) := by
  obtain ⟨hnamesVal, htypesVal⟩ := Layered.Check.declaration_inductive_names hnamesCall
  obtain ⟨nst, hne, hnodupRs, _, hlenRs, hformRs, hctorsRs, hprimRs, hauxRs⟩ :=
    inductive_rowsOf_structure hrowsOf
  have htypesDen : List.Forall₂ (DenotesName before) types.val (b.types.map (·.sig.name)) := by
    rw [htypesVal]
    exact (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (hden.2.imp fun _ _ h => h.1.1)))
  have hnamesDen : List.Forall₂ (DenotesName before) names.val
      (b.types.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
    rw [hnamesVal]
    have hgen : ∀ {rawsT : List declaration.Inductive} {bsT : List Model.IndDecl},
        List.Forall₂ (DenotesIndDecl before) rawsT bsT →
        List.Forall₂ (DenotesName before)
          (rawsT.flatMap fun t => t.signature.name :: t.constructors.val.map (·.signature.name))
          (bsT.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
      intro rawsT bsT h
      induction h with
      | nil => exact .nil
      | cons hhd _ ih =>
        simp only [List.flatMap_cons]
        refine .cons hhd.1.1 (Layered.Check.forall₂_append' ?_ ih)
        exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hhd.2.2.1.imp fun _ _ hc => hc.1.1))
    exact hgen hden.2
  unfold parse.views.Input.register_installed at hcall
  obtain ⟨initial, copied, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨primary, primaryKeys, endIdx⟩, primaries, hcall⟩ := bind_eq_ok hcall
  obtain ⟨first, firstAt, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨prepared, installed⟩, auxiliaries, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨registered, changed⟩, written, hcall⟩ := bind_eq_ok hcall
  simp only [Aeneas.Std.uncurry_apply_pair] at hcall
  obtain ⟨ready, refreshed, afterRefresh⟩ := bind_eq_ok hcall
  have hinitVal : initial.val = names.val := by
    have hs := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 names.deref (fun _ _ => rfl)
    rw [copied, WP.spec_ok] at hs
    exact (congrArg Slice.val hs).symm.trans (Layered.Check.vec_deref_val names)
  obtain ⟨primKeys, hprimVec, _, hprimTrace⟩ :=
    Layered.Check.register_primary_recursors _ _ _ _ _ _ _ primaries
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, Layered.Check.vec_deref_val] at hprimTrace
  obtain ⟨hprimShape, hgrowP, hpP, hprimDen, hprimCells⟩ :=
    primaryRecursorNames_facts hprimTrace hp htypesDen
  have htypesPos : 0 < types.val.length := by
    have hl1 := htypesDen.length_eq
    have hl2 : 0 < b.types.length := List.length_pos_iff.mpr hne
    simp only [List.length_map] at hl1
    omega
  have hb0Pos : 0 < b.types.length := List.length_pos_iff.mpr hne
  let b0 := b.types[0]'hb0Pos
  have hb0At : b.types[0]? = some b0 := List.getElem?_eq_getElem hb0Pos
  let f0 := types.val[0]'htypesPos
  have hfirstSome : core.slice.Slice.first types.deref = .ok (some f0) := by
    unfold core.slice.Slice.first
    have htd : types.deref.val = types.val := Layered.Check.vec_deref_val types
    cases ht : types.val with
    | nil => simp [ht] at htypesPos
    | cons hd tl =>
      simp only [htd, ht, f0, List.getElem_cons_zero]
      rfl
  cases Result.ok_injective (firstAt.symm.trans hfirstSome)
  -- `f0` denotes `b0.sig.name`, which matches former row 0 in `rs` with `nested.val = nst`
  have hf0Den : DenotesName before f0 b0.sig.name := by
    have h0 := (List.forall₂_iff_get.mp htypesDen).2 0 htypesPos (by simp [hb0Pos])
    simpa only [f0, b0, List.get_eq_getElem, List.getElem_map] using h0
  obtain ⟨r0, hr0At, hr0Nm, ctors0, rec0, refl0, all0, res0, idxL0, hr0Kind⟩ := hformRs ⟨0, hb0Pos⟩
  have hr0Lt : 0 < rs.length := by omega
  have hr0Eq : rs[0]'hr0Lt = r0 := Option.some.inj ((List.getElem?_eq_getElem hr0Lt).symm.trans hr0At)
  have hraw0Lt : 0 < raws.length := by rw [hfor2.length_eq]; exact hr0Lt
  let raw0 := raws[0]'hraw0Lt
  have hraw0Den : DenotesRow before raw0 r0 := by
    rw [← hr0Eq]
    simpa only [List.get_eq_getElem] using (List.forall₂_iff_get.mp hfor2).2 0 hraw0Lt hr0Lt
  have hraw0Name : raw0.name = f0 :=
    DenotesName.inj hp.keys.keys hraw0Den.name (hr0Nm.symm ▸ hf0Den)
  have hraw0In : rows' f0 = some raw0 := hraw0Name ▸ htable raw0 (List.getElem_mem hraw0Lt)
  have hgetF0 : env.Environment.get primary.env f0 = .ok (.Ok raw0) :=
    (env_get_rows hpP.envRows f0 raw0).mpr hraw0In
  obtain ⟨found, hfound, auxiliaries⟩ := bind_eq_ok auxiliaries
  cases Result.ok_injective (hfound.symm.trans hgetF0)
  have hraw0Kind := hraw0Den.kind
  rw [hr0Kind] at hraw0Kind
  cases hk0 : raw0.kind with
  | Inductive np0 ni0 ct0 rc0 rf0 nested0 al0 rs0 ix0 =>
    rw [hk0] at hraw0Kind
    have hnstEq : nested0.val = nst := hraw0Kind.2.2.2.2.2.1
    simp only [hk0] at auxiliaries
    obtain ⟨auxKeys, hauxVec, hauxLen, hauxTrace⟩ :=
      Layered.Check.register_auxiliary_recursors _ _ _ _ _ _ _ _ _ auxiliaries
    simp only [show (0#usize).val = 0 from rfl, Nat.sub_zero, hnstEq] at hauxLen hauxTrace
    obtain ⟨hauxShape, hgrowA, hpA, hauxFacts⟩ :=
      auxiliaryRecursorNames_facts hauxTrace hpP (hf0Den.mono hgrowP)
    have hinstVal : installed.val = names.val ++ primKeys ++ auxKeys := by
      rw [hauxVec, hprimVec, hinitVal]
    have hprepShape : prepared = { before with env := prepared.env } := by
      rw [hauxShape, hprimShape]
    have hgrowPrep : ArenasExtend before prepared := hgrowP.trans hgrowA
    have hfor2WireNames : List.Forall₂ (DenotesName prepared) installed.val
        ((Model.wireRows (.inductive b.params b.types) rs).map (·.name)) := by
      rw [inductive_wireRows_names hlenRs
        (fun s => let ⟨r, h1, h2, _⟩ := hformRs s; ⟨r, h1, h2⟩)
        (hctorsRs.imp fun _ _ h => h.1)
        (fun s => let ⟨r, h1, h2, _⟩ := hprimRs s; ⟨r, h1, h2⟩)
        (fun a => let ⟨r, b0', hb0', h1, h2, _⟩ := hauxRs a;
          ⟨r, h1, (Option.some.inj (hb0'.symm.trans hb0At)) ▸ h2⟩)]
      rw [hinstVal]
      refine Layered.Check.forall₂_append' (Layered.Check.forall₂_append'
        (hnamesDen.imp fun _ _ h => h.mono hgrowPrep) ?_) ?_
      · exact List.forall₂_map_right_iff.mpr
          ((List.forall₂_map_right_iff.mp hprimDen).imp fun _ _ h => h.mono hgrowA)
      · apply List.forall₂_iff_get.mpr
        refine ⟨by simp [hauxLen], fun i hi₁ hi₂ => ?_⟩
        simpa only [List.get_eq_getElem, List.getElem_ofFn, Fin.getElem_fin, Nat.zero_add] using (hauxFacts ⟨i, hi₁⟩).1
    have hfor2Wire : List.Forall₂ (fun h r => DenotesName prepared h r.name) installed.val
        (Model.wireRows (.inductive b.params b.types) rs) :=
      List.forall₂_map_right_iff.mp hfor2WireNames
    have hpermWire : (Model.wireRows (.inductive b.params b.types) rs).Perm rs :=
      Model.wireRows_perm (.inductive b.params b.types) rs
    have hrawNamesFor2 : List.Forall₂ (DenotesName prepared) (raws.map env.Decl.name) (rs.map (·.name)) :=
      List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hfor2.imp fun _ _ h => h.name.mono hgrowPrep))
    have hpermKeys : installed.val.Perm (raws.map env.Decl.name) := by
      have hpermNms : ((Model.wireRows (.inductive b.params b.types) rs).map (·.name)).Perm (rs.map (·.name)) :=
        hpermWire.map (·.name)
      have hgen : ∀ {l₁ l₂ : List U32} {m₁ m₂ : List Model.Name},
          List.Forall₂ (DenotesName prepared) l₁ m₁ →
          List.Forall₂ (DenotesName prepared) l₂ m₂ →
          m₁.Perm m₂ → l₁.Perm l₂ := by
        intro l₁ l₂ m₁ m₂ hf1 hf2 hp
        induction hp generalizing l₁ l₂ with
        | nil => cases hf1; cases hf2; exact .nil
        | cons x _ ih =>
          cases hf1 with
          | cons hx1 ht1 =>
            cases hf2 with
            | cons hx2 ht2 =>
              have hEq := DenotesName.inj hpA.keys.keys hx1 hx2
              subst hEq
              exact .cons _ (ih ht1 ht2)
        | swap x y l =>
          cases hf1 with
          | cons hx1 h1 =>
            cases h1 with
            | cons hy1 ht1 =>
              cases hf2 with
              | cons hy2 h2 =>
                cases h2 with
                | cons hx2 ht2 =>
                  have hEq1 := DenotesName.inj hpA.keys.keys hx1 hx2
                  have hEq2 := DenotesName.inj hpA.keys.keys hy1 hy2
                  have hdet : ∀ {a b : List U32} {m : List Model.Name},
                      List.Forall₂ (DenotesName prepared) a m →
                      List.Forall₂ (DenotesName prepared) b m → a = b := by
                    intro a b m ha hb
                    induction ha generalizing b with
                    | nil => cases hb; rfl
                    | cons h1 _ ih' =>
                      cases hb with
                      | cons h2 hb' =>
                        rw [DenotesName.inj hpA.keys.keys h1 h2, ih' hb']
                  have htl := hdet ht1 ht2
                  subst hEq1; subst hEq2; subst htl
                  exact .swap _ _ _
        | trans _ _ ih1 ih2 =>
          have hex : ∀ {a : List U32} {m m' : List Model.Name},
              List.Forall₂ (DenotesName prepared) a m → m.Perm m' →
              ∃ a', a.Perm a' ∧ List.Forall₂ (DenotesName prepared) a' m' := by
            intro a m m' ha hpm
            induction hpm generalizing a with
            | nil => cases ha; exact ⟨[], .nil, .nil⟩
            | cons x _ ihp =>
              cases ha with
              | cons hx ht =>
                obtain ⟨t', hpt, hft⟩ := ihp ht
                exact ⟨_ :: t', .cons _ hpt, .cons hx hft⟩
            | swap x y l =>
              cases ha with
              | cons hx h1 =>
                cases h1 with
                | cons hy ht =>
                  exact ⟨_ :: _ :: _, .swap _ _ _, .cons hy (.cons hx ht)⟩
            | trans _ _ iha ihb =>
              obtain ⟨b, hp1, hfb⟩ := iha ha
              obtain ⟨c, hp2, hfc⟩ := ihb hfb
              exact ⟨c, hp1.trans hp2, hfc⟩
          obtain ⟨lmid, hpm1, hfmid⟩ := hex hf1 ‹_›
          exact (ih1 hf1 hfmid).trans (ih2 hfmid hf2)
      exact hgen hfor2WireNames hrawNamesFor2 hpermNms
    have hnodupKeys : installed.val.Nodup := by
      have hndWire : ((Model.wireRows (.inductive b.params b.types) rs).map (·.name)).Nodup :=
        (hpermWire.map (·.name)).nodup_iff.mpr hnodupRs
      have hgenNd : ∀ {l : List U32} {m : List Model.Name},
          List.Forall₂ (DenotesName prepared) l m → m.Nodup → l.Nodup := by
        intro l m hf hnd
        induction hf with
        | nil => exact List.nodup_nil
        | @cons a b xs ys hab htl ih =>
          obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hnd'⟩
          obtain ⟨b', hb', hab'⟩ := List.Forall₂.mem_left htl hmem
          exact hnot (hab.functional hab' ▸ hb')
      exact hgenNd hfor2WireNames hndWire
    have hrecCells : ∀ pk ∈ primKeys ++ auxKeys, ∃ par ∈ types.val, ∃ suf sufStr,
        arenaCell prepared.env.name_keys pk.val = some (.Str par suf) ∧
        strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr := by
      intro pk hpk
      rcases List.mem_append.mp hpk with hpMem | haMem
      · obtain ⟨par, hparMem, suf, hc, hs⟩ := hprimCells pk hpMem
        exact ⟨par, hparMem, suf, "rec", hgrowA.2.2.2.2.2 pk.val _ hc, hs, .inl rfl⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem haMem
        obtain ⟨_, suf, hc, hs⟩ := hauxFacts ⟨idx, hidx⟩
        exact ⟨f0, List.getElem_mem htypesPos, suf, s!"rec_{idx + 1}", hc,
          by simpa only [Nat.zero_add] using hs, .inr ⟨idx, rfl⟩⟩
    have hregRows := Layered.Check.register_installed_rows installed _ _ _ _ _ written
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at hregRows
    have hprepActive : prepared.views.current = some ord := by rw [hprepShape]; exact hactive
    refine ⟨primKeys, auxKeys, prepared, registered, ready, installed, changed,
      hinstVal, hprepShape, hgrowPrep, hpA,
      hfor2Wire, hpermKeys, hnodupKeys, hrecCells, hregRows, ?_, ?_, ?_, ?_⟩
    · intro hch
      subst hch
      exact (register_loop_keeps_local_of_unchanged installed ord prepared false _ registered hprepActive written).2.trans
        (by rw [hprepShape])
    · cases changed
      · simp only [Bool.false_eq_true, ↓reduceIte] at refreshed ⊢
        exact (Result.ok_injective refreshed).symm
      · simpa only [↓reduceIte] using refreshed
    · obtain ⟨record, _, finish⟩ := bind_eq_ok afterRefresh
      split at finish
      · obtain ⟨_, _, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        rfl
      · cases Result.ok_injective finish
        rfl
    · obtain ⟨record, _, finish⟩ := bind_eq_ok afterRefresh
      refine ⟨record, ?_⟩
      cases record with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at finish ⊢
        cases Result.ok_injective finish
        rfl
      | true =>
        simp only [↓reduceIte] at finish ⊢
        obtain ⟨blks, hpush, finish⟩ := bind_eq_ok finish
        cases Result.ok_injective finish
        exact Layered.Check.vec_push_val hpush
  | Axiom | Definition _ _ | Opaque | Constructor _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ =>
    rw [hk0] at hraw0Kind; cases hraw0Kind

/-- Display of a recursor `key = Str(par, suf)` when `key` is unminted/uncopied and `par` already
has a distinct `copy_of` entry `dPar`: `display_name` allocates `str_name dPar suf` and returns
`(dst, { a with env := env' })`. -/
private theorem display_name_str_relocated {a shown : parse.Input} {key par dPar dst : U32} {suf : Str}
    (hunp : a.views.copy_of.flat = none)
    (hcoKey : lookupModU32 a.views.copy_of key = .ok none)
    (hmiKey : lookupModU32 a.views.minted key = .ok none)
    (hcell : arenaCell a.env.name_keys key.val = some (.Str par suf))
    (hcoPar : lookupModU32 a.views.copy_of par = .ok (some dPar))
    (hnePar : dPar ≠ par)
    (hcall : parse.views.Input.display_name a key = .ok (dst, shown)) :
    ∃ env', env.Environment.str_name a.env dPar suf = .ok (dst, env') ∧
      shown = { a with env := env' } := by
  have hdir : parse.views.Input.display a key = .ok (dst, shown) := by
    unfold parse.views.Input.display_name at hcall
    obtain ⟨clen, hclen, hcall⟩ := bind_eq_ok hcall
    split at hcall
    · rename_i hzero
      have hemp := map_empty_of_unpacked_zero hunp (hzero ▸ hclen)
      have habs : lookupModU32 a.views.copy_of par = .ok none := hemp.get par
      rw [habs] at hcoPar; cases Result.ok_injective hcoPar
    · exact hcall
  rw [parse.views.Input.display] at hdir
  obtain ⟨co, hco, hdir⟩ := bind_eq_ok hdir
  change lookupModU32 a.views.copy_of key = .ok co at hco
  cases Result.ok_injective (hco.symm.trans hcoKey)
  obtain ⟨mi, hmi, hdir⟩ := bind_eq_ok hdir
  simp only [core.option.Option.or_else,
    parse.views.Input.display.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared0U32.call_once] at hmi
  change lookupModU32 a.views.minted key = .ok mi at hmi
  cases Result.ok_injective (hmi.symm.trans hmiKey)
  dsimp only at hdir
  rw [name_key_of_cell hcell, bind_ok, nameKey_clone (.Str par suf), bind_ok] at hdir
  obtain ⟨⟨p, mid⟩, hparDisp, hdirNext⟩ := bind_eq_ok hdir
  have hparEval : p = dPar ∧ mid = a := by
    rw [parse.views.Input.display] at hparDisp
    obtain ⟨cop, hcop, hparDisp⟩ := bind_eq_ok hparDisp
    change lookupModU32 a.views.copy_of par = .ok cop at hcop
    cases Result.ok_injective (hcop.symm.trans hcoPar)
    simp only [core.option.Option.or_else, bind_ok] at hparDisp
    exact Prod.mk.inj (Result.ok_injective hparDisp).symm
  rw [hparEval.1, hparEval.2] at hdirNext
  have hdirNext' : (if dPar = par then .ok (key, a) else do
      let s1 ← lift (alloc.sync.Arc.deref suf)
      let (n1, e) ← a.env.str_name dPar s1
      .ok (n1, { a with env := e })) = .ok (dst, shown) := hdirNext
  simp only [hnePar, ↓reduceIte] at hdirNext'
  obtain ⟨s1, hs1, hdirNext2⟩ := bind_eq_ok hdirNext'
  simp only [lift, alloc.sync.Arc.deref] at hs1
  cases Result.ok_injective hs1
  obtain ⟨⟨n1, env'⟩, hstr, hdirEnd⟩ := bind_eq_ok hdirNext2
  obtain ⟨hn1, hsh⟩ := Prod.mk.inj (Result.ok_injective hdirEnd)
  exact ⟨env', hn1 ▸ hstr, hsh.symm⟩

/-- Split a `RegisterBlockRows` trace across list append. -/
private theorem registerBlockRows_split {xs ys : List U32} {a c : parse.Input}
    (h : Layered.Check.RegisterBlockRows (xs ++ ys) a c) :
    ∃ b, Layered.Check.RegisterBlockRows xs a b ∧ Layered.Check.RegisterBlockRows ys b c := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil, h⟩
  | cons x xs ih =>
    cases h with
    | cons disp write rest =>
      obtain ⟨b, h1, h2⟩ := ih rest
      exact ⟨b, .cons disp write h1, h2⟩

/-- Classification of a single display-and-register step in an inductive block: either it uses
an existing `s.views` route (or stays unchanged), or it is an unminted recursor of a minted
former whose display is allocated via `str_name dPar suf`. -/
private def InductiveStepRoute (s a shown : parse.Input) (key dst : U32) : Prop :=
  (shown = a ∧
    (dst ≠ key → lookupModU32 s.views.copy_of key = .ok (some dst) ∨
      lookupModU32 s.views.minted key = .ok (some dst)) ∧
    (∀ nm, DenotesName a key nm → copyMarked nm → dst ≠ key)) ∨
  (∃ par suf sufStr dPar dnPar,
    arenaCell a.env.name_keys key.val = some (.Str par suf) ∧
    strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr ∧
    lookupModU32 s.views.minted key = .ok none ∧
    lookupModU32 s.views.minted par = .ok (some dPar) ∧
    lookupModU32 a.views.copy_of par = .ok (some dPar) ∧
    env.Environment.str_name a.env dPar suf = .ok (dst, shown.env) ∧
    shown = { a with env := shown.env } ∧
    dst ≠ key ∧
    DenotesName a dPar dnPar ∧
    DenotesName shown dst (.str dnPar sufStr) ∧
    ∀ parNm, DenotesName a par parNm → ViewNamePlacement dnPar parNm)

/-- Inductive block registration trace over `installed.val`, tracking both screened keys
(formers and constructors) and generated recursors (including recursors of minted formers). -/
private inductive InductiveRegisteredRows (s : parse.Input) :
    List U32 → parse.Input → parse.Input → Prop where
  | nil {before} : InductiveRegisteredRows s ([] : List U32) before before
  | cons {key dst : U32} {rest : List U32} {before shown after : parse.Input}
      {changed : Bool} {written : parse.views.ModuleViews}
      (display : parse.views.Input.display_name before key = .ok (dst, shown))
      (step : InductiveStepRoute s before shown key dst)
      (write : shown.views.register key dst shown.env = .ok (changed, written))
      (following : InductiveRegisteredRows s rest { shown with views := written } after) :
      InductiveRegisteredRows s (key :: rest) before after

private theorem InductiveRegisteredRows.append {s a b c : parse.Input} {xs ys : List U32}
    (h1 : InductiveRegisteredRows s xs a b) (h2 : InductiveRegisteredRows s ys b c) :
    InductiveRegisteredRows s (xs ++ ys) a c := by
  induction h1 with
  | nil => exact h2
  | cons disp step write _ ih => exact .cons disp step write (ih h2)

private theorem InductiveRegisteredRows.input {s before after : parse.Input} {keys : List U32}
    (trace : InductiveRegisteredRows s keys before after) :
    after = { before with env := after.env, views := after.views } := by
  induction trace with
  | nil => rfl
  | @cons _ _ _ a shown _ _ _ _ step _ _ ih =>
    have hsh : shown = { a with env := shown.env } := by
      rcases step with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsh, _, _, _, _⟩
      · rfl
      · exact hsh
    rw [ih, hsh]

private theorem InductiveRegisteredRows.keepsCandidate {s before after : parse.Input}
    {keys : List U32} {ord disp key : U32} {raw : env.Decl}
    (trace : InductiveRegisteredRows s keys before after)
    (active : before.views.current = some ord)
    (candidate : QuotientCandidate before disp key)
    (installed : lookupDeclInMap before.env.decls key = .ok (some raw)) :
    QuotientCandidate after disp key := by
  induction trace with
  | nil => exact candidate
  | @cons next disp' rest a shown b changed written dispCall step write _ ih =>
    have hsh : shown = { a with env := shown.env } := by
      rcases step with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsh, _, _, _, _⟩
      · rfl
      · exact hsh
    have hviewsEq : shown.views = a.views := congrArg (·.views) hsh
    have hdeclsEq : shown.env.decls = a.env.decls :=
      (Layered.Check.ModuleCodec.display_name_frame dispCall).1.1.1
    have hactShown : shown.views.current = some ord := hviewsEq.symm ▸ active
    have hcandShown : QuotientCandidate shown disp key := by
      simpa only [QuotientCandidate, BootstrapBucketMember, hviewsEq] using candidate
    have hinstShown : lookupDeclInMap shown.env.decls key = .ok (some raw) := by
      rw [hdeclsEq]; exact installed
    have hstep := (register_quotient_candidates (out := { shown with views := written })
      hactShown write rfl).2.1 disp key raw hcandShown hinstShown
    exact ih (register_active_owner_insert hactShown write).1 hstep hinstShown

private theorem InductiveRegisteredRows.copyUnwritten {s before after : parse.Input}
    {keys : List U32} {ord : U32}
    (trace : InductiveRegisteredRows s keys before after)
    (active : before.views.current = some ord) :
    ∀ h ∉ keys, lookupModU32 after.views.copy_of h = lookupModU32 before.views.copy_of h := by
  induction trace with
  | nil => intro _ _; rfl
  | @cons key dst rest a shown b changed written _ step write _ ih =>
    intro h hnot
    have hne : h ≠ key := fun heq => hnot (heq ▸ List.mem_cons_self)
    have hrest : h ∉ rest := fun hm => hnot (List.mem_cons_of_mem _ hm)
    have hviewsEq : shown.views = a.views := by
      rcases step with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsh, _, _, _, _⟩
      · rfl
      · exact congrArg (·.views) hsh
    have hactShown : shown.views.current = some ord := hviewsEq.symm ▸ active
    exact (ih (register_active_owner_insert hactShown write).1 h hrest).trans
      ((register_copy_lookup hactShown write h).trans
        ((ite_eq_right (fun p => hne p.1)).trans (by rw [hviewsEq])))

/-- A freshly relocated recursor route written in `views.copy_of`: `h` is an unminted recursor
`Str(par, suf)` (`IsRecSuffix sufStr`) of a minted former `par` (`s.views.minted par = some dPar`),
and `d` is the allocated display `str_name dPar suf` denoting `.str dnPar sufStr`. -/
private def RecRelocatedCopy (s final : parse.Input) (h d : U32) : Prop :=
  ∃ par suf sufStr dPar parNm dnPar,
    arenaCell final.env.name_keys h.val = some (.Str par suf) ∧
    strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr ∧
    lookupModU32 s.views.minted h = .ok none ∧
    lookupModU32 s.views.minted par = .ok (some dPar) ∧
    h ≠ d ∧
    DenotesName final par parNm ∧
    DenotesName final dPar dnPar ∧
    DenotesName final d (.str dnPar sufStr) ∧
    ViewNamePlacement dnPar parNm

private theorem RecRelocatedCopy.mono {s a b : parse.Input} (grow : ArenasExtend a b)
    {h d : U32} (hr : RecRelocatedCopy s a h d) : RecRelocatedCopy s b h d := by
  obtain ⟨par, suf, sufStr, dPar, parNm, dnPar, hc, hs, hrec, hmiH, hmiP, hne, hp, hdP, hdD, hvp⟩ := hr
  exact ⟨par, suf, sufStr, dPar, parNm, dnPar, grow.2.2.2.2.2 _ _ hc, hs, hrec, hmiH, hmiP, hne,
    hp.mono grow, hdP.mono grow, hdD.mono grow, hvp⟩

private theorem RecRelocatedCopy.display_ne_eq {s final : parse.Input} {h d : U32}
    (hr : RecRelocatedCopy s final h d) (hden : DenotesName final d `Eq) : False := by
  obtain ⟨_, _, sufStr, _, _, dnPar, _, _, hrec, _, _, _, _, _, hdD, _⟩ := hr
  have heq := hdD.functional hden
  cases heq
  exact hrec.ne_eq rfl

private theorem RecRelocatedCopy.display_ne_anon {s final : parse.Input} {h d : U32}
    (hr : RecRelocatedCopy s final h d) (hden : DenotesName final d .anonymous) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hdD, _⟩ := hr
  cases hdD.functional hden

private theorem RecRelocatedCopy.display_not_quot {s final : parse.Input} {h d : U32}
    {qk : Model.QuotKind} (hr : RecRelocatedCopy s final h d)
    (hden : DenotesName final d (Model.quotName qk)) : False := by
  obtain ⟨_, _, sufStr, _, _, dnPar, _, _, hrec, _, _, _, _, _, hdD, _⟩ := hr
  exact hrec.not_quotName qk (hdD.functional hden)

private theorem RecRelocatedCopy.display_not_fixedSupport {s final : parse.Input} {h d : U32}
    {nm : Model.Name} (hr : RecRelocatedCopy s final h d)
    (hden : DenotesName final d nm) (hmem : nm ∈ Lean.Name.anonymous :: fixedSupportNames) : False := by
  obtain ⟨_, _, sufStr, _, _, dnPar, _, _, hrec, _, _, _, _, _, hdD, _⟩ := hr
  rw [← hdD.functional hden] at hmem
  exact hrec.not_fixedSupport hmem

private structure InductiveRouteFrame (s final : parse.Input) (views : parse.views.ModuleViews)
    (keys : List U32) : Prop where
  copyUnwritten : ∀ h ∉ keys, lookupModU32 views.copy_of h = lookupModU32 s.views.copy_of h
  copyNew : ∀ h d, lookupModU32 views.copy_of h = .ok (some d) →
    lookupModU32 s.views.copy_of h = .ok (some d) ∨
      (h ∈ keys ∧ (lookupModU32 s.views.minted h = .ok (some d) ∨ RecRelocatedCopy s final h d))
  fixedWritten : ∀ h ∈ keys, ∀ n fn, DenotesName final h n → fn ∈ Model.fixedNames → Model.IsCopyOf fn n →
    ∃ d, lookupModU32 views.copy_of h = .ok (some d) ∧ DenotesName final d fn
  eqLocal : ∀ d, DenotesName s d `Eq → lookupModU32 views.«local» d = lookupModU32 s.views.«local» d
  localRead : ∀ d h, lookupModU32 views.«local» d = .ok (some h) →
    lookupModU32 s.views.«local» d = .ok (some h) ∨
      (h ∈ keys ∧ (h = d ∨ lookupModU32 views.copy_of h = .ok (some d)))
  bucketKeep : ∀ d h, ∀ cs, lookupCopiesMap s.views.copies d = .ok (some cs) → h ∈ cs.val →
    ∃ out, lookupCopiesMap views.copies d = .ok (some out) ∧ h ∈ out.val
  bucketRead : ∀ d h, ∀ cs, lookupCopiesMap views.copies d = .ok (some cs) → h ∈ cs.val →
    (∃ old, lookupCopiesMap s.views.copies d = .ok (some old) ∧ h ∈ old.val) ∨
      ((h = d ∧ (d ∈ keys ∨ ∃ c ∈ keys, lookupModU32 views.copy_of c = .ok (some d))) ∨
        (h ∈ keys ∧ lookupModU32 views.copy_of h = .ok (some d)))
  bucketKey : ∀ d cs, lookupCopiesMap views.copies d = .ok (some cs) →
    (∃ old, lookupCopiesMap s.views.copies d = .ok (some old)) ∨
      d ∈ keys ∨ ∃ h ∈ keys, lookupModU32 views.copy_of h = .ok (some d)
  mintedCopy : ∀ h ∈ keys, ∀ d, lookupModU32 s.views.minted h = .ok (some d) →
    lookupModU32 views.copy_of h = .ok (some d)
  recMintedParentCopy : ∀ h ∈ keys, ∀ par suf sufStr dPar,
    arenaCell final.env.name_keys h.val = some (.Str par suf) →
    strToUTF8? suf = some sufStr → IsRecSuffix sufStr →
    lookupModU32 s.views.minted h = .ok none →
    lookupModU32 s.views.minted par = .ok (some dPar) →
    ∃ d, lookupModU32 views.copy_of h = .ok (some d) ∧ RecRelocatedCopy s final h d

/-- Lift `RegisterBlockRows (names.val ++ recKeys)` over an inductive block to
`InductiveRegisteredRows`, classifying Phase 1 (screened formers + ctors) and Phase 2
(recursors, including recursors of minted formers). -/
private theorem inductive_register_trace {s prepared registered : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {rows' : U32 → Option env.Decl}
    {namesKeys typesKeys recKeys : List U32} {ord : U32}
    (hrep : RepM s k g ctr)
    (hgrow0 : ArenasExtend s prepared)
    (hp0 : RepPacked prepared rows')
    (hviews0 : prepared.views = s.views)
    (hactive0 : prepared.views.current = some ord)
    (htypesSub : ∀ par ∈ typesKeys, par ∈ namesKeys)
    (hnd : (namesKeys ++ recKeys).Nodup)
    (hfresh : ∀ h ∈ namesKeys ++ recKeys, g.rows h = none)
    (hnamedS : ∀ h ∈ namesKeys, ∃ nm, DenotesName s h nm)
    (hscreen : ∀ h ∈ namesKeys, parse.views.Input.screen_copy_name s h = .ok (.Ok ()))
    (hrecCells : ∀ pk ∈ recKeys, ∃ par ∈ typesKeys, ∃ suf sufStr,
      arenaCell prepared.env.name_keys pk.val = some (.Str par suf) ∧
      strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr)
    (htrace : Layered.Check.RegisterBlockRows (namesKeys ++ recKeys) prepared registered) :
    InductiveRegisteredRows s (namesKeys ++ recKeys) prepared registered := by
  let Source (a : parse.Input) :=
    ∀ c disp, lookupModU32 a.views.copy_of c = .ok (some disp) →
      lookupModU32 s.views.copy_of c = .ok (some disp) ∨
      lookupModU32 s.views.minted c = .ok (some disp) ∨
      RecRelocatedCopy s a c disp
  have hnoRoute : ∀ {a : parse.Input}, ArenasExtend s a → RepPacked a rows' →
      a.views.minted = s.views.minted → Source a →
      ∀ {h target actual}, DenotesName a h actual → copyMarked actual = false →
        (lookupModU32 a.views.copy_of h = .ok (some target) ∨
          lookupModU32 a.views.minted h = .ok (some target)) → False := by
    intro a hgrowA hpA hmiEq hsrc h target actual hden hplain hhit
    have horig : lookupModU32 s.views.copy_of h = .ok (some target) ∨
        lookupModU32 s.views.minted h = .ok (some target) ∨ RecRelocatedCopy s a h target := by
      rcases hhit with hco | hmi
      · exact hsrc h target hco
      · exact .inr (.inl (by rwa [hmiEq] at hmi))
    rcases horig with hcoS | hmiS | hrecR
    · obtain ⟨_, _, an, dn, han, hdn, hvp⟩ := hrep.views.displayRouting.1 h target hcoS
      have hsame := (han.mono hgrowA).functional hden
      have heq := placement_eq_of_plain (hsame ▸ hvp) hplain
      exact hrep.views.copyRoutesDistinct.1 h target hcoS (DenotesName.inj hrep.packed.keys.keys han ((heq.trans hsame.symm) ▸ hdn))
    · obtain ⟨_, _, an, dn, han, hdn, hvp⟩ := hrep.views.displayRouting.2.2.1 h target hmiS
      have hsame := (han.mono hgrowA).functional hden
      have heq := placement_eq_of_plain (hsame ▸ hvp) hplain
      exact hrep.views.copyRoutesDistinct.2 h target hmiS (DenotesName.inj hrep.packed.keys.keys han ((heq.trans hsame.symm) ▸ hdn))
    · obtain ⟨par, suf, sufStr, dPar, parNm, dnPar, hc, hs, _, _, hmiP, _, hparDen, hdP, _, hvp⟩ := hrecR
      have hactEq : actual = .str parNm sufStr := hden.functional (.str hc hs hparDen)
      subst hactEq
      have hparPlain : copyMarked parNm = false := (Bool.or_eq_false_iff.mp hplain).2
      have heq := placement_eq_of_plain hvp hparPlain
      have hdEq : dPar = par := DenotesName.inj hpA.keys.keys (heq ▸ hdP) hparDen
      exact hrep.views.copyRoutesDistinct.2 par dPar hmiP hdEq.symm
  have hdistOfSrc : ∀ {a : parse.Input}, a.views.minted = s.views.minted → Source a →
      (∀ c d, lookupModU32 a.views.copy_of c = .ok (some d) → c ≠ d) ∧
      (∀ c d, lookupModU32 a.views.minted c = .ok (some d) → c ≠ d) := by
    intro a hmiEq hsrc
    refine ⟨fun c d hco => ?_, fun c d hmi => hrep.views.copyRoutesDistinct.2 c d (hmiEq ▸ hmi)⟩
    rcases hsrc c d hco with h1 | h2 | h3
    · exact hrep.views.copyRoutesDistinct.1 c d h1
    · exact hrep.views.copyRoutesDistinct.2 c d h2
    · exact h3.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have htotMap : ∀ (m : storage.Map U32 U32), m.flat = none → ∀ x, ∃ o, lookupModU32 m x = .ok o := by
    intro m hflat x
    unfold lookupModU32 storage.Map.get
    rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
      U32.Insts.CoreHashHash lawfulEq_u32 m.local x, bind_ok]
    cases (m.local.contents.entries.find? (fun p => decide (id p.1 = x))).map Prod.snd <;>
      simp [hflat, core.option.Option.is_none]
  have hfreshCopyS : ∀ h, g.rows h = none → lookupModU32 s.views.copy_of h = .ok none := by
    intro h hnone
    obtain ⟨o, ho⟩ := htotMap s.views.copy_of hrep.views.copyMapsUnpacked.2 h
    cases o with
    | none => exact ho
    | some d =>
      have his := hrep.views.copyOfInstalled h d ho
      rw [hnone] at his; cases his
  obtain ⟨mid, htr1, htr2⟩ := registerBlockRows_split htrace
  obtain ⟨hnd1, hnd2, hdisj⟩ := List.nodup_append.mp hnd
  -- Phase 1: screened `namesKeys`
  have phase1 : ∀ {ks a b}, Layered.Check.RegisterBlockRows ks a b →
      ∀ {done},
        ArenasExtend s a → ArenasExtend prepared a → RepPacked a rows' →
        a.views.current = some ord → a.views.minted = s.views.minted → a.views.copy_of.flat = none →
        Source a →
        (done ++ ks).Nodup →
        (∀ h ∈ done, ∀ d, lookupModU32 s.views.minted h = .ok (some d) → lookupModU32 a.views.copy_of h = .ok (some d)) →
        (∀ h ∈ ks, lookupModU32 a.views.copy_of h = .ok none) →
        (∀ h ∈ ks, g.rows h = none) →
        (∀ h ∈ ks, ∃ nm, DenotesName s h nm) →
        (∀ h ∈ ks, parse.views.Input.screen_copy_name s h = .ok (.Ok ())) →
        InductiveRegisteredRows s ks a b ∧
        ArenasExtend s b ∧ ArenasExtend prepared b ∧ RepPacked b rows' ∧
        b.views.current = some ord ∧ b.views.minted = s.views.minted ∧ b.views.copy_of.flat = none ∧
        Source b ∧
        (∀ h ∈ done ++ ks, ∀ d, lookupModU32 s.views.minted h = .ok (some d) → lookupModU32 b.views.copy_of h = .ok (some d)) := by
    intro ks a b tr
    induction tr with
    | nil =>
      intro done hgs hgp hpa hact hmi hfl hsrc _ hdone _ _ _ _
      exact ⟨.nil, hgs, hgp, hpa, hact, hmi, hfl, hsrc, by simpa using hdone⟩
    | @cons key dst tail a shown ch vw b disp write _ ih =>
      intro done hgs hgp hpa hact hmi hfl hsrc hndAll hdone hcoKs hfr hnm hscr
      obtain ⟨nm, hdenS⟩ := hnm key List.mem_cons_self
      have hdenA : DenotesName a key nm := hdenS.mono hgs
      have hunp : a.views.minted.flat = none ∧ a.views.copy_of.flat = none :=
        ⟨by rw [hmi]; exact hrep.views.copyMapsUnpacked.1, hfl⟩
      have hsel : shown = a ∧
          (dst ≠ key → lookupModU32 s.views.copy_of key = .ok (some dst) ∨ lookupModU32 s.views.minted key = .ok (some dst)) ∧
          (copyMarked nm → dst ≠ key) ∧
          (∀ d, lookupModU32 s.views.minted key = .ok (some d) → dst = d ∧ key ≠ d) := by
        obtain ⟨om, hom⟩ := htotMap s.views.minted hrep.views.copyMapsUnpacked.1 key
        cases om with
        | some d0 =>
          have hpres : (∃ disp, lookupModU32 a.views.copy_of key = .ok (some disp)) ∨
              (∃ disp, lookupModU32 a.views.minted key = .ok (some disp)) := .inr ⟨d0, hmi.symm ▸ hom⟩
          obtain ⟨hsh, hne, hrt⟩ := block_display_of_route hunp (hdistOfSrc hmi hsrc) hpres disp
          have hdEq : dst = d0 := by
            rcases hrt with hco | ⟨_, hmi'⟩
            · rw [hcoKs key List.mem_cons_self] at hco; cases Result.ok_injective hco
            · rw [hmi] at hmi'; exact Option.some.inj (Result.ok_injective (hmi'.symm.trans hom))
          subst hdEq
          exact ⟨hsh, fun _ => .inr hom, fun _ => hne, fun d hd => by
            have he := Option.some.inj (Result.ok_injective (hom.symm.trans hd))
            exact ⟨he, he ▸ hne.symm⟩⟩
        | none =>
          have hplain : copyMarked nm = false := by
            cases hcm : copyMarked nm
            · rfl
            · exfalso
              rcases screen_copy_name_reads_marked_route hdenS hcm (hscr key List.mem_cons_self) with ⟨d, hco⟩ | ⟨d, hmi'⟩
              · have his := hrep.views.copyOfInstalled key d hco
                rw [hfr key List.mem_cons_self] at his; cases his
              · rw [hom] at hmi'; cases Result.ok_injective hmi'
          obtain ⟨hdstEq, hshEq⟩ := block_display_name_plain_same (hnoRoute hgs hpa hmi hsrc) hdenA hplain disp
          exact ⟨hshEq, fun h => (h hdstEq).elim, by simp [hplain], fun d hd => by rw [hom] at hd; cases Result.ok_injective hd⟩
      obtain ⟨hshEq, hdstSrc, hdstMark, hdstMint⟩ := hsel
      subst shown
      have hwrites := register_active_view_writes hact write
      have hact' := (register_active_owner_insert hact write).1
      have hmi' : vw.minted = s.views.minted := hwrites.2.2.2.2.1.trans hmi
      have hfl' : vw.copy_of.flat = none := by
        rcases hwrites.1 with ⟨heq, _⟩ | ⟨_, hins⟩
        · exact heq.symm ▸ hfl
        · exact (map_insert_flat hins).trans hfl
      have hsrc' : Source { a with views := vw } := by
        intro c disp' hread
        rw [register_copy_lookup hact write c] at hread
        split at hread
        · rename_i hw
          obtain ⟨rfl, hne⟩ := hw
          cases Option.some.inj (Result.ok_injective hread)
          exact (hdstSrc hne.symm).imp id .inl
        · exact hsrc c disp' hread
      have hpa' : RepPacked { a with views := vw } rows' :=
        (RegisterInstalledProof.registerBlockRows_packed (.cons disp write .nil) hpa).2
      have hadv : done ++ key :: tail = (done ++ [key]) ++ tail := by simp
      have hnotDone : key ∉ done := fun hm => (List.nodup_append.mp hndAll).2.2 key hm key List.mem_cons_self rfl
      have hnotTail : key ∉ tail := (List.nodup_cons.mp (List.nodup_append.mp hndAll).2.1).1
      have hdone' : ∀ h ∈ done ++ [key], ∀ d, lookupModU32 s.views.minted h = .ok (some d) →
          lookupModU32 vw.copy_of h = .ok (some d) := by
        intro h hm d hmd
        rw [register_copy_lookup hact write h]
        rcases List.mem_append.mp hm with hd | hsing
        · have hne : h ≠ key := fun heq => hnotDone (heq ▸ hd)
          rw [ite_eq_right (fun p => hne p.1)]
          exact hdone h hd d hmd
        · cases List.mem_singleton.mp hsing
          obtain ⟨rfl, hne⟩ := hdstMint d hmd
          rw [ite_eq_left ⟨rfl, hne⟩]
      have hcoTail : ∀ h ∈ tail, lookupModU32 vw.copy_of h = .ok none := by
        intro h hm
        have hne : h ≠ key := fun heq => hnotTail (heq ▸ hm)
        rw [register_copy_lookup hact write h, ite_eq_right (fun p => hne p.1)]
        exact hcoKs h (List.mem_cons_of_mem _ hm)
      obtain ⟨hrest, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
        ih (done := done ++ [key]) hgs hgp hpa' hact' hmi' hfl' hsrc'
          (hadv ▸ hndAll) hdone' hcoTail
          (fun h hm => hfr h (List.mem_cons_of_mem _ hm))
          (fun h hm => hnm h (List.mem_cons_of_mem _ hm))
          (fun h hm => hscr h (List.mem_cons_of_mem _ hm))
      have hstep : InductiveStepRoute s a a key dst :=
        .inl ⟨rfl, hdstSrc, fun nm' hdn' hcm' => hdstMark (hdn'.functional hdenA ▸ hcm')⟩
      exact ⟨.cons disp hstep write hrest, r1, r2, r3, r4, r5, r6, r7, hadv.symm ▸ r8⟩
  have hsrc0 : Source prepared := fun c d hco => .inl (by rwa [hviews0] at hco)
  obtain ⟨hir1, hgsM, hgpM, hpaM, hactM, hmiM, hflM, hsrcM, hdoneM⟩ :=
    phase1 (done := []) htr1 hgrow0 (ArenasExtend.refl prepared) hp0 hactive0 (by rw [hviews0])
      (by rw [hviews0]; exact hrep.views.copyMapsUnpacked.2) hsrc0
      (by simpa using hnd1) (fun _ h => by cases h)
      (fun h hm => by rw [hviews0]; exact hfreshCopyS h (hfresh h (List.mem_append_left _ hm)))
      (fun h hm => hfresh h (List.mem_append_left _ hm)) hnamedS hscreen
  -- Every `h ∈ recKeys` still has `mid.views.copy_of h = none`
  have hcoRec0 : ∀ h ∈ recKeys, lookupModU32 mid.views.copy_of h = .ok none := by
    intro h hm
    have hnot1 : h ∉ namesKeys := fun hm1 => hdisj h hm1 h hm rfl
    rw [hir1.copyUnwritten hactive0 h hnot1, hviews0]
    exact hfreshCopyS h (hfresh h (List.mem_append_right _ hm))
  have htypesCopyM : ∀ par ∈ typesKeys, ∀ d, lookupModU32 s.views.minted par = .ok (some d) →
      lookupModU32 mid.views.copy_of par = .ok (some d) :=
    fun par hpar d hmd => hdoneM par (by simpa using htypesSub par hpar) d hmd
  -- Phase 2: generated recursors `recKeys`
  have phase2 : ∀ {ks a b}, Layered.Check.RegisterBlockRows ks a b →
      ArenasExtend s a → ArenasExtend prepared a → RepPacked a rows' →
      a.views.current = some ord → a.views.minted = s.views.minted → a.views.copy_of.flat = none →
      Source a →
      ks.Nodup →
      (∀ par ∈ typesKeys, par ∉ ks) →
      (∀ par ∈ typesKeys, ∀ d, lookupModU32 s.views.minted par = .ok (some d) → lookupModU32 a.views.copy_of par = .ok (some d)) →
      (∀ h ∈ ks, lookupModU32 a.views.copy_of h = .ok none) →
      (∀ h ∈ ks, g.rows h = none) →
      (∀ pk ∈ ks, ∃ par ∈ typesKeys, ∃ suf sufStr,
        arenaCell prepared.env.name_keys pk.val = some (.Str par suf) ∧
        strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr) →
      InductiveRegisteredRows s ks a b := by
    intro ks a b tr
    induction tr with
    | nil => intros; exact .nil
    | @cons key dst tail a shown ch vw b disp write _ ih =>
      intro hgs hgp hpa hact hmi hfl hsrc hndK htypesOut htypesCo hcoKs hfr hrecK
      obtain ⟨hnotTail, hndTail⟩ := List.nodup_cons.mp hndK
      obtain ⟨par, hparT, suf, sufStr, hcellP, hsuf, hrecSuf⟩ := hrecK key List.mem_cons_self
      have hcellA : arenaCell a.env.name_keys key.val = some (.Str par suf) := hgp.2.2.2.2.2 key.val _ hcellP
      have hparIn1 : par ∈ namesKeys := htypesSub par hparT
      obtain ⟨parNm, hparDenS⟩ := hnamedS par hparIn1
      have hparDenA : DenotesName a par parNm := hparDenS.mono hgs
      have hkeyDenA : DenotesName a key (.str parNm sufStr) := .str hcellA hsuf hparDenA
      have hunp : a.views.minted.flat = none ∧ a.views.copy_of.flat = none :=
        ⟨by rw [hmi]; exact hrep.views.copyMapsUnpacked.1, hfl⟩
      obtain ⟨omK, homK⟩ := htotMap s.views.minted hrep.views.copyMapsUnpacked.1 key
      have hstepFacts :
          InductiveStepRoute s a shown key dst ∧
          ArenasExtend a shown ∧ RepPacked shown rows' ∧
          shown = { a with env := shown.env } ∧
          (dst ≠ key → lookupModU32 s.views.copy_of key = .ok (some dst) ∨
            lookupModU32 s.views.minted key = .ok (some dst) ∨ RecRelocatedCopy s shown key dst) := by
        cases omK with
        | some d0 =>
          have hpres : (∃ disp, lookupModU32 a.views.copy_of key = .ok (some disp)) ∨
              (∃ disp, lookupModU32 a.views.minted key = .ok (some disp)) := .inr ⟨d0, hmi.symm ▸ homK⟩
          obtain ⟨hsh, hne, hrt⟩ := block_display_of_route hunp (hdistOfSrc hmi hsrc) hpres disp
          have hdEq : dst = d0 := by
            rcases hrt with hco | ⟨_, hmi'⟩
            · rw [hcoKs key List.mem_cons_self] at hco; cases Result.ok_injective hco
            · rw [hmi] at hmi'; exact Option.some.inj (Result.ok_injective (hmi'.symm.trans homK))
          subst hdEq
          exact ⟨.inl ⟨hsh, fun _ => .inr homK, fun _ _ _ => hne⟩,
            hsh ▸ ArenasExtend.refl a, hsh ▸ hpa, by rw [hsh], fun _ => .inr (.inl homK)⟩
        | none =>
          obtain ⟨omP, homP⟩ := htotMap s.views.minted hrep.views.copyMapsUnpacked.1 par
          cases omP with
          | some dPar =>
            have hcoPar : lookupModU32 a.views.copy_of par = .ok (some dPar) := htypesCo par hparT dPar homP
            have hnePar : dPar ≠ par := (hrep.views.copyRoutesDistinct.2 par dPar homP).symm
            obtain ⟨env', hstr, hsh⟩ := display_name_str_relocated hfl (hcoKs key List.mem_cons_self)
              (hmi.symm ▸ homK) hcellA hcoPar hnePar disp
            have hshownEq : shown = { a with env := shown.env } := by rw [hsh]
            have hstrShown : env.Environment.str_name a.env dPar suf = .ok (dst, shown.env) := by rw [hsh]; exact hstr
            obtain ⟨hgrowS', hpaS'⟩ := RegisterInstalledProof.str_name_packed hpa ⟨sufStr, hsuf⟩ hstr
            have hgrowS : ArenasExtend a shown := by rw [hsh]; exact hgrowS'
            have hpaS : RepPacked shown rows' := by rw [hsh]; exact hpaS'
            obtain ⟨_, _, anP, dnPar, hanP, hdnP, hvpP⟩ := hrep.views.displayRouting.2.2.1 par dPar homP
            have hvpPar : ViewNamePlacement dnPar parNm := hanP.functional hparDenS ▸ hvpP
            have hdParLt : dPar.val < arenaLen a.env.names :=
              display_parent_bound hpa.keys.keys (hdnP.mono hgs)
            obtain ⟨_, _, _, hcellDst, _, _⟩ :=
              str_name_keys hpa.keys.keys hpa.compactNone hdParLt ⟨sufStr, hsuf⟩ hstrShown
            have hdstDen : DenotesName shown dst (.str dnPar sufStr) :=
              .str hcellDst hsuf ((hdnP.mono hgs).mono hgrowS)
            have hneDst : dst ≠ key := by
              intro heq; subst heq
              have hsame := hdstDen.functional (hkeyDenA.mono hgrowS)
              cases hsame
              have hEqP := DenotesName.inj hrep.packed.keys.keys hdnP hparDenS
              exact hnePar hEqP
            have hrecRel : RecRelocatedCopy s shown key dst :=
              ⟨par, suf, sufStr, dPar, parNm, dnPar, hgrowS.2.2.2.2.2 key.val _ hcellA, hsuf, hrecSuf,
                homK, homP, hneDst.symm, hparDenA.mono hgrowS, (hdnP.mono hgs).mono hgrowS, hdstDen, hvpPar⟩
            refine ⟨.inr ⟨par, suf, sufStr, dPar, dnPar, hcellA, hsuf, hrecSuf, homK, homP, hcoPar,
              hstrShown, hshownEq, hneDst, hdnP.mono hgs, hdstDen, fun nm' hnm' => hnm'.functional hparDenA ▸ hvpPar⟩,
              hgrowS, hpaS, hshownEq, fun _ => .inr (.inr hrecRel)⟩
          | none =>
            have hparPlain : copyMarked parNm = false := by
              cases hcm : copyMarked parNm
              · rfl
              · exfalso
                rcases screen_copy_name_reads_marked_route hparDenS hcm (hscreen par hparIn1) with ⟨d, hco⟩ | ⟨d, hmi'⟩
                · have his := hrep.views.copyOfInstalled par d hco
                  rw [hfresh par (List.mem_append_left _ hparIn1)] at his; cases his
                · rw [homP] at hmi'; cases Result.ok_injective hmi'
            have hrecPlain : copyMarked (.str parNm sufStr) = false := by
              have hneC : (sufStr == "_leap_copy") = false := beq_false_of_ne hrecSuf.ne_copy
              simp [copyMarked, hneC, hparPlain]
            obtain ⟨hdstEq, hshEq⟩ := block_display_name_plain_same (hnoRoute hgs hpa hmi hsrc) hkeyDenA hrecPlain disp
            exact ⟨.inl ⟨hshEq, fun h => (h hdstEq).elim, fun nm' hdn' hcm' => by rw [hdn'.functional hkeyDenA, hrecPlain] at hcm'; cases hcm'⟩,
              hshEq ▸ ArenasExtend.refl a, hshEq ▸ hpa, by rw [hshEq], fun h => (h hdstEq).elim⟩
      obtain ⟨hstep, hgrowS, hpaS, hshownEq, hdstSrc⟩ := hstepFacts
      have hviewsShown : shown.views = a.views := congrArg (·.views) hshownEq
      have hactShown : shown.views.current = some ord := hviewsShown.symm ▸ hact
      have hwrites := register_active_view_writes hactShown write
      have hact' := (register_active_owner_insert hactShown write).1
      have hmi' : vw.minted = s.views.minted := hwrites.2.2.2.2.1.trans (hviewsShown.symm ▸ hmi)
      have hfl' : vw.copy_of.flat = none := by
        rcases hwrites.1 with ⟨heq, _⟩ | ⟨_, hins⟩
        · exact heq.symm ▸ (hviewsShown.symm ▸ hfl)
        · exact (map_insert_flat hins).trans (hviewsShown.symm ▸ hfl)
      have hsrc' : Source { shown with views := vw } := by
        intro c disp' hread
        rw [register_copy_lookup hactShown write c] at hread
        split at hread
        · rename_i hw
          obtain ⟨rfl, hne⟩ := hw
          cases Option.some.inj (Result.ok_injective hread)
          exact hdstSrc hne.symm
        · rw [hviewsShown] at hread
          exact (hsrc c disp' hread).imp id (fun r => r.imp id (fun rr => rr.mono hgrowS))
      have hpa' : RepPacked { shown with views := vw } rows' :=
        (RegisterInstalledProof.registerBlockRows_packed (.cons disp write .nil) hpa).2
      have htypesCo' : ∀ p ∈ typesKeys, ∀ d, lookupModU32 s.views.minted p = .ok (some d) →
          lookupModU32 vw.copy_of p = .ok (some d) := by
        intro p hp d hmd
        have hne : p ≠ key := fun heq => htypesOut p hp (heq ▸ List.mem_cons_self)
        rw [register_copy_lookup hactShown write p, ite_eq_right (fun w => hne w.1), hviewsShown]
        exact htypesCo p hp d hmd
      have hcoTail : ∀ h ∈ tail, lookupModU32 vw.copy_of h = .ok none := by
        intro h hm
        have hne : h ≠ key := fun heq => hnotTail (heq ▸ hm)
        rw [register_copy_lookup hactShown write h, ite_eq_right (fun w => hne w.1), hviewsShown]
        exact hcoKs h (List.mem_cons_of_mem _ hm)
      have hrest := ih (hgs.trans hgrowS) (hgp.trans hgrowS) hpa' hact' hmi' hfl' hsrc' hndTail
        (fun p hp hm => htypesOut p hp (List.mem_cons_of_mem _ hm)) htypesCo' hcoTail
        (fun h hm => hfr h (List.mem_cons_of_mem _ hm))
        (fun pk hm => hrecK pk (List.mem_cons_of_mem _ hm))
      exact .cons disp hstep write hrest
  have hir2 := phase2 htr2 hgsM hgpM hpaM hactM hmiM hflM hsrcM hnd2
    (fun par hpar hm => hdisj par (htypesSub par hpar) par hm rfl) htypesCopyM hcoRec0
    (fun h hm => hfresh h (List.mem_append_right _ hm)) hrecCells
  exact hir1.append hir2

private theorem inductive_block_routes {s before after : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {rows' : U32 → Option env.Decl}
    {ord : U32} {keys : List U32}
    (prior : RepM s k g ctr)
    (hgrow0 : ArenasExtend s before)
    (hp0 : RepPacked before rows')
    (trace : InductiveRegisteredRows s keys before after)
    (views : before.views = s.views)
    (active : before.views.current = some ord)
    (distinct : keys.Nodup)
    (fresh : ∀ h ∈ keys, g.rows h = none)
    (hnamed0 : ∀ h ∈ keys, ∃ nm, DenotesName before h nm) :
    InductiveRouteFrame s after after.views keys := by
  have loop : ∀ {todo a b}, InductiveRegisteredRows s todo a b → ∀ {done},
      ArenasExtend s a → ArenasExtend before a → RepPacked a rows' →
      a.views.current = some ord →
      a.views.minted = s.views.minted →
      a.views.copy_of.flat = none →
      (done ++ todo).Nodup →
      (∀ h ∈ done ++ todo, g.rows h = none) →
      (∀ h ∈ done ++ todo, ∃ nm, DenotesName before h nm) →
      InductiveRouteFrame s a a.views done →
      InductiveRouteFrame s b b.views (done ++ todo) := by
    intro todo a b ran
    induction ran with
    | nil =>
      intro done _ _ _ _ _ _ _ _ _ old
      simpa only [List.append_nil] using old
    | @cons key dst rest a shown b flag written disp step write _ ih =>
      intro done hgs hgb hpa hact hmi hfl unique hfr hnmAll old
      have advance : done ++ key :: rest = (done ++ [key]) ++ rest := by simp
      have freshHere := hfr key (List.mem_append_right _ List.mem_cons_self)
      have notDone : key ∉ done := fun mem => (List.nodup_append.mp unique).2.2 key mem key List.mem_cons_self rfl
      have hstepInfo :
          shown = { a with env := shown.env } ∧
          ArenasExtend a shown ∧ RepPacked shown rows' ∧
          (key ≠ dst → lookupModU32 s.views.minted key = .ok (some dst) ∨ RecRelocatedCopy s shown key dst) ∧
          (∀ n fn, DenotesName shown key n → fn ∈ Model.fixedNames → Model.IsCopyOf fn n →
            key ≠ dst ∧ lookupModU32 s.views.minted key = .ok (some dst)) ∧
          (∀ d, DenotesName s d `Eq → key = dst ∨ d ≠ dst ∨ lookupModU32 a.views.«local» d = .ok (some key)) ∧
          (∀ d, lookupModU32 s.views.minted key = .ok (some d) → dst = d ∧ key ≠ d) ∧
          (∀ par suf sufStr dPar,
            arenaCell shown.env.name_keys key.val = some (.Str par suf) →
            strToUTF8? suf = some sufStr → IsRecSuffix sufStr →
            lookupModU32 s.views.minted key = .ok none →
            lookupModU32 s.views.minted par = .ok (some dPar) →
            key ≠ dst ∧ RecRelocatedCopy s shown key dst) := by
        rcases step with ⟨hshEq, hsrc, hmark⟩ |
          ⟨par, suf, sufStr, dPar, dnPar, hcell, hsuf, hrecSuf, hmiK, hmiP, _, hstr, hsh, hne, hdP, hdD, hvp⟩
        · subst shown
          have hviaMint : key ≠ dst → lookupModU32 s.views.minted key = .ok (some dst) := by
            intro hne
            rcases hsrc hne.symm with hco | hmi'
            · have his := prior.views.copyOfInstalled key dst hco
              rw [freshHere] at his; cases his
            · exact hmi'
          have hcoKeyNone : lookupModU32 a.views.copy_of key = .ok none := by
            rw [old.copyUnwritten key notDone]
            unfold lookupModU32 storage.Map.get
            rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
              U32.Insts.CoreHashHash lawfulEq_u32 s.views.copy_of.local key, bind_ok]
            cases hfind : (s.views.copy_of.local.contents.entries.find? (fun p => decide (id p.1 = key))).map Prod.snd with
            | none => simp [prior.views.copyMapsUnpacked.2, core.option.Option.is_none]
            | some d =>
              have hco : lookupModU32 s.views.copy_of key = .ok (some d) := by
                unfold lookupModU32 storage.Map.get
                rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
                  U32.Insts.CoreHashHash lawfulEq_u32 s.views.copy_of.local key, bind_ok, hfind]
              have his := prior.views.copyOfInstalled key d hco
              rw [freshHere] at his; cases his
          refine ⟨rfl, ArenasExtend.refl a, hpa, fun hne => .inl (hviaMint hne), ?_, ?_, ?_, ?_⟩
          · intro n fn hdn _ hisCopy
            have hcm : copyMarked n = true := by obtain ⟨i, rfl⟩ := hisCopy; rfl
            have hne := (hmark n hdn hcm).symm
            exact ⟨hne, hviaMint hne⟩
          · intro d hdenEqS
            by_cases hsame : key = dst
            · exact .inl hsame
            · by_cases hat : d = dst
              · subst d
                have hmiD := hviaMint hsame
                rw [old.eqLocal dst hdenEqS]
                exact .inr (.inr (prior.views.eqMintedLocal key dst hmiD hdenEqS).2)
              · exact .inr (.inl hat)
          · intro d hmd
            have hunp : a.views.minted.flat = none ∧ a.views.copy_of.flat = none :=
              ⟨by rw [hmi]; exact prior.views.copyMapsUnpacked.1, hfl⟩
            have hdist : (∀ c d', lookupModU32 a.views.copy_of c = .ok (some d') → c ≠ d') ∧
                (∀ c d', lookupModU32 a.views.minted c = .ok (some d') → c ≠ d') := by
              refine ⟨fun c d' hc => ?_, fun c d' hm => prior.views.copyRoutesDistinct.2 c d' (hmi ▸ hm)⟩
              rcases old.copyNew c d' hc with h1 | ⟨_, h2 | h3⟩
              · exact prior.views.copyRoutesDistinct.1 c d' h1
              · exact prior.views.copyRoutesDistinct.2 c d' h2
              · exact h3.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
            obtain ⟨_, hne, hrt⟩ := block_display_of_route hunp hdist (.inr ⟨d, hmi.symm ▸ hmd⟩) disp
            have hdEq : dst = d := by
              rcases hrt with hco | ⟨_, hmi'⟩
              · rw [hcoKeyNone] at hco; cases Result.ok_injective hco
              · rw [hmi] at hmi'; exact Option.some.inj (Result.ok_injective (hmi'.symm.trans hmd))
            exact ⟨hdEq, hdEq ▸ hne.symm⟩
          · intro par suf sufStr dPar hcellA hsuf _ hmiK hmiP
            exfalso
            obtain ⟨_, _, parNm, dnPar, hparDenS, hdnParS, hvpP⟩ := prior.views.displayRouting.2.2.1 par dPar hmiP
            have hparMarked : copyMarked parNm = true := by
              cases hcm : copyMarked parNm
              · exfalso
                have heq := placement_eq_of_plain hvpP hcm
                exact prior.views.copyRoutesDistinct.2 par dPar hmiP
                  (DenotesName.inj prior.packed.keys.keys hparDenS (heq ▸ hdnParS))
              · rfl
            have hkeyDen : DenotesName a key (.str parNm sufStr) := .str hcellA hsuf (hparDenS.mono hgs)
            have hkeyMarked : copyMarked (.str parNm sufStr) = true := by simp [copyMarked, hparMarked]
            have hne := (hmark _ hkeyDen hkeyMarked).symm
            have hmiDst := hviaMint hne
            rw [hmiK] at hmiDst; cases Result.ok_injective hmiDst
        · obtain ⟨hgrowS', hpaS'⟩ := RegisterInstalledProof.str_name_packed hpa ⟨sufStr, hsuf⟩ hstr
          have hgrowS : ArenasExtend a shown := by
            have h1 : shown = { a with env := shown.env } := hsh
            rw [h1]; exact hgrowS'
          have hpaS : RepPacked shown rows' := by
            have h1 : shown = { a with env := shown.env } := hsh
            rw [h1]; exact hpaS'
          obtain ⟨_, _, parNm, _, hparDenS, _, _⟩ := prior.views.displayRouting.2.2.1 par dPar hmiP
          have hparDenA : DenotesName a par parNm := hparDenS.mono hgs
          have hrecRel : RecRelocatedCopy s shown key dst :=
            ⟨par, suf, sufStr, dPar, parNm, dnPar, hgrowS.2.2.2.2.2 key.val _ hcell, hsuf, hrecSuf,
              hmiK, hmiP, hne.symm, hparDenA.mono hgrowS, hdP.mono hgrowS, hdD, hvp parNm hparDenA⟩
          refine ⟨hsh, hgrowS, hpaS, fun _ => .inr hrecRel, ?_, ?_, ?_, ?_⟩
          · intro n fn hdn _ hisCopy
            have hkeyDen : DenotesName shown key (.str parNm sufStr) :=
              (NameKeyDenotes.str hcell hsuf hparDenA).mono hgrowS.2.2.2.2.2
            rw [← hkeyDen.functional hdn] at hisCopy
            exact (IsRecSuffix.not_isCopyOf hisCopy).elim
          · intro d hdenEqS
            by_cases hat : d = dst
            · subst d
              exact (hrecRel.display_ne_eq (hdenEqS.mono (hgs.trans hgrowS))).elim
            · exact .inr (.inl hat)
          · intro d hmd
            rw [hmiK] at hmd; cases Result.ok_injective hmd
          · intro _ _ _ _ _ _ _ _ _
            exact ⟨hne.symm, hrecRel⟩
      obtain ⟨hsh, hgrowS, hpaS, hviaSrc, hfixedStep, heqStep, hmintStep, hrecStep⟩ := hstepInfo
      have hviewsShown : shown.views = a.views := congrArg (·.views) hsh
      have hactShown : shown.views.current = some ord := hviewsShown.symm ▸ hact
      have hnextActive := (register_active_owner_insert hactShown write).1
      have hwrites := register_active_view_writes hactShown write
      have hmi' : written.minted = s.views.minted := hwrites.2.2.2.2.1.trans (hviewsShown.symm ▸ hmi)
      have hfl' : written.copy_of.flat = none := by
        rcases hwrites.1 with ⟨heq, _⟩ | ⟨_, hins⟩
        · exact heq.symm ▸ (hviewsShown.symm ▸ hfl)
        · exact (map_insert_flat hins).trans (hviewsShown.symm ▸ hfl)
      have hpa' : RepPacked { shown with views := written } rows' :=
        (RegisterInstalledProof.registerBlockRows_packed (.cons disp write .nil) hpa).2
      have copied (h : U32) := register_copy_lookup hactShown write h
      have atKey (ne : key ≠ dst) : lookupModU32 written.copy_of key = .ok (some dst) := by
        rw [copied, ite_eq_left ⟨rfl, ne⟩]
      have keepCopy (h d : U32) (read : lookupModU32 a.views.copy_of h = .ok (some d)) :
          lookupModU32 written.copy_of h = .ok (some d) := by
        rw [copied, hviewsShown]
        split
        · rename_i wrote
          have same := wrote.1
          subst h
          rw [old.copyUnwritten key notDone] at read
          have installed := prior.views.copyOfInstalled _ _ read
          simp [freshHere] at installed
        · exact read
      have stays (h : U32) (mem : h ∈ done) : h ∈ done ++ [key] := List.mem_append_left _ mem
      have keyMem : key ∈ done ++ [key] := List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨_, restored, call, copyBuckets, _, _, _⟩ := register_restores_copy_columns hactShown write
      obtain ⟨grows, new, _, _, _, keyRead⟩ := restoreBootstrapCopyBucketFrame call
      rw [advance]
      apply ih (hgs.trans hgrowS) (hgb.trans hgrowS) hpa' hnextActive hmi' hfl'
        (advance ▸ unique) (advance ▸ hfr) (advance ▸ hnmAll)
      change InductiveRouteFrame s { shown with views := written } written (done ++ [key])
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h outside
        have ne : h ≠ key := fun eq => outside (eq ▸ keyMem)
        rw [copied, ite_eq_right (fun test => ne test.1), hviewsShown]
        exact old.copyUnwritten h (fun mem => outside (stays h mem))
      · intro h d read
        rw [copied, hviewsShown] at read
        split at read
        · rename_i wrote
          obtain ⟨rfl, ne⟩ := wrote
          cases Option.some.inj (Result.ok_injective read)
          exact .inr ⟨keyMem, hviaSrc ne⟩
        · exact (old.copyNew h d read).imp id (fun ⟨mem, src⟩ =>
            ⟨stays h mem, src.imp id (fun rr => rr.mono hgrowS)⟩)
      · intro h mem n fn named fixed isCopy
        rcases List.mem_append.mp mem with previous | newest
        · obtain ⟨nm0, hden0⟩ := hnmAll h (List.mem_append_left _ previous)
          have hdenA : DenotesName a h n := ((hden0.mono hgb).mono hgrowS).functional named ▸ (hden0.mono hgb)
          obtain ⟨d, read, displayName⟩ := old.fixedWritten h previous n fn hdenA fixed isCopy
          exact ⟨d, keepCopy h d read, displayName.mono hgrowS⟩
        · cases List.mem_singleton.mp newest
          obtain ⟨hne, hmiK⟩ := hfixedStep n fn named fixed isCopy
          obtain ⟨_, _, cn, dn, denKey, denDst, place⟩ := prior.views.displayRouting.2.2.1 key dst hmiK
          have p : ViewNamePlacement dn n := (denKey.mono (hgs.trans hgrowS)).functional named ▸ place
          have other : dn ≠ n := fun eq =>
            hne.symm (DenotesName.inj hpaS.keys.keys (eq ▸ (denDst.mono (hgs.trans hgrowS))) named)
          have eq := fixed_copy_display_of_placement fixed isCopy p other
          exact ⟨dst, atKey hne, eq ▸ (denDst.mono (hgs.trans hgrowS))⟩
      · intro d named
        have hpres := heqStep d named
        have hpresShown : key = dst ∨ d ≠ dst ∨ lookupModU32 shown.views.«local» d = .ok (some key) := by
          simpa only [hviewsShown] using hpres
        exact (register_view_local_kept write hpresShown).trans (by rw [hviewsShown]; exact old.eqLocal d named)
      · intro d h read
        rw [(register_local_lookup hactShown write).2.2 d, hviewsShown] at read
        split at read
        · rename_i wrote
          cases wrote.2
          cases Option.some.inj (Result.ok_injective read)
          exact .inr ⟨keyMem, by
            by_cases same : key = dst
            · exact .inl same
            · exact .inr (atKey same)⟩
        · exact (old.localRead d h read).imp id (fun ⟨mem, src⟩ =>
            ⟨stays h mem, src.imp id (keepCopy h d)⟩)
      · intro d h cs read mem
        obtain ⟨previous, found, was⟩ := old.bucketKeep d h cs read mem
        obtain ⟨out, now, member⟩ := grows d h ⟨previous, hviewsShown.symm ▸ found, was⟩
        exact ⟨out, copyBuckets ▸ now, member⟩
      · intro d h cs read mem
        have found : BootstrapBucketMember restored d h :=
          ⟨cs, copyBuckets.symm ▸ read, mem⟩
        rcases new d h found with ⟨earlier, rd, was⟩ | ⟨atDst, wrote⟩
        · rcases old.bucketRead d h earlier (hviewsShown ▸ rd) was with start | ⟨same, p⟩ | ⟨hm, hc⟩
          · exact .inl start
          · exact .inr (.inl ⟨same, p.imp (stays d) (fun ⟨c, mem, copy⟩ => ⟨c, stays c mem, keepCopy c d copy⟩)⟩)
          · exact .inr (.inr ⟨stays h hm, keepCopy h d hc⟩)
        · subst d
          by_cases ne : key = dst
          · subst dst
            have eq : h = key := wrote.elim id id
            exact .inr (.inl ⟨eq, .inl keyMem⟩)
          · rcases wrote with rfl | rfl
            · exact .inr (.inr ⟨keyMem, atKey ne⟩)
            · exact .inr (.inl ⟨rfl, .inr ⟨key, keyMem, atKey ne⟩⟩)
      · intro d cs found
        rcases keyRead d cs (copyBuckets.symm ▸ found) with earlier | keyEq
        · rcases old.bucketKey d cs (hviewsShown ▸ earlier) with orig | inDone | ⟨h, hm, hco⟩
          · exact .inl orig
          · exact .inr (.inl (stays d inDone))
          · exact .inr (.inr ⟨h, stays h hm, keepCopy h d hco⟩)
        · subst d
          by_cases ne : key = dst
          · subst dst; exact .inr (.inl keyMem)
          · exact .inr (.inr ⟨key, keyMem, atKey ne⟩)
      · intro h hm d hmd
        rcases List.mem_append.mp hm with hd | hsing
        · exact keepCopy h d (old.mintedCopy h hd d hmd)
        · have hhk := List.mem_singleton.mp hsing
          subst hhk
          obtain ⟨rfl, hne⟩ := hmintStep d hmd
          exact atKey hne
      · intro h hm par suf sufStr dPar hcell hsuf hrecSuf hmiH hmiP
        rcases List.mem_append.mp hm with hd | hsing
        · obtain ⟨nm0, hden0⟩ := hnmAll h (List.mem_append_left _ hd)
          have hcellA : arenaCell a.env.name_keys h.val = some (.Str par suf) := by
            cases hden0.mono hgb with
            | root hc => have := hgrowS.2.2.2.2.2 h.val _ hc; rw [this] at hcell; cases hcell
            | num hc _ => have := hgrowS.2.2.2.2.2 h.val _ hc; rw [this] at hcell; cases hcell
            | str hc _ _ => have := hgrowS.2.2.2.2.2 h.val _ hc; rw [this] at hcell; cases Option.some.inj hcell; exact hc
          obtain ⟨d, hcoD, hrrD⟩ := old.recMintedParentCopy h hd par suf sufStr dPar hcellA hsuf hrecSuf hmiH hmiP
          exact ⟨d, keepCopy h d hcoD, hrrD.mono hgrowS⟩
        · have hhk := List.mem_singleton.mp hsing
          subst hhk
          obtain ⟨hne, hrr⟩ := hrecStep par suf sufStr dPar hcell hsuf hrecSuf hmiH hmiP
          exact ⟨dst, atKey hne, hrr⟩
  exact loop (done := []) trace hgrow0 (ArenasExtend.refl before) hp0 active (by rw [views])
    (by rw [views]; exact prior.views.copyMapsUnpacked.2) (by simpa using distinct) (by simpa using fresh)
    (by simpa using hnamed0)
    { copyUnwritten := fun _ _ => by rw [views]
      copyNew := fun _ _ h => .inl (by rwa [views] at h)
      fixedWritten := fun _ hm => by cases hm
      eqLocal := fun _ _ => by rw [views]
      localRead := fun _ _ h => .inl (by rwa [views] at h)
      bucketKeep := fun _ _ cs h hm => ⟨cs, by rwa [views], hm⟩
      bucketRead := fun _ _ cs h hm => .inl ⟨cs, by rwa [views] at h, hm⟩
      bucketKey := fun _ cs h => .inl ⟨cs, by rwa [views] at h⟩
      mintedCopy := fun _ hm => by cases hm
      recMintedParentCopy := fun _ hm => by cases hm }

private theorem InductiveRegisteredRows.candidate {s before after : parse.Input}
    {keys : List U32} {ord : U32}
    (trace : InductiveRegisteredRows s keys before after)
    (active : before.views.current = some ord)
    (distinct : keys.Nodup)
    (freshBefore : ∀ h ∈ keys, lookupModU32 before.views.copy_of h = .ok none)
    (installed : ∀ h ∈ keys, ∃ raw, lookupDeclInMap before.env.decls h = .ok (some raw)) :
    ∀ h ∈ keys, ∀ oh, lookupModU32 after.views.copy_of h = .ok oh →
      QuotientCandidate after (oh.getD h) h := by
  induction trace with
  | nil => intro _ hm; cases hm
  | @cons key dst rest a shown b ch written disp step write following ih =>
    obtain ⟨hnotRest, hndRest⟩ := List.nodup_cons.mp distinct
    have hviewsShown : shown.views = a.views := by
      rcases step with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsh, _, _, _, _⟩
      · rfl
      · exact congrArg (·.views) hsh
    have hdeclsShown : shown.env.decls = a.env.decls :=
      (Layered.Check.ModuleCodec.display_name_frame disp).1.1.1
    have hactShown : shown.views.current = some ord := hviewsShown.symm ▸ active
    have hnextActive := (register_active_owner_insert hactShown write).1
    have hfreshRest : ∀ h ∈ rest, lookupModU32 written.copy_of h = .ok none := by
      intro h hm
      have hne : h ≠ key := fun heq => hnotRest (heq ▸ hm)
      rw [register_copy_lookup hactShown write h, ite_eq_right (fun p => hne p.1), hviewsShown]
      exact freshBefore h (List.mem_cons_of_mem _ hm)
    intro h hm oh hoh
    rcases List.mem_cons.mp hm with hEq | hrest
    · subst h
      obtain ⟨raw, hraw⟩ := installed key List.mem_cons_self
      have hrawS : lookupDeclInMap shown.env.decls key = .ok (some raw) := hdeclsShown.symm ▸ hraw
      rw [following.copyUnwritten hnextActive key hnotRest, register_copy_lookup hactShown write key, hviewsShown] at hoh
      have hcandW : QuotientCandidate { shown with views := written } dst key :=
        (register_quotient_candidates (out := { shown with views := written }) hactShown write rfl).1
      have hcandB := following.keepsCandidate hnextActive hcandW hrawS
      by_cases hne : key = dst
      · subst hne
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hoh
        have hohEq : oh = none := Result.ok_injective (hoh.symm.trans (freshBefore key List.mem_cons_self))
        subst hohEq; exact hcandB
      · rw [ite_eq_left ⟨rfl, hne⟩] at hoh
        have hohEq : oh = some dst := (Result.ok_injective hoh).symm
        subst hohEq; exact hcandB
    · exact ih hnextActive hndRest hfreshRest
        (fun x hx => let ⟨raw, hr⟩ := installed x (List.mem_cons_of_mem _ hx); ⟨raw, hdeclsShown.symm ▸ hr⟩)
        h hrest oh hoh

private theorem registered_quotientCopyOwners
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {v : Model.View}
    {b : Model.BlockDecl}
    {sp : List Model.Name}
    {rs : List Model.Row}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    (rep : RepM s k g ctr)
    {registered : parse.Input}
    {installed : alloc.vec.Vec U32}
    (hrawMem : ∀ key ∈ installed.val, ∃ d ∈ raws, d.name = key)
    (routes : InductiveRouteFrame s registered registered.views installed.val)
    (hgrowOut : ArenasExtend s out)
    (houtRoot : out.root = s.root)
    (hnamesLeOut : arenaLen s.env.names ≤ arenaLen out.env.names)
    (horderedOut : List.Forall₂ (DenotesRow out) raws rs)
    (hcopyCol : out.views.copy_of = registered.views.copy_of)
    (hcopiesCol : out.views.copies = registered.views.copies)
    (hcopyNewOut : ∀ h d, lookupModU32 out.views.copy_of h = .ok (some d) →
          lookupModU32 s.views.copy_of h = .ok (some d) ∨
            (h ∈ installed.val ∧ (lookupModU32 s.views.minted h = .ok (some d) ∨ RecRelocatedCopy s out h d)))
    (hnewBound : ∀ h ∈ installed.val, h.val < arenaLen out.env.names)
    (hcopyRouting : ∀ c d, lookupModU32 out.views.copy_of c = .ok (some d) →
          c.val < arenaLen out.env.names ∧ d.val < arenaLen out.env.names ∧
            ∃ cn dn, DenotesName out c cn ∧ DenotesName out d dn ∧ ViewNamePlacement dn cn)
    (hkeepPres : ∀ {key}, (g.rows key).isSome → (rows' key).isSome)
    (hnewPres : ∀ {key}, key ∈ installed.val → (rows' key).isSome)
    (holdOrRec : ∀ {disp actual},
          (lookupModU32 out.views.«local» disp = .ok (some actual) ∨
            lookupModU32 out.views.minted actual = .ok (some disp) ∨
            lookupModU32 out.views.copy_of actual = .ok (some disp)) →
          actual ≠ disp →
          (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
            lookupModU32 s.views.minted actual = .ok (some disp) ∨
            lookupModU32 s.views.copy_of actual = .ok (some disp)) ∨
          RecRelocatedCopy s out actual disp)
    (hdispOldDenS : ∀ {disp actual nm},
          (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
            lookupModU32 s.views.minted actual = .ok (some disp) ∨
            lookupModU32 s.views.copy_of actual = .ok (some disp)) →
          actual ≠ disp → DenotesName out disp nm → DenotesName s disp nm) :
    let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    (∀ key cs, lookupCopiesMap out.views.copies key = .ok (some cs) →
          key.val < arenaLen out.env.names ∧
          ∃ dn, DenotesName out key dn ∧
            (out.root = false → ∀ qk : Model.QuotKind, qk ≠ .type → dn = Model.quotName qk →
              (rows' key).isSome ∨ k'.ownerOf `Quot ≠ none)) ∧
        (out.root = false → ∀ disp actual qk,
          (lookupModU32 out.views.«local» disp = .ok (some actual) ∨
           lookupModU32 out.views.minted actual = .ok (some disp) ∨
           lookupModU32 out.views.copy_of actual = .ok (some disp)) →
          actual ≠ disp → DenotesName out disp (Model.quotName qk) →
          (rows' disp).isSome ∨ (qk ≠ .type ∧ k'.ownerOf `Quot ≠ none)) := by
  let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  constructor
  · intro key cs hfound
    rcases routes.bucketKey key cs (hcopiesCol ▸ hfound) with ⟨old, hread⟩ | hdir | ⟨actual, hm, hco⟩
    · obtain ⟨hb, dn, hdn, hsup⟩ := rep.views.quotientCopyOwners.1 key old hread
      exact ⟨Nat.lt_of_lt_of_le hb hnamesLeOut, dn, hdn.mono hgrowOut, fun hr qk other same =>
        (hsup (houtRoot.symm.trans hr) qk other same).imp hkeepPres
          (ownerOf_append_ne_none (new := [entry]) rfl)⟩
    · obtain ⟨raw, hrm, rfl⟩ := hrawMem key hdir
      obtain ⟨model, _, hdn⟩ := List.Forall₂.mem_left horderedOut hrm
      exact ⟨hnewBound raw.name hdir, model.name, hdn.name, fun _ _ _ _ => .inl (hnewPres hdir)⟩
    · have houtCo := hcopyCol.symm ▸ hco
      obtain ⟨_, hb, _, dn, _, hdn, _⟩ := hcopyRouting actual key houtCo
      refine ⟨hb, dn, hdn, fun hr qk other hnm => ?_⟩
      rcases hcopyNewOut actual key houtCo with hcoS | ⟨_, hmiS | hrecR⟩
      · have hne := rep.views.copyRoutesDistinct.1 actual key hcoS
        obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.1 actual key hcoS
        have hdnS : DenotesName s key (Model.quotName qk) :=
          (hdn0.mono hgrowOut).functional (hnm ▸ hdn) ▸ hdn0
        exact (rep.views.quotientCopyOwners.2 (houtRoot.symm.trans hr) key actual qk (.inr (.inr hcoS)) hne hdnS).imp
          hkeepPres (fun ⟨_, hown⟩ => ownerOf_append_ne_none (new := [entry]) rfl hown)
      · have hne := rep.views.copyRoutesDistinct.2 actual key hmiS
        obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.2.2.1 actual key hmiS
        have hdnS : DenotesName s key (Model.quotName qk) :=
          (hdn0.mono hgrowOut).functional (hnm ▸ hdn) ▸ hdn0
        exact (rep.views.quotientCopyOwners.2 (houtRoot.symm.trans hr) key actual qk (.inr (.inl hmiS)) hne hdnS).imp
          hkeepPres (fun ⟨_, hown⟩ => ownerOf_append_ne_none (new := [entry]) rfl hown)
      · exact (hrecR.display_not_quot (hnm ▸ hdn)).elim
  · intro hr disp actual qk hrt hne hdn
    rcases holdOrRec hrt hne with hold | hrecR
    · exact (rep.views.quotientCopyOwners.2 (houtRoot.symm.trans hr) disp actual qk
        hold hne (hdispOldDenS hold hne hdn)).imp hkeepPres
        (fun ⟨other, hown⟩ => ⟨other, ownerOf_append_ne_none (new := [entry]) rfl hown⟩)
    · exact (hrecR.display_not_quot hdn).elim

private theorem registered_fixedSupportCopyOwner
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {v : Model.View}
    {b : Model.BlockDecl}
    {sp : List Model.Name}
    {rs : List Model.Row}
    {raws : List env.Decl}
    (rep : RepM s k g ctr)
    (view : k.view = some v)
    {installed : alloc.vec.Vec U32}
    (hrawMem : ∀ key ∈ installed.val, ∃ d ∈ raws, d.name = key)
    (hgrowOut : ArenasExtend s out)
    (horderedOut : List.Forall₂ (DenotesRow out) raws rs)
    (hmodelFreshOut : ∀ r ∈ rs, r.name ∉ List.map Model.Row.name (Model.allRows k.toK.entries))
    (hcopyNewOut : ∀ h d, lookupModU32 out.views.copy_of h = .ok (some d) →
          lookupModU32 s.views.copy_of h = .ok (some d) ∨
            (h ∈ installed.val ∧ (lookupModU32 s.views.minted h = .ok (some d) ∨ RecRelocatedCopy s out h d))) :
    let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    ∀ disp actual nm,
        lookupModU32 out.views.copy_of actual = .ok (some disp) →
        actual ≠ disp →
        DenotesName out disp nm →
        nm ∈ fixedSupportNames →
        ∃ v cn, k'.view = some v ∧ DenotesName out actual cn ∧ k'.ownerOf cn = some v.module := by
  intro entry k' disp actual nm hco hne hdn hmem
  rcases hcopyNewOut actual disp hco with hcoS | ⟨hmAct, _ | hrecR⟩
  · obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.1 actual disp hcoS
    have hdnS : DenotesName s disp nm := (hdn0.mono hgrowOut).functional hdn ▸ hdn0
    obtain ⟨v0, cn, hkv0, hcn, hown0⟩ := rep.views.fixedSupportCopyOwner disp actual nm hcoS hne hdnS hmem
    refine ⟨v0, cn, hkv0, hcn.mono hgrowOut, ?_⟩
    have hmemOld : cn ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
      unfold Model.KM.ownerOf at hown0
      cases hf : k.entries.find? (fun e => e.rows.any (·.name == cn)) with
      | none => rw [hf] at hown0; cases hown0
      | some e0 =>
        have hlist := List.find?_some (p := fun (e : Model.MEntry) => e.rows.any (·.name == cn)) hf
        obtain ⟨r0, hr0, hr0Eq⟩ := List.any_eq_true.mp hlist
        exact List.mem_map.mpr ⟨r0, List.mem_flatMap.mpr ⟨e0.toEntry,
          List.mem_map.mpr ⟨e0, List.mem_of_find?_eq_some hf, rfl⟩, hr0⟩, by simpa using hr0Eq⟩
    exact (Model.KM.ownerOf_append_of_mem (new := [entry]) rfl hmemOld).trans hown0
  · obtain ⟨raw, hrm, rfl⟩ := hrawMem actual hmAct
    obtain ⟨model, hmM, hmdn⟩ := List.Forall₂.mem_left horderedOut hrm
    refine ⟨v, model.name, view, hmdn.name, ?_⟩
    unfold Model.KM.ownerOf
    rw [show k'.entries = k.entries ++ [entry] from rfl, List.find?_append]
    have hnone : k.entries.find? (fun e => e.rows.any (·.name == model.name)) = none := by
      apply List.find?_eq_none.mpr
      intro e he
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]
      intro r0 hr0 heq
      exact hmodelFreshOut model hmM (List.mem_map.mpr ⟨r0, List.mem_flatMap.mpr ⟨e.toEntry,
        List.mem_map.mpr ⟨e, he, rfl⟩, hr0⟩, heq⟩)
    rw [hnone, Option.none_or]
    have hany : entry.rows.any (·.name == model.name) = true :=
      List.any_eq_true.mpr ⟨model, hmM, beq_self_eq_true _⟩
    simp [hany, entry]
  · exact (hrecR.display_not_fixedSupport hdn (List.mem_cons_of_mem _ hmem)).elim

private theorem registered_rootQuotEqTether
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {v : Model.View}
    {b : Model.BlockDecl}
    {sp : List Model.Name}
    {rs : List Model.Row}
    {rows' : U32 → Option env.Decl}
    (rep : RepM s k g ctr)
    {ordinal : U32}
    (current : s.views.current = some ordinal)
    (hnoQuot : ∀ r ∈ rs, ∀ (qk : Model.QuotKind) (fam eqName : Model.Name), r.kind ≠ Model.Kind.quotient qk fam eqName)
    (hvisOut : ∀ (h : U32), out.views.visible h = s.views.visible h)
    (hgrowOut : ArenasExtend s out)
    (houtRoot : out.root = s.root)
    (hcurrent' : out.views.current = s.views.current)
    (hcopyPos : ∀ h d, lookupModU32 s.views.copy_of h = .ok (some d) → lookupModU32 out.views.copy_of h = .ok (some d))
    (hkeeps : ∀ (h : U32) (raw : env.Decl), g.rows h = some raw → rows' h = some raw)
    (heqPres : EqRoutePreserved s out g.rows) :
    let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    out.root = true → ∀ fam eqName,
          (∃ r ∈ Model.logical k'.toK.entries, r.name = fam ∧ r.kind = .quotient .type fam eqName) →
          k'.ownerOf fam = k'.view.map (·.module) →
          ∃ disp key dEq, DenotesName out disp `Eq ∧ DenotesName out key eqName ∧
            parse.views.Input.visible_constant out disp = .ok key ∧
            rows' key = some dEq ∧ NotAxiomOrDefinition dEq.kind ∧ dEq.kind ≠ .Opaque ∧
            out.views.visible key = .ok true ∧
            (key ≠ disp → lookupModU32 out.views.copy_of key = .ok (some disp)) := by
  intro entry k' hr fam eqName ⟨model, hmem, hnm, hkind⟩ hown
  simp only [k', Model.KM.toK, List.map_append, List.map_cons, List.map_nil, Model.logical,
    List.flatMap_append, List.filter_append, List.mem_append] at hmem
  rcases hmem with hold | hnew
  · have hpres : fam ∈ (Model.allRows k.toK.entries).map Model.Row.name :=
      List.mem_map.mpr ⟨model, (List.mem_filter.mp hold).1, hnm⟩
    rw [Model.KM.ownerOf_append_of_mem (new := [entry]) rfl hpres] at hown
    obtain ⟨disp, key, dEq, hsh, hact, hrt, hrw, hnoAx, hnoOp, hseen, hco⟩ :=
      rep.views.rootQuotEqTether (houtRoot.symm.trans hr) fam eqName ⟨model, hold, hnm, hkind⟩ hown
    exact ⟨disp, key, dEq, hsh.mono hgrowOut, hact.mono hgrowOut,
      heqPres (by simp [current]) hcurrent' disp key hsh hrt (by simp [hrw]) hseen,
      hkeeps key dEq hrw, hnoAx, hnoOp, (hvisOut key).trans hseen, fun hne => hcopyPos key disp (hco hne)⟩
  · have hmE : model ∈ rs := by simpa using (List.mem_filter.mp hnew).1
    exact (hnoQuot model hmE .type fam eqName hkind).elim

private theorem registered_eqCopyIsEqName
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    (rep : RepM s k g ctr)
    (holdOrRec : ∀ {disp actual},
          (lookupModU32 out.views.«local» disp = .ok (some actual) ∨
            lookupModU32 out.views.minted actual = .ok (some disp) ∨
            lookupModU32 out.views.copy_of actual = .ok (some disp)) →
          actual ≠ disp →
          (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
            lookupModU32 s.views.minted actual = .ok (some disp) ∨
            lookupModU32 s.views.copy_of actual = .ok (some disp)) ∨
          RecRelocatedCopy s out actual disp)
    (hdispOldDenS : ∀ {disp actual nm},
          (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
            lookupModU32 s.views.minted actual = .ok (some disp) ∨
            lookupModU32 s.views.copy_of actual = .ok (some disp)) →
          actual ≠ disp → DenotesName out disp nm → DenotesName s disp nm)
    (hactOldDenS : ∀ {disp actual nm},
          (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
            lookupModU32 s.views.minted actual = .ok (some disp) ∨
            lookupModU32 s.views.copy_of actual = .ok (some disp)) →
          actual ≠ disp → DenotesName out actual nm → DenotesName s actual nm) :
    ∀ c disp cn,
          (lookupModU32 out.views.copy_of c = .ok (some disp) ∨
           lookupModU32 out.views.minted c = .ok (some disp) ∨
           lookupModU32 out.views.«local» disp = .ok (some c)) →
          DenotesName out disp `Eq → DenotesName out c cn → Leap.Statement.MultiProcess.IsEqName cn := by
  intro actual disp nm hrt hdn hactDn
  by_cases hsame : actual = disp
  · subst actual; exact .inl (hactDn.functional hdn)
  · have hrt' : lookupModU32 out.views.«local» disp = .ok (some actual) ∨
        lookupModU32 out.views.minted actual = .ok (some disp) ∨
        lookupModU32 out.views.copy_of actual = .ok (some disp) := by
      rcases hrt with h1 | h2 | h3
      · exact .inr (.inr h1)
      · exact .inr (.inl h2)
      · exact .inl h3
    rcases holdOrRec hrt' hsame with hold | hrecR
    · apply rep.views.eqCopyIsEqName actual disp nm _ (hdispOldDenS hold hsame hdn) (hactOldDenS hold hsame hactDn)
      rcases hold with h1 | h2 | h3
      · exact .inr (.inr h1)
      · exact .inr (.inl h2)
      · exact .inl h3
    · exact (hrecR.display_ne_eq hdn).elim

private theorem registered_eqMintedInstalledCopyOf
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    (rep : RepM s k g ctr)
    {registered : parse.Input}
    {installed : alloc.vec.Vec U32}
    (hpermKeys : (installed.val).Perm (List.map env.Decl.name raws))
    (routes : InductiveRouteFrame s registered registered.views installed.val)
    (hgrowOut : ArenasExtend s out)
    (hcopyCol : out.views.copy_of = registered.views.copy_of)
    (hmintedCol : out.views.minted = s.views.minted)
    (hcopyPos : ∀ h d, lookupModU32 s.views.copy_of h = .ok (some d) → lookupModU32 out.views.copy_of h = .ok (some d))
    (hfromOld : ∀ {h : U32} {raw : env.Decl}, rows' h = some raw → raw ∈ raws ∧ raw.name = h ∨ g.rows h = some raw) :
    ∀ c disp,
        lookupModU32 out.views.minted c = .ok (some disp) →
        DenotesName out disp `Eq →
        (rows' c).isSome →
        lookupModU32 out.views.copy_of c = .ok (some disp) := by
  intro c disp hmi hdisp hrow
  rw [hmintedCol] at hmi
  obtain ⟨raw, hrw⟩ := Option.isSome_iff_exists.mp hrow
  rcases hfromOld hrw with ⟨hrm, rfl⟩ | hold
  · exact hcopyCol.symm ▸ routes.mintedCopy raw.name (hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨raw, hrm, rfl⟩)) disp hmi
  · obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.2.2.1 c disp hmi
    have hdispS : DenotesName s disp `Eq := (hdn0.mono hgrowOut).functional hdisp ▸ hdn0
    exact hcopyPos c disp (rep.views.eqMintedInstalledCopyOf c disp hmi hdispS (by simp [hold]))

private theorem registered_rootEqCandidates
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    (rep : RepM s k g ctr)
    {installed : alloc.vec.Vec U32}
    (hpermKeys : (installed.val).Perm (List.map env.Decl.name raws))
    (hgrowOut : ArenasExtend s out)
    (hpackedOut : RepPacked out rows')
    (houtRoot : out.root = s.root)
    (hcopyFlat : out.views.copy_of.flat = none)
    (hcopyKept : ∀ h ∉ installed.val, lookupModU32 out.views.copy_of h = lookupModU32 s.views.copy_of h)
    (hcopyRouting : ∀ c d, lookupModU32 out.views.copy_of c = .ok (some d) →
          c.val < arenaLen out.env.names ∧ d.val < arenaLen out.env.names ∧
            ∃ cn dn, DenotesName out c cn ∧ DenotesName out d dn ∧ ViewNamePlacement dn cn)
    (hcopyDist : (∀ c d, lookupModU32 out.views.copy_of c = .ok (some d) → c ≠ d) ∧
          (∀ c d, lookupModU32 out.views.minted c = .ok (some d) → c ≠ d))
    (hfromOld : ∀ {h : U32} {raw : env.Decl}, rows' h = some raw → raw ∈ raws ∧ raw.name = h ∨ g.rows h = some raw)
    (hinstOld : ∀ {h : U32} {raw : env.Decl}, g.rows h = some raw → h ∉ installed.val)
    (hdenOldAtS : ∀ {h raw nm}, g.rows h = some raw → DenotesName out h nm → DenotesName s h nm)
    (holdCand : ∀ disp key raw, g.rows key = some raw →
          QuotientCandidate s disp key → QuotientCandidate out disp key)
    (hnewCand : ∀ h ∈ installed.val, ∀ oh, lookupModU32 out.views.copy_of h = .ok oh →
          QuotientCandidate out (oh.getD h) h) :
    out.root = true → ∀ disp key,
          DenotesName out disp `Eq →
          (rows' key).isSome →
          (key = disp ∨ lookupModU32 out.views.copy_of key = .ok (some disp)) →
          (key = disp ∧ ∀ cs, lookupCopiesMap out.views.copies disp ≠ .ok (some cs)) ∨
            ∃ cs, lookupCopiesMap out.views.copies disp = .ok (some cs) ∧ key ∈ cs.val := by
  intro hr disp key hdisp hrow hrt
  obtain ⟨raw, hrw⟩ := Option.isSome_iff_exists.mp hrow
  rcases hfromOld hrw with ⟨hrm, rfl⟩ | hold
  · have hkm : raw.name ∈ installed.val := hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨raw, hrm, rfl⟩)
    rcases hrt with rfl | hco
    · -- `disp = raw.name`: check `out.views.copy_of raw.name`
      unfold lookupModU32 storage.Map.get at *
      cases hfind : (out.views.copy_of.local.contents.entries.find? (fun p => decide (id p.1 = raw.name))).map Prod.snd with
      | none =>
        have hcoNone : lookupModU32 out.views.copy_of raw.name = .ok none := by
          unfold lookupModU32 storage.Map.get
          rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
            U32.Insts.CoreHashHash lawfulEq_u32 out.views.copy_of.local raw.name, bind_ok, hfind]
          simp [hcopyFlat, core.option.Option.is_none]
        exact hnewCand raw.name hkm none hcoNone
      | some d0 =>
        have hcoSome : lookupModU32 out.views.copy_of raw.name = .ok (some d0) := by
          unfold lookupModU32 storage.Map.get
          rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
            U32.Insts.CoreHashHash lawfulEq_u32 out.views.copy_of.local raw.name, bind_ok, hfind]
        exfalso
        obtain ⟨_, _, cn, dn, hcn, hdn, hvp⟩ := hcopyRouting raw.name d0 hcoSome
        have hcnEq : cn = `Eq := hcn.functional hdisp
        have hdnEq : dn = `Eq := viewNamePlacement_eq_of_noNum (hcnEq ▸ hvp) trivial
        exact hcopyDist.1 raw.name d0 hcoSome (DenotesName.inj hpackedOut.keys.keys hdisp (hdnEq ▸ hdn))
    · exact hnewCand raw.name hkm (some disp) hco
  · have hnotNew := hinstOld hold
    rw [hcopyKept key hnotNew] at hrt
    have hdispS : DenotesName s disp `Eq := by
      rcases hrt with rfl | hco
      · exact hdenOldAtS hold hdisp
      · obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.1 key disp hco
        exact (hdn0.mono hgrowOut).functional hdisp ▸ hdn0
    exact holdCand disp key raw hold
      (rep.views.rootEqCandidates (houtRoot.symm.trans hr) disp key hdispS (by simp [hold]) hrt)

private theorem registered_recDisplaySuffix
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {block : declaration.InductiveBlock}
    {b : Model.BlockDecl}
    {rs : List Model.Row}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    {names : alloc.vec.Vec U32}
    {types : alloc.vec.Vec U32}
    (rep : RepM s k g ctr)
    (inv : k.Inv)
    (hdenB : DenotesInductiveBlock s block b)
    (screen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (core.result.Result.Ok ()))
    {nst : Nat}
    (hnodupRs : (List.map (fun x => x.name) rs).Nodup)
    (hlenRs : rs.length = b.types.length + Model.totalCtorsT b + b.types.length + nst)
    (hformRs : ∀ (s : Fin b.types.length),
        ∃ r,
          rs[s.val]? = some r ∧
            r.name = b.types[s].sig.name ∧
              ∃ ctors rec refl all res idxL,
                r.kind = Model.Kind.former b.params b.types[s].indices ctors rec refl nst all res idxL)
    (hctorsRs : List.Forall₂ (fun (ic : Model.IndDecl × Model.CtorDecl) (r : Model.Row) => r.name = ic.2.sig.name ∧ r.kind = Model.Kind.ctor ic.1.sig.name b.params ic.2.fields)
        (List.flatMap (fun i => List.map (fun x => (i, x)) i.ctors) b.types)
        (List.take (Model.totalCtorsT b) (List.drop b.types.length rs)))
    (hnamesVal : names.val = List.flatMap (fun t => t.signature.name :: List.map (fun x => x.signature.name) t.constructors.val) block.types.val)
    (htypesSub : ∀ par ∈ types.val, par ∈ names.val)
    (hnamedS : ∀ h ∈ names.val, ∃ nm, DenotesName s h nm)
    {primKeys : List U32}
    {auxKeys : List U32}
    {prepared : parse.Input}
    {registered : parse.Input}
    {ready : parse.Input}
    {installed : alloc.vec.Vec U32}
    (hpermKeys : (installed.val).Perm (List.map env.Decl.name raws))
    (hrecCells : ∀ pk ∈ primKeys ++ auxKeys,
        ∃ par ∈ types.val,
          ∃ suf sufStr,
            arenaCell prepared.env.name_keys pk.val = some (env.NameKey.Str par suf) ∧
              strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr)
    (hrecBlks : ∃ record : Bool,
        out.views.installed_blocks.val =
          if record = true then ready.views.installed_blocks.val ++ [installed] else ready.views.installed_blocks.val)
    (hrawMem : ∀ key ∈ installed.val, ∃ d ∈ raws, d.name = key)
    (habsent : ∀ key ∈ installed.val, g.rows key = none)
    (hinstSplit : installed.val = names.val ++ (primKeys ++ auxKeys))
    (routes : InductiveRouteFrame s registered registered.views installed.val)
    (hgrowReg : ArenasExtend prepared registered)
    (hownerTrace : Layered.Check.ModuleCodec.OwnerRegistrations installed.val s.views registered.views)
    (hreadyViews : ready.views = registered.views)
    (hgrowOut : ArenasExtend s out)
    (hgrowRegOut : ArenasExtend registered out)
    (hpackedOut : RepPacked out rows')
    (horderedOut : List.Forall₂ (DenotesRow out) raws rs)
    (hmodelFreshOut : ∀ r ∈ rs, r.name ∉ List.map Model.Row.name (Model.allRows k.toK.entries))
    (hcopyCol : out.views.copy_of = registered.views.copy_of)
    (hcopyKept : ∀ h ∉ installed.val, lookupModU32 out.views.copy_of h = lookupModU32 s.views.copy_of h)
    (hcopyNewOut : ∀ h d, lookupModU32 out.views.copy_of h = .ok (some d) →
          lookupModU32 s.views.copy_of h = .ok (some d) ∨
            (h ∈ installed.val ∧ (lookupModU32 s.views.minted h = .ok (some d) ∨ RecRelocatedCopy s out h d)))
    (hfromOld : ∀ {h : U32} {raw : env.Decl}, rows' h = some raw → raw ∈ raws ∧ raw.name = h ∨ g.rows h = some raw)
    (hinstOld : ∀ {h : U32} {raw : env.Decl}, g.rows h = some raw → h ∉ installed.val)
    (hdenOldAtS : ∀ {h raw nm}, g.rows h = some raw → DenotesName out h nm → DenotesName s h nm) :
    RecDisplaySuffixAt out rows' (out.views.installed_blocks.val.flatMap (·.val)) := by
  intro x dx par suf sufStr oh opar dnH dnPar hmem hx hpar hrec hcell hsuf hcoX hcoP hdnH hdnP
  rcases hfromOld hx with ⟨hrm, hnameEq⟩ | hxOld
  · -- New recursor in this inductive block!
    subst hnameEq
    have hxInInst : dx.name ∈ installed.val := hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨dx, hrm, rfl⟩)
    -- Must lie in `primKeys ++ auxKeys` (not `names.val`, because `names.val` are formers and constructors)
    have hxInRec : dx.name ∈ primKeys ++ auxKeys := by
      rw [hinstSplit] at hxInInst
      rcases List.mem_append.mp hxInInst with hnmMem | hrecMem
      · exfalso
        -- Show `dx.name ∈ names.val` contradicts `dx.kind = .Recursor`
        obtain ⟨r, hrM, hrDen⟩ := List.Forall₂.mem_left horderedOut hrm
        have hrRec : ∃ np ni nm nmin rules kf ind, r.kind = .recursor np ni nm nmin rules kf ind := by
          obtain ⟨np, ni, nm, nmin, rules, kf, ind, hk⟩ := hrec
          have hdk := hrDen.kind; rw [hk] at hdk
          cases hrk : r.kind with
          | recursor np' ni' nm' nmin' rules' kf' ind' => exact ⟨np', ni', nm', nmin', rules', kf', ind', rfl⟩
          | _ => rw [hrk] at hdk; exact hdk.elim
        -- `dx.name ∈ names.val` means `r.name` is a former or constructor name; but all `rs` names are `Nodup`!
        obtain ⟨nm0, hdn0⟩ := hnamedS dx.name hnmMem
        -- Every name in `names.val` appears in the first `b.types.length + totalCtorsT b` rows of `rs` (all non-recursors)
        have hrNotRec : ∀ idx < b.types.length + Model.totalCtorsT b, ∀ r0, rs[idx]? = some r0 →
            ∀ np ni nm nmin rules kf ind, r0.kind ≠ .recursor np ni nm nmin rules kf ind := by
          intro idx hidx r0 hr0 np ni nm nmin rules kf ind hk
          by_cases h1 : idx < b.types.length
          · obtain ⟨r1, hr1, _, _, _, _, _, _, _, hk1⟩ := hformRs ⟨idx, h1⟩
            cases Option.some.inj (hr0.symm.trans hr1); rw [hk] at hk1; cases hk1
          · have hsub : idx - b.types.length < ((rs.drop b.types.length).take (Model.totalCtorsT b)).length := by
              rw [List.length_take, List.length_drop]; omega
            have hmemC : r0 ∈ (rs.drop b.types.length).take (Model.totalCtorsT b) := by
              have hget : ((rs.drop b.types.length).take (Model.totalCtorsT b))[idx - b.types.length]'hsub = r0 := by
                simp only [List.getElem_take, List.getElem_drop,
                  show b.types.length + (idx - b.types.length) = idx by omega]
                exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hr0)
              rw [← hget]; exact List.getElem_mem hsub
            obtain ⟨_, _, _, hkc⟩ := List.Forall₂.mem_right hctorsRs _ hmemC
            rw [hk] at hkc; cases hkc
        -- `r.name = nm0` comes from `names.val`, hence from `b.types.flatMap (fun i => i.sig.name :: i.ctors.map ...)`
        have hnmInFC : r.name ∈ (rs.take (b.types.length + Model.totalCtorsT b)).map (·.name) := by
          have hnamesDenS : List.Forall₂ (DenotesName s) names.val
              (b.types.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
            rw [hnamesVal]
            have hgen : ∀ {rawsT : List declaration.Inductive} {bsT : List Model.IndDecl},
                List.Forall₂ (DenotesIndDecl s) rawsT bsT →
                List.Forall₂ (DenotesName s)
                  (rawsT.flatMap fun t => t.signature.name :: t.constructors.val.map (·.signature.name))
                  (bsT.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
              intro rawsT bsT h
              induction h with
              | nil => exact .nil
              | cons hhd _ ih =>
                simp only [List.flatMap_cons]
                refine .cons hhd.1.1 (Layered.Check.forall₂_append' ?_ ih)
                exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hhd.2.2.1.imp fun _ _ hc => hc.1.1))
            exact hgen hdenB.2
          obtain ⟨nmFC, hnmFC, hdnFC⟩ := List.Forall₂.mem_left hnamesDenS hnmMem
          have hsame : r.name = nmFC := hrDen.name.functional (hdnFC.mono hgrowOut)
          rw [hsame]
          obtain ⟨i, hiM, hmemI⟩ := List.mem_flatMap.mp hnmFC
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hiM
          rcases List.mem_cons.mp hmemI with rfl | hctM
          · obtain ⟨r1, hr1, hnm1, _⟩ := hformRs ⟨idx, hidx⟩
            refine List.mem_map.mpr ⟨r1, ?_, hnm1⟩
            have hget : (rs.take (b.types.length + Model.totalCtorsT b))[idx]'(by rw [List.length_take]; omega) = r1 := by
              rw [List.getElem_take]
              exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hr1)
            rw [← hget]; exact List.getElem_mem _
          · obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hctM
            have hicM : (b.types[idx], c) ∈ b.types.flatMap (fun i => i.ctors.map (i, ·)) :=
              List.mem_flatMap.mpr ⟨b.types[idx], List.getElem_mem hidx, List.mem_map.mpr ⟨c, hcM, rfl⟩⟩
            obtain ⟨r1, hr1M, hnm1, _⟩ := List.Forall₂.mem_left hctorsRs hicM
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr1M
            refine List.mem_map.mpr ⟨((rs.drop b.types.length).take (Model.totalCtorsT b))[j]'hj, ?_, hnm1⟩
            rw [List.getElem_take, List.getElem_drop]
            have hjLt : j < Model.totalCtorsT b := by
              rw [List.length_take] at hj; omega
            have hlt1 : b.types.length + j < (rs.take (b.types.length + Model.totalCtorsT b)).length := by
              rw [List.length_take]; omega
            have hget : (rs.take (b.types.length + Model.totalCtorsT b))[b.types.length + j]'hlt1 = rs[b.types.length + j]'(by omega) :=
              List.getElem_take
            rw [← hget]; exact List.getElem_mem hlt1
        obtain ⟨r0, hr0Take, hr0Nm⟩ := List.mem_map.mp hnmInFC
        obtain ⟨i0, hi0, rfl⟩ := List.getElem_of_mem hr0Take
        have hi0Lt : i0 < b.types.length + Model.totalCtorsT b := by rw [List.length_take] at hi0; omega
        have hi0Rs : i0 < rs.length := by omega
        have hrEq : rs[i0]'hi0Rs = r := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrM
          have hgetEq : (rs.map (·.name))[i0]'(by simp [hi0Rs]) = (rs.map (·.name))[j]'(by simp [hj]) := by
            simp only [List.getElem_map]; rw [← List.getElem_take (xs := rs) (i := i0) (j := b.types.length + Model.totalCtorsT b) (h := hi0), hr0Nm]
          have hij := (List.nodup_iff_injective_getElem.mp hnodupRs) (a₁ := ⟨i0, by simp [hi0Rs]⟩) (a₂ := ⟨j, by simp [hj]⟩) hgetEq
          have hiEqj : i0 = j := congrArg Fin.val hij
          subst hiEqj; rfl
        obtain ⟨np, ni, nm', nmin, rules, kf, ind, hkR⟩ := hrRec
        exact hrNotRec i0 hi0Lt r (hrEq ▸ List.getElem?_eq_getElem hi0Rs) np ni nm' nmin rules kf ind hkR
      · exact hrecMem
    obtain ⟨par0, hpar0T, suf0, sufStr0, hcellP, hsuf0, hrecSuf0⟩ := hrecCells dx.name hxInRec
    have hcellOut := (hgrowReg.trans hgrowRegOut).2.2.2.2.2 dx.name.val _ hcellP
    cases Option.some.inj (hcellOut.symm.trans hcell)
    cases Option.some.inj (hsuf0.symm.trans hsuf)
    have hparInNames : par ∈ names.val := htypesSub par hpar0T
    have hparInInst : par ∈ installed.val := hinstSplit.symm ▸ List.mem_append_left _ hparInNames
    obtain ⟨parNm, hparDenS⟩ := hnamedS par hparInNames
    -- Case split on `s.views.minted dx.name` and `s.views.minted par`
    have htotMint : ∀ u, ∃ o, lookupModU32 s.views.minted u = .ok o := fun u => by
      unfold lookupModU32 storage.Map.get
      rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
        U32.Insts.CoreHashHash lawfulEq_u32 s.views.minted.local u, bind_ok]
      cases (s.views.minted.local.contents.entries.find? (fun p => decide (id p.1 = u))).map Prod.snd <;>
        simp [rep.views.copyMapsUnpacked.1, core.option.Option.is_none]
    obtain ⟨omX, homX⟩ := htotMint dx.name
    cases omX with
    | some dH =>
      have hcoX' : lookupModU32 out.views.copy_of dx.name = .ok (some dH) :=
        hcopyCol.symm ▸ routes.mintedCopy dx.name hxInInst dH homX
      cases Result.ok_injective (hcoX.symm.trans hcoX')
      obtain ⟨_, _, anX, dnH0, hdenXS, hdenDS, _⟩ := rep.views.displayRouting.2.2.1 dx.name dH homX
      have hdnHEq : dnH0 = dnH := (hdenDS.mono hgrowOut).functional hdnH
      subst hdnHEq
      have hcellS : arenaCell s.env.name_keys dx.name.val = some (.Str par suf) := by
        cases hdenXS with
        | root hc => have := hgrowOut.2.2.2.2.2 dx.name.val _ hc; rw [this] at hcell; cases hcell
        | num hc _ => have := hgrowOut.2.2.2.2.2 dx.name.val _ hc; rw [this] at hcell; cases hcell
        | str hc _ _ => have := hgrowOut.2.2.2.2.2 dx.name.val _ hc; rw [this] at hcell; cases Option.some.inj hcell; exact hc
      obtain ⟨dPar, dnPar0, hmiP, hdnP0, hstrEq⟩ :=
        minted_rec_parent_suffix rep hcellS hsuf homX hdenDS (habsent par hparInInst) hparDenS (screen par hparInNames)
      have hcoP' : lookupModU32 out.views.copy_of par = .ok (some dPar) :=
        hcopyCol.symm ▸ routes.mintedCopy par hparInInst dPar hmiP
      cases Result.ok_injective (hcoP.symm.trans hcoP')
      have hdnPEq : dnPar0 = dnPar := (hdnP0.mono hgrowOut).functional hdnP
      exact hdnPEq ▸ hstrEq
    | none =>
      obtain ⟨omP, homP⟩ := htotMint par
      cases omP with
      | some dPar =>
        have hcoP' : lookupModU32 out.views.copy_of par = .ok (some dPar) :=
          hcopyCol.symm ▸ routes.mintedCopy par hparInInst dPar homP
        cases Result.ok_injective (hcoP.symm.trans hcoP')
        have hcellR : arenaCell registered.env.name_keys dx.name.val = some (.Str par suf) :=
          hgrowReg.2.2.2.2.2 dx.name.val _ hcellP
        obtain ⟨dH, hcoR, hrr⟩ := routes.recMintedParentCopy dx.name hxInInst par suf sufStr dPar hcellR hsuf hrecSuf0 homX homP
        cases Result.ok_injective (hcoX.symm.trans (hcopyCol.symm ▸ hcoR))
        obtain ⟨par', suf', sufStr', dPar', _, dnPar', hc', hs', _, _, hmiP', _, _, hdP', hdD', _⟩ := hrr.mono hgrowRegOut
        cases Option.some.inj (hc'.symm.trans hcell)
        cases Option.some.inj (hs'.symm.trans hsuf)
        cases Option.some.inj (Result.ok_injective (hmiP'.symm.trans homP))
        have hdnPEq : dnPar' = dnPar := hdP'.functional hdnP
        have hdnHEq : .str dnPar' sufStr = dnH := hdD'.functional hdnH
        rw [← hdnHEq, hdnPEq]
      | none =>
        have hcoPNone : opar = none := by
          cases opar with
          | none => rfl
          | some dP =>
            exfalso
            rcases hcopyNewOut par dP hcoP with hcoS | ⟨_, hmiS | hrecR⟩
            · have his := rep.views.copyOfInstalled par dP hcoS; rw [habsent par hparInInst] at his; cases his
            · rw [homP] at hmiS; cases Result.ok_injective hmiS
            · obtain ⟨p', s', ss', dp', pn', dnp', hc', hs', _, _, hmip', _, hpden', hdpden', _, hvp'⟩ := hrecR
              have hparPlain : copyMarked parNm = false := by
                cases hcm : copyMarked parNm
                · rfl
                · exfalso
                  rcases screen_copy_name_reads_marked_route hparDenS hcm (screen par hparInNames) with ⟨d, hco⟩ | ⟨d, hmi⟩
                  · have his := rep.views.copyOfInstalled par d hco; rw [habsent par hparInInst] at his; cases his
                  · rw [homP] at hmi; cases Result.ok_injective hmi
              have hparEq : parNm = .str pn' ss' := (hparDenS.mono hgrowOut).functional (.str hc' hs' hpden')
              rw [hparEq] at hparPlain
              have hpnPlain : copyMarked pn' = false := (Bool.or_eq_false_iff.mp hparPlain).2
              have heq := placement_eq_of_plain hvp' hpnPlain
              exact rep.views.copyRoutesDistinct.2 p' dp' hmip'
                (DenotesName.inj hpackedOut.keys.keys hpden' (heq ▸ hdpden'))
        have hcoXNone : oh = none := by
          cases oh with
          | none => rfl
          | some dX =>
            exfalso
            rcases hcopyNewOut dx.name dX hcoX with hcoS | ⟨_, hmiS | hrecR⟩
            · have his := rep.views.copyOfInstalled dx.name dX hcoS; rw [habsent dx.name hxInInst] at his; cases his
            · rw [homX] at hmiS; cases Result.ok_injective hmiS
            · obtain ⟨par', _, _, _, _, _, hc', _, _, _, hmiP', _⟩ := hrecR
              cases Option.some.inj (hc'.symm.trans hcell)
              rw [homP] at hmiP'; cases Result.ok_injective hmiP'
        subst hcoPNone; subst hcoXNone
        dsimp only [Option.getD_none] at hdnH hdnP
        exact hdnH.functional (.str hcell hsuf hdnP)
  · -- Old recursor (`g.rows x = some dx`)
    have hxNe := hinstOld hxOld
    have hmemOld : x ∈ s.views.installed_blocks.val.flatMap (·.val) := by
      obtain ⟨recordB, hblksRec⟩ := hrecBlks
      have hkeptR : ready.views.installed_blocks = s.views.installed_blocks := by
        rw [hreadyViews]; exact congrArg (·.2.2.2) hownerTrace.viewFields.1
      rw [hblksRec, hkeptR] at hmem
      cases recordB with
      | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hmem
      | true =>
        simp only [↓reduceIte, List.flatMap_append, List.mem_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] at hmem
        exact hmem.resolve_right hxNe
    obtain ⟨rx, hrxMem, hrxDen⟩ := rep.views.effectiveBackward x dx hxOld
    have hrxName : DenotesName s x rx.name := rep.packed.envRows.names x dx hxOld ▸ hrxDen.name
    have hcellOld : arenaCell s.env.name_keys x.val = some (.Str par suf) := by
      generalize hrn0 : rx.name = rxNm0 at hrxName
      cases hrxName with
      | root hc => have := hgrowOut.2.2.2.2.2 x.val _ hc; rw [this] at hcell; cases hcell
      | num hc _ => have := hgrowOut.2.2.2.2.2 x.val _ hc; rw [this] at hcell; cases hcell
      | str hc _ _ => have := hgrowOut.2.2.2.2.2 x.val _ hc; rw [this] at hcell; cases Option.some.inj hcell; exact hc
    have hparNe : par ∉ installed.val := by
      intro hnewKey
      obtain ⟨new, hnewM, hkeyEq⟩ := hrawMem par hnewKey
      obtain ⟨newRow, hrowM, hdenNew⟩ := List.Forall₂.mem_left horderedOut hnewM
      have hrxRec : ∃ np ni nm nmin rules kf ind, rx.kind = .recursor np ni nm nmin rules kf ind := by
        obtain ⟨np, ni, nm, nmin, rules, kf, ind, hk⟩ := hrec
        have hdk := hrxDen.kind; rw [hk] at hdk
        cases hrk : rx.kind with
        | recursor np' ni' nm' nmin' rules' kf' ind' => exact ⟨np', ni', nm', nmin', rules', kf', ind', rfl⟩
        | _ => rw [hrk] at hdk; exact hdk.elim
      generalize hrn : rx.name = rxNm at hrxName
      cases hrxName with
      | root hc => rw [hcellOld] at hc; cases hc
      | num hc _ => rw [hcellOld] at hc; cases hc
      | str hc hsp hparDen =>
        rw [hcellOld] at hc; cases Option.some.inj hc
        cases Option.some.inj (hsp.symm.trans hsuf)
        have hparMem := recursor_parent_mem_allRows inv hrxMem hrxRec hrn
        have hsame := (hparDen.mono hgrowOut.2.2.2.2.2).functional (hkeyEq ▸ hdenNew.name)
        rw [hsame] at hparMem
        exact hmodelFreshOut newRow hrowM hparMem
    have hparOld : ∃ dPar, g.rows par = some dPar := by
      obtain ⟨dPar, hdPar⟩ := hpar
      rcases hfromOld hdPar with ⟨hrm, rfl⟩ | hold
      · exact (hparNe (hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨dPar, hrm, rfl⟩))).elim
      · exact ⟨dPar, hold⟩
    have hcoXO : lookupModU32 s.views.copy_of x = .ok oh := by rwa [hcopyKept x hxNe] at hcoX
    have hcoPO : lookupModU32 s.views.copy_of par = .ok opar := by rwa [hcopyKept par hparNe] at hcoP
    have hdnHS : DenotesName s (oh.getD x) dnH := by
      cases oh with
      | none => exact hdenOldAtS hxOld hdnH
      | some dX =>
        obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.1 x dX hcoXO
        exact (hdn0.mono hgrowOut).functional hdnH ▸ hdn0
    have hdnPS : DenotesName s (opar.getD par) dnPar := by
      cases opar with
      | none => obtain ⟨dPar, hdPar⟩ := hparOld; exact hdenOldAtS hdPar hdnP
      | some dP =>
        obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.1 par dP hcoPO
        exact (hdn0.mono hgrowOut).functional hdnP ▸ hdn0
    exact rep.views.recDisplaySuffix x dx par suf sufStr oh opar dnH dnPar hmemOld hxOld hparOld hrec
      hcellOld hsuf hcoXO hcoPO hdnHS hdnPS

private theorem registered_displayRouting
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    (rep : RepM s k g ctr)
    {registered : parse.Input}
    {installed : alloc.vec.Vec U32}
    (hpermKeys : (installed.val).Perm (List.map env.Decl.name raws))
    (routes : InductiveRouteFrame s registered registered.views installed.val)
    (hvisOut : ∀ (h : U32), out.views.visible h = s.views.visible h)
    (hgrowOut : ArenasExtend s out)
    (hnamesLeOut : arenaLen s.env.names ≤ arenaLen out.env.names)
    (hcopyCol : out.views.copy_of = registered.views.copy_of)
    (hcopiesCol : out.views.copies = registered.views.copies)
    (hlocalCol : out.views.«local» = registered.views.«local»)
    (hmintedCol : out.views.minted = s.views.minted)
    (hcopyPos : ∀ h d, lookupModU32 s.views.copy_of h = .ok (some d) → lookupModU32 out.views.copy_of h = .ok (some d))
    (hnewVis : ∀ h ∈ installed.val, out.views.visible h = .ok true)
    (hnewBound : ∀ h ∈ installed.val, h.val < arenaLen out.env.names)
    (hcopyRouting : ∀ c d, lookupModU32 out.views.copy_of c = .ok (some d) →
          c.val < arenaLen out.env.names ∧ d.val < arenaLen out.env.names ∧
            ∃ cn dn, DenotesName out c cn ∧ DenotesName out d dn ∧ ViewNamePlacement dn cn)
    (hfromOld : ∀ {h : U32} {raw : env.Decl}, rows' h = some raw → raw ∈ raws ∧ raw.name = h ∨ g.rows h = some raw) :
    (∀ c disp, lookupModU32 out.views.copy_of c = .ok (some disp) →
          c.val < arenaLen out.env.names ∧ disp.val < arenaLen out.env.names ∧
          ∃ cn dn, DenotesName out c cn ∧ DenotesName out disp dn ∧ ViewNamePlacement dn cn) ∧
        (∀ disp actual, lookupModU32 out.views.«local» disp = .ok (some actual) →
          actual.val < arenaLen out.env.names ∧
          (actual = disp ∨ lookupModU32 out.views.copy_of actual = .ok (some disp) ∨
            lookupModU32 out.views.minted actual = .ok (some disp)) ∧
          ((rows' actual).isSome → parse.views.ModuleViews.visible out.views actual = .ok true)) ∧
        (∀ c disp, lookupModU32 out.views.minted c = .ok (some disp) →
          c.val < arenaLen out.env.names ∧ disp.val < arenaLen out.env.names ∧
          ∃ cn dn, DenotesName out c cn ∧ DenotesName out disp dn ∧ ViewNamePlacement dn cn) ∧
        (∀ disp cs, lookupCopiesMap out.views.copies disp = .ok (some cs) →
          ∀ c ∈ cs.val, c.val < arenaLen out.env.names ∧
            (c = disp ∨ lookupModU32 out.views.copy_of c = .ok (some disp))) := by
  refine ⟨hcopyRouting, ?_, ?_, ?_⟩
  · intro d h hread
    rw [hlocalCol] at hread
    rcases routes.localRead d h hread with hold | ⟨hm, hkn⟩
    · obtain ⟨hb, hpath, hseen⟩ := rep.views.displayRouting.2.1 d h hold
      refine ⟨Nat.lt_of_lt_of_le hb hnamesLeOut, ?_, ?_⟩
      · rcases hpath with h1 | h2 | h3
        · exact .inl h1
        · exact .inr (.inl (hcopyPos _ _ h2))
        · exact .inr (.inr (hmintedCol.symm ▸ h3))
      · intro hpres
        obtain ⟨raw, hr⟩ := Option.isSome_iff_exists.mp hpres
        rcases hfromOld hr with ⟨hrm, rfl⟩ | holdR
        · exact hnewVis _ (hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨raw, hrm, rfl⟩))
        · exact (hvisOut h).trans (hseen (Option.isSome_iff_exists.mpr ⟨raw, holdR⟩))
    · exact ⟨hnewBound h hm, hkn.imp id (fun hc => .inl (hcopyCol.symm ▸ hc)), fun _ => hnewVis h hm⟩
  · intro c d hread
    rw [hmintedCol] at hread
    obtain ⟨cb, db, cn, dn, hcn, hdn, hvp⟩ := rep.views.displayRouting.2.2.1 c d hread
    exact ⟨Nat.lt_of_lt_of_le cb hnamesLeOut, Nat.lt_of_lt_of_le db hnamesLeOut,
      cn, dn, hcn.mono hgrowOut, hdn.mono hgrowOut, hvp⟩
  · intro d cs hread h hm
    rw [hcopiesCol] at hread
    rcases routes.bucketRead d h cs hread hm with ⟨old, hfound, hwas⟩ | ⟨hsame, hdir | hrt⟩ | ⟨hmem, hco⟩
    · obtain ⟨hb, hpath⟩ := rep.views.displayRouting.2.2.2 d old hfound h hwas
      exact ⟨Nat.lt_of_lt_of_le hb hnamesLeOut, hpath.imp id (hcopyPos _ _)⟩
    · exact ⟨hsame.symm ▸ hnewBound d hdir, .inl hsame⟩
    · obtain ⟨c, _, hc⟩ := hrt
      exact ⟨hsame.symm ▸ (hcopyRouting c d (hcopyCol.symm ▸ hc)).2.1, .inl hsame⟩
    · exact ⟨hnewBound h hmem, .inr (hcopyCol.symm ▸ hco)⟩

private theorem registered_quotientDisplay
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {rs : List Model.Row}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    (rep : RepM s k g ctr)
    (hnoQuot : ∀ r ∈ rs, ∀ (qk : Model.QuotKind) (fam eqName : Model.Name), r.kind ≠ Model.Kind.quotient qk fam eqName)
    (hgrowOut : ArenasExtend s out)
    (horderedOut : List.Forall₂ (DenotesRow out) raws rs)
    (hfromOld : ∀ {h : U32} {raw : env.Decl}, rows' h = some raw → raw ∈ raws ∧ raw.name = h ∨ g.rows h = some raw)
    (holdCand : ∀ disp key raw, g.rows key = some raw →
          QuotientCandidate s disp key → QuotientCandidate out disp key) :
    ∀ h raw r qk fam eqName,
        rows' h = some raw → DenotesRow out raw r → r.kind = .quotient qk fam eqName → qk ≠ .type →
        (DenotesName out h (Model.quotName qk) ∧ ∀ cs, lookupCopiesMap out.views.copies h ≠ .ok (some cs)) ∨
          ∃ disp cs, DenotesName out disp (Model.quotName qk) ∧
            lookupCopiesMap out.views.copies disp = .ok (some cs) ∧ h ∈ cs.val := by
  intro h raw model q fam eq hrow hmean hq hne
  rcases hfromOld hrow with ⟨hrm, _⟩ | hold
  · obtain ⟨r, hrM, hrDen⟩ := List.Forall₂.mem_left horderedOut hrm
    have hk1 := hmean.kind; rw [hq] at hk1
    have hk2 := hrDen.kind
    cases hrk : r.kind with
    | quotient q' f' e' => exact (hnoQuot r hrM q' f' e' hrk).elim
    | «axiom» | «opaque» | definition _ _ | former _ _ _ _ _ _ _ _ _ | ctor _ _ _ | recursor _ _ _ _ _ _ _ =>
      cases hrawk : raw.kind <;> rw [hrawk] at hk1 hk2 <;> rw [hrk] at hk2 <;> simp [DenotesKind] at hk1 hk2
  · obtain ⟨rOld, _, hrOldDen⟩ := rep.views.effectiveBackward h raw hold
    have hqOld : ∃ fam' eq', rOld.kind = .quotient q fam' eq' := by
      have hk1 := hmean.kind; rw [hq] at hk1
      have hk2 := hrOldDen.kind
      cases hrawk : raw.kind with
      | Quot str =>
        rw [hrawk] at hk1 hk2
        cases hrk : rOld.kind with
        | quotient q' f' e' =>
          rw [hrk] at hk2
          cases Option.some.inj (hk2.symm.trans hk1)
          exact ⟨f', e', rfl⟩
        | _ => rw [hrk] at hk2; exact hk2.elim
      | _ => rw [hrawk] at hk1; exact hk1.elim
    obtain ⟨fam', eq', hrOldQ⟩ := hqOld
    have hkeptCand : ∀ disp, DenotesName s disp (Model.quotName q) → QuotientCandidate s disp h →
        (DenotesName out h (Model.quotName q) ∧ ∀ cs, lookupCopiesMap out.views.copies h ≠ .ok (some cs)) ∨
          ∃ disp cs, DenotesName out disp (Model.quotName q) ∧
            lookupCopiesMap out.views.copies disp = .ok (some cs) ∧ h ∈ cs.val := by
      intro disp hsh hcand
      rcases holdCand disp h raw hold hcand with ⟨rfl, hemp⟩ | ⟨cs, hgot, hmem⟩
      · exact .inl ⟨hsh.mono hgrowOut, hemp⟩
      · exact .inr ⟨disp, cs, hsh.mono hgrowOut, hgot, hmem⟩
    rcases rep.views.quotientDisplay h raw rOld q fam' eq' hold hrOldDen hrOldQ hne with
      ⟨hsh, hemp⟩ | ⟨disp, cs, hsh, hgot, hmem⟩
    · exact hkeptCand h hsh (.inl ⟨rfl, hemp⟩)
    · exact hkeptCand disp hsh (.inr ⟨cs, hgot, hmem⟩)

private theorem registered_fixedSupportLocal
    {s : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    (rep : RepM s k g ctr)
    {registered : parse.Input}
    {installed : alloc.vec.Vec U32}
    (hpermKeys : (installed.val).Perm (List.map env.Decl.name raws))
    (routes : InductiveRouteFrame s registered registered.views installed.val)
    (hvisOut : ∀ (h : U32), out.views.visible h = s.views.visible h)
    (hgrowOut : ArenasExtend s out)
    (houtRoot : out.root = s.root)
    (hcopyCol : out.views.copy_of = registered.views.copy_of)
    (hlocalCol : out.views.«local» = registered.views.«local»)
    (hmintedCol : out.views.minted = s.views.minted)
    (hcurrent' : out.views.current = s.views.current)
    (hcopyNewOut : ∀ h d, lookupModU32 out.views.copy_of h = .ok (some d) →
          lookupModU32 s.views.copy_of h = .ok (some d) ∨
            (h ∈ installed.val ∧ (lookupModU32 s.views.minted h = .ok (some d) ∨ RecRelocatedCopy s out h d)))
    (hnewVis : ∀ h ∈ installed.val, out.views.visible h = .ok true)
    (hfromOld : ∀ {h : U32} {raw : env.Decl}, rows' h = some raw → raw ∈ raws ∧ raw.name = h ∨ g.rows h = some raw)
    (hkeepPres : ∀ {key}, (g.rows key).isSome → (rows' key).isSome)
    (hrootNotFixed : out.root = true → ∀ key ∈ installed.val, ∀ nm, DenotesName out key nm →
          nm ∈ Lean.Name.anonymous :: fixedSupportNames → False)
    (hdispOldDenS : ∀ {disp actual nm},
          (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
            lookupModU32 s.views.minted actual = .ok (some disp) ∨
            lookupModU32 s.views.copy_of actual = .ok (some disp)) →
          actual ≠ disp → DenotesName out disp nm → DenotesName s disp nm) :
    ∀ disp actual nm,
        (lookupModU32 out.views.«local» disp = .ok (some actual) ∨
         lookupModU32 out.views.minted actual = .ok (some disp) ∨
         (lookupModU32 out.views.copy_of actual = .ok (some disp) ∧
          (out.views.current = none ∨ parse.views.ModuleViews.visible out.views actual = .ok true))) →
        actual ≠ disp →
        DenotesName out disp nm →
        nm ∈ .anonymous :: fixedSupportNames →
        out.views.current.isSome ∧
        (out.root = true → ¬ ((rows' disp).isSome ∧ parse.views.ModuleViews.visible out.views disp = .ok true)) ∧
        (out.root = false →
          nm ≠ .anonymous ∧
          (((rows' disp).isSome ∧ parse.views.ModuleViews.visible out.views disp = .ok false) ∨
           (∃ par suf hPar, nm = .str par suf ∧ par ≠ .anonymous ∧ DenotesName out hPar par ∧
             (rows' hPar).isSome ∧ parse.views.ModuleViews.visible out.views hPar = .ok false))) := by
  intro disp actual nm hrt hne hdn hmem
  have holdCopy : lookupModU32 out.views.copy_of actual = .ok (some disp) →
      (out.views.current = none ∨ out.views.visible actual = .ok true) →
      lookupModU32 s.views.minted actual = .ok (some disp) ∨
        (lookupModU32 s.views.copy_of actual = .ok (some disp) ∧
          (s.views.current = none ∨ s.views.visible actual = .ok true)) := by
    intro hco hseen
    rcases hcopyNewOut actual disp hco with hcoS | ⟨_, hmiS | hrecR⟩
    · exact .inr ⟨hcoS, hseen.imp (hcurrent'.symm.trans) ((hvisOut actual).symm.trans)⟩
    · exact .inl hmiS
    · exact (hrecR.display_not_fixedSupport hdn hmem).elim
  have hsrc : lookupModU32 s.views.«local» disp = .ok (some actual) ∨
      lookupModU32 s.views.minted actual = .ok (some disp) ∨
      (lookupModU32 s.views.copy_of actual = .ok (some disp) ∧
        (s.views.current = none ∨ s.views.visible actual = .ok true)) := by
    rcases hrt with hloc | hmi | ⟨hco, hseen⟩
    · rcases routes.localRead disp actual (hlocalCol ▸ hloc) with hold | ⟨hm, hsame | hco⟩
      · exact .inl hold
      · exact (hne hsame).elim
      · exact .inr (holdCopy (hcopyCol.symm ▸ hco) (.inr (hnewVis actual hm)))
    · exact .inr (.inl (hmintedCol ▸ hmi))
    · exact .inr (holdCopy hco hseen)
  have hsrcBase : lookupModU32 s.views.«local» disp = .ok (some actual) ∨
      lookupModU32 s.views.minted actual = .ok (some disp) ∨
      lookupModU32 s.views.copy_of actual = .ok (some disp) :=
    hsrc.imp id (fun r => r.imp id And.left)
  obtain ⟨hact, hrootDen, hmemOld⟩ :=
    rep.views.fixedSupportLocal disp actual nm hsrc hne (hdispOldDenS hsrcBase hne hdn) hmem
  refine ⟨hcurrent'.symm ▸ hact, ?_, ?_⟩
  · rintro hr ⟨hpres, hseen⟩
    obtain ⟨raw, hrw⟩ := Option.isSome_iff_exists.mp hpres
    rcases hfromOld hrw with ⟨hrm, rfl⟩ | hold
    · exact hrootNotFixed hr raw.name (hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨raw, hrm, rfl⟩)) nm hdn hmem
    · exact hrootDen (houtRoot.symm.trans hr)
        ⟨Option.isSome_iff_exists.mpr ⟨raw, hold⟩, (hvisOut disp).symm.trans hseen⟩
  · intro hr
    obtain ⟨hnotAnon, hold⟩ := hmemOld (houtRoot.symm.trans hr)
    refine ⟨hnotAnon, hold.imp (fun ⟨hpres, hseen⟩ => ⟨hkeepPres hpres, (hvisOut disp).trans hseen⟩) ?_⟩
    rintro ⟨par, suf, hPar, hnmEq, hne', hnamed, hpres, hseen⟩
    exact ⟨par, suf, hPar, hnmEq, hne', hnamed.mono hgrowOut, hkeepPres hpres, (hvisOut hPar).trans hseen⟩

private theorem registered_old_route_names {s : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} (rep : RepM s k g ctr) {disp actual : U32}
    (route : lookupModU32 s.views.«local» disp = .ok (some actual) ∨
      lookupModU32 s.views.minted actual = .ok (some disp) ∨
      lookupModU32 s.views.copy_of actual = .ok (some disp))
    (hne : actual ≠ disp) :
    ∃ an dn, DenotesName s actual an ∧ DenotesName s disp dn := by
  have sources : lookupModU32 s.views.copy_of actual = .ok (some disp) ∨
      lookupModU32 s.views.minted actual = .ok (some disp) := by
    rcases route with loc | minted | copy
    · exact (rep.views.displayRouting.2.1 disp actual loc).2.1.resolve_left hne
    · exact .inr minted
    · exact .inl copy
  rcases sources with copy | minted
  · obtain ⟨_, _, an, dn, ha, hd, _⟩ := rep.views.displayRouting.1 actual disp copy
    exact ⟨an, dn, ha, hd⟩
  · obtain ⟨_, _, an, dn, ha, hd, _⟩ := rep.views.displayRouting.2.2.1 actual disp minted
    exact ⟨an, dn, ha, hd⟩

private theorem registered_active_views
    {s : parse.Input}
    {before : parse.Input}
    {out : parse.Input}
    {k : Model.KM}
    {g : RepGhost}
    {ctr : Nat}
    {v : Model.View}
    {block : declaration.InductiveBlock}
    {b : Model.BlockDecl}
    {sp : List Model.Name}
    {rs : List Model.Row}
    {raws : List env.Decl}
    {rows' : U32 → Option env.Decl}
    {names : alloc.vec.Vec U32}
    {types : alloc.vec.Vec U32}
    {nd : Usize}
    (rep : RepM s k g ctr)
    (inv : k.Inv)
    (view : k.view = some v)
    (sameViews : before.views = s.views)
    (hdenB : DenotesInductiveBlock s block b)
    (hrowsOf : Model.RowsOf k.toK.entries (Model.Decl.inductive b.params b.types) rs)
    (hnamesCall : (declaration.Declaration.Inductive block).names = .ok (names, types))
    (fresh : ∀ d ∈ raws, g.rows d.name = none)
    (lookup : ∀ (h : U32) (d : env.Decl), rows' h = some d ↔ g.rows h = some d ∨ d ∈ raws ∧ d.name = h)
    (screen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (core.result.Result.Ok ()))
    (hrootDecl : s.root = true → declaration.Input.root_declaration s names.deref true = .ok (core.result.Result.Ok ()))
    (declCount : nd.val = k.effectiveRows.length + rs.length)
    (register : parse.views.Input.register_installed before names.deref types.deref = .ok out)
    (htypesSub : ∀ par ∈ types.val, par ∈ names.val)
    (hnamedS : ∀ h ∈ names.val, ∃ nm, DenotesName s h nm)
    {primKeys : List U32}
    {auxKeys : List U32}
    {prepared : parse.Input}
    {registered : parse.Input}
    {ready : parse.Input}
    {installed : alloc.vec.Vec U32}
    (hpPrep : RepPacked prepared rows')
    (hfor2Wire : List.Forall₂ (fun h (r : Model.Row) => DenotesName prepared h r.name) (installed.val)
        (Model.wireRows (Model.Decl.inductive b.params b.types) rs))
    (hpermKeys : (installed.val).Perm (List.map env.Decl.name raws))
    (hnodupKeys : (installed.val).Nodup)
    (hrecCells : ∀ pk ∈ primKeys ++ auxKeys,
        ∃ par ∈ types.val,
          ∃ suf sufStr,
            arenaCell prepared.env.name_keys pk.val = some (env.NameKey.Str par suf) ∧
              strToUTF8? suf = some sufStr ∧ IsRecSuffix sufStr)
    (hrecBlks : ∃ record : Bool,
        out.views.installed_blocks.val =
          if record = true then ready.views.installed_blocks.val ++ [installed] else ready.views.installed_blocks.val)
    (hrawMem : ∀ key ∈ installed.val, ∃ d ∈ raws, d.name = key)
    (habsent : ∀ key ∈ installed.val, g.rows key = none)
    (hinstSplit : installed.val = names.val ++ (primKeys ++ auxKeys))
    (hprepViews : prepared.views = s.views)
    (hindTrace' : InductiveRegisteredRows s (installed.val) prepared registered)
    (hnamedPrep : ∀ h ∈ installed.val, ∃ nm, DenotesName prepared h nm)
    (routes : InductiveRouteFrame s registered registered.views installed.val)
    (hgrowReg : ArenasExtend prepared registered)
    (hownerTrace : Layered.Check.ModuleCodec.OwnerRegistrations installed.val s.views registered.views)
    (hreadyViews : ready.views = registered.views)
    (houtViews : out.views = { registered.views with installed_blocks := out.views.installed_blocks })
    (hvisOut : ∀ (h : U32), out.views.visible h = s.views.visible h)
    (hgrowOut : ArenasExtend s out)
    (hgrowRegOut : ArenasExtend registered out)
    (hpackedOut : RepPacked out rows')
    (houtRoot : out.root = s.root)
    (houtRootView : out.root_view = s.root_view)
    (houtDecls : mapLen out.env.decls = .ok nd)
    (horderedOut : List.Forall₂ (DenotesRow out) raws rs) :
    let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    EqRoutePreserved s out g.rows ∧ RepViews out k' rows' := by
  let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  obtain ⟨ordinal, index, current, moduleAt, mapped, inclusions, imported, nativeClosure, hnativeBlocks⟩ :=
    rep.views.viewMatch.2.2.1 v view
  have beforeActive : before.views.current = some ordinal := sameViews.symm ▸ current
  obtain ⟨_, _, hnodupRs, hmodelFresh, hlenRs, hformRs, hctorsRs, _, _⟩ :=
    inductive_rowsOf_structure hrowsOf
  obtain ⟨_, hnoQuot⟩ := inductive_rowsOf_no_quotient_and_nonempty hrowsOf
  obtain ⟨hnamesVal, _⟩ := Layered.Check.declaration_inductive_names hnamesCall
  have htableRaws : ∀ raw ∈ raws, rows' raw.name = some raw :=
    fun raw hr => (lookup raw.name raw).mpr (.inr ⟨hr, rfl⟩)
  have hprepActive : prepared.views.current = some ordinal := hprepViews.symm ▸ current
  have hviewOK := inv.viewOK
  rw [Model.ViewOK.eq_def, view] at hviewOK
  have hnamesLeOut : arenaLen s.env.names ≤ arenaLen out.env.names := by
    have le := hgrowOut.2.1.1.length_le
    rwa [arenaVals_length rep.packed.keys.keys.tables.1, arenaVals_length hpackedOut.keys.keys.tables.1] at le
  have hlevelsLeOut : arenaLen s.t.u.levels ≤ arenaLen out.t.u.levels := by
    have le := hgrowOut.1.levels.length_le
    rwa [arenaVals_length rep.packed.terms.phys.levels.mem, arenaVals_length hpackedOut.terms.phys.levels.mem] at le
  have hmodelFreshOut : ∀ r ∈ rs, r.name ∉ (Model.allRows k.toK.entries).map Model.Row.name :=
    fun r hr => (hmodelFresh r hr).2
  have hordinary : ∀ r ∈ rs, Model.maskRow k.masked r = r :=
    fun r hr => maskRow_of_fresh_name inv view (hmodelFresh r hr).2
  have hvisModel := append_active_block_visibility (entry := entry) rep.views rep.packed.envRows inv view hvisOut hgrowOut
    fresh horderedOut hmodelFreshOut lookup rfl
  obtain ⟨curW, mintedW, namesW, parentsW, idsW, _, ordinalsW, importsW, localFlatW, copyFlatW⟩ :=
    registered_block_columns hownerTrace current
  obtain ⟨scopeW, registryW⟩ := hownerTrace.viewFields
  have hcopyCol : out.views.copy_of = registered.views.copy_of := congrArg (·.copy_of) houtViews
  have hcopiesCol : out.views.copies = registered.views.copies := congrArg (·.copies) houtViews
  have hlocalCol : out.views.«local» = registered.views.«local» := congrArg (·.«local») houtViews
  have hmintedCol : out.views.minted = s.views.minted := (congrArg (·.minted) houtViews).trans mintedW
  have hlocalFlat : out.views.«local».flat = none := by rw [hlocalCol, localFlatW]; exact rep.views.localFlatNone
  have hcopyFlat : out.views.copy_of.flat = none := by rw [hcopyCol, copyFlatW]; exact rep.views.copyMapsUnpacked.2
  have hclosures : out.views.closures = s.views.closures := (congrArg (·.closures) houtViews).trans (congrArg Prod.fst registryW)
  have hmodules : out.views.modules = s.views.modules := (congrArg (·.modules) houtViews).trans (congrArg (·.2.1) registryW)
  have hnative : out.views.native_modules = s.views.native_modules := (congrArg (·.native_modules) houtViews).trans (congrArg (·.2.2.1) registryW)
  have hnativeIdx : out.views.native_indices = s.views.native_indices := (congrArg (·.native_indices) houtViews).trans (congrArg (·.2.2.2) registryW)
  have hartifacts : out.views.artifacts = s.views.artifacts := (congrArg (·.artifacts) houtViews).trans (congrArg (·.2.2.1) scopeW)
  have hcurrent' : out.views.current = s.views.current := (congrArg (·.current) houtViews).trans (curW.trans current.symm)
  have himports' : out.views.direct_imports = s.views.direct_imports := (congrArg (·.direct_imports) houtViews).trans importsW
  have hnamesCol' : out.views.names = s.views.names := (congrArg (·.names) houtViews).trans namesW
  have hparents' : out.views.parents = s.views.parents := (congrArg (·.parents) houtViews).trans parentsW
  have hids' : out.views.identities = s.views.identities := (congrArg (·.identities) houtViews).trans idsW
  have hordinals' : out.views.ordinals_by_name = s.views.ordinals_by_name := (congrArg (·.ordinals_by_name) houtViews).trans ordinalsW
  have hpartials : out.views.partial_definitions = s.views.partial_definitions := (congrArg (·.partial_definitions) houtViews).trans (congrArg Prod.fst scopeW)
  have hincFrame : ∀ a b, out.views.includes a b = s.views.includes a b := fun a b => by
    unfold parse.views.ModuleViews.includes; rw [hclosures]
  have hcopyKept : ∀ h ∉ installed.val, lookupModU32 out.views.copy_of h = lookupModU32 s.views.copy_of h :=
    fun h hnot => by rw [hcopyCol]; exact routes.copyUnwritten h hnot
  have hcopyPos : ∀ h d, lookupModU32 s.views.copy_of h = .ok (some d) → lookupModU32 out.views.copy_of h = .ok (some d) := by
    intro h d hco
    have hold := rep.views.copyOfInstalled h d hco
    exact (hcopyKept h (fun hm => by simp [habsent h hm] at hold)).trans hco
  have hcopyNewOut : ∀ h d, lookupModU32 out.views.copy_of h = .ok (some d) →
      lookupModU32 s.views.copy_of h = .ok (some d) ∨
        (h ∈ installed.val ∧ (lookupModU32 s.views.minted h = .ok (some d) ∨ RecRelocatedCopy s out h d)) := by
    intro h d hco
    rw [hcopyCol] at hco
    exact (routes.copyNew h d hco).imp id (fun ⟨hm, hsrc⟩ => ⟨hm, hsrc.imp id (fun rr => rr.mono hgrowRegOut)⟩)
  have hnewVis : ∀ h ∈ installed.val, out.views.visible h = .ok true := by
    intro h hm
    rw [hvisOut]
    simp [parse.views.ModuleViews.visible, current, storage.packed.OwnerMap.owner,
      rep.views.ownerSupport h (habsent h hm), core.option.Option.map]
  have hnewBound : ∀ h ∈ installed.val, h.val < arenaLen out.env.names := by
    intro h hm
    obtain ⟨d, hd, rfl⟩ := hrawMem h hm
    obtain ⟨r, _, hden⟩ := List.Forall₂.mem_left horderedOut hd
    exact display_parent_bound hpackedOut.keys.keys hden.name
  have hcopyRouting : ∀ c d, lookupModU32 out.views.copy_of c = .ok (some d) →
      c.val < arenaLen out.env.names ∧ d.val < arenaLen out.env.names ∧
        ∃ cn dn, DenotesName out c cn ∧ DenotesName out d dn ∧ ViewNamePlacement dn cn := by
    intro c d hco
    rcases hcopyNewOut c d hco with hcoS | ⟨_, hmiS | hrecR⟩
    · obtain ⟨cb, db, cn, dn, hcn, hdn, hvp⟩ := rep.views.displayRouting.1 c d hcoS
      exact ⟨Nat.lt_of_lt_of_le cb hnamesLeOut, Nat.lt_of_lt_of_le db hnamesLeOut,
        cn, dn, hcn.mono hgrowOut, hdn.mono hgrowOut, hvp⟩
    · obtain ⟨cb, db, cn, dn, hcn, hdn, hvp⟩ := rep.views.displayRouting.2.2.1 c d hmiS
      exact ⟨Nat.lt_of_lt_of_le cb hnamesLeOut, Nat.lt_of_lt_of_le db hnamesLeOut,
        cn, dn, hcn.mono hgrowOut, hdn.mono hgrowOut, hvp⟩
    · obtain ⟨par, suf, sufStr, dPar, parNm, dnPar, hcell, hsuf, _, _, _, _, hparDen, _, hdD, hvp⟩ := hrecR
      have hcDen : DenotesName out c (.str parNm sufStr) := .str hcell hsuf hparDen
      exact ⟨display_parent_bound hpackedOut.keys.keys hcDen,
        display_parent_bound hpackedOut.keys.keys hdD,
        .str parNm sufStr, .str dnPar sufStr, hcDen, hdD, .str hvp sufStr⟩
  have hcopyDist : (∀ c d, lookupModU32 out.views.copy_of c = .ok (some d) → c ≠ d) ∧
      (∀ c d, lookupModU32 out.views.minted c = .ok (some d) → c ≠ d) := by
    refine ⟨fun c d hco => ?_, by simpa only [hmintedCol] using rep.views.copyRoutesDistinct.2⟩
    rcases hcopyNewOut c d hco with h1 | ⟨_, h2 | h3⟩
    · exact rep.views.copyRoutesDistinct.1 c d h1
    · exact rep.views.copyRoutesDistinct.2 c d h2
    · exact h3.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have heffective : k'.effectiveRows = k.effectiveRows ++ rs := by
    simp only [k', Model.KM.effectiveRows, Model.allRows_toK, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append]
    congr 1
    calc _ = rs.map id := List.map_congr_left fun r hr => hordinary r hr
      _ = _ := List.map_id _
  have hkeeps : ∀ h raw, g.rows h = some raw → rows' h = some raw := fun h raw hr => (lookup h raw).mpr (.inl hr)
  have hfromOld : ∀ {h raw}, rows' h = some raw → (raw ∈ raws ∧ raw.name = h) ∨ g.rows h = some raw :=
    fun hr => ((lookup _ _).mp hr).symm
  have hinstOld : ∀ {h raw}, g.rows h = some raw → h ∉ installed.val := fun {h _} hr hm => by
    rw [habsent h hm] at hr; cases hr
  have holdName : ∀ {h nm}, (g.rows h).isSome → DenotesName s h nm →
      nm ∈ (Model.allRows k.toK.entries).map Model.Row.name := by
    intro h nm hocc hdn
    obtain ⟨raw, hr⟩ := Option.isSome_iff_exists.mp hocc
    obtain ⟨row, hmem, hmean⟩ := rep.views.effectiveBackward h raw hr
    have hsame := (rep.packed.envRows.names h raw hr ▸ hmean.name).functional hdn
    obtain ⟨base, hold, rfl⟩ := List.mem_map.mp hmem
    have hkn : (Model.maskRow k.masked base).name = base.name := by unfold Model.maskRow; split <;> rfl
    exact List.mem_map.mpr ⟨base, hold, hkn.symm.trans hsame⟩
  have hdenOldAtS : ∀ {h raw nm}, g.rows h = some raw → DenotesName out h nm → DenotesName s h nm := by
    intro h raw nm hr hdn
    obtain ⟨row, _, hmean⟩ := rep.views.effectiveBackward h raw hr
    have hdenS : DenotesName s h row.name := rep.packed.envRows.names h raw hr ▸ hmean.name
    exact (hdenS.mono hgrowOut).functional hdn ▸ hdenS
  have hactiveNotArt : ¬ (k.artifactOf v.module).isSome := by
    intro found
    obtain ⟨p, hpm, hnm⟩ := Model.KM.artifactOf_isSome_iff.mp found
    exact (hviewOK.2.2.1 p (by simpa [Model.KM.artifactsAt_self] using hpm)) hnm
  obtain ⟨hownersMatch, ⟨no, hownerLen, hbound⟩, hownerSup⟩ :=
    append_active_block_owners (entries := [entry]) rep.views view hownerTrace hpermKeys rfl rfl
      (by rw [houtViews]) (by rw [houtViews]; exact congrArg (·.2.1) hownerTrace.moduleIdentity)
      hgrowOut hnodupKeys fresh horderedOut (by intro row; simp [entry]) hmodelFreshOut lookup
      (by intro e he; cases List.mem_singleton.mp he; rfl) houtDecls declCount
  have heqPres : EqRoutePreserved s out g.rows := by
    apply eq_route_preserved_by_registration rep.views.localFlatNone hlocalFlat
    intro d hdn
    rw [hlocalCol]; exact routes.eqLocal d hdn
  have hkeepPres : ∀ {key}, (g.rows key).isSome → (rows' key).isSome := by
    intro key h
    obtain ⟨raw, hr⟩ := Option.isSome_iff_exists.mp h
    exact Option.isSome_iff_exists.mpr ⟨raw, hkeeps _ _ hr⟩
  have hnewPres : ∀ {key}, key ∈ installed.val → (rows' key).isSome := by
    intro key hm
    obtain ⟨raw, hr, heq⟩ := hrawMem _ hm
    exact heq ▸ Option.isSome_iff_exists.mpr ⟨raw, htableRaws raw hr⟩
  have holdCand : ∀ disp key raw, g.rows key = some raw →
      QuotientCandidate s disp key → QuotientCandidate out disp key := by
    intro disp key raw hr hcand
    have hinst : lookupDeclInMap prepared.env.decls key = .ok (some raw) := by
      rw [hpPrep.envRows.map, hkeeps key raw hr]
    have hkept := hindTrace'.keepsCandidate hprepActive
      (by simpa only [QuotientCandidate, BootstrapBucketMember, hprepViews] using hcand) hinst
    simpa only [QuotientCandidate, BootstrapBucketMember, hcopiesCol] using hkept
  have hfreshCopyS : ∀ h ∈ installed.val, lookupModU32 s.views.copy_of h = .ok none := by
    intro h hm
    unfold lookupModU32 storage.Map.get
    rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
      U32.Insts.CoreHashHash lawfulEq_u32 s.views.copy_of.local h, bind_ok]
    cases hf : (s.views.copy_of.local.contents.entries.find? (fun p => decide (id p.1 = h))).map Prod.snd with
    | none => simp [rep.views.copyMapsUnpacked.2, core.option.Option.is_none]
    | some d =>
      have hco : lookupModU32 s.views.copy_of h = .ok (some d) := by
        unfold lookupModU32 storage.Map.get
        rw [hashmap_get _ core.cmp.EqU32 U32.Insts.CoreHashHash (f := id) (fun _ => rfl)
          U32.Insts.CoreHashHash lawfulEq_u32 s.views.copy_of.local h, bind_ok, hf]
      have his := rep.views.copyOfInstalled h d hco
      rw [habsent h hm] at his; cases his
  have hnewCand : ∀ h ∈ installed.val, ∀ oh, lookupModU32 out.views.copy_of h = .ok oh →
      QuotientCandidate out (oh.getD h) h := by
    intro h hm oh hoh
    have hcandR := hindTrace'.candidate hprepActive hnodupKeys
      (fun x hx => by rw [hprepViews]; exact hfreshCopyS x hx)
      (fun x hx => by
        obtain ⟨raw, hr, heq⟩ := hrawMem x hx
        exact ⟨raw, by rw [hpPrep.envRows.map, ← heq, htableRaws raw hr]⟩)
      h hm oh (hcopyCol ▸ hoh)
    simpa only [QuotientCandidate, BootstrapBucketMember, hcopiesCol] using hcandR
  have hrootNotFixed : out.root = true → ∀ key ∈ installed.val, ∀ nm, DenotesName out key nm →
      nm ∈ Lean.Name.anonymous :: fixedSupportNames → False := by
    intro hr key hm nm hdn hfix
    rw [hinstSplit] at hm
    rcases List.mem_append.mp hm with hnmMem | hrecMem
    · obtain ⟨nm0, hdnS⟩ := hnamedS key hnmMem
      have hnmEq : nm0 = nm := (hdnS.mono hgrowOut).functional hdn
      subst hnmEq
      rcases List.mem_cons.mp hfix with rfl | hsup
      · obtain ⟨raw, hrawM, rfl⟩ := hrawMem key (hinstSplit.symm ▸ List.mem_append_left _ hnmMem)
        obtain ⟨row, hrowM, hrowDen⟩ := List.Forall₂.mem_left horderedOut hrawM
        exact (hmodelFresh row hrowM).1 (hrowDen.name.functional hdn)
      · have hprot := fixedSupport_protected rep.packed.keys.keys.tables hdnS hsup
        have hchk := root_declaration_unprotected (hrootDecl (houtRoot.symm.trans hr)) key
          (by simpa only [Layered.Check.vec_deref_val] using hnmMem)
        cases Result.ok_injective (hchk.symm.trans hprot)
    · obtain ⟨par, hparT, suf, sufStr, hcellP, hsuf, hrecSuf⟩ := hrecCells key hrecMem
      obtain ⟨parNm, hparS⟩ := hnamedS par (htypesSub par hparT)
      have hkeyDen : DenotesName out key (.str parNm sufStr) :=
        .str ((hgrowReg.trans hgrowRegOut).2.2.2.2.2 key.val _ hcellP) hsuf (hparS.mono hgrowOut)
      rw [← hkeyDen.functional hdn] at hfix
      exact hrecSuf.not_fixedSupport hfix
  have hdeclsKeep : ∀ i d0, lookupDeclInMap s.env.decls i = .ok (some d0) →
      lookupDeclInMap out.env.decls i = .ok (some d0) := by
    intro i d0 hfound
    rw [rep.packed.envRows.map] at hfound
    have hold := Result.ok_injective hfound
    rw [hpackedOut.envRows.map, hkeeps i d0 hold]
  have hkeepSpelledLit : ∀ nm ∈ strLitNames, Spelled s.env nm → Spelled out.env nm := by
    intro nm hnm ⟨i, d0, hng, hnk, hld⟩
    have hfixed : nm ∈ fixedSpellings := by
      simp only [strLitNames, natLitNames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;>
        simp [fixedSpellings]
    have hcellS := rep.packed.keys.keys.tables.2.2.2.2.2.1 _ i hng
    have hcellOut := hgrowOut.2.2.2.2.1 i.val _ hcellS
    have hnkOut := NameKeyDenotes.mono hgrowOut.2.2.2.2.2 hnk
    exact ⟨i, d0, hpackedOut.keys.keys.spelling nm hfixed i _ hnkOut hcellOut, hnkOut, hdeclsKeep i d0 hld⟩
  -- Helper: any route `(disp, actual)` with `actual ≠ disp` either comes from `s.views` or is a new `RecRelocatedCopy`
  have holdOrRec : ∀ {disp actual},
      (lookupModU32 out.views.«local» disp = .ok (some actual) ∨
        lookupModU32 out.views.minted actual = .ok (some disp) ∨
        lookupModU32 out.views.copy_of actual = .ok (some disp)) →
      actual ≠ disp →
      (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
        lookupModU32 s.views.minted actual = .ok (some disp) ∨
        lookupModU32 s.views.copy_of actual = .ok (some disp)) ∨
      RecRelocatedCopy s out actual disp := by
    intro disp actual hrt hne
    rcases hrt with hloc | hmi | hco
    · rcases routes.localRead disp actual (hlocalCol ▸ hloc) with hold | ⟨_, hsame | hco⟩
      · exact .inl (.inl hold)
      · exact (hne hsame).elim
      · rcases hcopyNewOut actual disp (hcopyCol.symm ▸ hco) with hcoS | ⟨_, hmiS | hrecR⟩
        · exact .inl (.inr (.inr hcoS))
        · exact .inl (.inr (.inl hmiS))
        · exact .inr hrecR
    · exact .inl (.inr (.inl (hmintedCol ▸ hmi)))
    · rcases hcopyNewOut actual disp hco with hcoS | ⟨_, hmiS | hrecR⟩
      · exact .inl (.inr (.inr hcoS))
      · exact .inl (.inr (.inl hmiS))
      · exact .inr hrecR
  have hdispOldDenS : ∀ {disp actual nm},
      (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
        lookupModU32 s.views.minted actual = .ok (some disp) ∨
        lookupModU32 s.views.copy_of actual = .ok (some disp)) →
      actual ≠ disp → DenotesName out disp nm → DenotesName s disp nm := by
    intro disp actual nm hrt hne hdn
    obtain ⟨_, _, _, old⟩ := registered_old_route_names rep hrt hne
    exact (old.mono hgrowOut).functional hdn ▸ old
  have hactOldDenS : ∀ {disp actual nm},
      (lookupModU32 s.views.«local» disp = .ok (some actual) ∨
        lookupModU32 s.views.minted actual = .ok (some disp) ∨
        lookupModU32 s.views.copy_of actual = .ok (some disp)) →
      actual ≠ disp → DenotesName out actual nm → DenotesName s actual nm := by
    intro disp actual nm hrt hne hdn
    obtain ⟨_, _, old, _⟩ := registered_old_route_names rep hrt hne
    exact (old.mono hgrowOut).functional hdn ▸ old
  have hviewsOut : RepViews out k' rows' := by
    refine {
      rootEq := houtRoot.trans rep.views.rootEq
      nativesByIdx := by simpa only [parse.views.Input.native_module_name, hnative, k', Model.KM.nativeNameOf] using rep.views.nativesByIdx
      nativesByName := by simpa only [parse.views.Input.native_module_index, hnativeIdx, k', Model.KM.nativeIdxOf] using rep.views.nativesByName
      artifactsMatch := ?_
      registryMatch := by
        simpa only [k', Model.KM.artifactOf, Model.KM.nativeNameOf, Model.closureOfAt, hnamesCol',
          hparents', hids', hclosures, hartifacts, hmodules, hincFrame, hordinals'] using rep.views.registryMatch
      ownersMatch := by simpa only [k'] using hownersMatch
      viewMatch := ?_
      displayRouting := ?_
      quotientDisplay := ?_
      quotientCopyOwners := ?_
      eqCopyIsEqName := ?_
      anonNotCopied := fun disp actual hrt hne hdn => by
        rcases holdOrRec hrt hne with hold | hrecR
        · exact rep.views.anonNotCopied disp actual hold hne (hdispOldDenS hold hne hdn)
        · exact hrecR.display_ne_anon hdn
      rootQuotEqTether := ?_
      eqMintedInstalledCopyOf := ?_
      repeatedFlatOK := by
        rw [congrArg (·.repeated) houtViews]
        exact (registered_block_repeated s hownerTrace current rep.views.repeatedFlatOK rep.views.copiesRepeated).1
      copiesRepeated := fun d cs hcs => by
        rw [congrArg (·.repeated) houtViews]
        exact (registered_block_repeated s hownerTrace current rep.views.repeatedFlatOK rep.views.copiesRepeated).2
          d cs (by rwa [← hcopiesCol])
      inactiveLocalEmpty := fun hc => by rw [hcurrent', current] at hc; cases hc
      rootEqCandidates := ?_
      effectiveForward := ?_
      effectiveBackward := ?_
      maskedExact := by
        rw [hpartials]
        exact rep.views.maskedExact.imp fun _ _ ⟨hdn, raw, hr, hlab, hk, hfl, hty⟩ =>
          ⟨hdn.mono hgrowOut, raw, hkeeps _ _ hr, hlab.mono hgrowOut, hk, hfl, hty⟩
      maskOwners := ?_
      fixedUnrelocated := ?_
      writerDisplay := ?_
      viewsBases := by simpa only [hnamesCol', hclosures] using rep.views.viewsBases
      localFlatNone := hlocalFlat
      copyMapsUnpacked := ⟨hmintedCol.symm ▸ rep.views.copyMapsUnpacked.1, hcopyFlat⟩
      nativeIndicesFlatNone := hnativeIdx.symm ▸ rep.views.nativeIndicesFlatNone
      ordinalsByNameFlatNone := hordinals'.symm ▸ rep.views.ordinalsByNameFlatNone
      identitiesFlatOK := hids'.symm ▸ rep.views.identitiesFlatOK
      closureSupport := by simpa only [k', Model.closureOfAt, hmodules, hincFrame] using rep.views.closureSupport
      copyOfInstalled := ?_
      copyOfMintedAgree := ?_
      mintedStrRelocated := rep.views.mintedStrRelocated_transport hgrowOut hcopyPos
        (fun _ _ h => by rwa [hmintedCol] at h) (fun _ _ h => by rwa [hmintedCol])
      mintedDirtyDirect := rep.views.mintedDirtyDirect_transport hgrowOut (fun _ _ h => by rwa [hmintedCol] at h)
      recDisplaySuffix := ?_
      activeIdentity := fun w ord found active => by
        rw [hids']; exact rep.views.activeIdentity w ord found (hcurrent'.symm ▸ active)
      eqMintedLocal := fun c disp hmi hdn => by
        rw [hmintedCol] at hmi
        obtain ⟨_, _, _, dn0, _, hdn0, _⟩ := rep.views.displayRouting.2.2.1 c disp hmi
        have hdnS : DenotesName s disp `Eq := (hdn0.mono hgrowOut).functional hdn ▸ hdn0
        rw [hlocalCol, routes.eqLocal disp hdnS]
        exact ⟨by simp [hcurrent', current], (rep.views.eqMintedLocal c disp hmi hdnS).2⟩
      declarationCounts := ⟨nd, no, houtDecls, hownerLen, by rw [heffective, List.length_append]; exact declCount, hbound⟩
      ownerSupport := hownerSup
      copyRoutesDistinct := hcopyDist
      rootViewMatch := fun w hw hrt => by
        obtain ⟨idx, curOrd, h1, h2, h3, h4⟩ := rep.views.rootViewMatch w hw hrt
        exact ⟨idx, curOrd, h1, houtRootView.trans h2, hcurrent'.trans h3, by rw [hmodules]; exact h4⟩
      maskedNodup := by rw [hpartials]; exact rep.views.maskedNodup
      maskedDeclOK := fun dm hdm => by
        rw [hpartials] at hdm
        exact (rep.views.maskedDeclOK dm hdm).mono_lits hgrowOut
          (fun n hn => by
            obtain ⟨d0, hd0⟩ := Option.isSome_iff_exists.mp hn
            simp [hkeeps n d0 hd0])
          hkeepSpelledLit
      nativesValid := fun idx raw hraw => by
        unfold parse.views.Input.native_module_name at hraw; rw [hnative] at hraw
        exact rep.views.nativesValid idx raw hraw
      fixedSupportLocal := ?_
      fixedSupportCopyOwner := ?_ }
    · -- artifactsMatch
      intro idx
      obtain ⟨o, hlook, hpres, hrel⟩ := rep.views.artifactsMatch idx
      refine ⟨o, hartifacts.symm ▸ hlook, hpres, fun raw art hread haveArt => ?_⟩
      have hasArt : k.artifactOf (UInt32.ofNat idx.val) = some art := haveArt
      unfold Model.KM.artifactOf at hasArt
      obtain ⟨⟨i, ts, oldArt⟩, hfound, hres⟩ := Option.map_eq_some_iff.mp hasArt
      cases hres
      exact artifactMatches_after_fresh_rows rep (Model.KM.artifact_rows_mem inv (List.mem_of_find?_eq_some hfound))
        (hrel raw oldArt hread haveArt) hgrowOut hnamesLeOut hlevelsLeOut habsent hcopyKept
    · -- viewMatch
      refine ⟨by simp [hcurrent', current, k', view], by simp [k', view], ?_, hvisModel⟩
      intro w hw
      have hweq : w = v := Option.some.inj ((show k.view = some w from hw).symm.trans view)
      subst w
      refine ⟨ordinal, index, hcurrent'.trans current, moduleAt, hmodules.symm ▸ mapped,
        by simpa only [hincFrame, hmodules] using inclusions,
        by simpa only [himports', k', Model.KM.artifactOf] using imported,
        by simpa only [himports', k', Model.closureOf', Model.KM.nativeNameOf] using nativeClosure, ?_⟩
      intro hnat
      obtain ⟨id, hidx, hst⟩ := rep.views.activeIdentity v ordinal view current
      obtain ⟨text, hsomeId⟩ := Option.isSome_iff_exists.mp (hst.trans hnat)
      have hlookId : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index
          core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord before.views.identities
          (UScalar.cast .Usize ordinal) = .ok (some text) := by
        simpa only [sameViews, hsomeId] using hidx
      obtain ⟨instN, regN, trN, _, houtBlks, _, _, _, _⟩ :=
        register_installed_native beforeActive hlookId register
      obtain ⟨recordB, hblksRec⟩ := hrecBlks
      have hkeptN : regN.installed_blocks = s.views.installed_blocks :=
        (congrArg (·.2.2.2) trN.viewFields.1).trans (congrArg (·.installed_blocks) sameViews)
      have hkeptR : ready.views.installed_blocks = s.views.installed_blocks := by
        rw [hreadyViews]; exact (congrArg (·.2.2.2) hownerTrace.viewFields.1)
      have hinstEq : instN = installed := by
        rw [hkeptN] at houtBlks
        rw [hkeptR] at hblksRec
        cases recordB with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hblksRec
          have hlen := congrArg List.length (houtBlks.symm.trans hblksRec)
          simp at hlen
        | true =>
          simp only [↓reduceIte] at hblksRec
          exact (List.cons.inj (List.append_cancel_left (houtBlks.symm.trans hblksRec))).1
      subst instN
      have hkeptN : regN.installed_blocks = s.views.installed_blocks :=
        (congrArg (·.2.2.2) trN.viewFields.1).trans (congrArg (·.installed_blocks) sameViews)
      have hfull : out.views.installed_blocks.val = s.views.installed_blocks.val ++ [installed] := by
        simpa only [hkeptN] using houtBlks
      have hentries : (k.entries ++ [entry]).filter (·.owner == some v.module) =
          k.entries.filter (·.owner == some v.module) ++ [entry] := by simp [entry]
      obtain ⟨hlens, hpaired⟩ := hnativeBlocks hnat
      have hfor2Out : List.Forall₂ (fun h r => DenotesName out h r.name) installed.val entry.wireRows :=
        hfor2Wire.imp fun _ _ h => h.mono (hgrowReg.trans hgrowRegOut)
      rw [hentries, hfull]
      refine ⟨by simp only [List.map_append, List.map_cons, List.map_nil, hlens, hfor2Out.length_eq], ?_⟩
      exact Layered.Check.forall₂_append' (hpaired.imp fun _ _ h => h.imp fun _ _ d => d.mono hgrowOut)
        (.cons hfor2Out .nil)
    · exact registered_displayRouting rep hpermKeys routes hvisOut hgrowOut hnamesLeOut hcopyCol hcopiesCol
        hlocalCol hmintedCol hcopyPos hnewVis hnewBound hcopyRouting hfromOld
    · exact registered_quotientDisplay rep hnoQuot hgrowOut horderedOut hfromOld holdCand
    · exact registered_quotientCopyOwners (b := b) (sp := sp) (v := v) (rs := rs) rep hrawMem routes hgrowOut
        houtRoot hnamesLeOut horderedOut hcopyCol hcopiesCol hcopyNewOut hnewBound hcopyRouting hkeepPres
        hnewPres holdOrRec hdispOldDenS
    · exact registered_eqCopyIsEqName rep holdOrRec hdispOldDenS hactOldDenS
    · exact registered_rootQuotEqTether (b := b) (sp := sp) (v := v) (rs := rs) rep current hnoQuot
        hvisOut hgrowOut houtRoot hcurrent' hcopyPos hkeeps heqPres
    · exact registered_eqMintedInstalledCopyOf rep hpermKeys routes hgrowOut hcopyCol hmintedCol hcopyPos
        hfromOld
    · exact registered_rootEqCandidates rep hpermKeys hgrowOut hpackedOut houtRoot hcopyFlat hcopyKept
        hcopyRouting hcopyDist hfromOld hinstOld hdenOldAtS holdCand hnewCand
    · -- effectiveForward
      intro row hmem
      rw [heffective] at hmem
      rcases List.mem_append.mp hmem with hold | hnew
      · obtain ⟨h, raw, hfound, hmean⟩ := rep.views.effectiveForward row hold
        exact ⟨h, raw, hkeeps h raw hfound, hmean.mono hgrowOut⟩
      · obtain ⟨raw, hrm, hden⟩ := List.Forall₂.mem_right horderedOut _ hnew
        exact ⟨raw.name, raw, htableRaws raw hrm, hden⟩
    · -- effectiveBackward
      intro h raw hrow
      rw [heffective]
      rcases hfromOld hrow with ⟨hrm, _⟩ | hold
      · obtain ⟨r, hmem, hden⟩ := List.Forall₂.mem_left horderedOut hrm
        exact ⟨r, List.mem_append_right _ hmem, hden⟩
      · obtain ⟨row, hmem, hmean⟩ := rep.views.effectiveBackward h raw hold
        exact ⟨row, List.mem_append_left _ hmem, hmean.mono hgrowOut⟩
    · -- maskOwners
      intro w hw m hmasked
      have hweq : w = v := Option.some.inj ((show k.view = some w from hw).symm.trans view)
      subst w
      obtain ⟨row, hlook, _⟩ := hviewOK.2.2.2.2 m hmasked
      simp only [List.take_length] at hlook
      unfold Model.findRow at hlook
      have hkeyAt : m.actualName ∈ (Model.allRows k.toK.entries).map Model.Row.name :=
        List.mem_map.mpr ⟨row, List.mem_of_find?_eq_some hlook,
          beq_iff_eq.mp (List.find?_some (p := fun (r : Model.Row) => r.name == m.actualName) hlook)⟩
      rw [Model.KM.ownerOf_append_of_mem (new := [entry]) rfl hkeyAt]
      exact rep.views.maskOwners v view m hmasked
    · -- fixedUnrelocated
      intro e hmem ord' hown art row hrow
      rcases List.mem_append.mp hmem with hold | hnew
      · exact rep.views.fixedUnrelocated e hold ord' hown art row hrow
      · cases List.mem_singleton.mp hnew
        cases Option.some.inj (hown.symm.trans rfl)
        exact (hactiveNotArt art).elim
    · -- writerDisplay
      intro w hw hnat h raw cn hrow hmean hown fn hfixed hcopy
      have hweq : w = v := Option.some.inj ((show k.view = some w from hw).symm.trans view)
      subst w
      rcases hfromOld hrow with ⟨hrm, rfl⟩ | hold
      · have hkm : raw.name ∈ installed.val := hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨raw, hrm, rfl⟩)
        obtain ⟨nm0, hdnP⟩ := hnamedPrep raw.name hkm
        have hdnReg : DenotesName registered raw.name cn :=
          ((hdnP.mono hgrowReg).mono hgrowRegOut).functional hmean ▸ (hdnP.mono hgrowReg)
        obtain ⟨d, hco, hsh⟩ := routes.fixedWritten raw.name hkm cn fn hdnReg hfixed hcopy
        exact ⟨d, hcopyCol.symm ▸ hco, hsh.mono hgrowRegOut⟩
      · have hmeanS := hdenOldAtS hold hmean
        rw [Model.KM.ownerOf_append_of_mem (new := [entry]) rfl (holdName (by simp [hold]) hmeanS)] at hown
        obtain ⟨d, hco, hsh⟩ := rep.views.writerDisplay v view hnat h raw cn hold hmeanS hown fn hfixed hcopy
        exact ⟨d, hcopyPos h d hco, hsh.mono hgrowOut⟩
    · -- copyOfInstalled
      intro c d hco
      rcases hcopyNewOut c d hco with hold | ⟨hm, _⟩
      · exact hkeepPres (rep.views.copyOfInstalled c d hold)
      · exact hnewPres hm
    · -- copyOfMintedAgree
      intro c d₁ d₂ h1 h2
      rw [hmintedCol] at h2
      rcases hcopyNewOut c d₁ h1 with hold | ⟨_, hmi | hrecR⟩
      · exact rep.views.copyOfMintedAgree c d₁ d₂ hold h2
      · exact Option.some.inj (Result.ok_injective (hmi.symm.trans h2))
      · obtain ⟨_, _, _, _, _, _, _, _, _, hmiNone, _⟩ := hrecR
        rw [hmiNone] at h2; cases Result.ok_injective h2
    · exact registered_recDisplaySuffix rep inv hdenB screen hnodupRs hlenRs hformRs hctorsRs hnamesVal
        htypesSub hnamedS hpermKeys hrecCells hrecBlks hrawMem habsent hinstSplit routes hgrowReg hownerTrace
        hreadyViews hgrowOut hgrowRegOut hpackedOut horderedOut hmodelFreshOut hcopyCol hcopyKept hcopyNewOut
        hfromOld hinstOld hdenOldAtS
    · exact registered_fixedSupportLocal rep hpermKeys routes hvisOut hgrowOut houtRoot hcopyCol hlocalCol
        hmintedCol hcurrent' hcopyNewOut hnewVis hfromOld hkeepPres hrootNotFixed hdispOldDenS
    · exact registered_fixedSupportCopyOwner (b := b) (sp := sp) (v := v) (rs := rs) rep view hrawMem hgrowOut
        horderedOut hmodelFreshOut hcopyNewOut
  exact ⟨heqPres, hviewsOut⟩

/-- Active-view registration of a checked inductive block (`parse.views.Input.register_installed`)
through the `before → mid → out` split (`mid := { before with env := registered.env }`):
- `before → mid` transports `RepPacked`, `RepMarksM`, `EnvOK`, `RepCaches`, `RepJobs`, `DeclIdentityOK`
  across the `DecoderNameSteps` generated by recursor interning and minted-former recursor `display_name`;
- `mid → out` installs owners, routes, native block records, refreshed context, and `FingerprintsValidFor`
  (via `FingerprintsAgree.of_arenaExtends` + `declaration_identity_of_fresh_keys` + `hbf.2.2.2.2`). -/
private theorem register_checked_inductive_block {s before out : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {v : Model.View}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {sp : List Model.Name} {rs : List Model.Row} {raws : List env.Decl}
    {rows' : U32 → Option env.Decl} {names types : alloc.vec.Vec U32} {nd : Usize}
    (rep : RepM s k g ctr) (inv : Model.KM.Inv k) (view : k.view = some v)
    (hgrowB : ArenasExtend s before)
    (sameViews : before.views = s.views)
    (sameRoot : before.root = s.root) (sameRootView : before.root_view = s.root_view)
    (sameFingerprints : before.fingerprints = s.fingerprints)
    (hdenB : DenotesInductiveBlock s block b)
    (hrowsOf : Model.RowsOf k.toK.entries (.inductive b.params b.types) rs)
    (hnamesCall : declaration.Declaration.names (.Inductive block) = .ok (names, types))
    (fresh : ∀ d ∈ raws, g.rows d.name = none)
    (ordered : List.Forall₂ (DenotesRow before) raws rs)
    (lookup : ∀ h d, rows' h = some d ↔ g.rows h = some d ∨ (d ∈ raws ∧ d.name = h))
    (screen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (hrootDecl : s.root = true → declaration.Input.root_declaration s names.deref true = .ok (.Ok ()))
    (decls : mapLen before.env.decls = .ok nd) (declCount : nd.val = k.effectiveRows.length + rs.length)
    (register : parse.views.Input.register_installed before names.deref types.deref = .ok out)
    (prefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩]))
    (frame :
      let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
      let k' : Model.KM := { k with entries := k.entries ++ [entry] }
      let g' : RepGhost := { g with rows := rows' }
      before.transaction_failed = false ∧ RepPacked before rows' ∧
      PartialShape before.env ∧ EnvOK before.t before.env synthetic.Context.LIVE rows' ∧
      RepMarksM before k' g' ctr ∧ RepCaches before g' ∧ RepJobs before k'.toK g' ∧
      DeclIdentityOK before k'.toK.entries rows') :
    let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
    ArenasExtend s out ∧ EqRoutePreserved s out g.rows ∧
      RepM out { k with entries := k.entries ++ [entry] } { g with rows := rows' } ctr := by
  let entry : Model.MEntry := ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := rows' }
  obtain ⟨healthy, packed, partialShape, live, marks, caches, jobs, identity⟩ := frame
  obtain ⟨ordinal, index, current, moduleAt, mapped, inclusions, imported, nativeClosure, hnativeBlocks⟩ :=
    rep.views.viewMatch.2.2.1 v view
  have beforeActive : before.views.current = some ordinal := sameViews.symm ▸ current
  obtain ⟨hrsPos, _⟩ := inductive_rowsOf_no_quotient_and_nonempty hrowsOf
  obtain ⟨hnamesVal, htypesVal⟩ := Layered.Check.declaration_inductive_names hnamesCall
  have htypesSub : ∀ par ∈ types.val, par ∈ names.val := by
    intro par hpar
    rw [htypesVal] at hpar
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpar
    rw [hnamesVal]
    exact List.mem_flatMap.mpr ⟨t, ht, List.mem_cons_self⟩
  have hnamedS : ∀ h ∈ names.val, ∃ nm, DenotesName s h nm := by
    have hnamesDenS : List.Forall₂ (DenotesName s) names.val
        (b.types.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
      rw [hnamesVal]
      have hgen : ∀ {rawsT : List declaration.Inductive} {bsT : List Model.IndDecl},
          List.Forall₂ (DenotesIndDecl s) rawsT bsT →
          List.Forall₂ (DenotesName s)
            (rawsT.flatMap fun t => t.signature.name :: t.constructors.val.map (·.signature.name))
            (bsT.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
        intro rawsT bsT h
        induction h with
        | nil => exact .nil
        | cons hhd _ ih =>
          simp only [List.flatMap_cons]
          refine .cons hhd.1.1 (Layered.Check.forall₂_append' ?_ ih)
          exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hhd.2.2.1.imp fun _ _ hc => hc.1.1))
      exact hgen hdenB.2
    intro h hm
    obtain ⟨nm, _, hdn⟩ := List.Forall₂.mem_left hnamesDenS hm
    exact ⟨nm, hdn⟩
  have htableRaws : ∀ raw ∈ raws, rows' raw.name = some raw :=
    fun raw hr => (lookup raw.name raw).mpr (.inr ⟨hr, rfl⟩)
  obtain ⟨primKeys, auxKeys, prepared, registered, ready, installed, changed,
    hinstVal, hprepShape, hgrowPrep, hpPrep,
    hfor2Wire, hpermKeys, hnodupKeys, hrecCells, hregRows, hlocalUnch, hrefresh, houtShape, hrecBlks⟩ :=
    inductive_register_installed_trace packed beforeActive
      ⟨hdenB.1, hdenB.2.imp fun _ _ h => ⟨h.1.mono hgrowB, h.2.1, h.2.2.1.imp fun _ _ hc => ⟨hc.1.mono hgrowB, hc.2.1, hc.2.2⟩, h.2.2.2⟩⟩
      hrowsOf ordered htableRaws hnamesCall register
  have hrawMem : ∀ key ∈ installed.val, ∃ d ∈ raws, d.name = key := fun key hm =>
    List.mem_map.mp (hpermKeys.mem_iff.mp hm)
  have habsent : ∀ key ∈ installed.val, g.rows key = none := by
    intro key hm
    obtain ⟨d, hd, hEq⟩ := hrawMem key hm
    exact hEq ▸ fresh d hd
  have hinstSplit : installed.val = names.val ++ (primKeys ++ auxKeys) := by
    rw [hinstVal, List.append_assoc]
  have hprepViews : prepared.views = s.views := (congrArg (·.views) hprepShape).trans sameViews
  have hprepActive : prepared.views.current = some ordinal := hprepViews.symm ▸ current
  have hindTrace := inductive_register_trace rep (hgrowB.trans hgrowPrep) hpPrep hprepViews hprepActive
    htypesSub (hinstSplit ▸ hnodupKeys) (hinstSplit ▸ habsent) hnamedS screen hrecCells (hinstSplit ▸ hregRows)
  have hindTrace' : InductiveRegisteredRows s installed.val prepared registered := hinstSplit.symm ▸ hindTrace
  have hnamedPrep : ∀ h ∈ installed.val, ∃ nm, DenotesName prepared h nm := by
    intro h hm
    obtain ⟨r, _, hdn⟩ := List.Forall₂.mem_left hfor2Wire hm
    exact ⟨r.name, hdn⟩
  have routes := inductive_block_routes rep (hgrowB.trans hgrowPrep) hpPrep hindTrace'
    hprepViews hprepActive hnodupKeys habsent hnamedPrep
  obtain ⟨hgrowReg, hpReg⟩ := RegisterInstalledProof.registerBlockRows_packed hregRows hpPrep
  have hregInput : registered = { prepared with env := registered.env, views := registered.views } :=
    hindTrace'.input
  have hregFromBefore : registered = { before with env := registered.env, views := registered.views } := by
    rw [hregInput, hprepShape]
  have hreadyEnv : ready.env = registered.env := by
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrefresh
      rw [hrefresh]
    | true =>
      simp only [↓reduceIte] at hrefresh
      rw [(refresh_context_progress hrefresh).1]
  have houtEnvReg : out.env = registered.env := (congrArg (·.env) houtShape).trans hreadyEnv
  obtain ⟨_, _, _, _, _, _, _, hdkOut, hnsOut, _, _⟩ := register_installed_blocks register
  have hdkAll : Layered.Check.DeclsKept before.env registered.env := houtEnvReg ▸ hdkOut
  have hnsAll : Layered.Check.ModuleCodec.DecoderNameSteps before.env registered.env := houtEnvReg ▸ hnsOut
  -- Clean `before → mid → out` split with `mid := { before with env := registered.env }`
  let mid : parse.Input := { before with env := registered.env }
  have hmidShape : mid = { before with env := mid.env } := rfl
  obtain ⟨hgrowMid, hpMid⟩ := RegisterInstalledProof.decoderNameSteps_packed hnsAll rfl packed
  obtain ⟨hkeysMid, hcompMid, hjourMid, hwritMid, hngMid, hkeepGetMid⟩ :=
    DisplayNameProof.decoderNameSteps_facts hnsAll packed.keys.keys packed.compactNone marks.journaled
  have hnameMapFlatMid : mid.env.name_map.flat = before.env.name_map.flat :=
    (RegisterInstalledProof.decoderNameSteps_backing hnsAll packed.compactNone).2.2.2.2.1
  have hliveMid : EnvOK mid.t mid.env synthetic.Context.LIVE rows' :=
    DisplayNameProof.envOK_nameStep live hdkAll hnameMapFlatMid hpMid.keys.keys.tables hgrowMid.2.2.2.2.1 hngMid.1
  have hpsMid : PartialShape mid.env := by
    change PartialShape registered.env
    unfold PartialShape
    rw [hdkAll.1]
    exact partialShape
  have hmarksMid : RepMarksM mid k' g' ctr :=
    DisplayNameProof.marks_nameStep marks hgrowMid hmidShape hjourMid
      (fun img himg => RegisterInstalledProof.decoderNameSteps_singleBaseImage (s' := mid) hnsAll packed.compactNone rfl himg)
  obtain ⟨hcachesMid, hjobsMid⟩ :=
    DisplayNameProof.repCaches_jobs_nameStep packed live partialShape caches jobs hmidShape hpMid
      hgrowMid hdkAll hnameMapFlatMid hwritMid hngMid hkeepGetMid
  have hidentMid : DeclIdentityOK mid k'.toK.entries rows' := identity.of_arenasExtend hgrowMid
  -- Now `mid → registered → ready → out` (`env` and `t` are frozen!)
  have hregMidShape : registered = { mid with views := registered.views } := by
    rw [hregFromBefore]
  have hownerTracePrep := Layered.Check.ModuleCodec.owner_registrations_of_block hregRows
  have hownerTrace : Layered.Check.ModuleCodec.OwnerRegistrations installed.val s.views registered.views :=
    hprepViews ▸ hownerTracePrep
  have hownerTraceMid : Layered.Check.ModuleCodec.OwnerRegistrations installed.val mid.views registered.views :=
    (sameViews.symm ▸ hownerTrace)
  have hviewOK := inv.viewOK
  rw [Model.ViewOK.eq_def, view] at hviewOK
  have hself : s.views.includes ordinal ordinal = .ok true :=
    (inclusions ordinal).mpr ⟨index, mapped, moduleAt.symm ▸ hviewOK.2.1⟩
  have hvisReg : ∀ h, registered.views.visible h = s.views.visible h :=
    registered_fresh_block_visibility hownerTrace current hself hnodupKeys
      (fun key hm => rep.views.ownerSupport key (habsent key hm))
  have hvisRegMid : ∀ h, registered.views.visible h = mid.views.visible h :=
    fun h => (hvisReg h).trans (by change _ = before.views.visible h; rw [sameViews])
  have hlocalUnchMid : changed = false → registered.views.«local» = mid.views.«local» := hlocalUnch
  obtain ⟨hcachedReady, hreadyShape, hgenAdv, hctxAdv⟩ :=
    cached_context_of_registration_refresh hcachesMid.cached hregMidShape hlocalUnchMid hvisRegMid hrefresh
  have hreadyViews : ready.views = registered.views := congrArg (·.views) hreadyShape
  have houtViews : out.views = { registered.views with installed_blocks := out.views.installed_blocks } := by
    have h1 := congrArg (·.views) houtShape
    simpa only [hreadyViews] using h1
  have houtEnv : out.env = mid.env := (congrArg (·.env) houtShape).trans (congrArg (·.env) hreadyShape)
  have houtT : out.t = mid.t := (congrArg (·.t) houtShape).trans (congrArg (·.t) hreadyShape)
  have houtCtx : out.context = ready.context := congrArg (·.context) houtShape
  have houtGen : out.generations = ready.generations := congrArg (·.generations) houtShape
  have houtFromMid : out = { mid with views := out.views, context := out.context, generations := out.generations } := by
    refine houtShape.trans ((congrArg (fun st : parse.Input =>
      { st with views := { st.views with installed_blocks := out.views.installed_blocks } }) hreadyShape).trans ?_)
    change { mid with
      views := { registered.views with installed_blocks := out.views.installed_blocks }
      context := ready.context
      generations := ready.generations } = _
    rw [← houtViews, ← houtCtx, ← houtGen]
  have hvisOutReg : ∀ h, out.views.visible h = registered.views.visible h := by
    intro h
    unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes
    have h1 : out.views.current = registered.views.current := congrArg (·.current) houtViews
    have h2 : out.views.owners = registered.views.owners := congrArg (·.owners) houtViews
    have h3 : out.views.closures = registered.views.closures := congrArg (·.closures) houtViews
    simp only [h1, h2, h3]
  have hvisOut : ∀ h, out.views.visible h = s.views.visible h := fun h => (hvisOutReg h).trans (hvisReg h)
  have hcachedOut : CachedContextOK out := by
    have hloc : out.views.«local» = ready.views.«local» := by
      rw [hreadyViews]; exact congrArg (·.«local») houtViews
    exact cached_context_of_same_routes hcachedReady (congrArg (·.env) houtShape) houtCtx
      (by rw [houtGen]) hloc (fun h => by rw [hreadyViews]; exact hvisOutReg h)
  have hgrowMidOut : ArenasExtend mid out := by
    unfold ArenasExtend NamesPrefix
    rw [houtT, houtEnv]
    exact ArenasExtend.refl mid
  have hgrowOut : ArenasExtend s out := (hgrowB.trans hgrowMid).trans hgrowMidOut
  have hgrowBeforeOut : ArenasExtend before out := hgrowMid.trans hgrowMidOut
  have hgrowRegOut : ArenasExtend registered out := by
    unfold ArenasExtend NamesPrefix
    rw [houtT, houtEnv]
    have h1 : registered.t = mid.t := congrArg (·.t) hregMidShape
    have h2 : registered.env = mid.env := congrArg (·.env) hregMidShape
    rw [h1, h2]; exact ArenasExtend.refl mid
  have hpackedOut : RepPacked out rows' := (register_installed_sim packed register).2
  -- Build `RepViews out k' rows'`
  have houtRoot : out.root = s.root := (congrArg (·.root) houtFromMid).trans sameRoot
  have houtRootView : out.root_view = s.root_view := (congrArg (·.root_view) houtFromMid).trans sameRootView
  have houtFp : out.fingerprints = s.fingerprints := (congrArg (·.fingerprints) houtFromMid).trans sameFingerprints
  have horderedOut : List.Forall₂ (DenotesRow out) raws rs := ordered.imp fun _ _ d => d.mono hgrowBeforeOut
  have houtDecls : mapLen out.env.decls = .ok nd := by rw [houtEnv, hdkAll.1]; exact decls
  obtain ⟨heqPres, hviewsOut⟩ :=
    registered_active_views (sp := sp) rep inv view sameViews hdenB hrowsOf hnamesCall fresh lookup screen
      hrootDecl declCount register htypesSub hnamedS hpPrep hfor2Wire hpermKeys hnodupKeys hrecCells hrecBlks
      hrawMem habsent hinstSplit hprepViews hindTrace' hnamedPrep routes hgrowReg hownerTrace hreadyViews
      houtViews hvisOut hgrowOut hgrowRegOut hpackedOut houtRoot houtRootView houtDecls horderedOut
  obtain ⟨_, _, _, _, idsW, baseW, _⟩ := registered_block_columns hownerTrace current
  have hids' : out.views.identities = s.views.identities := (congrArg (·.identities) houtViews).trans idsW
  have hbase' : out.views.base = s.views.base := (congrArg (·.base) houtViews).trans baseW
  have hkeeps : ∀ h raw, g.rows h = some raw → rows' h = some raw := fun h raw hr => (lookup h raw).mpr (.inl hr)
  have hfromOld : ∀ {h raw}, rows' h = some raw → (raw ∈ raws ∧ raw.name = h) ∨ g.rows h = some raw :=
    fun hr => ((lookup _ _).mp hr).symm
  -- Now finish `RepCaches`, `RepMarksM`, `RepJobs`, `DeclIdentityOK`, `RepM` from `mid → out`!
  obtain ⟨_, initSize, _, initOwners, oldCount, oldBound⟩ := rep.views.declarationCounts
  have hroom : initSize.val + installed.val.length ≤ Usize.max := by
    have hfit : nd.val ≤ Usize.max := by
      have := nd.hBounds
      have hUm : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
        simp [Usize.max, Usize.numBits, UScalarTy.numBits]
      omega
    rw [hpermKeys.length_eq, List.length_map, ordered.length_eq]
    omega
  obtain ⟨_, _, _, _, hownerOutside, _⟩ := owner_registrations_count hownerTrace current hnodupKeys
    (fun key hm => rep.views.ownerSupport key (habsent key hm)) initOwners hroom
  have hownerOut : out.views.owners = registered.views.owners := congrArg (·.owners) houtViews
  have hfingerprints : FingerprintsValidFor out out.fingerprints := by
    rw [houtFp]
    apply rep.caches.fingerprints.mono
    apply FingerprintsAgree.of_arenaExtends hgrowOut.2.2.1 hgrowOut.2.2.2.1 hgrowOut.2.2.2.2.2
    exact Layered.Check.declaration_identity_of_fresh_keys hbase' hids'
      (fun h hm => by rw [rep.packed.envRows.map, habsent h hm])
      (fun h hm => rep.views.ownerSupport h (habsent h hm))
      (fun h hout => by
        rw [hpackedOut.envRows.map, rep.packed.envRows.map]
        congr 1
        cases hread : rows' h with
        | none =>
          cases hwas : g.rows h with
          | none => rfl
          | some d => rw [hkeeps h d hwas] at hread; cases hread
        | some d =>
          rcases hfromOld hread with ⟨hrm, rfl⟩ | hold
          · exact (hout (hpermKeys.mem_iff.mpr (List.mem_map.mpr ⟨d, hrm, rfl⟩))).elim
          · exact hold.symm)
      (fun h hout => by rw [hownerOut, hownerOutside h hout])
  have hcachesOut : RepCaches out g' := by
    have hsameFp : out.fingerprints = mid.fingerprints := congrArg (·.fingerprints) houtFromMid
    rw [hsameFp] at hfingerprints
    rw [houtFromMid]
    exact registration_keeps_caches hcachesMid (houtFromMid ▸ hviewsOut) hpMid.keys.keys hpMid.envRows
      (fun h => (hvisOut h).trans (by change _ = before.views.visible h; rw [sameViews]))
      (by simpa only [houtGen] using hgenAdv) (by simpa only [houtCtx] using hctxAdv)
      (houtFromMid ▸ hcachedOut) (houtFromMid ▸ hfingerprints)
  have hmarksNonempty : g'.marks ≠ [] := by
    intro hemp
    have hme : k.marks = [] := by
      have hcnt := rep.marks.model.lenEq
      simpa [Model.KM.toK, show g.marks = [] from hemp] using hcnt
    obtain ⟨m, hm, _⟩ := inv.viewNeedsMark (by simp [view])
    rw [hme] at hm; cases hm
  obtain ⟨_, _, record, _, _, _, hblks, _, _, _, _⟩ := register_installed_blocks register
  have hextBlks : mid.views.installed_blocks.val <+: out.views.installed_blocks.val := by
    change before.views.installed_blocks.val <+: _
    rw [hblks]; cases record <;> simp
  have hmarksOut : RepMarksM out k' g' ctr := by
    have hkept := register_block_keeps_mark_views hmarksMid hmarksNonempty beforeActive hownerTraceMid hextBlks
    rw [houtFromMid, houtViews]
    exact { hkept with }
  have hjobsOut : RepJobs out k'.toK g' :=
    registration_keeps_jobs hjobsMid houtEnv houtT (congrArg (·.jobs) houtFromMid)
      hgrowMidOut (by simpa only [houtGen] using hgenAdv) (by simpa only [houtCtx] using hctxAdv)
  exact ⟨hgrowOut, heqPres,
    { notFailed := ⟨(congrArg (·.transaction_failed) houtFromMid).trans healthy, rep.notFailed.2⟩
      packed := hpackedOut
      partialShape := houtEnv.symm ▸ hpsMid
      live := by rw [houtT, houtEnv]; exact hliveMid
      views := hviewsOut
      marks := hmarksOut
      caches := hcachesOut
      jobs := hjobsOut
      identityOK := hidentMid.of_arenasExtend hgrowMidOut
      prefixSafeRowRefs := by simpa [k', Model.KM.toK] using prefixSafe }⟩

private theorem inductive_names_fresh {s s₁ : parse.Input} {g : RepGhost}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl} {es : List Model.Entry}
    {rs : List Model.Row} {raws : List env.Decl} {names types : alloc.vec.Vec U32}
    (hgrow : ArenasExtend s s₁) (hkeys₁ : NameKeysOK s₁.env)
    (hden : DenotesInductiveBlock s block b)
    (hrowsOf : Model.RowsOf es (.inductive b.params b.types) rs)
    (hfor2 : List.Forall₂ (DenotesRow s₁) raws rs)
    (hfresh : ∀ d ∈ raws, g.rows d.name = none)
    (hnamesCall : declaration.Declaration.names (.Inductive block) = .ok (names, types)) :
    ∀ key ∈ names.val, g.rows key = none := by
  obtain ⟨hnamesVal, _⟩ := Layered.Check.declaration_inductive_names hnamesCall
  obtain ⟨_, _, _, _, hlenRs, hformRs, hctorsRs, _, _⟩ := inductive_rowsOf_structure hrowsOf
  have hnamesDenS : List.Forall₂ (DenotesName s) names.val
      (b.types.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
    rw [hnamesVal]
    have hgen : ∀ {rawsT : List declaration.Inductive} {bsT : List Model.IndDecl},
        List.Forall₂ (DenotesIndDecl s) rawsT bsT →
        List.Forall₂ (DenotesName s)
          (rawsT.flatMap fun t => t.signature.name :: t.constructors.val.map (·.signature.name))
          (bsT.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)) := by
      intro rawsT bsT h
      induction h with
      | nil => exact .nil
      | cons hhd _ ih =>
        simp only [List.flatMap_cons]
        refine .cons hhd.1.1 (Layered.Check.forall₂_append' ?_ ih)
        exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hhd.2.2.1.imp fun _ _ hc => hc.1.1))
    exact hgen hden.2
  intro key hkey
  obtain ⟨nm, hnmMem, hdnS⟩ := List.Forall₂.mem_left hnamesDenS hkey
  obtain ⟨ind, hindMem, hmemInd⟩ := List.mem_flatMap.mp hnmMem
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hindMem
  have hrowIn : ∃ r ∈ rs, r.name = nm := by
    rcases List.mem_cons.mp hmemInd with rfl | hctM
    · obtain ⟨r, hrAt, hnmEq, _⟩ := hformRs ⟨idx, hidx⟩
      have hlt : idx < rs.length := by omega
      have hget : rs[idx]'hlt = r := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hrAt)
      exact ⟨r, hget ▸ List.getElem_mem hlt, hnmEq⟩
    · obtain ⟨c, hcM, rfl⟩ := List.mem_map.mp hctM
      have hicM : (b.types[idx], c) ∈ b.types.flatMap (fun i => i.ctors.map (i, ·)) :=
        List.mem_flatMap.mpr ⟨b.types[idx], List.getElem_mem hidx, List.mem_map.mpr ⟨c, hcM, rfl⟩⟩
      obtain ⟨r, hrMem, hnmEq, _⟩ := List.Forall₂.mem_left hctorsRs hicM
      exact ⟨r, List.mem_of_mem_drop (List.mem_of_mem_take hrMem), hnmEq⟩
  obtain ⟨r, hrMem, hrNm⟩ := hrowIn
  obtain ⟨raw, hrawMem, hrawDen⟩ := List.Forall₂.mem_right hfor2 _ hrMem
  have hkeyEq : key = raw.name := DenotesName.inj hkeys₁ (hdnS.mono hgrow) (hrNm.symm ▸ hrawDen.name)
  exact hkeyEq ▸ hfresh raw hrawMem

/-- Unified generated-run module caller connecting `ModuleDeclare` to `inductive_checked_block_runP`
(`CheckedBlock.lean`), handling refusal (`NeutralFailCore` + `BlockPackedFrame` → `RepMFailed`),
inactive acceptance (`append_inactive_block_views_grow`), and active acceptance
(`register_checked_inductive_block`) with a single `inductive_checked_block_runP` invocation and
exposing `g'.marks = g.marks` on every exit. -/
theorem inductive_add_typed_repM_runP {blake3 : List UInt8 → Model.Digest}
    {s s₁ s₂ s₃ s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {names types : alloc.vec.Vec U32}
    {o : Option InputId} {q : Cursor pureSignature}
    {res r₂ r' : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hnamesCall : declaration.Declaration.names (.Inductive block) = .ok (names, types))
    (hscreen : k.view.isSome → ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (hrootDecl : s.root = true → (∀ key ∈ names.val, g.rows key = none) →
      declaration.Input.root_declaration s names.deref true = .ok (.Ok ()))
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.inductive.add_typed s block) q = .ok (res, s₁))
    (hfin : parse.Input.finish_package s₁ res = .ok (r₂, s₂))
    (hregOk : r₂ = .Ok () → s₂.views.current.isSome → (∀ key ∈ names.val, g.rows key = none) →
      RegisterBacking s₂ →
      parse.views.Input.register_installed s₂ names.deref types.deref = .ok s₃)
    (hregSkip : (r₂ ≠ .Ok () ∨ s₂.views.current = none) → s₃ = s₂)
    (htx : parse.transaction.Input.transaction_result s₃ r₂ = .ok (r', s')) :
    r' = res ∧ ArenasExtend s s' ∧
      ∃ k' g', g'.marks = g.marks ∧
        (r' = .Ok () →
          ∃ d, DenotesDeclaration s (.Inductive block) d ∧
            QuotEqNameM6 k' ∧ EqRoutePreserved s s' g.rows ∧
            Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
            RepM s' k' g' ctr) ∧
        (∀ err, r' = .Err err →
          Model.KM.Step blake3 k (.session (.declare (.inductive 0 List.nil))) .err k' ∧
          k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr) := by
  have hcb := inductive_checked_block_runP (BlockInputNeutral.of_repM hrep hinv) hinv.base hq hrun
  cases res with
  | Err err =>
    obtain ⟨hfail, hpf, _⟩ := hcb.2 err rfl
    obtain ⟨r₂Eq, -, -, -⟩ := finish_package_frame (s₀ := s) (k := k.toK) (g := g) (ctr := ctr) hfin
    subst r₂Eq
    have hs₃ : s₃ = s₂ := hregSkip (.inl (by intro h; cases h))
    subst hs₃
    obtain ⟨hr'Eq, hgrow', g', hmarksEq, hstep, hrepF⟩ :=
      inductive_add_typed_repM_refusal (blake3 := blake3) hrep hfail hpf hfin htx
    exact ⟨hr'Eq, hgrow', { k with failed := true }, g', hmarksEq,
      (fun h => by rw [hr'Eq] at h; cases h),
      (fun err' herr' => by exact ⟨hstep, rfl, hrepF⟩)⟩
  | Ok u =>
    cases u
    obtain ⟨b, sp, rs, raws, rows', hden, hsp, hunp, hfor2, hfresh, htable, hnodup, hrowsOf, hchecks,
      hcone, hsafeRefs, _hmentions, hwitness, hcore, hps, hlive, hcaches, hjobs, hident, _hspk, _hcached,
      hgrow, hbf, hbmr, hbmk, hpf, hcount, _hphys⟩ := hcb.1 rfl
    obtain ⟨r₂Eq, s₂Ok, -, -⟩ := finish_package_frame (s₀ := s) (k := k.toK) (g := g) (ctr := ctr) hfin
    subst r₂Eq
    have hs₂ : s₂ = { s₁ with count := Std.Usize.wrapping_add s₁.count 1#usize } := s₂Ok rfl
    obtain ⟨r'Eq, hs'⟩ := transaction_result_eq htx
    subst r'Eq
    have hs'Eq : s' = s₃ := by simpa only [failOn] using hs'
    have hpacked₁ : RepPacked s₁ rows' := hrep.packed.of_blockPackedFrame hcore hpf hbf
    have hnamesLe : arenaLen s.env.names ≤ arenaLen s₁.env.names := by
      have le := hgrow.2.1.1.length_le
      rwa [arenaVals_length hrep.packed.keys.keys.tables.1, arenaVals_length hcore.keys.tables.1] at le
    have hlevelsLe : arenaLen s.t.u.levels ≤ arenaLen s₁.t.u.levels := by
      have le := hgrow.1.levels.length_le
      rwa [arenaVals_length hrep.packed.terms.phys.levels.mem, arenaVals_length hcore.terms.levels.mem] at le
    obtain ⟨nd, no, hnd, hno, hndEq, hle⟩ := hrep.views.declarationCounts
    have hrawBound : ∀ key ∈ raws.map (·.name), key.val < arenaLen s₁.env.names := by
      intro key hkey
      obtain ⟨raw, hrawMem, rfl⟩ := List.mem_map.mp hkey
      have hhit : rows' raw.name = some raw := (htable raw.name raw).mpr (.inr ⟨hrawMem, rfl⟩)
      exact (hcore.envNames raw.name raw hhit).1
    have hroom : k.effectiveRows.length + raws.length ≤ Usize.max := by
      have h := effectiveRows_room_at_output_names hrep hinv hnamesLe hpacked₁.bounded.names
        hnodup (fun key hkey => let ⟨raw, hrm, hEq⟩ := List.mem_map.mp hkey; hEq ▸ hfresh raw hrm) hrawBound
      simpa only [List.length_map] using h
    obtain ⟨nd', hnd', hnd'Val⟩ := hcount nd hnd (by rw [hndEq]; exact hroom)
    have hlenEq : raws.length = rs.length := hfor2.length_eq
    obtain ⟨_, hnoQuot⟩ := inductive_rowsOf_no_quotient_and_nonempty hrowsOf
    let d : Model.Decl := .inductive b.params b.types
    let entry : Model.MEntry := ⟨⟨d, rs, true, sp⟩, k.view.map (·.module), false⟩
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    let g' : RepGhost := { g with rows := rows' }
    have hnamesFresh : ∀ key ∈ names.val, g.rows key = none :=
      inductive_names_fresh hgrow hcore.keys hden hrowsOf hfor2 hfresh hnamesCall
    have hrootView : k.isRoot = true → k.view.isSome := by
      intro hr
      have hcur := root_declaration_in_module (hrootDecl (hrep.views.rootEq.trans hr) hnamesFresh)
      cases hv : k.view with
      | none => rw [hrep.views.viewMatch.1.mpr hv] at hcur; cases hcur
      | some _ => rfl
    have hviewOK : Model.DeclareViewOK k d sp rs :=
      declareViewOK_of_block_resolution hrep hgrow hrootView hrowsOf hwitness
    have hstep : Model.KM.Step blake3 k (.session (.declare d)) .ok k' :=
      Model.KM.Step.declareNow hrep.notFailed.2 (by simp [Model.Immediate]) hrowsOf hchecks
        (fun np types heq hsafe => by dsimp only [d] at heq; cases heq; exact hcone hsafe) hviewOK
    have hgrow₁ : ArenasExtend s₁ s₂ := by rw [hs₂]; exact ArenasExtend.refl s₁
    have hquot' : QuotEqNameM6 k' := by
      intro e he r hr qk fam eqName hq
      rcases List.mem_append.mp he with hold | hnew
      · exact hquot e hold r hr qk fam eqName hq
      · cases List.mem_singleton.mp hnew
        exact (hnoQuot r hr qk fam eqName hq).elim
    have hprefix' : PrefixSafeRowRefs k'.toK.entries := by
      have htoK : k'.toK.entries = k.toK.entries ++ [entry.toEntry] := by simp [k', Model.KM.toK]
      rw [htoK]
      exact prefixSafeRowRefs_append_inductive hrep.prefixSafeRowRefs hsafeRefs
    have hcounted : RepFieldsEq s₁ s₂ := hs₂.symm ▸ RepFieldsEq.of_count (Std.Usize.wrapping_add s₁.count 1#usize)
    have hpacked₂ : RepPacked s₂ rows' := by
      rw [hs₂]
      refine { hpacked₁ with bounded := { hpacked₁.bounded with }, baseCoherence := ?_ }
      obtain ⟨img, paired, base⟩ := hpacked₁.baseCoherence
      exact ⟨img, paired, fun image equal => let ⟨w⟩ := base image equal; ⟨{ w with }⟩⟩
    have hmarks₂ : RepMarksM s₂ k' g' ctr := by
      rw [hs₂]
      exact { hrep.marks.of_block_frame_accept hgrow hbf hpf hbmr hbmk with }
    have hcaches₂ : RepCaches s₂ g' :=
      hcaches.of_repStep (hs₂.symm ▸ RepStep.of_count (Std.Usize.wrapping_add s₁.count 1#usize))
    have hjobs₂ : RepJobs s₂ k'.toK g' := by
      have htoK : k'.toK = { k.toK with entries := k.toK.entries ++ [entry.toEntry] } := by
        simp [k', Model.KM.toK]
      rw [htoK]; exact hjobs.of_repFields hcounted
    have hident₂ : DeclIdentityOK s₂ k'.toK.entries g'.rows := by
      have htoK : k'.toK.entries = k.toK.entries ++ [entry.toEntry] := by simp [k', Model.KM.toK]
      rw [htoK]; exact hident.of_arenasExtend hgrow₁
    have hviews₂ : s₂.views = s.views := by rw [hs₂]; exact hbf.1
    cases hview : k.view with
    | none =>
      have hidleS : s.views.current = none := hrep.views.viewMatch.1.mpr hview
      have hs₃Eq : s₃ = s₂ := hregSkip (.inr ((congrArg (·.current) hviews₂).trans hidleS))
      have hnonroot : s.root = false := by
        cases hrt : s.root
        · rfl
        · have hv := hrootView (hrep.views.rootEq.symm.trans hrt); rw [hview] at hv; cases hv
      have hnoQuotRaw : ∀ raw ∈ raws, ∀ q fam eq, DenotesKind s₂ raw.kind (.quotient q fam eq) → q ≠ .type →
          DenotesName s₂ raw.name (Model.quotName q) ∧ QuotientCandidate s₂ raw.name raw.name := by
        intro raw hraw q fam eq hdk _
        obtain ⟨r, hrMem, hrDen⟩ := List.Forall₂.mem_left hfor2 hraw
        have hk := (hrDen.mono hgrow₁).kind
        cases hrk : r.kind with
        | quotient q' fam' eq' => exact (hnoQuot r hrMem q' fam' eq' hrk).elim
        | «axiom» | «opaque» | definition _ _ | former _ _ _ _ _ _ _ _ _ | ctor _ _ _ | recursor _ _ _ _ _ _ _ =>
          cases hrawk : raw.kind <;> rw [hrawk] at hdk hk <;> rw [hrk] at hk <;> simp [DenotesKind] at hdk hk
      have hviewsOut : RepViews s₂ k' rows' :=
        append_inactive_block_views_grow hrep.views hrep.packed.envRows (by rw [hs₂]; exact hcore.keys)
          hinv hview hviews₂ (by rw [hs₂]; exact hbf.2.1)
          (hgrow.trans hgrow₁) (by rw [hs₂]; exact hnamesLe) (by rw [hs₂]; exact hlevelsLe)
          hfresh (hfor2.imp fun _ _ hd => hd.mono hgrow₁) hnoQuotRaw htable (by simp [entry, hview]) hnonroot
          ⟨nd', no, by rw [hs₂]; exact hnd', by rw [hviews₂]; exact hno, by rw [hnd'Val, hndEq, hlenEq], by omega⟩
      have hrep' : RepM s₂ k' g' ctr :=
        { notFailed := ⟨by rw [hs₂]; exact hunp, hrep.notFailed.2⟩
          packed := hpacked₂
          partialShape := by rw [hs₂]; exact hps
          live := by rw [hs₂]; exact hlive
          views := hviewsOut
          marks := hmarks₂
          caches := hcaches₂
          jobs := hjobs₂
          identityOK := hident₂
          prefixSafeRowRefs := hprefix' }
      rw [hs'Eq, hs₃Eq]
      exact ⟨rfl, hgrow.trans hgrow₁, k', g', rfl,
        fun _ => ⟨d, hden, hquot', (fun hact => by simp [hidleS] at hact), hstep, hrep'⟩,
        fun _ h => by cases h⟩
    | some v =>
      have hbacking₂ : RegisterBacking s₂ :=
        ⟨hpacked₂.keys.keys.tables.1.base, hpacked₂.keys.keys.tables.2.1.base,
          fun fm hf => (hpacked₂.nameInternFlat.flatOK fm hf).1,
          fun fm hf => (hpacked₂.nameMapFlat.flatOK fm hf).1,
          fun fm hf => (hpacked₂.declsFlat.flatOK fm hf).1,
          hviews₂.symm ▸ hrep.views.copyMapsUnpacked.2,
          hviews₂.symm ▸ hrep.views.copyMapsUnpacked.1,
          hviews₂.symm ▸ hrep.views.localFlatNone,
          hviews₂.symm ▸ hrep.views.viewsBases.2,
          hviews₂.symm ▸ hrep.views.identitiesFlatOK⟩
      obtain ⟨ord, _, hcurS, _⟩ := hrep.views.viewMatch.2.2.1 v hview
      have hregCall : parse.views.Input.register_installed s₂ names.deref types.deref = .ok s₃ :=
        hregOk rfl (by rw [hviews₂, hcurS]; rfl) hnamesFresh hbacking₂
      have hentryEq : entry = ⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩ := by
        simp [entry, d, hview]
      have hk'Eq : k' = { k with entries := k.entries ++ [⟨⟨.inductive b.params b.types, rs, true, sp⟩, some v.module, false⟩] } := by
        simp only [k', hentryEq]
      obtain ⟨hgrowOut, heqPres, hrepOut⟩ :=
        register_checked_inductive_block hrep hinv hview (hgrow.trans hgrow₁) hviews₂
          (by rw [hs₂]; exact hbf.2.1) (by rw [hs₂]; exact hbf.2.2.1) (by rw [hs₂]; exact hbf.2.2.2.2)
          hden hrowsOf hnamesCall hfresh (hfor2.imp fun _ _ d => d.mono hgrow₁) htable
          (hscreen (by simp [hview])) (fun hrt => hrootDecl hrt hnamesFresh) (by rw [hs₂]; exact hnd')
          (by rw [hnd'Val, hndEq, hlenEq]) hregCall
          (by simpa [k', Model.KM.toK, entry, d] using hprefix')
          ⟨by rw [hs₂]; exact hunp, hpacked₂, by rw [hs₂]; exact hps, by rw [hs₂]; exact hlive,
            hk'Eq ▸ hmarks₂, hcaches₂, by rw [← hk'Eq]; exact hjobs₂, by rw [← hk'Eq]; exact hident₂⟩
      rw [hs'Eq]
      exact ⟨rfl, hgrowOut, k', g', rfl,
        fun _ => ⟨d, hden, hquot', heqPres, hstep, hk'Eq.symm ▸ hrepOut⟩,
        fun _ h => by cases h⟩

/-! ## Generated-run `declaration.Input.declare` wrapper and live DAG caller under `RepM` -/

section DeclareRunM6

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Host.Transfer Leap.Statement

private theorem declare_names_any_src {it : core.slice.iter.Iter U32} {ev : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature} {r : Bool × core.slice.iter.Iter U32}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.StdModel.any.i703758602.LeapRefinement.Host.Twin.Bodies.L046_0 it ev).eval
      (Twin.Body.StdModel.any.i703758602.LeapRefinement.Host.Twin.Bodies.L046_0 it ev).entry q = .ok (r, rest)) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool it ev = .ok r := by
  rw [Twin.Body.StdModel.any.i703758602.LeapRefinement.Host.Twin.Bodies.L046_0.eq_body] at h
  have hmain : (∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      AllReplies (LegalReply pureClosures own) q →
      StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
        declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool it ev = .ok r := by
    refine Body.mutual_spec
      (spec := fun (_ : Unit) (x : core.slice.iter.Iter U32 × declaration.Input.declare.closure)
        (q' : Cursor pureSignature) (r' : Bool × core.slice.iter.Iter U32) _ =>
        (∀ fm, (alloc.sync.Arc.deref x.2.decls).flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
        AllReplies (LegalReply pureClosures own) q' →
        StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
          declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool x.1 x.2 = .ok r')
      _ ?_ () (it, ev) q r rest h
    intro _ ⟨it', ev'⟩ _ ih q' r' mid' hrun hdecls' hq'
    dsimp only at hrun hdecls' ⊢
    obtain ⟨⟨item, self_it⟩, ha, hrun⟩ := bind_lift_ok hrun
    unfold StdModel.any
    have ha' : (core.iter.traits.iterator.IteratorSliceIter U32).next it' = .ok (item, self_it) := ha
    rw [ha', bind_ok]
    dsimp only at hrun ⊢
    cases item with
    | none => exact (MBody.evalWith_lift_ok hrun).1
    | some val =>
      obtain ⟨a1, mid1, hcm, hrun⟩ := bind_body_ok hrun
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hcm
      have hq1 := allReplies_suffix (hu1 ▸ hq')
      have hcm' : declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut ev' val = .ok a1 := by
        rw [Twin.Body.Kernel.declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut.eq_body] at hcm
        unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
        obtain ⟨dm, hdm, hcm⟩ := body_bind_lift_ok hcm
        rw [hdm, bind_ok]
        have hdmEq : dm = alloc.sync.Arc.deref ev'.decls := Result.ok_injective hdm |>.symm
        obtain ⟨b, _, hck, hcm⟩ := body_bind_ok hcm
        rw [Twin.Body.Kernel.storage.Map.contains_key.i2632023131.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body] at hck
        unfold storage.Map.contains_key
        obtain ⟨o, _, hg, hck⟩ := body_bind_ok hck
        have hg' := Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl (hdmEq ▸ hdecls') hq' hg
        rw [hg', bind_ok, (body_lift_ok hck).1, bind_ok]
        exact (body_lift_ok hcm).1
      have ha12 : a1.2 = ev' := by
        unfold declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut at hcm'
        obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
        obtain ⟨_, _, hcm'⟩ := bind_eq_ok hcm'
        exact (Prod.mk.inj (Result.ok_injective hcm')).2.symm
      change (declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut ev' val >>=
        fun (keep, p1) => if keep = true then .ok (true, self_it)
          else StdModel.any (core.iter.traits.iterator.IteratorSliceIter U32)
            declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool self_it p1) = .ok r'
      rw [hcm', Aeneas.Std.bind_tc_ok]
      dsimp only
      by_cases hb : a1.1 = true
      · replace hrun := (evalWith_dite_pos hb).symm.trans hrun
        simp only [hb, ↓reduceIte]
        exact (MBody.evalWith_lift_ok hrun).1
      · replace hrun := (evalWith_dite_neg hb).symm.trans hrun
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih () (self_it, a1.2) mid1 r' mid' (MBody.evalWith_call_ok hrun) (ha12 ▸ hdecls') hq1
  exact hmain hdecls hq

private theorem root_declaration_src {s : parse.Input} {names : Slice U32} {fresh : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.declaration.Input.root_declaration s names fresh).eval
      (Twin.Body.Kernel.declaration.Input.root_declaration s names fresh).entry q = .ok (r, rest)) :
    declaration.Input.root_declaration s names fresh = .ok r := by
  rw [Twin.Body.Kernel.declaration.Input.root_declaration.eq_body] at h
  unfold declaration.Input.root_declaration
  obtain ⟨inMod, hinMod, h⟩ := body_bind_lift_ok h
  rw [hinMod, bind_ok]
  by_cases hm : inMod = true
  · replace h := (body_dite_pos hm).symm.trans h
    simp only [hm, ↓reduceIte]
    by_cases hf : fresh = true
    · replace h := (body_dite_pos hf).symm.trans h
      simp only [hf, ↓reduceIte]
      obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
      rw [hit, bind_ok]
      obtain ⟨⟨foundVal, foundIt⟩, mid1, hfind, h⟩ := body_bind_ok h
      obtain ⟨u1, hu1⟩ := body_prefix _ _ hfind
      have hq1 := allReplies_suffix (hu1 ▸ hq)
      have hfind' : core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.find
          declaration.Input.root_declaration.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared0U32Bool it s =
            .ok (foundVal, foundIt) :=
        Leap.Host.Transfer.StdModel.find.i4241392998_src hnames hq hfind
      rw [hfind', bind_ok]
      dsimp only at h
      simp only [Aeneas.Std.uncurry_apply_pair]
      cases foundVal with
      | none => exact (body_lift_ok h).1
      | some val =>
        dsimp only
        obtain ⟨na, hna, h⟩ := body_bind_lift_ok h
        obtain ⟨idx, hidx, h⟩ := body_bind_lift_ok h
        obtain ⟨arg, _, hget, h⟩ := body_bind_ok h
        have hnaEq : na = s.env.names := (Result.ok_injective hna).symm
        rw [hna, bind_ok, hidx, bind_ok,
          DeclareTransfer.names_index_L000_5_src (hnaEq ▸ hnames) hq1 hget, bind_ok]
        exact (body_lift_ok h).1
    · replace h := (body_dite_neg hf).symm.trans h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact (body_lift_ok h).1
  · replace h := (body_dite_neg hm).symm.trans h
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact (body_lift_ok h).1

private theorem moduleViews_register_src {mv : parse.views.ModuleViews} {n display : U32}
    {ev : env.Environment} {own : Option InputId} {q rest : Cursor pureSignature}
    {r : Bool × parse.views.ModuleViews}
    (hdecls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.ModuleViews.register mv n display ev).eval
      (Twin.Body.Kernel.parse.views.ModuleViews.register mv n display ev).entry q = .ok (r, rest)) :
    parse.views.ModuleViews.register mv n display ev = .ok r := by
  rw [Twin.Body.Kernel.parse.views.ModuleViews.register.eq_body] at h
  unfold parse.views.ModuleViews.register
  cases hcur : mv.current with
  | none =>
    rw [hcur] at h
    exact (body_lift_ok h).1
  | some cur =>
    rw [hcur] at h
    dsimp only
    obtain ⟨idx, hidx, h⟩ := body_bind_lift_ok h
    rw [hidx, bind_ok]
    obtain ⟨idOpt, mid1, hid, h⟩ := body_bind_ok h
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hid
    have hq1 := allReplies_suffix (hu1 ▸ hq)
    rw [baseIndex_panic_OptionArcStr hq hid, bind_ok]
    obtain ⟨_, hmass, h⟩ := body_bind_lift_ok h
    rw [hmass, bind_ok]
    obtain ⟨⟨i1, row⟩, hnr, h⟩ := body_bind_lift_ok h
    rw [hnr, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨om, hom, h⟩ := body_bind_lift_ok h
    rw [hom, bind_ok]
    by_cases hsame : display = n
    · replace h := (body_dite_pos hsame).symm.trans h
      simp only [hsame, ↓reduceIte]
      obtain ⟨coOpt, mid2, hco, h⟩ := body_bind_ok h
      obtain ⟨u2, hu2⟩ := body_prefix _ _ hco
      have hq2 := allReplies_suffix (hu2 ▸ hq1)
      have hco' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq1 hco
      rw [hsame] at hco'
      rw [hco', bind_ok]
      cases coOpt with
      | none => exact (body_lift_ok h).1
      | some copies =>
        dsimp only
        obtain ⟨c1, hc1, h⟩ := body_bind_lift_ok h
        obtain ⟨b1, hb1, h⟩ := body_bind_lift_ok h
        rw [hc1, bind_ok, hb1, bind_ok]
        by_cases hcont : b1 = true
        · replace h := (body_dite_pos hcont).symm.trans h
          simp only [hcont, ↓reduceIte]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hcont).symm.trans h
          simp only [hcont, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c2, hc2, h⟩ := body_bind_lift_ok h
          rw [hc2, bind_ok]
          obtain ⟨m', _, hm', h⟩ := body_bind_ok h
          have hm'' := Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32 hq2 hm'
          rw [hsame] at hm''
          rw [hm'', bind_ok]
          exact (body_lift_ok h).1
    · replace h := (body_dite_neg hsame).symm.trans h
      simp only [hsame, ↓reduceIte]
      obtain ⟨coOpt, mid2, hco, h⟩ := body_bind_ok h
      obtain ⟨u2, hu2⟩ := body_prefix _ _ hco
      have hq2 := allReplies_suffix (hu2 ▸ hq1)
      have hco' := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 hq1 hco
      rw [hco', bind_ok]
      obtain ⟨⟨repB, copies⟩, mid3, hprep, h⟩ := body_bind_ok h
      obtain ⟨u3, hu3⟩ := body_prefix _ _ hprep
      have hq3 := allReplies_suffix (hu3 ▸ hq2)
      have hprep_ok : ∀ (mprep : Result (storage.Base U32 × alloc.vec.Vec U32))
          (kcont : storage.Base U32 × alloc.vec.Vec U32 → Result (Bool × parse.views.ModuleViews)),
          mprep = .ok (repB, copies) → kcont (repB, copies) = .ok r → (mprep >>= kcont) = .ok r := by
        intro mprep kcont hm hk; rw [hm, Aeneas.Std.bind_tc_ok, hk]
      refine hprep_ok _ _ ?_ ?_
      · cases coOpt with
        | some copies1 => exact (body_lift_ok hprep).1
        | none =>
          dsimp only
          obtain ⟨b2, hb2, hprep⟩ := body_bind_lift_ok hprep
          obtain ⟨dm, hdm, hprep⟩ := body_bind_lift_ok hprep
          have hdmEq : dm = alloc.sync.Arc.deref ev.decls := (Result.ok_injective hdm).symm
          obtain ⟨b3, _, hb3, hprep⟩ := body_bind_ok hprep
          rw [hb2, bind_ok, hdm, bind_ok,
            DeclareTransfer.decls_contains_key_L000_7_src (hdmEq ▸ hdecls) hq2 hb3, bind_ok]
          exact (body_lift_ok hprep).1
      · simp only [Aeneas.Std.uncurry_apply_pair]
        obtain ⟨c1, hc1, h⟩ := body_bind_lift_ok h
        rw [hc1, bind_ok]
        obtain ⟨m, mid4, hm, h⟩ := body_bind_ok h
        obtain ⟨u4, hu4⟩ := body_prefix _ _ hm
        have hq4 := allReplies_suffix (hu4 ▸ hq3)
        rw [Leap.Host.Accessors.mapInsert_U32_Vec_EqU32_CloneU32_PairU32VecU32 hq3 hm, bind_ok]
        obtain ⟨m1, mid5, hm1, h⟩ := body_bind_ok h
        obtain ⟨u5, hu5⟩ := body_prefix _ _ hm1
        have hq5 := allReplies_suffix (hu5 ▸ hq4)
        rw [Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32 hq4 hm1, bind_ok]
        obtain ⟨o2, mid6, ho2, h⟩ := body_bind_ok h
        obtain ⟨u6, hu6⟩ := body_prefix _ _ ho2
        have hq6 := allReplies_suffix (hu6 ▸ hq5)
        rw [Leap.Host.Accessors.mapGet_U32_EqU32_Blanket_PairU32U32 hq5 ho2, bind_ok]
        obtain ⟨b2, hb2, h⟩ := body_bind_lift_ok h
        rw [hb2, bind_ok]
        by_cases hchg : b2 = true
        · replace h := (body_dite_pos hchg).symm.trans h
          simp only [hchg, ↓reduceIte]
          obtain ⟨m2, _, hm2, h⟩ := body_bind_ok h
          rw [Leap.Host.Accessors.mapInsert_U32_EqU32_CloneU32_PairU32U32 hq6 hm2, bind_ok]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg hchg).symm.trans h
          simp only [hchg, Bool.false_eq_true, ↓reduceIte]
          exact (body_lift_ok h).1

private theorem RegisterBacking.of_str_name {s : parse.Input} {ev' : env.Environment}
    {pre r : U32} {part : Str} (hb : RegisterBacking s)
    (hcall : env.Environment.str_name s.env pre part = .ok (r, ev')) :
    RegisterBacking { s with env := ev' } := by
  have hnb := str_name_backing hcall
  obtain ⟨h1, h2, h3, h4⟩ := nameBacking_reads hnb hb.names hb.keys hb.intern hb.nameMap
  have hdeclsEq : ev'.decls = s.env.decls :=
    (Layered.Check.ModuleCodec.str_name_decl_frame hcall).1
  exact ⟨h1, h2, h3, h4, hdeclsEq.symm ▸ hb.decls, hb.copyOf, hb.minted, hb.localNone, hb.closures, hb.identities⟩

private theorem register_installed_loop0_src {types : Slice U32} {s : parse.Input}
    {inst : alloc.vec.Vec U32} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : parse.Input × alloc.vec.Vec U32 × Usize}
    (hb : RegisterBacking s) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.Input.register_installed_loop0 types s inst i).eval
      (Twin.Body.Kernel.parse.views.Input.register_installed_loop0 types s inst i).entry q = .ok (r, rest)) :
    parse.views.Input.register_installed_loop0 types s inst i = .ok r ∧ RegisterBacking r.1 := by
  rw [Twin.Body.Kernel.parse.views.Input.register_installed_loop0.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : Slice U32 × parse.Input × alloc.vec.Vec U32 × Usize)
      (q' : Cursor pureSignature) (r' : parse.Input × alloc.vec.Vec U32 × Usize) _ =>
      RegisterBacking x.2.1 → AllReplies (LegalReply pureClosures own) q' →
      parse.views.Input.register_installed_loop0 x.1 x.2.1 x.2.2.1 x.2.2.2 = .ok r' ∧ RegisterBacking r'.1)
    _ ?_ () (types, s, inst, i) q r rest h hb hq
  intro _ ⟨ts, s0, inst0, j⟩ _ ih q' r' mid' hrun hb0 hq0
  dsimp only at hrun hb0 ⊢
  rw [parse.views.Input.register_installed_loop0]
  by_cases hlt : j < ts.len
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨par, hpar, hrun⟩ := bind_lift_ok hrun
    obtain ⟨⟨k, ev'⟩, mid1, hstr, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hstr
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    have hstr' := env.Environment.str_name_src hb0.names hb0.keys hb0.intern hb0.nameMap hq0 hstr
    obtain ⟨inst1, hinst1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨j1, hj1, hrun⟩ := bind_lift_ok hrun
    rw [hpar, bind_ok, hstr', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hinst1, bind_ok, hj1, bind_ok]
    exact ih () (ts, { s0 with env := ev' }, inst1, j1) mid1 r' mid' (MBody.evalWith_call_ok hrun)
      (hb0.of_str_name hstr') hq1
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    have heq := (MBody.evalWith_lift_ok hrun).1
    cases Result.ok_injective heq
    exact ⟨rfl, hb0⟩

private theorem register_installed_loop1_src {s : parse.Input} {inst : alloc.vec.Vec U32}
    {i1 : Usize} {f f1 : U32} {nested k : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : parse.Input × alloc.vec.Vec U32}
    (hb : RegisterBacking s) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.Input.register_installed_loop1 s inst i1 f f1 nested k).eval
      (Twin.Body.Kernel.parse.views.Input.register_installed_loop1 s inst i1 f f1 nested k).entry q = .ok (r, rest)) :
    parse.views.Input.register_installed_loop1 s inst i1 f f1 nested k = .ok r ∧ RegisterBacking r.1 := by
  rw [Twin.Body.Kernel.parse.views.Input.register_installed_loop1.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : parse.Input × alloc.vec.Vec U32 × Usize × U32 × U32 × Usize × Usize)
      (q' : Cursor pureSignature) (r' : parse.Input × alloc.vec.Vec U32) _ =>
      RegisterBacking x.1 → AllReplies (LegalReply pureClosures own) q' →
      parse.views.Input.register_installed_loop1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = .ok r' ∧
        RegisterBacking r'.1)
    _ ?_ () (s, inst, i1, f, f1, nested, k) q r rest h hb hq
  intro _ ⟨s0, inst0, i1', f', f1', nest', k0⟩ _ ih q' r' mid' hrun hb0 hq0
  dsimp only at hrun hb0 ⊢
  rw [parse.views.Input.register_installed_loop1]
  by_cases hlt : k0 < nest'
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨k1, hk1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨suf, hsuf, hrun⟩ := bind_lift_ok hrun
    obtain ⟨i2, hi2, hrun⟩ := bind_lift_ok hrun
    obtain ⟨suf1, hsuf1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨st, hst, hrun⟩ := bind_lift_ok hrun
    obtain ⟨⟨nm, ev'⟩, mid1, hstr, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hstr
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    have hstr' := env.Environment.str_name_src hb0.names hb0.keys hb0.intern hb0.nameMap hq0 hstr
    obtain ⟨inst1, hinst1, hrun⟩ := bind_lift_ok hrun
    rw [hk1, bind_ok, hsuf, bind_ok, hi2, bind_ok, hsuf1, bind_ok, hst, bind_ok, hstr', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hinst1, bind_ok]
    exact ih () ({ s0 with env := ev' }, inst1, i1', f', f1', nest', k1) mid1 r' mid'
      (MBody.evalWith_call_ok hrun) (hb0.of_str_name hstr') hq1
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    have heq := (MBody.evalWith_lift_ok hrun).1
    cases Result.ok_injective heq
    exact ⟨rfl, hb0⟩

private theorem register_installed_loop2_src {s : parse.Input} {inst : alloc.vec.Vec U32}
    {chg : Bool} {i : Usize} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : parse.Input × Bool}
    (hb : RegisterBacking s) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.Input.register_installed_loop2 s inst chg i).eval
      (Twin.Body.Kernel.parse.views.Input.register_installed_loop2 s inst chg i).entry q = .ok (r, rest)) :
    parse.views.Input.register_installed_loop2 s inst chg i = .ok r ∧ RegisterBacking r.1 := by
  rw [Twin.Body.Kernel.parse.views.Input.register_installed_loop2.eq_body] at h
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (x : parse.Input × alloc.vec.Vec U32 × Bool × Usize)
      (q' : Cursor pureSignature) (r' : parse.Input × Bool) _ =>
      RegisterBacking x.1 → AllReplies (LegalReply pureClosures own) q' →
      parse.views.Input.register_installed_loop2 x.1 x.2.1 x.2.2.1 x.2.2.2 = .ok r' ∧ RegisterBacking r'.1)
    _ ?_ () (s, inst, chg, i) q r rest h hb hq
  intro _ ⟨s0, inst0, chg0, j⟩ _ ih q' r' mid' hrun hb0 hq0
  dsimp only at hrun hb0 ⊢
  rw [parse.views.Input.register_installed_loop2]
  by_cases hlt : j < inst0.len
  · replace hrun := (evalWith_dite_pos hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    obtain ⟨n, hn, hrun⟩ := bind_lift_ok hrun
    obtain ⟨j1, hj1, hrun⟩ := bind_lift_ok hrun
    obtain ⟨⟨disp, s1⟩, mid1, hdisp, hrun⟩ := bind_body_ok hrun
    obtain ⟨u1, hu1⟩ := body_prefix _ _ hdisp
    have hq1 := allReplies_suffix (hu1 ▸ hq0)
    have ⟨hdisp', hb1⟩ : parse.views.Input.display_name s0 n = .ok (disp, s1) ∧ RegisterBacking s1 := by
      rw [Twin.Body.Kernel.parse.views.Input.display_name.eq_body] at hdisp
      unfold parse.views.Input.display_name
      obtain ⟨copyLen, copyLenEq, hdisp⟩ := body_bind_lift_ok hdisp
      rw [copyLenEq, bind_ok]
      by_cases copyEmpty : copyLen = 0#usize
      · replace hdisp := (body_dite_pos copyEmpty).symm.trans hdisp
        simp only [copyEmpty, ↓reduceIte]
        obtain ⟨mintLen, mintLenEq, hdisp⟩ := body_bind_lift_ok hdisp
        rw [mintLenEq, bind_ok]
        by_cases mintEmpty : mintLen = 0#usize
        · replace hdisp := (body_dite_pos mintEmpty).symm.trans hdisp
          simp only [mintEmpty, ↓reduceIte]
          have heq := (body_lift_ok hdisp).1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective heq)
          exact ⟨rfl, hb0⟩
        · replace hdisp := (body_dite_neg mintEmpty).symm.trans hdisp
          simp only [mintEmpty, ↓reduceIte]
          obtain ⟨hsrc, hnb, hvw⟩ := parse.views.Input.display_replay
            hb0.names hb0.keys hb0.intern hb0.nameMap hq0 hdisp
          obtain ⟨hn', hk', hi', hm'⟩ := nameBacking_reads hnb hb0.names hb0.keys hb0.intern hb0.nameMap
          have hdeclsEq : s1.env.decls = s0.env.decls :=
            (Layered.Check.ModuleCodec.display_name_frame (by
              unfold parse.views.Input.display_name
              rw [copyLenEq, bind_ok, ite_eq_left copyEmpty, mintLenEq, bind_ok, ite_eq_right mintEmpty]
              exact hsrc)).1.1.1
          exact ⟨hsrc, ⟨hn', hk', hi', hm', hdeclsEq.symm ▸ hb0.decls,
            hvw.symm ▸ hb0.copyOf, hvw.symm ▸ hb0.minted, hvw.symm ▸ hb0.localNone,
            hvw.symm ▸ hb0.closures, hvw.symm ▸ hb0.identities⟩⟩
      · replace hdisp := (body_dite_neg copyEmpty).symm.trans hdisp
        simp only [copyEmpty, ↓reduceIte]
        obtain ⟨hsrc, hnb, hvw⟩ := parse.views.Input.display_replay
          hb0.names hb0.keys hb0.intern hb0.nameMap hq0 hdisp
        obtain ⟨hn', hk', hi', hm'⟩ := nameBacking_reads hnb hb0.names hb0.keys hb0.intern hb0.nameMap
        have hdeclsEq : s1.env.decls = s0.env.decls :=
          (Layered.Check.ModuleCodec.display_name_frame (by
            unfold parse.views.Input.display_name
            rw [copyLenEq, bind_ok, ite_eq_right copyEmpty]
            exact hsrc)).1.1.1
        exact ⟨hsrc, ⟨hn', hk', hi', hm', hdeclsEq.symm ▸ hb0.decls,
          hvw.symm ▸ hb0.copyOf, hvw.symm ▸ hb0.minted, hvw.symm ▸ hb0.localNone,
          hvw.symm ▸ hb0.closures, hvw.symm ▸ hb0.identities⟩⟩
    obtain ⟨⟨b, mv⟩, mid2, hreg, hrun⟩ := bind_body_ok hrun
    obtain ⟨u2, hu2⟩ := body_prefix _ _ hreg
    have hq2 := allReplies_suffix (hu2 ▸ hq1)
    have hreg' := moduleViews_register_src hb1.decls hq1 hreg
    have hb2 : RegisterBacking { s1 with views := mv } := by
      have hflat : mv.copy_of.flat = none ∧ mv.minted.flat = none ∧ mv.«local».flat = none ∧
          mv.closures = s1.views.closures ∧ mv.identities = s1.views.identities := by
        cases hcur : s1.views.current with
        | none =>
          unfold parse.views.ModuleViews.register at hreg'
          rw [hcur] at hreg'
          have hmvEq : mv = s1.views := (Prod.mk.inj (Result.ok_injective hreg')).2.symm
          rw [hmvEq]
          exact ⟨hb1.copyOf, hb1.minted, hb1.localNone, rfl, rfl⟩
        | some ord =>
          have hw := register_active_view_writes hcur hreg'
          have hco : mv.copy_of.flat = none := by
            rcases hw.1 with ⟨heq, _⟩ | ⟨_, hins⟩
            · exact (congrArg (·.flat) heq).trans hb1.copyOf
            · exact (map_insert_flat hins).trans hb1.copyOf
          have hlo : mv.«local».flat = none := by
            have hloc := hw.2.2.2.1
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hloc
              exact (congrArg (·.flat) hloc).trans hb1.localNone
            | true =>
              simp only [↓reduceIte] at hloc
              exact (map_insert_flat hloc).trans hb1.localNone
          have hclo : mv.closures = s1.views.closures :=
            congrArg Prod.fst (Layered.Check.ModuleCodec.register_view_fields hreg').2
          exact ⟨hco, (congrArg (·.flat) hw.2.2.2.2.1).trans hb1.minted, hlo, hclo, hw.2.2.2.2.2.2.2.1⟩
      exact ⟨hb1.names, hb1.keys, hb1.intern, hb1.nameMap, hb1.decls,
        hflat.1, hflat.2.1, hflat.2.2.1, hflat.2.2.2.1.symm ▸ hb1.closures, hflat.2.2.2.2.symm ▸ hb1.identities⟩
    rw [hn, bind_ok, hj1, bind_ok, hdisp', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hreg', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact ih () ({ s1 with views := mv }, inst0, chg0 || b, j1) mid2 r' mid' (MBody.evalWith_call_ok hrun) hb2 hq2
  · replace hrun := (evalWith_dite_neg hlt).symm.trans hrun
    simp only [hlt, ↓reduceIte]
    have heq := (MBody.evalWith_lift_ok hrun).1
    cases Result.ok_injective heq
    exact ⟨rfl, hb0⟩

private theorem register_installed_src {s out : parse.Input} {names types : Slice U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hb : RegisterBacking s) (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Twin.Body.Kernel.parse.views.Input.register_installed s names types).eval
      (Twin.Body.Kernel.parse.views.Input.register_installed s names types).entry q = .ok (out, rest)) :
    parse.views.Input.register_installed s names types = .ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.register_installed.eq_body] at h
  unfold parse.views.Input.register_installed
  obtain ⟨inst0, hinst0, h⟩ := body_bind_lift_ok h
  rw [hinst0, bind_ok]
  obtain ⟨⟨s1, inst1, idx1⟩, mid1, hl0, h⟩ := body_bind_ok h
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hl0
  have hq1 := allReplies_suffix (hu1 ▸ hq)
  obtain ⟨hl0', hb1⟩ := register_installed_loop0_src hb hq hl0
  rw [hl0', bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨firstOpt, hfirst, h⟩ := body_bind_lift_ok h
  rw [hfirst, bind_ok]
  obtain ⟨⟨s2, inst2⟩, mid2, hl1, h⟩ := body_bind_ok h
  obtain ⟨u2, hu2⟩ := body_prefix _ _ hl1
  have hq2 := allReplies_suffix (hu2 ▸ hq1)
  have hbind_hl1 : ∀ (m : Result (parse.Input × alloc.vec.Vec U32))
      (kcont : parse.Input × alloc.vec.Vec U32 → Result parse.Input),
      (m = Result.ok (s2, inst2) ∧ RegisterBacking s2) →
      (RegisterBacking s2 → kcont (s2, inst2) = Result.ok out) → (m >>= kcont) = Result.ok out := by
    intro m kcont hm hk; rw [hm.1, Aeneas.Std.bind_tc_ok, hk hm.2]
  refine hbind_hl1 _ _ ?_ ?_
  · cases firstOpt with
    | none =>
      dsimp only
      obtain ⟨hs2Eq, hinst2Eq⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hl1).1)
      rw [← hs2Eq, ← hinst2Eq]
      exact ⟨rfl, hb1⟩
    | some first =>
      dsimp only
      obtain ⟨rget, mid1b, hget, hl1⟩ := body_bind_ok hl1
      obtain ⟨u1b, hu1b⟩ := body_prefix _ _ hget
      have hq1b := allReplies_suffix (hu1b ▸ hq1)
      cases rget with
      | Err _ => exact (vis_not_ok (body_lift_ok hl1).1).elim
      | Ok d =>
        have hgetOk : env.Environment.get s1.env first = Result.ok (.Ok d) := by
          rw [Twin.Body.Kernel.env.Environment.get.eq_body] at hget
          unfold env.Environment.get
          obtain ⟨o, _, hgo, hget⟩ := body_bind_ok hget
          rw [env.Environment.get_opt_src hb1.decls hq1 hgo, bind_ok]
          cases o with
          | none =>
            obtain ⟨_, _, _, hget⟩ := body_bind_ok hget
            cases Result.ok_injective (body_lift_ok hget).1
          | some d' =>
            simpa only [core.option.Option.ok_or_else] using (body_lift_ok hget).1
        rw [hgetOk, bind_ok]
        dsimp only at hl1 ⊢
        cases hk : d.kind with
        | Inductive _ _ _ _ _ nested _ _ _ =>
          rw [hk] at hl1; dsimp only at hl1
          exact register_installed_loop1_src hb1 hq1b hl1
        | Axiom | Definition _ _ | Opaque | Constructor _ _ _ | Recursor _ _ _ _ _ _ _ | Quot _ =>
          rw [hk] at hl1; dsimp only at hl1
          exact (vis_not_ok (body_lift_ok hl1).1).elim
  · intro hb2
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨s3, chg⟩, mid3, hl2, h⟩ := body_bind_ok h
    obtain ⟨u3, hu3⟩ := body_prefix _ _ hl2
    have hq3 := allReplies_suffix (hu3 ▸ hq2)
    obtain ⟨hl2', hb3⟩ := register_installed_loop2_src hb2 hq2 hl2
    rw [hl2', bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨s4, mid4, href, h⟩ := body_bind_ok h
    obtain ⟨u4, hu4⟩ := body_prefix _ _ href
    have hq4 := allReplies_suffix (hu4 ▸ hq3)
    have ⟨href', hid4⟩ : (if chg = true then parse.views.Input.refresh_context s3 false else .ok s3) = .ok s4 ∧
        FlatBaseOK core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord s4.views.identities := by
      by_cases hc : chg = true
      · replace href := (body_dite_pos hc).symm.trans href
        simp only [hc, ↓reduceIte]
        have hrefSrc := parse.views.Input.refresh_context_src
          (fun m hm => by cases Result.ok_injective hm; exact hb3.nameMap)
          (fun m hm => by cases Result.ok_injective hm; exact hb3.decls)
          (fun _ _ => hb3.closures) hq3 href
        have hvEq : s4.views = s3.views := congrArg (·.views) (refresh_context_progress hrefSrc).1
        exact ⟨hrefSrc, by rw [hvEq]; exact hb3.identities⟩
      · replace href := (body_dite_neg hc).symm.trans href
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have heq := (body_lift_ok href).1
        cases Result.ok_injective heq
        exact ⟨rfl, hb3.identities⟩
    rw [href', bind_ok]
    obtain ⟨b, _, hrec, h⟩ := body_bind_ok h
    have hrec' : core.option.Option.is_some_and
        parse.views.Input.register_installed.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        s4.views.current s4.views.identities = .ok b := by
      unfold core.option.Option.is_some_and
      cases hcur : s4.views.current with
      | none =>
        rw [hcur] at hrec; dsimp only at hrec
        exact (body_lift_ok hrec).1
      | some cur =>
        rw [hcur] at hrec; dsimp only at hrec
        exact Leap.Host.Transfer.parse.views.Input.register_installed.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once_src
          hid4 hq4 hrec
    rw [hrec', bind_ok]
    exact (body_lift_ok h).1

/-- Failed-input refusal for `Twin.Body.Kernel.declaration.Input.declare`: when
`s.transaction_failed = true`, `transaction_ready` returns `.Err _` immediately without mutation. -/
theorem failedDeclareRun {s s' : parse.Input} {raw : declaration.Declaration}
    {q rest : Cursor pureSignature}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfail : s.transaction_failed = true)
    (hrun : (Twin.Body.Kernel.declaration.Input.declare s raw).eval
      (Twin.Body.Kernel.declaration.Input.declare s raw).entry q = .ok ((r, s'), rest)) :
    (∃ err, r = .Err err) ∧ s' = s := by
  rw [Twin.Body.Kernel.declaration.Input.declare.eq_body] at hrun
  obtain ⟨ready, hready, hrun⟩ := body_bind_lift_ok hrun
  unfold parse.transaction.Input.transaction_ready at hready
  simp only [hfail, ↓reduceIte] at hready
  obtain ⟨e, he, hready⟩ := bind_eq_ok hready
  cases Result.ok_injective hready
  obtain ⟨heq, _⟩ := body_lift_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective heq)
  exact ⟨⟨e, rfl⟩, rfl⟩

/-- Unpacks `Twin.Body.Kernel.declaration.Input.declare` under `RepM` (including active views and
import roots) into either an early unpoisoned/poisoned refusal or an execution of `declare_inner`
followed by conditional `register_installed` and `transaction_result`. -/
theorem declare_wrapper_repM_P {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare s raw) q = .ok (r, s')) :
    (∃ err, r = .Err err ∧ (s' = s ∨ s' = { s with transaction_failed := true })) ∨
    ∃ (names types : alloc.vec.Vec U32) (taken : Bool)
      (answer : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (s₁ s₂ : parse.Input) (pre q₁ : Cursor pureSignature),
      declaration.Declaration.names raw = .ok (names, types) ∧
      (taken = false ↔ ∀ key ∈ names.val, g.rows key = none) ∧
      (s.root = true → declaration.Input.root_declaration s names.deref (!taken) = .ok (.Ok ())) ∧
      (∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ())) ∧
      q = pre ++ q₁ ∧
      bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q₁ = .ok (answer, s₁) ∧
      (answer = .Ok () → taken = false → s₁.views.current.isSome →
        RegisterBacking s₁ →
        parse.views.Input.register_installed s₁ names.deref types.deref = .ok s₂) ∧
      ((answer ≠ .Ok () ∨ taken = true ∨ s₁.views.current = none) → s₂ = s₁) ∧
      parse.transaction.Input.transaction_result s₂ answer = .ok (r, s') := by
  have ready : parse.transaction.Input.transaction_ready s = .ok (.Ok ()) := by
    simp [parse.transaction.Input.transaction_ready, hrep.notFailed.1]
  obtain ⟨rest, h⟩ := of_bodyAt hrun
  rw [Twin.Body.Kernel.declaration.Input.declare.eq_body] at h
  obtain ⟨_, eq, h⟩ := body_bind_lift_ok h
  rw [ready] at eq; cases Result.ok_injective eq
  obtain ⟨⟨names, types⟩, hnames, h⟩ := body_bind_lift_ok h
  obtain ⟨it, hit, h⟩ := body_bind_lift_ok h
  obtain ⟨⟨taken, itEnd⟩, mid1, hany, h⟩ := body_bind_ok h
  obtain ⟨u1, hu1⟩ := body_prefix _ _ hany
  have hq1 := allReplies_suffix (hu1 ▸ hq)
  have hany' := declare_names_any_src (fun fm hf => (hrep.packed.declsFlat.flatOK fm hf).1) hq hany
  have htakenIff : taken = false ↔ ∀ key ∈ names.val, g.rows key = none := by
    let pred := declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool
    have hlookup : ∀ (key : U32) (b : Bool) (st : declaration.Input.declare.closure),
        pred.call_mut s.env key = .ok (b, st) →
        st = s.env ∧ ∃ row, lookupDeclInMap s.env.decls key = .ok row ∧ b = row.isSome := by
      intro key b st call
      unfold pred declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool
        declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut
        env.Environment.impl.decls at call
      simp only [alloc.sync.Arc.deref, bind_ok] at call
      obtain ⟨pres, htest, call⟩ := bind_eq_ok call
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
      unfold storage.Map.contains_key at htest
      obtain ⟨row, hgot, htest⟩ := bind_eq_ok htest
      exact ⟨rfl, row, hgot, (Result.ok_injective htest).symm⟩
    have hrest := slice_iter_rest hit
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at hany'
    cases taken with
    | false =>
      refine ⟨fun _ key hmem => ?_, fun _ => rfl⟩
      have hall := any_false (pred := pred)
        (Q := fun key => lookupDeclInMap s.env.decls key = .ok none)
        (p0 := (s.env : declaration.Input.declare.closure)) slice_pops
        (fun key b st call => by
          obtain ⟨same, row, hgot, htest⟩ := hlookup key b st call
          refine ⟨same, fun hno => ?_⟩
          rw [hno] at htest
          cases row with
          | none => exact hgot
          | some _ => cases htest)
        _ _ itEnd hany' rfl
      have hnone := hall key (by simpa only [hrest] using hmem)
      rw [hrep.packed.envRows.map] at hnone
      exact Result.ok_injective hnone
    | true =>
      refine ⟨(fun h => by cases h), fun habsent => ?_⟩
      obtain ⟨key, hmem, hocc⟩ := any_true (pred := pred)
        (Q := fun key => lookupDeclInMap s.env.decls key ≠ .ok none)
        (p0 := (s.env : declaration.Input.declare.closure)) slice_pops
        (fun key b st call => by
          obtain ⟨same, row, hgot, htest⟩ := hlookup key b st call
          refine ⟨same, fun hyes hno => ?_⟩
          cases Result.ok_injective (hgot.symm.trans hno)
          exact Bool.noConfusion (hyes.symm.trans htest))
        _ _ itEnd hany' rfl
      have hnone : lookupDeclInMap s.env.decls key = .ok none := by
        rw [hrep.packed.envRows.map, habsent key (by simpa only [hrest] using hmem)]
      exact (hocc hnone).elim
  obtain ⟨isRt, hisRt, h⟩ := body_bind_lift_ok h
  have hisRtEq : isRt = s.root := (Result.ok_injective hisRt).symm
  subst isRt
  obtain ⟨gate, mid2, hgate, h⟩ := body_bind_ok h
  obtain ⟨u2, hu2⟩ := body_prefix _ _ hgate
  have hq2 := allReplies_suffix (hu2 ▸ hq1)
  cases gate with
  | inr stopped =>
    obtain ⟨eq, _⟩ := body_lift_ok h
    have hstop : stopped = (r, s') := Result.ok_injective eq
    by_cases hrt : s.root = true
    · replace hgate := (body_dite_pos hrt).symm.trans hgate
      obtain ⟨r1, _, _, hgate⟩ := body_bind_ok hgate
      cases r1 with
      | Ok _ => cases (Sum.inl_ne_inr (Result.ok_injective (body_lift_ok hgate).1))
      | Err err =>
        have hsr := Sum.inr.inj (Result.ok_injective (body_lift_ok hgate).1)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hsr.trans hstop)
        exact .inl ⟨err, rfl, .inl rfl⟩
    · replace hgate := (body_dite_neg hrt).symm.trans hgate
      cases (Sum.inl_ne_inr (Result.ok_injective (body_lift_ok hgate).1))
  | inl _ =>
    have hrootOk : s.root = true → declaration.Input.root_declaration s names.deref (!taken) = .ok (.Ok ()) := by
      intro hrt
      replace hgate := (body_dite_pos hrt).symm.trans hgate
      obtain ⟨r1, _, hrtRun, hgate⟩ := body_bind_ok hgate
      have hrtSrc := root_declaration_src hrep.packed.keys.keys.tables.1.base hq1 hrtRun
      cases r1 with
      | Ok u => cases u; exact hrtSrc
      | Err _ => cases (Sum.inr_ne_inl (Result.ok_injective (body_lift_ok hgate).1))
    obtain ⟨screen, mid3, hscrRun, h⟩ := body_bind_ok h
    obtain ⟨u3, hu3⟩ := body_prefix _ _ hscrRun
    have hq3 := allReplies_suffix (hu3 ▸ hq2)
    have hscrSrc := DeclareTransfer.screen_copy_names_src
      hrep.packed.keys.keys.tables.1.base hrep.packed.keys.keys.tables.2.1.base
      hq2 hscrRun
    obtain ⟨⟨answer, outC⟩, mid4, hdisp, h⟩ := body_bind_ok h
    obtain ⟨u4, hu4⟩ := body_prefix _ _ hdisp
    have hq4 := allReplies_suffix (hu4 ▸ hq3)
    obtain ⟨isOk, hisOk, h⟩ := body_bind_lift_ok h
    have hfinish : ∀ err, answer = .Err err → outC.2.2.1 = s →
        r = .Err err ∧ s' = { s with transaction_failed := true } := by
      intro err hans hsEq
      subst hans
      have hisOkF : isOk = false := (Result.ok_injective hisOk).symm
      subst hisOkF
      replace h := (body_dite_neg Bool.false_ne_true).symm.trans h
      have htr : parse.transaction.Input.transaction_result outC.2.2.1 (.Err err) = .ok (r, s') :=
        (body_lift_ok h).1
      rw [hsEq] at htr
      obtain ⟨rfl, hs'⟩ := transaction_result_eq htr
      exact ⟨rfl, by simpa only [failOn] using hs'⟩
    cases screen with
    | Err err =>
      erw [Twin.Body.Kernel.core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1.eq_body] at hdisp
      obtain ⟨_, eq, hdisp⟩ := body_bind_lift_ok hdisp
      cases Result.ok_injective eq
      obtain ⟨eq, _⟩ := body_lift_ok hdisp
      obtain ⟨hans, houtC⟩ := Prod.mk.inj (Result.ok_injective eq)
      have hsEq : outC.2.2.1 = s := by rw [← houtC]
      obtain ⟨rfl, hs'⟩ := hfinish err hans.symm hsEq
      exact .inl ⟨err, rfl, .inr hs'⟩
    | Ok u =>
      cases u
      have hscrMem : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()) :=
        fun key hk => screen_copy_members hscrSrc key (by simpa only [Layered.Check.vec_deref_val] using hk)
      rcases declare_dispatch_runP hdisp with ⟨err, hans, hsEq⟩ | ⟨preD, q₁, hq3Eq, hinner⟩
      · obtain ⟨rfl, hs'⟩ := hfinish err hans hsEq
        exact .inl ⟨err, rfl, .inr hs'⟩
      · have hqEq : q = (u1 ++ u2 ++ u3 ++ preD) ++ q₁ := by
          rw [hu1, hu2, hu3, hq3Eq]; simp only [List.append_assoc]
        cases answer with
        | Err err =>
          have hisOkF : isOk = false := (Result.ok_injective hisOk).symm
          subst hisOkF
          replace h := (body_dite_neg Bool.false_ne_true).symm.trans h
          have htr : parse.transaction.Input.transaction_result outC.2.2.1 (.Err err) = .ok (r, s') :=
            (body_lift_ok h).1
          exact .inr ⟨names, types, taken, .Err err, outC.2.2.1, outC.2.2.1,
            u1 ++ u2 ++ u3 ++ preD, q₁, hnames, htakenIff, hrootOk, hscrMem, hqEq, hinner,
            (fun h => by cases h), (fun _ => rfl), htr⟩
        | Ok u =>
          cases u
          have hisOkT : isOk = true := (Result.ok_injective hisOk).symm
          subst hisOkT
          replace h := (body_dite_pos (show (true : Bool) = true from rfl)).symm.trans h
          cases taken with
          | true =>
            replace h := (body_dite_neg (by decide : ¬ (!(true : Bool)) = true)).symm.trans h
            have htr : parse.transaction.Input.transaction_result outC.2.2.1 (.Ok ()) = .ok (r, s') :=
              (body_lift_ok h).1
            exact .inr ⟨names, types, true, .Ok (), outC.2.2.1, outC.2.2.1,
              u1 ++ u2 ++ u3 ++ preD, q₁, hnames, htakenIff, hrootOk, hscrMem, hqEq, hinner,
              (fun _ h => by cases h), (fun _ => rfl), htr⟩
          | false =>
            replace h := (body_dite_pos (show (!(false : Bool)) = true from rfl)).symm.trans h
            obtain ⟨inMod, hinMod, h⟩ := body_bind_lift_ok h
            have hinModEq : inMod = outC.2.2.1.views.current.isSome := by
              unfold parse.views.Input.in_module core.option.Option.is_some at hinMod
              cases hcur : outC.2.2.1.views.current <;> simp [hcur] at hinMod ⊢ <;>
                exact hinMod
            cases hcur : outC.2.2.1.views.current with
            | none =>
              have hinModF : inMod = false := by rw [hinModEq, hcur]; rfl
              subst hinModF
              replace h := (body_dite_neg Bool.false_ne_true).symm.trans h
              have htr : parse.transaction.Input.transaction_result outC.2.2.1 (.Ok ()) = .ok (r, s') :=
                (body_lift_ok h).1
              exact .inr ⟨names, types, false, .Ok (), outC.2.2.1, outC.2.2.1,
                u1 ++ u2 ++ u3 ++ preD, q₁, hnames, htakenIff, hrootOk, hscrMem, hqEq, hinner,
                (fun _ _ hcur' => by simp [hcur] at hcur'), (fun _ => rfl), htr⟩
            | some ord =>
              have hinModT : inMod = true := by rw [hinModEq, hcur]; rfl
              subst hinModT
              replace h := (body_dite_pos (show (true : Bool) = true from rfl)).symm.trans h
              obtain ⟨s₂, _, hregRun, h⟩ := body_bind_ok h
              have htr : parse.transaction.Input.transaction_result s₂ (.Ok ()) = .ok (r, s') :=
                (body_lift_ok h).1
              exact .inr ⟨names, types, false, .Ok (), outC.2.2.1, s₂,
                u1 ++ u2 ++ u3 ++ preD, q₁, hnames, htakenIff, hrootOk, hscrMem, hqEq, hinner,
                (fun _ _ _ hb₁ => register_installed_src hb₁ hq4 hregRun),
                (fun hskip => by rcases hskip with hne | htk | hnone <;> [exact (hne rfl).elim; cases htk; simp [hcur] at hnone]),
                htr⟩

private noncomputable def flaggedValuePhase (s : parse.Input) (row : env.Decl) (val : Option U32) :
    Body pureSignature ((parse.Input × env.Kind × Option U32) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)) :=
  Option.casesOn val (Body.lift (.ok (.inl (s, row.kind, none)))) fun value =>
    (Body.lift (installValueKind row)).bind fun kind =>
    (Body.lift (if kind.2 = true then
        Result.ok (Array.make 1#usize (List.cons (row.name, row.params.len) List.nil)).to_slice
      else Result.ok (Std.Array.empty (U32 × Usize)).to_slice)).bind fun scope =>
    (Twin.Body.Kernel.parse.Input.check_uninterpreted_expr s value row.params.deref scope (!row.unsafe_)).bind fun checked =>
    (core.result.Result.casesOn (motive := fun _ => Body pureSignature
        (core.result.Result Unit (error_ast.Error error.Diagnostic))) checked.1
      (fun okValue => Body.lift (.ok (.Ok okValue)))
      (fun diagnostic =>
        (Twin.Body.Kernel.parse.Input.install.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic.call_once
          (checked.2, row.name, value) diagnostic).bind fun err => Body.lift (.ok (.Err err)))).bind fun result =>
    Body.lift (match result with
      | .Ok _ => .ok (.inl (checked.2, kind.1, some value))
      | .Err _ => .ok (.inr (result, checked.2)))

private theorem flagged_value_phase {s sUnTy : parse.Input} {row : env.Decl} {val : Option U32}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {o : Option InputId}
    {mid6a mid6 : Cursor pureSignature} {phase}
    (hrep : RepM s k g ctr) (hspTy : SPOnly sUnTy s)
    (hq6a : AllReplies (LegalReply pureClosures o) mid6a)
    (hphaseRun : (flaggedValuePhase sUnTy row val).eval (flaggedValuePhase sUnTy row val).entry mid6a =
      .ok (phase, mid6)) :
    (∃ e a, phase = .inr (.Err e, a) ∧ SPOnly a s) ∨
                     ∃ a k1, phase = .inl (a, k1, val) ∧ k1 = row.kind ∧ SPOnly a s ∧
                       (match val with
                        | none => a = sUnTy
                        | some v => ∃ b2 scope,
                            (match row.kind with
                              | .Axiom => Result.ok (env.Kind.Axiom, false)
                              | .Definition _ _ => Result.ok (row.kind, true)
                              | .Opaque => Result.ok (env.Kind.Opaque, false)
                              | _ => Result.ok (row.kind, false)) = .ok (k1, b2) ∧
                            (if b2 = true then Result.ok (Array.to_slice (Array.make 1#usize (List.cons (row.name, alloc.vec.Vec.len row.params) List.nil)))
                              else Result.ok (Array.to_slice (Std.Array.empty (U32 × Usize)))) = .ok scope ∧
                            parse.Input.check_uninterpreted_expr sUnTy v (alloc.vec.Vec.deref row.params) scope (!row.unsafe_) =
                              .ok (.Ok (), a)) := by
  have hp := hrep.packed
  have hwf := hp.terms.phys.store.terms.store
  have hlev := hp.terms.phys.levels.mem
  have hnm := hp.keys.keys.tables.1
  have hnmM : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hf => (hp.nameMapFlat.flatOK fm hf).1
  have hdcM : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hf => (hp.declsFlat.flatOK fm hf).1
  have hlc : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun _ _ _ fm hf => by rw [hrep.views.localFlatNone] at hf; cases hf
  have hcl : ∀ current, s.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures :=
    fun _ _ => hrep.views.viewsBases.2
  unfold flaggedValuePhase installValueKind at hphaseRun
  cases val with
  | none =>
    exact .inr ⟨sUnTy, row.kind, (Result.ok_injective (body_lift_ok hphaseRun).1).symm, rfl, hspTy, rfl⟩
  | some v =>
    obtain ⟨⟨k0, b2⟩, hk0Run, hphaseRun⟩ := body_bind_lift_ok hphaseRun
    have hk0Eq : k0 = row.kind := by
      cases hk : row.kind <;> simp only [hk] at hk0Run <;>
        exact (Prod.mk.inj (Result.ok_injective hk0Run)).1.symm
    obtain ⟨scope, hscRun, hphaseRun⟩ := body_bind_lift_ok hphaseRun
    obtain ⟨⟨rUnVal, sUnVal⟩, _, hUnValRun, hphaseRun⟩ := body_bind_ok hphaseRun
    obtain ⟨spTy, hspTyEq⟩ := hspTy
    have hUnValSrc : parse.Input.check_uninterpreted_expr sUnTy v
        (alloc.vec.Vec.deref row.params) scope (!row.unsafe_) = .ok (rUnVal, sUnVal) :=
      Leap.Host.Transfer.parse.Input.check_uninterpreted_expr_src
        (by rw [hspTyEq]; exact hwf) (by rw [hspTyEq]; exact hlev)
        (by rw [hspTyEq]; exact hnm) (by rw [hspTyEq]; exact hnmM)
        (by rw [hspTyEq]; exact hdcM)
        (by rw [hspTyEq]; exact hcl) hq6a hUnValRun
    have hspVal : SPOnly sUnVal s :=
      (check_uninterpreted_expr_sp hUnValSrc).trans ⟨spTy, hspTyEq⟩
    cases rUnVal with
    | Err _ =>
      dsimp only at hphaseRun
      obtain ⟨rMap2, _, hmapRun2, hphaseRun⟩ := body_bind_ok hphaseRun
      obtain ⟨e, _, _, hmapRun2⟩ := body_bind_ok hmapRun2
      have hrMapEq : rMap2 = .Err e := (Result.ok_injective (body_lift_ok hmapRun2).1).symm
      subst hrMapEq
      exact .inl ⟨e, sUnVal, (Result.ok_injective (body_lift_ok hphaseRun).1).symm, hspVal⟩
    | Ok uUnVal =>
      cases uUnVal
      dsimp only at hphaseRun
      obtain ⟨rMap2, hmapLift2, hphaseRun⟩ := body_bind_lift_ok hphaseRun
      cases Result.ok_injective hmapLift2
      exact .inr ⟨sUnVal, k0, (Result.ok_injective (body_lift_ok hphaseRun).1).symm, hk0Eq, hspVal,
        b2, scope, hk0Run, hscRun, hUnValSrc⟩


/-- Replay a flagged (`unsafe_ = true ∨ partial = true`, `fp = false`) single-constant
`Twin.Body.Kernel.parse.Input.install` under `RepM`:
- every refusal exit leaves `SPOnly s₁ s`;
- every accepting exit reproduces the source call `parse.Input.install s row val isThm false = .ok (.Ok (), s₁)`. -/
private theorem install_flagged_packed_run {s s₁ : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {row : env.Decl} {val : Option U32} {isThm : Bool}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {answer : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr)
    (hflag : row.unsafe_ = true ∨ row.partial = true)
    (hidNone : row.identity = none)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : (Twin.Body.Kernel.parse.Input.install s row val isThm false).eval
      (Twin.Body.Kernel.parse.Input.install s row val isThm false).entry q = .ok ((answer, s₁), rest)) :
    (∀ err, answer = .Err err → SPOnly s₁ s) ∧
    (answer = .Ok () → parse.Input.install s row val isThm false = .ok (.Ok (), s₁)) := by
  have hp := hrep.packed
  have hwf := hp.terms.phys.store.terms.store
  have hlev := hp.terms.phys.levels.mem
  have hnm := hp.keys.keys.tables.1
  have hky := hp.keys.keys.tables.2.1
  have hnmM : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hf => (hp.nameMapFlat.flatOK fm hf).1
  have hdcM : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hf => (hp.declsFlat.flatOK fm hf).1
  have hlc : ∀ len, storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash s.views.«local» = .ok len → len ≠ 0#usize →
      ∀ fm, s.views.«local».flat = some fm →
        FlatBaseOK PairU32U32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun _ _ _ fm hf => by rw [hrep.views.localFlatNone] at hf; cases hf
  have hcl : ∀ current, s.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures :=
    fun _ _ => hrep.views.viewsBases.2
  have hRefSP : ∀ {a : parse.Input} {e : error_ast.Error error.Diagnostic},
      SPOnly a s → answer = .Err e → s₁ = a →
      (∀ err, answer = .Err err → SPOnly s₁ s) ∧
      (answer = .Ok () → parse.Input.install s row val isThm false = .ok (.Ok (), s₁)) := by
    intro a e hsp hans hs1
    refine ⟨fun _ _ => hs1 ▸ hsp, fun h => by rw [hans] at h; cases h⟩
  rw [Twin.Body.Kernel.parse.Input.install.eq_body] at hrun
  obtain ⟨rScr, mid1, hscrRun, hrun⟩ := body_bind_ok hrun
  have hscrSrc := Leap.Host.Transfer.parse.views.Input.reject_copy_name_src hky.base hnm.base
    hq hscrRun
  obtain ⟨_, hpre1⟩ := body_prefix _ _ hscrRun
  have hq1 := allReplies_suffix (hpre1 ▸ hq)
  cases rScr with
  | Err e =>
    obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
    exact hRefSP (SPOnly.refl s) hans.symm hs1.symm
  | Ok uScr =>
    cases uScr
    obtain ⟨bRoot, mid2, hrootRun, hrun⟩ := body_bind_ok hrun
    have hrootSrc := Leap.Host.Transfer.env.Environment.has_root_src hky hq1 hrootRun
    obtain ⟨_, hpre2⟩ := body_prefix _ _ hrootRun
    have hq2 := allReplies_suffix (hpre2 ▸ hq1)
    by_cases hbRoot : bRoot = true
    · subst hbRoot
      replace hrun := (body_dite_pos rfl).symm.trans hrun
      obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
      have hok := (body_lift_ok hrun).1
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨e, _, hok⟩ := bind_eq_ok hok
      obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective hok)
      exact hRefSP (SPOnly.refl s) hans.symm hs1.symm
    · have hbRootF : bRoot = false := Bool.eq_false_iff.mpr hbRoot
      subst hbRootF
      replace hrun := (body_dite_neg Bool.false_ne_true).symm.trans hrun
      obtain ⟨bTaken, mid3, htakenRun, hrun⟩ := body_bind_ok hrun
      have htakenSrc := Leap.Host.Transfer.env.Environment.taken_src hdcM hky.base hq2 htakenRun
      obtain ⟨_, hpre3⟩ := body_prefix _ _ htakenRun
      have hq3 := allReplies_suffix (hpre3 ▸ hq2)
      by_cases hbTaken : bTaken = true
      · subst hbTaken
        replace hrun := (body_dite_pos rfl).symm.trans hrun
        obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
        have hok := (body_lift_ok hrun).1
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        obtain ⟨_, _, hok⟩ := bind_eq_ok hok
        obtain ⟨e, _, hok⟩ := bind_eq_ok hok
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective hok)
        exact hRefSP (SPOnly.refl s) hans.symm hs1.symm
      · have hbTakenF : bTaken = false := Bool.eq_false_iff.mpr hbTaken
        subst hbTakenF
        replace hrun := (body_dite_neg Bool.false_ne_true).symm.trans hrun
        obtain ⟨rTyCl, mid4, htyClRun, hrun⟩ := body_bind_ok hrun
        have htyClSrc := Leap.Host.Transfer.parse.Input.check_closed_src hnm hwf.packed hq3 htyClRun
        obtain ⟨_, hpre4⟩ := body_prefix _ _ htyClRun
        have hq4 := allReplies_suffix (hpre4 ▸ hq3)
        cases rTyCl with
        | Err e =>
          obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
          exact hRefSP (SPOnly.refl s) hans.symm hs1.symm
        | Ok uTyCl =>
          cases uTyCl
          obtain ⟨vChk, mid5, hvChkRun, hrun⟩ := body_bind_ok hrun
          obtain ⟨_, hpre5⟩ := body_prefix _ _ hvChkRun
          have hq5 := allReplies_suffix (hpre5 ▸ hq4)
          have hvStep : (∃ e, vChk = .inr (.Err e, s)) ∨
              (vChk = .inl val ∧ ∀ v, val = some v → parse.Input.check_closed s row.name v = .ok (.Ok ())) := by
            cases val with
            | none =>
              exact .inr ⟨(Result.ok_injective (body_lift_ok hvChkRun).1).symm, fun _ h => by cases h⟩
            | some v =>
              obtain ⟨rv, _, hvClRun, hvChkRun⟩ := body_bind_ok hvChkRun
              have hvClSrc := Leap.Host.Transfer.parse.Input.check_closed_src hnm hwf.packed hq4 hvClRun
              cases rv with
              | Err e => exact .inl ⟨e, (Result.ok_injective (body_lift_ok hvChkRun).1).symm⟩
              | Ok uv =>
                cases uv
                exact .inr ⟨(Result.ok_injective (body_lift_ok hvChkRun).1).symm,
                  fun w hw => Option.some.inj hw ▸ hvClSrc⟩
          rcases hvStep with ⟨e, hvEq⟩ | ⟨hvEq, hvClSrc⟩
          · rw [hvEq] at hrun
            obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
            exact hRefSP (SPOnly.refl s) hans.symm hs1.symm
          · rw [hvEq] at hrun
            obtain ⟨flagged, hflLift, hrun⟩ := body_bind_lift_ok hrun
            have hflTrue : flagged = true := by
              rcases hflag with hu | hp'
              · rw [hu] at hflLift; simp only [↓reduceIte] at hflLift; exact (Result.ok_injective hflLift).symm
              · cases hu : row.unsafe_ <;> simp only [hu, hp', ↓reduceIte, Bool.false_eq_true] at hflLift <;>
                  exact (Result.ok_injective hflLift).symm
            subst hflTrue
            obtain ⟨phase, mid6, hphaseRun, hrun⟩ := body_bind_ok hrun
            obtain ⟨_, hpre6⟩ := body_prefix _ _ hphaseRun
            have hq6 := allReplies_suffix (hpre6 ▸ hq5)
            replace hphaseRun := (body_dite_pos (show (true : Bool) = true from rfl)).symm.trans hphaseRun
            obtain ⟨sEmpty, hsEmpty, hphaseRun⟩ := body_bind_lift_ok hphaseRun
            obtain ⟨⟨rUnTy, sUnTy⟩, mid6a, hUnTyRun, hphaseRun⟩ := body_bind_ok hphaseRun
            have hUnTySrc := Leap.Host.Transfer.parse.Input.check_uninterpreted_expr_src
              hwf hlev hnm hnmM hdcM hcl hq5 hUnTyRun
            have hspTy : SPOnly sUnTy s := check_uninterpreted_expr_sp hUnTySrc
            obtain ⟨_, hpre6a⟩ := body_prefix _ _ hUnTyRun
            have hq6a := allReplies_suffix (hpre6a ▸ hq5)
            cases rUnTy with
            | Err _ =>
              obtain ⟨rMap, _, hmapRun, hphaseRun⟩ := body_bind_ok hphaseRun
              obtain ⟨e, _, _, hmapRun⟩ := body_bind_ok hmapRun
              have hrMapEq : rMap = .Err e := (Result.ok_injective (body_lift_ok hmapRun).1).symm
              subst hrMapEq
              have hphEq : phase = .inr (.Err e, sUnTy) := (Result.ok_injective (body_lift_ok hphaseRun).1).symm
              rw [hphEq] at hrun
              obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
              exact hRefSP hspTy hans.symm hs1.symm
            | Ok uUnTy =>
              cases uUnTy
              dsimp only at hphaseRun
              obtain ⟨rMap, hmapLift, hphaseRun⟩ := body_bind_lift_ok hphaseRun
              cases Result.ok_injective hmapLift
              have hphaseRes := flagged_value_phase (val := val) (row := row) hrep hspTy hq6a hphaseRun
              rcases hphaseRes with ⟨e, a, hphEq, hspA⟩ | ⟨a, k1, hphEq, hk1Eq, hspA, hvMatch⟩
              · rw [hphEq] at hrun
                obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                exact hRefSP hspA hans.symm hs1.symm
              · subst hk1Eq
                rw [hphEq] at hrun
                dsimp only at hrun
                obtain ⟨isOp, hisOp, hrun⟩ := body_bind_lift_ok hrun
                obtain ⟨sId, mid7, hidRun, hrun⟩ := body_bind_ok hrun
                obtain ⟨_, hpre7⟩ := body_prefix _ _ hidRun
                have hq7 := allReplies_suffix (hpre7 ▸ hq6)
                have hidStep : ∃ id', sId = .inl (a, id') ∧
                    ((if isOp = true then
                        if core.option.Option.is_none row.identity = true then do
                          let v3 ← core.option.Option.expect val (toStr "opaque body")
                          Result.ok (Sum.inl (a, some (alloc.sync.Arc.new (.Body v3 isThm))))
                        else Result.ok (Sum.inl (a, row.identity))
                      else Result.ok (Sum.inl (a, row.identity))) :
                      Result (Sum (parse.Input × Option (alloc.sync.Arc env.Identity))
                        (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input))) =
                      .ok (.inl (a, id')) := by
                  by_cases hop : isOp = true
                  · subst hop
                    replace hidRun := (body_dite_pos rfl).symm.trans hidRun
                    have hnoneT : core.option.Option.is_none row.identity = true := by rw [hidNone]; rfl
                    replace hidRun := (body_dite_pos hnoneT).symm.trans hidRun
                    obtain ⟨v3, hv3, hidRun⟩ := body_bind_lift_ok hidRun
                    obtain ⟨s3, _, hs3Run, hidRun⟩ := body_bind_ok hidRun
                    replace hs3Run := (body_dite_neg Bool.false_ne_true).symm.trans hs3Run
                    have hs3Eq : s3 = .inl (a, .Body v3 isThm) := (Result.ok_injective (body_lift_ok hs3Run).1).symm
                    rw [hs3Eq] at hidRun
                    have hfin := (body_lift_ok hidRun).1
                    dsimp only [lift, Aeneas.Std.uncurry, Function.uncurry] at hfin
                    simp only [bind_ok] at hfin
                    refine ⟨some (alloc.sync.Arc.new (.Body v3 isThm)), (Result.ok_injective hfin).symm, ?_⟩
                    simp only [hnoneT, ↓reduceIte, hv3, bind_ok]
                  · have hopF : isOp = false := Bool.eq_false_iff.mpr hop
                    subst hopF
                    replace hidRun := (body_dite_neg Bool.false_ne_true).symm.trans hidRun
                    refine ⟨row.identity, (Result.ok_injective (body_lift_ok hidRun).1).symm, ?_⟩
                    simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨id', hsIdEq, hidSrc⟩ := hidStep
                rw [hsIdEq] at hrun
                dsimp only at hrun
                obtain ⟨cap, hcapRun, hrun⟩ := body_bind_lift_ok hrun
                have hcapEq : cap = a.context := by
                  simpa [parse.views.Input.context, alloc.sync.Arc.clone, lift, bind_ok] using
                    (Result.ok_injective hcapRun).symm
                subst hcapEq
                obtain ⟨ctx, hctxRun, hrun⟩ := body_bind_lift_ok hrun
                have hctxEq : ctx = a.context := (Result.ok_injective hctxRun).symm
                subst hctxEq
                obtain ⟨⟨vVal, tVal⟩, mid8, hvalRun, hrun⟩ := body_bind_ok hrun
                obtain ⟨spA, hspAEq⟩ := hspA
                have hvalSrc : parse.validate_signature a.t a.env a.context { row with identity := id' } =
                    .ok (vVal, tVal) :=
                  Leap.Host.Transfer.parse.validate_signature_noncomputing_src (.inl hflag)
                    (by rw [hspAEq]; exact hnm) hq7 hvalRun
                have htValEq : tVal = a.t := by
                  unfold parse.validate_signature at hvalSrc
                  obtain ⟨cp, hcp, hvalSrc⟩ := bind_eq_ok hvalSrc
                  obtain ⟨⟨vv, tt⟩, hbv, hvalSrc⟩ := bind_eq_ok hvalSrc
                  have htt := Leap.Host.Transfer.builtins.validate_plain_terms (.inl hflag) hbv
                  subst htt
                  simp only [Aeneas.Std.uncurry_apply_pair] at hvalSrc
                  rw [hcp, bind_ok] at hvalSrc
                  obtain ⟨ch, hch, hvalSrc⟩ := bind_eq_ok hvalSrc
                  have hchF : ch = false := by
                    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
                      term.TermsCheckpoint.Insts.CoreCmpPartialEqTermsCheckpoint.eq,
                      scope_backend.StorageCheckpoint.Insts.CoreCmpPartialEqStorageCheckpoint.eq, bind_ok] at hch
                    exact hch
                  subst hchF
                  simp only [Bool.false_eq_true, ↓reduceIte] at hvalSrc
                  exact (Prod.mk.inj (Result.ok_injective hvalSrc)).2.symm
                cases vVal with
                | Err e =>
                  obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                  have hspOut : SPOnly s₁ s := ⟨spA, by rw [← hs1, htValEq, hspAEq]⟩
                  exact hRefSP hspOut hans.symm rfl
                | Ok uVal =>
                  cases uVal
                  dsimp only at hrun
                  obtain ⟨_, hpre8⟩ := body_prefix _ _ hvalRun
                  have hq8 := allReplies_suffix (hpre8 ▸ hq7)
                  replace hrun := (body_dite_pos (show (true : Bool) = true from rfl)).symm.trans hrun
                  obtain ⟨⟨rIns, sIns⟩, _, hinsRun, hrun⟩ := body_bind_ok hrun
                  have hprepEq : ({ a with t := tVal } : parse.Input) = a := by rw [htValEq]
                  have hinsSrc : parse.Input.insert_decl { a with t := tVal } { row with identity := id' } =
                      .ok (rIns, sIns) :=
                    Leap.Host.Transfer.parse.Input.insert_decl_src
                      (by change ArenaWF a.env.names; rw [hspAEq]; exact hnm)
                      (by change ∀ fm, (alloc.sync.Arc.deref a.env.name_map).flat = some fm → _; rw [hspAEq]; exact hnmM)
                      (by change ∀ fm, (alloc.sync.Arc.deref a.env.decls).flat = some fm → _; rw [hspAEq]; exact hdcM)
                      (by change ∀ cur, a.views.current = some cur → _; rw [hspAEq]; exact hcl)
                      hq8 hinsRun
                  cases rIns with
                  | Err e =>
                    have hsInsEq : sIns = { a with t := tVal } := insert_decl_refused hinsSrc
                    obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                    have hspOut : SPOnly s₁ s := ⟨spA, by rw [← hs1, hsInsEq, hprepEq, hspAEq]⟩
                    exact hRefSP hspOut hans.symm rfl
                  | Ok uIns =>
                    cases uIns
                    have hfin := (body_lift_ok hrun).1
                    obtain ⟨cnt, hcnt, hfin⟩ := bind_eq_ok hfin
                    obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective hfin)
                    refine ⟨(fun _ h => by rw [← hans] at h; cases h), fun _ => ?_⟩
                    rw [parse.Input.install.eq_def, hscrSrc, bind_ok, hrootSrc, bind_ok]
                    simp only [Bool.false_eq_true, ↓reduceIte, htakenSrc, bind_ok, htyClSrc]
                    refine bind_ok_of (a := Sum.inl val) ?_ ?_
                    · cases val with
                      | none => rfl
                      | some v => simp only [hvClSrc v rfl, bind_ok]
                    refine bind_ok_of (a := true) hflLift ?_
                    refine bind_ok_of (a := Sum.inl (a, row.kind, val)) ?_ ?_
                    · rw [ite_eq_left rfl]
                      refine bind_ok_of (a := sEmpty) hsEmpty ?_
                      refine bind_ok_of (a := (.Ok (), sUnTy)) hUnTySrc ?_
                      simp only [Aeneas.Std.uncurry_apply_pair]
                      refine bind_ok_of (a := core.result.Result.Ok ()) rfl ?_
                      cases val with
                      | none => rw [hvMatch]
                      | some v =>
                        obtain ⟨b2, sc, hk0, hsc1, hunv⟩ := hvMatch
                        refine bind_ok_of (a := (row.kind, b2)) hk0 ?_
                        simp only [Aeneas.Std.uncurry_apply_pair]
                        refine bind_ok_of (a := sc) hsc1 ?_
                        refine bind_ok_of (a := (.Ok (), a)) (by cases h : row.unsafe_ <;> simpa [h] using hunv) ?_
                        simp only [Aeneas.Std.uncurry_apply_pair]
                        exact bind_ok_of (a := core.result.Result.Ok ()) rfl rfl
                    simp only [Aeneas.Std.uncurry_apply_pair]
                    refine bind_ok_of (a := isOp) hisOp ?_
                    refine bind_ok_of (a := Sum.inl (a, id')) ?_ ?_
                    · simpa only [Bool.false_eq_true, ↓reduceIte, bind_ok, Aeneas.Std.uncurry_apply_pair, lift] using hidSrc
                    simp only [Aeneas.Std.uncurry_apply_pair, hcapRun, bind_ok, hctxRun, hvalSrc, ↓reduceIte,
                      hinsSrc, hcnt, ← hs1]

/-- Replay `Twin.Body.Kernel.declaration.Input.declare_inner` for a flagged single declaration
(`Axiom true`, `Definition Unsafe/Partial`, `Opaque true`) under `RepM`. -/
private theorem declare_flagged_inner_run {s s₁ : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {o : Option InputId} {q₁ : Cursor pureSignature}
    {answer : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hflag : FlaggedSingle raw)
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureClosures o) q₁)
    (hinner : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q₁ = .ok (answer, s₁)) :
    (∀ err, answer = .Err err → SPOnly s₁ s) ∧
    (answer = .Ok () → declareInnerReply deviceReply s raw = .ok (.Ok (), s₁)) := by
  have hp := hrep.packed
  have hwf := hp.terms.phys.store.terms.store
  have hnm := hp.keys.keys.tables.1
  have hda : DenotationArenasOK s := ⟨hp.keys.keys, hp.terms.phys, hp.termNames⟩
  obtain ⟨rest, run⟩ := of_bodyAt hinner
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨idAns, midId, hdup, run⟩ := body_bind_ok run
  have hidSrc := identical_redeclaration_reads_src (IdenticalReads.of_repM hrep) hq hdup
  have hidEq : idAns = .Ok false := Result.ok_injective (hidSrc.symm.trans hid)
  subst hidEq
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨_, hpreId⟩ := body_prefix _ _ hdup
  have hqMid := allReplies_suffix (hpreId ▸ hq)
  have hLower : ∀ {sig : declaration.Signature} {kind : env.Kind} {u p : Bool} {val : Option U32}
      {qL restL : Cursor pureSignature},
      (u = true ∨ p = true) →
      AllReplies (LegalReply pureClosures o) qL →
      ((Twin.Body.Kernel.declaration.Signature.into_decl sig s kind u p).bind fun r1 =>
        core.result.Result.casesOn r1
          (fun d => Twin.Body.Kernel.parse.Input.declaration s d val false)
          (fun e => Body.lift (.ok (.Err e, s)))).eval
        ((Twin.Body.Kernel.declaration.Signature.into_decl sig s kind u p).bind fun r1 =>
          core.result.Result.casesOn r1
            (fun d => Twin.Body.Kernel.parse.Input.declaration s d val false)
            (fun e => Body.lift (.ok (.Err e, s)))).entry qL = .ok ((answer, s₁), restL) →
      (∀ err, answer = .Err err → SPOnly s₁ s) ∧
      (answer = .Ok () → (do
        let r1 ← sig.into_decl s kind u p
        match r1 with
        | .Ok d => parse.Input.declaration s d val false
        | .Err e => Result.ok (.Err e, s)) = .ok (.Ok (), s₁)) := by
    intro sig kind u p val qL restL hup hqL hL
    obtain ⟨r1, mid1, hlowRun, hL⟩ := body_bind_ok hL
    have hlowSrc := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src hnm hwf.packed.base hwf.extra.base
      hwf.wide_masks.base hwf.free_bounds.base hqL hlowRun
    cases r1 with
    | Err e =>
      obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hL).1)
      exact ⟨fun _ _ => hs1 ▸ SPOnly.refl s, fun h => by rw [← hans] at h; cases h⟩
    | Ok row =>
      obtain ⟨_, _, _, _, _, huEq, hpEq, hidNone⟩ := into_decl_denotes_of_arenas hda hlowSrc
      obtain ⟨_, hpreLow⟩ := body_prefix _ _ hlowRun
      have hqInst := allReplies_suffix (hpreLow ▸ hqL)
      dsimp only at hL
      rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at hL
      obtain ⟨herr, hok⟩ := install_flagged_packed_run hrep (by rwa [huEq, hpEq]) hidNone hqInst hL
      refine ⟨herr, fun hans => ?_⟩
      rw [hlowSrc]
      exact (bind_ok ..).trans (hok hans)
  cases raw with
  | Axiom sig u =>
    cases u with
    | false => cases hflag
    | true =>
      obtain ⟨herr, hok⟩ := hLower (.inl rfl) hqMid run
      refine ⟨herr, fun hans => ?_⟩
      unfold declareInnerReply; rw [hid, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hok hans
  | Definition sig val hints sf =>
    cases sf with
    | Safe => cases hflag
    | Unsafe =>
      obtain ⟨vChk, midV, hvRun, run⟩ := body_bind_ok run
      have hvSrc := Leap.Host.Transfer.declaration.Input.valid_expr_src hwf hqMid hvRun
      cases vChk with
      | Err e =>
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact ⟨fun _ _ => hs1 ▸ SPOnly.refl s, fun h => by rw [← hans] at h; cases h⟩
      | Ok uV =>
        cases uV
        obtain ⟨bU, hbU, run⟩ := body_bind_lift_ok run
        obtain ⟨bP, hbP, run⟩ := body_bind_lift_ok run
        have hbUT : bU = true := (Result.ok_injective hbU).symm
        have hbPF : bP = false := (Result.ok_injective hbP).symm
        subst hbUT; subst hbPF
        obtain ⟨_, hpreV⟩ := body_prefix _ _ hvRun
        obtain ⟨herr, hok⟩ := hLower (.inl rfl) (allReplies_suffix (hpreV ▸ hqMid)) run
        refine ⟨herr, fun hans => ?_⟩
        unfold declareInnerReply; rw [hid, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hvSrc, bind_ok]
        exact hok hans
    | Partial =>
      obtain ⟨vChk, midV, hvRun, run⟩ := body_bind_ok run
      have hvSrc := Leap.Host.Transfer.declaration.Input.valid_expr_src hwf hqMid hvRun
      cases vChk with
      | Err e =>
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact ⟨fun _ _ => hs1 ▸ SPOnly.refl s, fun h => by rw [← hans] at h; cases h⟩
      | Ok uV =>
        cases uV
        obtain ⟨bU, hbU, run⟩ := body_bind_lift_ok run
        obtain ⟨bP, hbP, run⟩ := body_bind_lift_ok run
        have hbUF : bU = false := (Result.ok_injective hbU).symm
        have hbPT : bP = true := (Result.ok_injective hbP).symm
        subst hbUF; subst hbPT
        obtain ⟨_, hpreV⟩ := body_prefix _ _ hvRun
        obtain ⟨herr, hok⟩ := hLower (.inr rfl) (allReplies_suffix (hpreV ▸ hqMid)) run
        refine ⟨herr, fun hans => ?_⟩
        unfold declareInnerReply; rw [hid, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hvSrc, bind_ok]
        exact hok hans
  | Opaque sig val u =>
    cases u with
    | false => cases hflag
    | true =>
      obtain ⟨vChk, midV, hvRun, run⟩ := body_bind_ok run
      have hvSrc := Leap.Host.Transfer.declaration.Input.valid_expr_src hwf hqMid hvRun
      cases vChk with
      | Err e =>
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact ⟨fun _ _ => hs1 ▸ SPOnly.refl s, fun h => by rw [← hans] at h; cases h⟩
      | Ok uV =>
        cases uV
        obtain ⟨_, hpreV⟩ := body_prefix _ _ hvRun
        obtain ⟨herr, hok⟩ := hLower (.inl rfl) (allReplies_suffix (hpreV ▸ hqMid)) run
        refine ⟨herr, fun hans => ?_⟩
        unfold declareInnerReply; rw [hid, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte, hvSrc, bind_ok]
        exact hok hans
  | Theorem _ _ | Inductive _ | Quotient _ _ | MutualDefinitions _ _ => cases hflag

/-! ### Unflagged single-constant generated declaration arms (`Axiom false`, `Definition Safe`,
`Theorem`, `Opaque false`) under `RepM` -/

/-- `check_universe_scope` preserves `root_view`. -/
private theorem check_universe_scope_root_view {s s' : parse.Input}
    {root nm : U32} {params : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.check_universe_scope s root params nm = .ok (r, s')) :
    s'.root_view = s.root_view := by
  have hfast : ∀ {a b : parse.Input} {fl : Bool},
      parse.Input.params_within_fast a root params = .ok (fl, b) → b.root_view = a.root_view := fun hf => by
    have h := congrArg parse.Input.root_view (params_within_fast_frame hf)
    simpa [restoreUniverseScopeCaches] using h
  have hunint : ∀ {a b : parse.Input} {sc : Slice (U32 × Usize)} {rej : Bool}
      {rv : core.result.Result Unit (error_ast.Error error.Diagnostic)},
      parse.Input.check_uninterpreted_expr a root params sc rej = .ok (rv, b) → b.root_view = a.root_view := by
    intro a b sc rej rv hu
    obtain ⟨_, h2⟩ := check_uninterpreted_expr_sp hu
    rw [h2]
  unfold parse.Input.check_universe_scope at hcall
  unwind hcall using [hfast, hunint]
  all_goals first
    | (simp at hcall; done)
    | (cases Result.ok_injective hcall; grind)

/-- Transport `RepPacked` across equal term/env/views/dependencies fields. -/
private theorem repPacked_of_fields {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows)
    (ht : s'.t = s.t) (he : s'.env = s.env) (hv : s'.views = s.views)
    (hdeps : MemoTailClear s'.dependencies) :
    RepPacked s' rows := by
  obtain ⟨baseImg, hsb, hext⟩ := hp.baseCoherence
  exact {
    envRows := he.symm ▸ hp.envRows
    keys := he.symm ▸ hp.keys
    bounded := {
      packed := by rw [ht]; exact hp.bounded.packed
      extra := by rw [ht]; exact hp.bounded.extra
      levelArgs := by rw [ht]; exact hp.bounded.levelArgs
      wideMasks := by rw [ht]; exact hp.bounded.wideMasks
      nats := by rw [ht]; exact hp.bounded.nats
      strs := by rw [ht]; exact hp.bounded.strs
      freeBounds := by rw [ht]; exact hp.bounded.freeBounds
      levels := by rw [ht]; exact hp.bounded.levels
      names := by rw [he]; exact hp.bounded.names
      nameKeys := by rw [he]; exact hp.bounded.nameKeys }
    terms := ht.symm ▸ hp.terms
    termNames := ht.symm ▸ he.symm ▸ hp.termNames
    envNames := he.symm ▸ hp.envNames
    envHandles := ht.symm ▸ hp.envHandles
    quotValid := hp.quotValid
    unleased := by unfold Unleased; rw [ht, he]; exact hp.unleased
    compactNone := by rw [he]; exact hp.compactNone
    packedNodesBase := by rw [ht]; exact hp.packedNodesBase
    extraBase := by rw [ht]; exact hp.extraBase
    levelArgsBase := by rw [ht]; exact hp.levelArgsBase
    wideMasksBase := by rw [ht]; exact hp.wideMasksBase
    natsBase := by rw [ht]; exact hp.natsBase
    strsBase := by rw [ht]; exact hp.strsBase
    freeBoundsBase := by rw [ht]; exact hp.freeBoundsBase
    levelsBase := by rw [ht]; exact hp.levelsBase
    namesBase := by rw [he]; exact hp.namesBase
    nameKeysBase := by rw [he]; exact hp.nameKeysBase
    levelMapFlat := by rw [ht]; exact hp.levelMapFlat
    nameMapFlat := by rw [he]; exact hp.nameMapFlat
    nameInternFlat := by rw [he]; exact hp.nameInternFlat
    declsFlat := by rw [he]; exact hp.declsFlat
    baseCoherence := ⟨baseImg, by unfold SingleBaseImage at hsb ⊢; rwa [ht, he],
      fun img himg => by
        obtain ⟨w⟩ := hext img himg
        exact ⟨{ w with
          packedLe := by rw [ht]; exact w.packedLe
          extraLe := by rw [ht]; exact w.extraLe
          levelArgsLe := by rw [ht]; exact w.levelArgsLe
          wideMasksLe := by rw [ht]; exact w.wideMasksLe
          natsLe := by rw [ht]; exact w.natsLe
          strsLe := by rw [ht]; exact w.strsLe
          levelsLe := by rw [ht]; exact w.levelsLe
          namesLe := by rw [he]; exact w.namesLe
          prefixKeys := by rw [he]; exact w.prefixKeys
          prefixDisplay := by rw [he]; exact w.prefixDisplay
          prefixLevels := by rw [ht]; exact w.prefixLevels
          prefixNodes := by rw [ht]; exact w.prefixNodes
          prefixPacked := by rw [ht]; exact w.prefixPacked
          prefixExtra := by rw [ht]; exact w.prefixExtra
          prefixLevelArgs := by rw [ht]; exact w.prefixLevelArgs
          prefixWideMasks := by rw [ht]; exact w.prefixWideMasks
          prefixNats := by rw [ht]; exact w.prefixNats
          prefixStrs := by rw [ht]; exact w.prefixStrs
          declsFlat := by rw [he]; exact w.declsFlat }⟩⟩
    ownerMapOK := by rw [hv]; exact hp.ownerMapOK
    hintsOK := by rw [ht, he]; exact hp.hintsOK
    hintChains := by rw [ht]; exact hp.hintChains
    hintBasesUnpacked := by rw [ht]; exact hp.hintBasesUnpacked
    depsTail := hdeps }

/-- Transport `RepM` across a `RepStep` that preserves `root_view`. -/
private theorem repM_of_repStep {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (step : RepStep s s') (hrv : s'.root_view = s.root_view) :
    RepM s' k g ctr := by
  have f := step.fields
  have grow : ArenasExtend s s' := ArenasExtend.of_repFields f
  have hpacked : RepPacked s' g.rows :=
    repPacked_of_fields hrep.packed f.t f.env f.views (f.dependencies.symm ▸ hrep.packed.depsTail)
  have hviews : RepViews s' k g.rows :=
    hrep.views.tables_grow grow f.views f.root hrv (congrArg (·.decls) f.env)
      (fun _ _ h => f.env.symm ▸ h) hrep.packed.envRows.names
      (by rw [f.env]) (by rw [f.t])
  have hmarks : RepMarksM s' k g ctr := {
    hrep.marks with
    readers := by rw [f.names, f.levels, f.exprs]; exact hrep.marks.readers
    transaction := f.transaction.trans hrep.marks.transaction
    journaled := by rw [f.env]; exact hrep.marks.journaled
    modules := by rw [f.views]; exact hrep.marks.modules
    ordinals := by rw [f.views]; exact hrep.marks.ordinals
    artifacts := by rw [f.views]; exact hrep.marks.artifacts
    copies := by rw [f.views]; exact hrep.marks.copies
    copyOf := by rw [f.views]; exact hrep.marks.copyOf
    ownerUndo := by rw [f.views]; exact hrep.marks.ownerUndo
    repeatedWF := by rw [f.views]; exact hrep.marks.repeatedWF
    parentsIdentitiesWF := by rw [f.views]; exact hrep.marks.parentsIdentitiesWF
    viewChain := by rw [f.views]; exact hrep.marks.viewChain
    chain := by rw [f.t]; exact hrep.marks.chain
    nameChain := by rw [f.env]; exact hrep.marks.nameChain
    depUndo := fun m hm => by
      have hu := hrep.marks.depUndo m hm
      unfold DepUndoAt at hu ⊢
      rwa [f.dependencies, f.dependency_undo]
    outermost := fun hemp => by rw [f.dependency_undo]; exact hrep.marks.outermost hemp
    constant := fun m hm => by
      obtain ⟨hb, hr, ht⟩ := hrep.marks.constant m hm
      exact ⟨hb.trans f.base_verdicts.symm, hr.trans f.root.symm, ht.trans f.threads.symm⟩
    natives := fun m hm => by rw [f.views]; exact hrep.marks.natives m hm
    savedBaseLen := fun m hm => by rw [f.t]; exact hrep.marks.savedBaseLen m hm
    savedPackedHints := fun m hm => by rw [f.t]; exact hrep.marks.savedPackedHints m hm
    savedBaseImage := fun m hm img himg => by
      have h0 := hrep.marks.savedBaseImage m hm img himg
      unfold SingleBaseImage at h0 ⊢
      rwa [f.t, f.env]
    rootView := fun i m mk hi hm hv => hrv.trans (hrep.marks.rootView i m mk hi hm hv) }
  exact {
    notFailed := ⟨f.transaction_failed.trans hrep.notFailed.1, hrep.notFailed.2⟩
    packed := hpacked
    partialShape := f.env.symm ▸ hrep.partialShape
    live := f.t.symm ▸ f.env.symm ▸ hrep.live
    views := hviews
    marks := hmarks
    caches := hrep.caches.of_repStep step
    jobs := hrep.jobs.of_repFields f
    identityOK := hrep.identityOK.of_arenasExtend grow
    prefixSafeRowRefs := hrep.prefixSafeRowRefs }

/-- Under `RepM`, every positive `synthetic.resolve` on a fixed spelling text resolves to a visible
installed row in `Model.allRows k.toK.entries` with its canonical display cell. -/
private theorem repM_cached_resolve_row {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k)
    {text : Str} (hfixed : SpellingText text) {h : U32}
    (hres : synthetic.resolve s.env s.context text = .ok (some h)) :
    ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text ∧
      nm ∈ (Model.allRows k.toK.entries).map (·.name) ∧ Model.Visible k nm := by
  have hroute := repM_active_route_total hrep hinv
  have hnamesTotal : NameMapTotal s.env := fun q => hrep.packed.nameMapFlat.total q trivial
  obtain ⟨out, hsp⟩ := spelling_returns hrep.packed.envRows hnamesTotal hroute hfixed
  have hagree := (hrep.caches.cached.2.2.2 text hfixed out hsp).symm.trans hres
  have hopt : out = some h := Result.ok_injective hagree
  subst hopt
  obtain ⟨hng, hpres, _, hvis⟩ := spelling_positive hrep.packed.envRows hsp
  obtain ⟨raw, hrow⟩ := Option.isSome_iff_exists.mp hpres
  obtain ⟨rEff, hrEffMem, hrEffDen⟩ := hrep.views.effectiveBackward h raw hrow
  have hden : DenotesName s h rEff.name := hrep.packed.envRows.names h raw hrow ▸ hrEffDen.name
  have hcell : arenaCell s.env.names h.val = some text := hrep.packed.keys.keys.tables.2.2.2.2.2.1 text h hng
  obtain ⟨r0, hr0All, hr0Eq⟩ := List.mem_map.mp hrEffMem
  have hnameEq : r0.name = rEff.name := by
    have hm : (Model.maskRow k.masked r0).name = r0.name := by unfold Model.maskRow; split <;> rfl
    rw [← hm, hr0Eq]
  have hvisM : Model.Visible k rEff.name :=
    (hrep.views.viewMatch.2.2.2 h rEff.name (by simp [hrow]) hden).mp hvis
  exact ⟨rEff.name, hden, hcell, List.mem_map.mpr ⟨r0, hr0All, hnameEq⟩, hvisM⟩

/-- Extract the spelled fixed-name list `sp` for a deferred declaration under `RepM`. -/
private theorem repM_cached_spelled {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) :
    ∃ sp : List Model.Name,
      (∀ nm ∈ sp, nm ∈ Model.fixedNames ∧ nm ∈ Model.spelledNames ∧
        nm ∈ (Model.allRows k.toK.entries).map (·.name) ∧ Model.Visible k nm) ∧
      (∀ nm ∈ Model.fixedNames, nm ∈ sp ↔
        ∃ text h, SpellingText text ∧
          synthetic.resolve s.env s.context text = .ok (some h) ∧ DenotesName s h nm) := by
  classical
  let has (nm : Model.Name) := ∃ text h, SpellingText text ∧
    synthetic.resolve s.env s.context text = .ok (some h) ∧ DenotesName s h nm
  refine ⟨(Model.spelledNames.filter (fun nm => decide (nm ∈ Model.fixedNames))).filter (fun nm => decide (has nm)),
    ?_, ?_⟩
  · intro nm hmem
    obtain ⟨hmem1, hdec⟩ := List.mem_filter.mp hmem
    obtain ⟨hspMem, hfixDec⟩ := List.mem_filter.mp hmem1
    have ⟨text, h, hfixed, hres, hden⟩ := of_decide_eq_true hdec
    obtain ⟨nm', hden', _, hall, hvis⟩ := repM_cached_resolve_row hrep hinv hfixed hres
    have hsame : nm' = nm := DenotesName.functional hden' hden
    subst hsame
    exact ⟨of_decide_eq_true hfixDec, hspMem, hall, hvis⟩
  · intro nm hfix
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun hs => ⟨⟨?_, hfix⟩, hs⟩⟩
    obtain ⟨text, h, hfixed, hres, hden⟩ := hs
    obtain ⟨sp0, hsp0, hbv0⟩ := fixed_text_name hfixed
    obtain ⟨pl0, nz0⟩ := fixed_plain sp0 hsp0
    obtain ⟨_, _, hcell, _, _⟩ := repM_cached_resolve_row hrep hinv hfixed hres
    have hden0 := display_denotes hrep.packed.keys.keys.tables pl0 nz0 hcell hbv0
    rw [DenotesName.functional hden hden0]
    exact (HostBridge.fixedSpellings_iff_spelledNames sp0).mp hsp0

/-- `check_dependencies` frame under `RepM`: on `.Ok ()`, preserves `RepM` and exports mentions,
`RootOK`, string-package admission, and marked-`.Nat` visibility; on `.Err`, poisoning yields
`RepMFailed`. -/
private theorem check_dependencies_repM_frame {s s' : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {e self : U32} {tm : Model.Term}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hden : DenotesTerm s e tm)
    (hcall : parse.Input.check_dependencies s e = .ok (r, s')) :
    s'.t = s.t ∧ s'.env = s.env ∧ s'.views = s.views ∧ s'.root = s.root ∧ s'.root_view = s.root_view ∧
    (r = .Ok () →
      RepM s' k g ctr ∧
      RootOK s self e ∧
      (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
      (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
      (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
        ∃ h d, DenotesName s h nm ∧ g.rows h = some d ∧ s.views.visible h = .ok true)) ∧
    (∀ err, r = .Err err →
      RepMFailed { s' with transaction_failed := true } { k with failed := true } g ctr) := by
  have plain := hrep.caches.constant.1
  obtain ⟨ht, he, hn, hl, hx, th, jobs, plain', st, pk, base, ctx, gen, tx, tf, cl, views, fp, rt, tail, undo⟩ :=
    check_dependencies_rep_fields plain hrep.packed.depsTail hcall
  have hrv : s'.root_view = s.root_view := check_dependencies_root_view hcall
  let mid : parse.Input := { s with
    dependencies := s'.dependencies
    dependency_undo := s'.dependency_undo
    string_package := s'.string_package }
  have fields : RepFieldsEq mid s' := ⟨ht, he, hn, hl, hx, th, jobs, plain'.trans plain.symm,
    st, pk, base, ctx, gen, rfl, tx, rfl, tf, cl, views, fp, rt⟩
  have hmidPacked : RepPacked mid g.rows :=
    repPacked_of_fields hrep.packed rfl rfl rfl tail
  have hmidMarks : RepMarksM mid k g ctr := {
    hrep.marks with
    depUndo := fun m mem => by
      have present : s.transaction.isSome = true := by
        rw [hrep.marks.transaction]
        cases hs : g.marks with
        | nil => simp [hs] at mem
        | cons _ _ => rfl
      exact depUndoAt_check_dependencies (s' := s') plain present (hrep.marks.depUndo m mem) hcall
    outermost := fun empty => by
      have htx : s.transaction = none := by rw [hrep.marks.transaction, empty]; rfl
      change s'.dependency_undo.val = []
      rw [undo htx]
      exact hrep.marks.outermost empty }
  refine ⟨ht, he, views, rt, hrv, ?_, ?_⟩
  · intro settledDecls
    have success := settledDecls ▸ hcall
    have hw := hrep.packed.terms.phys.store.terms.store
    have hcd := hrep.packed.terms.phys.store.cellsDecode
    have hkt := hrep.packed.keys.keys.tables
    have dep := dep_ok hw hcd hrep.caches.entry.1.2.2 success
    have literals := (plain_dependencies_literals plain hkt hw hcd hrep.caches.entry.1.2.2
      hrep.caches.literals success).2.1
    have rootLits := (plain_dependencies_literals plain hkt hw hcd hrep.caches.entry.1.2.2
      hrep.caches.literals success).2.2
    have hdepNat := check_dependencies_stringPackageOK plain hkt hw hcd hrep.caches.entry.1.2.2
      hrep.caches.stringPackageSafe hrep.caches.natLitVisible success
    have midClosed : Layered.Check.DepClosed mid := by
      have closed := dep.2.2.2.2.1
      simp only [Layered.Check.DepClosed, plain', Bool.false_eq_true, ↓reduceIte] at closed
      simp only [Layered.Check.DepClosed, show mid.recording_deps = false from plain, Bool.false_eq_true, ↓reduceIte]
      rw [ht] at closed
      refine ⟨fun u x hu hx => ?_, closed.present, closed.tail⟩
      rcases closed.closed u x hu hx with pending | ⟨found, child⟩
      · exact .inl pending
      · exact .inr ⟨fun n hn => (declared_congr (inp := mid) views he).mp (found n hn), child⟩
    have fieldsRev : RepFieldsEq s' mid := ⟨ht.symm, he.symm, hn.symm, hl.symm, hx.symm, th.symm, jobs.symm,
      plain.trans plain'.symm, st.symm, pk.symm, base.symm, ctx.symm, gen.symm, rfl, tx.symm, rfl, tf.symm,
      cl.symm, views.symm, fp.symm, rt.symm⟩
    have lit : LiteralAdmission mid := (RepStep.of_fields_string fieldsRev rfl).lit plain' literals
    have midSpOK : StringPackageOK mid := by
      refine ⟨fun h => StringPackageAdmitted.of_repFields fieldsRev (hdepNat.1.1 h),
        fun u x hm hc' => ?_⟩
      apply hdepNat.1.2 u x _ (ht.symm ▸ hc')
      unfold DepMarked at hm ⊢
      simp only [show mid.recording_deps = false from plain, plain', Bool.false_eq_true, ↓reduceIte,
        show mid.dependencies = s'.dependencies from rfl] at hm ⊢
      exact hm
    have midNatVis : NatLiteralVisibleOK mid :=
      hdepNat.2.2.1.of_transport (he ▸ ArenaExtends.refl _)
        (fun e hm => by
          unfold DepMarked at hm ⊢
          simpa only [show mid.recording_deps = false from plain, plain', Bool.false_eq_true, ↓reduceIte,
            show mid.dependencies = s'.dependencies from rfl] using hm)
        (fun _ _ _ hc' => ht.symm ▸ hc')
        (fun _ d hd => ⟨d, he.symm ▸ hd⟩)
        (fun _ _ _ hv => views.symm ▸ hv)
    have hmidPool : ∀ st ∈ mid.stores.val, StorePoolEntryOK mid g.rows st := fun st mem => by
      rcases hrep.caches.pool st mem with pool | ⟨tag, gen, hlive, le, hold, dom, all⟩
      · exact .inl pool
      · refine .inr ⟨tag, gen, hlive, le, hold, dom, fun reader ctx eligible num => ?_⟩
        cases eligible with
        | captured => exact all _ _ .captured num
        | queued hj => exact all _ _ (.queued hj) num
    have hmidCaches : RepCaches mid g :=
      ⟨hrep.caches.cached, hrep.caches.packageHolder, hrep.caches.baseHolder, hmidPool,
       hrep.caches.poolPhys, ⟨⟨hrep.caches.entry.1.1, plain, midClosed⟩, hrep.caches.entry.2⟩,
       lit, midSpOK, midNatVis, hrep.caches.declsClosed,
       hrep.caches.fingerprints.mono (FingerprintsAgree.of_arenaExtends
         (TermArenasExtend.refl _) (ArenaExtends.refl _) (ArenaExtends.refl _) (fun _ _ h => h)),
       hrep.caches.constant⟩
    have growMid : ArenasExtend s mid := ArenasExtend.refl s
    have hmidJobs : RepJobs mid k.toK g := by
      refine ⟨fun job mem => ?_, hrep.jobs.gens, hrep.jobs.gensCached, hrep.jobs.model.1, ?_⟩
      · have checked := hrep.jobs.jobs job mem
        exact ⟨checked.row, checked.safe, checked.params, checked.dead, checked.known, checked.env, checked.closed⟩
      · intro i bounded
        obtain ⟨ent, index, checked, ⟨row, mem, slot, den⟩, body, mentions, spec, spelled,
          hnatC, hboolC, hnatL, hstrL⟩ := hrep.jobs.model.2 i bounded
        refine ⟨ent, index, checked, ⟨row, mem, slot, den.mono growMid⟩, ?_, mentions, ?_, ?_,
          hnatC, hboolC, hnatL, hstrL⟩
        · cases decl : ent.decl
          all_goals rw [decl] at body
          case' «axiom» _ u => cases u
          case' definition _ _ _ safety => cases safety
          case' «opaque» _ _ u => cases u
          all_goals simp only [JobBodyMatches] at body ⊢
          all_goals first
            | exact body
            | obtain ⟨e0, he0, read, kind⟩ := body; exact ⟨e0, he0, read.mono growMid, kind⟩
        · intro text mem has hr
          obtain ⟨nm, den, rest⟩ := spec text mem has hr
          exact ⟨nm, den.mono growMid, rest⟩
        · intro nm hfix
          exact (spelled nm hfix).trans
            ⟨fun ⟨text, h, read, slot, den⟩ => ⟨text, h, read, slot, den.mono growMid⟩,
             fun ⟨text, h, read, slot, den⟩ =>
               ⟨text, h, read, slot, den.mono (show ArenasExtend mid s from ArenasExtend.refl s)⟩⟩
    have hmidRep : RepM mid k g ctr :=
      { hrep with
        packed := hmidPacked
        views := hrep.views.tables_grow (ArenasExtend.refl s) rfl rfl rfl rfl (fun _ _ h => h)
          hrep.packed.envRows.names le_rfl le_rfl
        marks := hmidMarks
        caches := hmidCaches
        jobs := hmidJobs
        identityOK := hrep.identityOK.of_arenasExtend (ArenasExtend.refl s) }
    have hrep' : RepM s' k g ctr :=
      repM_of_repStep hmidRep (RepStep.of_fields_string fields rfl) hrv
    have hgrowRev : ArenasExtend s' s := by
      unfold ArenasExtend NamesPrefix; rw [ht, he]; exact ArenasExtend.refl s
    refine ⟨hrep', ⟨fun n reach => .inl (dep.2.2.2.2.2.1 n reach), rootLits⟩, ?_, ?_, ?_⟩
    · intro nm hnm
      obtain ⟨h, hdn, hreach⟩ := denotes_mentions_reach hden hnm
      exact ⟨h, hdn, dep.2.2.2.2.2.1 h hreach⟩
    · intro hstr
      obtain ⟨u, x, hnb, hcell⟩ := denotesTerm_hasStr_nodeBelow hden hstr
      exact StringPackageAdmitted.congr he.symm views.symm (hdepNat.2.1 u x hnb hcell)
    · intro hnat nm hnm
      obtain ⟨u, n, hnb, hcell⟩ := denotesTerm_hasNat_nodeBelow hden hnat
      obtain ⟨h, rawD, hdn', hdecl', hvis'⟩ := hdepNat.2.2.2 u n hnb hcell nm hnm
      have hdn : DenotesName s h nm := hdn'.mono hgrowRev
      have hdecl : lookupDeclInMap s.env.decls h = .ok (some rawD) := he ▸ hdecl'
      have hrow : g.rows h = some rawD := Result.ok_injective ((hrep.packed.envRows.map h).symm.trans hdecl)
      exact ⟨h, rawD, hdn, hrow, views ▸ hvis'⟩
  · intro _ _
    have hfailPacked : RepPacked { s' with transaction_failed := true } g.rows :=
      repPacked_of_fields hrep.packed ht he views tail
    have hfailMarks : RepMarksM { s' with transaction_failed := true } { k with failed := true } g ctr := {
      hmidMarks with
      readers := by rw [hn, hl, hx]; exact hrep.marks.readers
      transaction := tx.trans hrep.marks.transaction
      journaled := by rw [he]; exact hrep.marks.journaled
      modules := by rw [views]; exact hrep.marks.modules
      ordinals := by rw [views]; exact hrep.marks.ordinals
      artifacts := by rw [views]; exact hrep.marks.artifacts
      copies := by rw [views]; exact hrep.marks.copies
      copyOf := by rw [views]; exact hrep.marks.copyOf
      ownerUndo := by rw [views]; exact hrep.marks.ownerUndo
      repeatedWF := by rw [views]; exact hrep.marks.repeatedWF
      parentsIdentitiesWF := by rw [views]; exact hrep.marks.parentsIdentitiesWF
      viewChain := by rw [views]; exact hrep.marks.viewChain
      chain := by rw [ht]; exact hrep.marks.chain
      nameChain := by rw [he]; exact hrep.marks.nameChain
      constant := fun m hm => by
        obtain ⟨hb, hr, hth⟩ := hrep.marks.constant m hm
        exact ⟨hb.trans base.symm, hr.trans rt.symm, hth.trans th.symm⟩
      natives := fun m hm => by rw [views]; exact hrep.marks.natives m hm
      savedBaseLen := fun m hm => by rw [ht]; exact hrep.marks.savedBaseLen m hm
      savedPackedHints := fun m hm => by rw [ht]; exact hrep.marks.savedPackedHints m hm
      savedBaseImage := fun m hm img himg => by
        have h0 := hrep.marks.savedBaseImage m hm img himg
        unfold SingleBaseImage at h0 ⊢
        rwa [ht, he]
      rootView := fun i m mk hi hm hv => hrv.trans (hrep.marks.rootView i m mk hi hm hv)
      model := { hrep.marks.model with }
      markViews := fun i m mk hi hm => by
        obtain ⟨hcur, hmv⟩ := hrep.marks.markViews i m mk hi hm
        exact ⟨hcur, { hmv with }⟩ }
    exact ⟨⟨rfl, rfl⟩, hfailPacked,
      fun r hr => by
        obtain ⟨h, raw, found, den⟩ := hrep.views.effectiveForward r hr
        exact ⟨h, raw, found, den.mono (by unfold ArenasExtend NamesPrefix; rw [ht, he]; exact ArenasExtend.refl s)⟩,
      ⟨fun d h atLoc => by rw [views, he]; exact (hrep.views.displayRouting.2.1 d h (views ▸ atLoc)).1,
       fun d cs got h found => by rw [views, he]; exact (hrep.views.displayRouting.2.2.2 d cs (views ▸ got) h found).1,
       fun n d hcop => by rw [views, he]; exact (hrep.views.displayRouting.1 n d (views ▸ hcop)).2.1,
       fun n d hmint => by rw [views, he]; exact (hrep.views.displayRouting.2.2.1 n d (views ▸ hmint)).2.1⟩,
      hfailMarks, ⟨by rw [ht, he, base]; exact hrep.caches.baseHolder, ⟨plain', by rw [he]; exact hrep.caches.constant.2⟩⟩,
      by rw [views]; exact hrep.views.localFlatNone,
      by rw [views]; exact hrep.views.viewsBases.2⟩

/-- Replay `fingerprint_of` under `RepM` and preserve `RepM` while updating the fingerprint cache. -/
private theorem fingerprint_of_repM_frame {s s' : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hrep : RepM s k g ctr) (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : (Twin.Body.Kernel.declaration.identical.fingerprint_of s e).eval
      (Twin.Body.Kernel.declaration.identical.fingerprint_of s e).entry q = .ok ((r, s'), rest)) :
    s' = { s with fingerprints := s'.fingerprints } ∧ RepM s' k g ctr := by
  have hcall : declaration.identical.fingerprint_of s e = .ok (r, s') :=
    Leap.Host.Transfer.declaration.identical.fingerprint_of_src
      hrep.packed.terms.phys.levels.mem hrep.packed.terms.phys.store.terms.store
      hrep.packed.keys.keys.tables.2.1 hrep.packed.keys.keys.tables.1
      (fun fm hfm => (hrep.packed.declsFlat.flatOK fm hfm).1) hq hrun
  obtain ⟨eq, valid⟩ := fingerprint_of_valid hcall
  have hfp := (valid hrep.packed.terms.phys.store.terms.store hrep.caches.fingerprints).1
  refine ⟨eq, ?_⟩
  rw [eq] at hfp ⊢
  let mid : parse.Input := { s with fingerprints := s'.fingerprints }
  have grow : ArenasExtend s mid := ArenasExtend.refl s
  refine {
    notFailed := hrep.notFailed
    packed := repPacked_of_fields hrep.packed rfl rfl rfl hrep.packed.depsTail
    partialShape := hrep.partialShape
    live := hrep.live
    views := hrep.views.tables_grow grow rfl rfl rfl rfl (fun _ _ h => h)
      hrep.packed.envRows.names le_rfl le_rfl
    marks := {
      hrep.marks with
      depUndo := fun m hm => hrep.marks.depUndo m hm
      savedBaseImage := fun m hm img himg => hrep.marks.savedBaseImage m hm img himg }
    caches := by
      refine ⟨hrep.caches.cached, hrep.caches.packageHolder, hrep.caches.baseHolder, ?_,
        hrep.caches.poolPhys, hrep.caches.entry, ⟨hrep.caches.literals.cached, hrep.caches.literals.memo⟩,
        hrep.caches.stringPackageSafe, hrep.caches.natLitVisible, hrep.caches.declsClosed, hfp,
        hrep.caches.constant⟩
      intro st mem
      rcases hrep.caches.pool st mem with fresh | ⟨tag, gen, hlive, bounded, hold, names, atReader⟩
      · exact .inl fresh
      · refine .inr ⟨tag, gen, hlive, bounded, hold, names, fun reader ctx eligible num => ?_⟩
        cases eligible with
        | captured => exact atReader _ _ .captured num
        | queued hj => exact atReader _ _ (.queued hj) num
    jobs := by
      refine ⟨fun job mem => ?_, hrep.jobs.gens, hrep.jobs.gensCached, hrep.jobs.model.lenEq, fun i hi => ?_⟩
      · have h := hrep.jobs.jobs job mem
        exact ⟨h.row, h.safe, h.params, h.dead, h.known, h.env, h.closed⟩
      · obtain ⟨entry, idx, chk, ⟨row, one, hit, read⟩, body, mentions, spec, spelled, hnatC, hboolC, hnatL, hstrL⟩ :=
          hrep.jobs.model.entries i hi
        refine ⟨entry, idx, chk, ⟨row, one, hit, read.mono grow⟩, ?_, mentions, ?_, ?_, hnatC, hboolC, hnatL, hstrL⟩
        · cases decl : entry.decl <;> rw [decl] at body
          case' «axiom» _ flag => cases flag
          case' definition _ _ _ safety => cases safety
          case' «opaque» _ _ flag => cases flag
          all_goals first
            | exact body
            | obtain ⟨v, hv, hden, hthm⟩ := body; exact ⟨v, hv, hden.mono grow, hthm⟩
        · intro text fixed h hr
          obtain ⟨nm, hdn, hcell, hmem⟩ := spec text fixed h hr
          exact ⟨nm, hdn.mono grow, hcell, hmem⟩
        · intro nm hfix
          exact (spelled nm hfix).trans ⟨fun ⟨t, h, hf, hr, hd⟩ => ⟨t, h, hf, hr, hd.mono grow⟩,
            fun ⟨t, h, hf, hr, hd⟩ => ⟨t, h, hf, hr, hd⟩⟩
    identityOK := hrep.identityOK.of_arenasExtend grow
    prefixSafeRowRefs := hrep.prefixSafeRowRefs }

/-- `parse.validate_signature` frame under `RepM` (packed/mapped stores, any view): rewinds `t`
back to its pre-call checkpoint on both exits, preserving `RepM` and exposing `builtins.validate`. -/
private theorem validate_signature_repM_frame {s : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {ctx : synthetic.Context} {d : env.Decl} {t' : term.Terms}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr)
    (hcall : parse.validate_signature s.t s.env ctx d = .ok (r, t')) :
    ArenasExtend s { s with t := t' } ∧
    RepM { s with t := t' } k g ctr ∧
    (r = .Ok () → ∃ t₁, builtins.validate s.t s.env ctx d = .ok (.Ok (), t₁)) := by
  obtain ⟨base, checked, mark, baseCall, validate, markCall, finish⟩ := validate_signature_calls hcall
  let orig := hrep.packed.terms.phys
  have grow := builtins_validate_priv_ext orig.store orig.levels orig.inst validate
  let ht : TermsPhysOK checked := ⟨grow.1, grow.2.1, grow.2.2.1⟩
  let w := orig.store.terms.store
  let w' := ht.store.terms.store
  have pre : TermsPrefix s.t checked :=
    ⟨arenaVals_prefix_of_extends w.packed w'.packed grow.nodesExt.packed,
     arenaVals_prefix_of_extends w.extra w'.extra grow.nodesExt.extra,
     arenaVals_prefix_of_extends w.level_args w'.level_args grow.nodesExt.level_args,
     arenaVals_prefix_of_extends w.wide_masks w'.wide_masks grow.nodesExt.wide_masks,
     arenaVals_prefix_of_extends w.nats w'.nats grow.nodesExt.nats,
     arenaVals_prefix_of_extends w.strs w'.strs grow.nodesExt.strs,
     arenaVals_prefix_of_extends orig.levels.mem ht.levels.mem grow.levelsExt⟩
  have keep := builtins_validate_backing validate
  have valBases : Layered.Session.TermsFlatBasesKept s.t checked :=
    (Layered.Session.TermsRun.validate orig.store orig.levels orig.inst validate).backing
  have baseLen : checked.scope.base_len.val ≤ termLen s.t.scope := by
    rw [grow.2.2.2.2.2.2.2]
    exact orig.store.terms.freeBounds.baseLen
  have result : TermsPhysOK t' ∧ TermArenasEq t'.scope s.t.scope ∧
      arenaVals t'.u.levels = arenaVals s.t.u.levels ∧
      TermsBackingKept s.t t' ∧ Layered.Session.TermsFlatBasesKept s.t t' := by
    rcases finish with ⟨rfl, rfl⟩ | ⟨_, rewind⟩
    · obtain ⟨eq, lev⟩ := terms_same_checkpoint_arenas orig ht pre baseCall markCall
      exact ⟨ht, eq, lev, keep, valBases⟩
    · obtain ⟨store, eq, lev⟩ := terms_rewind_store_frame orig ht pre baseLen baseCall rewind
      exact ⟨store, eq, lev, keep.trans (terms_rewind_backing_kept rewind),
        Layered.Check.terms_rewind_exact_bases orig ht valBases baseCall rewind⟩
  obtain ⟨ht', eq, levels, kept, bases⟩ := result
  have sameNodes := eq.cells_eq ht'.store.terms.store w
  have sameLevels : ∀ i, arenaCell t'.u.levels i = arenaCell s.t.u.levels i := fun i => by
    rw [arenaCell_eq_vals ht'.levels.mem, arenaCell_eq_vals orig.levels.mem, levels]
  have sameStrs : ∀ i, arenaCell t'.scope.strs i = arenaCell s.t.scope.strs i := fun i => by
    rw [arenaCell_eq_vals ht'.store.terms.store.strs, arenaCell_eq_vals w.strs, eq.strs]
  have names : TermNamesIn t' s.env.names :=
    ⟨fun i u hu => hrep.packed.termNames.levels i u (sameLevels i ▸ hu),
      fun i x hx => hrep.packed.termNames.nodes i x (sameNodes ▸ hx)⟩
  have fwd : TermsPrefix s.t t' := TermsPrefix.of_arenasEq (Layered.Check.TermsPrefix.refl s.t) eq levels
  let s' : parse.Input := { s with t := t' }
  have growFwd : ArenasExtend s s' := arenasExtend_terms_of_prefix orig ht' fwd
  have pf : BlockPackedFrame s s' :=
    BlockPackedFrame.of_terms_growth orig ht' fwd kept bases (fun h i x hc => h i x (sameStrs i ▸ hc))
  have bf : BlockFrame s s' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have eb : EnvBackingKept s.env s'.env := by simp [s', EnvBackingKept]
  have core' : RepStoreCore s' g.rows := {
    hrep.packed.storeCore with
    terms := ht'
    termNames := names
    envHandles := envHandlesIn_mono_terms orig.store.terms.store ht'.store.terms.store
      orig.levels.mem ht'.levels.mem hrep.packed.envHandles fwd
    unleased := Unleased.of_backing hrep.packed.unleased eb kept
    hintBasesUnpacked := kept.hintBasesUnpacked hrep.packed.hintBasesUnpacked
    levelMap := fun fm hf => hrep.packed.storeCore.levelMap fm (bases.2.2.2.2.2.2.2.2.symm.trans hf) }
  have hpacked' : RepPacked s' g.rows := RepPacked.of_blockPackedFrame hrep.packed core' pf bf
  have hviews' : RepViews s' k g.rows :=
    hrep.views.tables_grow growFwd rfl rfl rfl rfl (fun _ _ h => h) hrep.packed.envRows.names le_rfl
      (by rw [← arenaVals_length orig.levels.mem, ← arenaVals_length ht'.levels.mem, levels])
  have hmarks' : RepMarksM s' k g ctr := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpackH, hbaseL, _⟩ := kept
    refine {
      hrep.marks with
      chain := ?_
      savedBaseLen := fun m hm => hbaseL.trans (hrep.marks.savedBaseLen m hm)
      savedPackedHints := fun m hm => hpackH.trans (hrep.marks.savedPackedHints m hm)
      savedBaseImage := fun m hm img himg =>
        (hrep.marks.savedBaseImage m hm img himg).of_blockPackedFrame pf }
    obtain ⟨h1, _, h3⟩ := List.pairwise_append.mp hrep.marks.chain
    refine List.pairwise_append.mpr ⟨h1, List.pairwise_singleton .., fun x hx y hy => ?_⟩
    cases List.mem_singleton.mp hy
    exact (h3 x hx s.t (List.mem_singleton_self _)).trans fwd
  obtain ⟨hcaches', hjobs'⟩ :=
    term_growth_caches_jobs hrep.live orig ht' hrep.caches hrep.jobs growFwd
  exact ⟨growFwd,
    ⟨hrep.notFailed, hpacked', hrep.partialShape,
     hrep.live.grow growFwd.2.2.1 orig.levels.mem ht'.levels.mem growFwd.2.2.2.1,
     hviews', hmarks', hcaches', hjobs', hrep.identityOK.of_arenasExtend growFwd, hrep.prefixSafeRowRefs⟩,
    fun hok => ⟨checked, hok ▸ validate⟩⟩

/-- Non-dependent wrapper for the opaque identity shape produced by `parse.Input.install`. -/
private def OpaqueIdentityOK (kind : env.Kind) (val : Option U32) (isThm fp : Bool)
    (o : Option (alloc.sync.Arc env.Identity)) : Prop :=
  match kind, val with
  | .Opaque, some v =>
    if fp then ∃ fpv, o = some (alloc.sync.Arc.new (.Theorem fpv))
    else o = some (alloc.sync.Arc.new (.Body v isThm))
  | _, _ => o = none

private theorem deferred_row_literals {s : parse.Input} {rawRow : env.Decl}
    {val : Option U32} {isThm : Bool} {d : Model.Decl} {row : Model.Row}
    {o : Option (alloc.sync.Arc env.Identity)}
    (hden : DenotesInstallInput s rawRow val isThm d) (hnotImm : ¬ Model.Immediate d)
    (rowDen : DenotesRow s { rawRow with identity := o } row) :
    (Model.RowHasNatTree row → Model.DeclHasNatTree d) ∧
    (Model.RowHasStrTree row → Model.DeclHasStrTree d) := by
  have hrowNatToDecl : Model.RowHasNatTree row → Model.DeclHasNatTree d := fun hnat => by
    cases d with
    | «axiom» sig0 flag =>
      cases flag
      · obtain ⟨ds, _, kd, _, _, _, _, _⟩ := hden
        have hkd := rowDen.kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        rcases hnat with h1 | h2
        · dsimp only [Model.DeclHasNatTree]; rwa [← DenotesTerm.functional rowDen.type ds.2.2]
        · simp [hrk] at h2
      · exact (hnotImm trivial).elim
    | definition sig0 v0 _ sf0 =>
      cases sf0
      · obtain ⟨_, _, ds, _, den0, _, kd, _, _, _, _, _⟩ := hden
        have hkd := rowDen.kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        rcases hnat with h1 | h2
        · exact .inl (by rwa [← DenotesTerm.functional rowDen.type ds.2.2])
        · simp only [hrk] at h2; exact .inr (by rwa [← DenotesTerm.functional hkd.1 den0])
      all_goals exact (hnotImm trivial).elim
    | «theorem» sig0 v0 =>
      obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
      have hkd := rowDen.kind; rw [kd] at hkd
      cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
      rcases hnat with h1 | h2
      · exact .inl (by rwa [← DenotesTerm.functional rowDen.type ds.2.2])
      · simp [hrk] at h2
    | «opaque» sig0 v0 flag =>
      cases flag
      · obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
        have hkd := rowDen.kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        rcases hnat with h1 | h2
        · exact .inl (by rwa [← DenotesTerm.functional rowDen.type ds.2.2])
        · simp [hrk] at h2
      · exact (hnotImm trivial).elim
    | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
  have hrowStrToDecl : Model.RowHasStrTree row → Model.DeclHasStrTree d := fun hstr => by
    cases d with
    | «axiom» sig0 flag =>
      cases flag
      · obtain ⟨ds, _, kd, _, _, _, _, _⟩ := hden
        have hkd := rowDen.kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        rcases hstr with h1 | h2
        · dsimp only [Model.DeclHasStrTree]; rwa [← DenotesTerm.functional rowDen.type ds.2.2]
        · simp [hrk] at h2
      · exact (hnotImm trivial).elim
    | definition sig0 v0 _ sf0 =>
      cases sf0
      · obtain ⟨_, _, ds, _, den0, _, kd, _, _, _, _, _⟩ := hden
        have hkd := rowDen.kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        rcases hstr with h1 | h2
        · exact .inl (by rwa [← DenotesTerm.functional rowDen.type ds.2.2])
        · simp only [hrk] at h2; exact .inr (by rwa [← DenotesTerm.functional hkd.1 den0])
      all_goals exact (hnotImm trivial).elim
    | «theorem» sig0 v0 =>
      obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
      have hkd := rowDen.kind; rw [kd] at hkd
      cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
      rcases hstr with h1 | h2
      · exact .inl (by rwa [← DenotesTerm.functional rowDen.type ds.2.2])
      · simp [hrk] at h2
    | «opaque» sig0 v0 flag =>
      cases flag
      · obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
        have hkd := rowDen.kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        rcases hstr with h1 | h2
        · exact .inl (by rwa [← DenotesTerm.functional rowDen.type ds.2.2])
        · simp [hrk] at h2
      · exact (hnotImm trivial).elim
    | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
  exact ⟨hrowNatToDecl, hrowStrToDecl⟩

private theorem visible_safe_literal {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hrepS : RepM s k g ctr) : ∀ {h rawD nm}, DenotesName s h nm → g.rows h = some rawD →
      rawD.unsafe_ = false → rawD.«partial» = false → s.views.visible h = .ok true →
      (∃ r0 ∈ Model.logical k.toK.entries, r0.name = nm) ∧ Model.Visible k nm := by
  intro h rawD nm hdn hrow hu hp hvis
  obtain ⟨rEff, hrEffMem, hrEffDen⟩ := hrepS.views.effectiveBackward h rawD hrow
  have hdenS : DenotesName s h rEff.name := hrepS.packed.envRows.names h rawD hrow ▸ hrEffDen.name
  have hsame : rEff.name = nm := hdenS.functional hdn
  have hsafeEff : rEff.safe = true := by
    simp [Model.Row.safe, hrEffDen.unsafeEq.symm.trans hu, hrEffDen.partialEq.symm.trans hp]
  obtain ⟨r0, hr0All, hr0Eq⟩ := List.mem_map.mp hrEffMem
  have hsafe0 : r0.safe = true := by
    unfold Model.maskRow at hr0Eq
    split at hr0Eq
    · rw [← hr0Eq] at hsafeEff; simp [Model.Row.safe] at hsafeEff
    · rw [hr0Eq]; exact hsafeEff
  have hr0Nm : r0.name = nm := by
    have hm : (Model.maskRow k.masked r0).name = r0.name := by unfold Model.maskRow; split <;> rfl
    rw [← hm, hr0Eq, hsame]
  exact ⟨⟨r0, List.mem_filter.mpr ⟨hr0All, hsafe0⟩, hr0Nm⟩,
    (hrepS.views.viewMatch.2.2.2 h nm (by simp [hrow]) (hsame ▸ hdenS)).mp hvis⟩

private theorem deferred_mentions {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm : Bool} {d : Model.Decl} {row : Model.Row}
    {o : Option (alloc.sync.Arc env.Identity)}
    (hrepS : RepM s k g ctr) (hden : DenotesInstallInput s rawRow val isThm d)
    (hnotImm : ¬ Model.Immediate d) (rowDen : DenotesRow s { rawRow with identity := o } row)
    (htypeMentions : ∀ tm, DenotesTerm s rawRow.ty tm →
      (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
      (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
      (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
        ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true))
    (hvalMentions : ∀ v, val = some v → ∀ tm, DenotesTerm s v tm →
      (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
      (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
      (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
        ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true)) :
    (∀ nm ∈ d.mentions ++ ([row]).flatMap Model.Row.refs,
      nm ∈ (Model.allRows k.toK.entries).map (·.name) ∧ Model.Visible k nm) ∧
    (Model.DeclHasNatTree d → ∀ nm ∈ Model.natLitNames,
      (∃ r0 ∈ Model.logical k.toK.entries, r0.name = nm) ∧ Model.Visible k nm) ∧
    (Model.DeclHasStrTree d → StringPackageAdmitted s) := by
  obtain ⟨_, _, _, _, _, _, sig, denSig, _⟩ := deferred_install_inputs hden hnotImm
  have hmentBoth : ∀ nm ∈ d.mentions ++ ([row]).flatMap Model.Row.refs,
      nm ∈ (Model.allRows k.toK.entries).map (·.name) ∧ Model.Visible k nm := by
    have hrowRefs : row.refs ⊆ d.mentions := by
      have htyEq : row.type = sig.type := DenotesTerm.functional rowDen.type denSig.2.2
      cases d with
      | «axiom» sig0 flag =>
        cases flag
        · obtain ⟨ds, _, kd, _, _, _, _, _⟩ := hden
          have hkd := rowDen.kind; rw [kd] at hkd
          cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
          intro x hx; simp [Model.Row.refs, Model.Kind.refs, hrk, htyEq,
            DenotesTerm.functional denSig.2.2 ds.2.2] at hx ⊢; exact hx
        · exact (hnotImm trivial).elim
      | definition sig0 v0 h0 sf0 =>
        cases sf0
        · obtain ⟨_, _, ds, _, den0, _, kd, _, _, _, _, _⟩ := hden
          have hkd := rowDen.kind; rw [kd] at hkd
          cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
          intro x hx
          simp only [Model.Row.refs, Model.Kind.refs, hrk, htyEq, DenotesTerm.functional denSig.2.2 ds.2.2,
            DenotesTerm.functional hkd.1 den0, Model.Decl.mentions] at hx ⊢
          exact hx
        all_goals exact (hnotImm trivial).elim
      | «theorem» sig0 v0 =>
        obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
        have hkd := rowDen.kind; rw [kd] at hkd
        cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
        intro x hx; simp [Model.Row.refs, Model.Kind.refs, Model.Decl.mentions, hrk, htyEq,
          DenotesTerm.functional denSig.2.2 ds.2.2] at hx ⊢; exact .inl hx
      | «opaque» sig0 v0 flag =>
        cases flag
        · obtain ⟨_, ds, _, _, kd, _, _, _, _, _⟩ := hden
          have hkd := rowDen.kind; rw [kd] at hkd
          cases hrk : row.kind <;> rw [hrk] at hkd <;> simp [DenotesKind] at hkd
          intro x hx; simp [Model.Row.refs, Model.Kind.refs, Model.Decl.mentions, hrk, htyEq,
            DenotesTerm.functional denSig.2.2 ds.2.2] at hx ⊢; exact .inl hx
        · exact (hnotImm trivial).elim
      | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
    intro nm hmem
    have hdm : nm ∈ d.mentions := by
      simp only [List.mem_append, List.flatMap_singleton] at hmem
      exact hmem.elim id (fun h => hrowRefs h)
    have hdeclOf : ∃ h, DenotesName s h nm ∧ Declared s h := by
      cases d with
      | «axiom» sig0 _ => exact (htypeMentions sig0.type hden.1.2.2).1 nm hdm
      | definition sig0 v0 _ sf0 =>
        obtain ⟨root, _, ds, _, den0, _, _, _, _, _, atVal, _⟩ := hden
        exact (List.mem_append.mp hdm).elim ((htypeMentions _ ds.2.2).1 nm) ((hvalMentions root atVal _ den0).1 nm)
      | «theorem» sig0 v0 =>
        obtain ⟨root, ds, _, den0, _, _, _, _, atVal, _⟩ := hden
        exact (List.mem_append.mp hdm).elim ((htypeMentions _ ds.2.2).1 nm) ((hvalMentions root atVal _ den0).1 nm)
      | «opaque» sig0 v0 _ =>
        obtain ⟨root, ds, _, den0, _, _, _, _, atVal, _⟩ := hden
        exact (List.mem_append.mp hdm).elim ((htypeMentions _ ds.2.2).1 nm) ((hvalMentions root atVal _ den0).1 nm)
      | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
    obtain ⟨h, hdn, hdec⟩ := hdeclOf
    exact hrepS.views.visibleModelRow hrepS.packed.envRows hdn hdec
  have hnatOfDecl : Model.DeclHasNatTree d → ∀ nm ∈ Model.natLitNames,
      (∃ r0 ∈ Model.logical k.toK.entries, r0.name = nm) ∧ Model.Visible k nm := by
    intro hdNat nm hnm
    have hgot : ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true := by
      cases d with
      | «axiom» sig0 _ => exact (htypeMentions sig0.type hden.1.2.2).2.2 hdNat nm hnm
      | definition sig0 v0 _ _ =>
        obtain ⟨root, _, ds, _, den0, _, _, _, _, _, atVal, _⟩ := hden
        exact hdNat.elim (fun h => (htypeMentions _ ds.2.2).2.2 h nm hnm)
          (fun h => (hvalMentions root atVal _ den0).2.2 h nm hnm)
      | «theorem» sig0 v0 =>
        obtain ⟨root, ds, _, den0, _, _, _, _, atVal, _⟩ := hden
        exact hdNat.elim (fun h => (htypeMentions _ ds.2.2).2.2 h nm hnm)
          (fun h => (hvalMentions root atVal _ den0).2.2 h nm hnm)
      | «opaque» sig0 v0 _ =>
        obtain ⟨root, ds, _, den0, _, _, _, _, atVal, _⟩ := hden
        exact hdNat.elim (fun h => (htypeMentions _ ds.2.2).2.2 h nm hnm)
          (fun h => (hvalMentions root atVal _ den0).2.2 h nm hnm)
      | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
    obtain ⟨h, rawD, hdn, hrow, hvis⟩ := hgot
    have hnmSp : nm ∈ Model.spelledNames := by
      simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> decide
    obtain ⟨_, hcell⟩ := spelledName_cell hrepS.packed.keys.keys.tables hnmSp hdn
    have hresText : toStr (nm.toStringWithSep "." false) ∈ reservedTexts := by
      simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl
      · have hs : (`Nat).toStringWithSep "." false = "Nat" := by decide
        rw [hs]; simp [reservedTexts]
      · have hs : (`Nat.zero).toStringWithSep "." false = "Nat.zero" := by decide
        rw [hs]; simp [reservedTexts]
      · have hs : (`Nat.succ).toStringWithSep "." false = "Nat.succ" := by decide
        rw [hs]; simp [reservedTexts]
    have ⟨hu, hp⟩ := hrepS.live.reservedSafe h rawD _ hrow hcell hresText
    exact visible_safe_literal hrepS hdn hrow hu hp hvis
  have hstrAdmOfDecl : Model.DeclHasStrTree d → StringPackageAdmitted s := fun hdStr => by
    cases d with
    | «axiom» sig0 _ => exact (htypeMentions sig0.type hden.1.2.2).2.1 hdStr
    | definition sig0 v0 _ _ =>
      obtain ⟨root, _, ds, _, den0, _, _, _, _, _, atVal, _⟩ := hden
      exact hdStr.elim (htypeMentions _ ds.2.2).2.1 (hvalMentions root atVal _ den0).2.1
    | «theorem» sig0 v0 =>
      obtain ⟨root, ds, _, den0, _, _, _, _, atVal, _⟩ := hden
      exact hdStr.elim (htypeMentions _ ds.2.2).2.1 (hvalMentions root atVal _ den0).2.1
    | «opaque» sig0 v0 _ =>
      obtain ⟨root, ds, _, den0, _, _, _, _, atVal, _⟩ := hden
      exact hdStr.elim (htypeMentions _ ds.2.2).2.1 (hvalMentions root atVal _ den0).2.1
    | «quotient» _ _ | «inductive» _ _ | mutualDefs _ _ => exact hden.elim
  exact ⟨hmentBoth, hnatOfDecl, hstrAdmOfDecl⟩

/-- Build `Model.KM.Step.declareDeferred` and post-`RepM` (handling both idle and active views)
from a validated, inserted, and queued unflagged single constant (`Axiom false`, `Definition Safe`,
`Theorem`, `Opaque false`). -/
private theorem deferred_single_install_repM {blake3 : List UInt8 → Model.Digest}
    {s b prep inserted before out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool} {d : Model.Decl}
    {o : Option (alloc.sync.Arc env.Identity)} {lim : limits.Limits} {t₁ : term.Terms}
    {names types : alloc.vec.Vec U32}
    (hrepS : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hrepB : RepM b k g ctr) (hrepP : RepM prep k g ctr)
    (hgrowB : ArenasExtend s b) (hgrowFwd : ArenasExtend s prep)
    (hprepEnv : prep.env = s.env) (hprepViews : prep.views = s.views)
    (hprepRoot : prep.root = s.root)
    (hden : DenotesInstallInput s rawRow val isThm d)
    (hnotImm : ¬ Model.Immediate d) (hfp : fp = true → isThm = true)
    (htypeClosed : s.check_closed rawRow.name rawRow.ty = .ok (.Ok ()))
    (hvalClosed : ∀ v, val = some v → s.check_closed rawRow.name v = .ok (.Ok ()))
    (htypeRoot : RootOK s rawRow.name rawRow.ty)
    (hvalRoot : ∀ v, val = some v → RootOK s rawRow.name v)
    (htypeMentions : ∀ tm, DenotesTerm s rawRow.ty tm →
      (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
      (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
      (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
        ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true))
    (hvalMentions : ∀ v, val = some v → ∀ tm, DenotesTerm s v tm →
      (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
      (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
      (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
        ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true))
    (hidOK : OpaqueIdentityOK rawRow.kind val isThm fp o)
    (hvalSig : builtins.validate b.t b.env b.context { rawRow with identity := o } = .ok (.Ok (), t₁))
    (hinsArc : prep.insert_decl_arc (alloc.sync.Arc.new { rawRow with identity := o }) = .ok (.Ok (), inserted))
    (hjobsAppend : before.jobs.val = inserted.jobs.val ++
      [⟨alloc.sync.Arc.new { rawRow with identity := o }, val, isThm, lim, prep.context⟩])
    (hbeforeShape : before = { inserted with count := before.count, jobs := before.jobs })
    (hnamesVal : names.val = [rawRow.name]) (htypesVal : types.val = [])
    (hroot : s.root = true → (∀ key ∈ names.val, g.rows key = none) →
      declaration.Input.root_declaration s names.deref true = .ok (.Ok ()))
    (hscreen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (hregActive : before.views.current.isSome → (∀ key ∈ names.val, g.rows key = none) →
      ∀ rows', RepPacked before rows' → before.views = s.views →
        parse.views.Input.register_installed before names.deref types.deref = .ok out)
    (hregInactive : before.views.current = none → out = before) :
    ∃ k' g', g'.marks = g.marks ∧ ArenasExtend s out ∧
      QuotEqNameM6 k' ∧ EqRoutePreserved s out g.rows ∧
      Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
      RepM out k' g' ctr := by
  let rowRaw : env.Decl := { rawRow with identity := o }
  obtain ⟨flags, _, ordinary, params, defValue, _, _, _, _⟩ :=
    deferred_install_inputs hden hnotImm
  obtain ⟨row, rowDen, layout, identityOK⟩ :=
    deferred_model_row hrepS.packed.keys.keys hden hnotImm hfp
  have ins : parse.Input.insert_decl prep rowRaw = .ok (.Ok (), inserted) := by
    unfold parse.Input.insert_decl
    simpa only [lift, bind_ok] using hinsArc
  have envInsert : prep.env.insert rowRaw = .ok (.Ok (), inserted.env) := insert_decl_env ins
  obtain ⟨vacant, tableIns, namesKept, nameMapKept, keysKept, _⟩ :=
    env_insert_rows hrepP.packed.envRows envInsert
  have denPrep : DenotesRow prep rowRaw row := (rowDen o).mono hgrowFwd
  have modelFresh := install_fresh_name_repM hrepP.views hrepP.packed.keys.keys hrepP.packed.envRows hinv
    denPrep.name envInsert
  have typeClosedPrep : TermClosed prep.t rowRaw.ty :=
    termClosed_mono (check_closed_ok hrepS.packed.terms.phys.store htypeClosed).toTermClosed hgrowFwd.2.2.1
  have valClosedPrep : ∀ v hints, rowRaw.kind = .Definition v hints → ValueClosed prep.t v := fun v hints hk =>
    (check_closed_ok hrepS.packed.terms.phys.store (hvalClosed v (defValue v hints hk))).mono hgrowFwd.2.2.1.cells
  obtain ⟨namesOK, handlesOK, rowOK⟩ :=
    plain_row_admissible_of_arenas hrepP.packed.keys.keys hrepP.packed.terms.phys denPrep ordinary
      typeClosedPrep valClosedPrep (fun _ _ _ => flags)
  have hreserved : Model.ReservedOK (Model.allRows k.toK.entries) row :=
    deferred_model_reserved (entries := k.toK.entries) hrepB.packed.keys.keys hrepB.packed.terms.phys
      (fun text fixed h hr => by
        obtain ⟨nm, hdn, hcell, hall, _⟩ := repM_cached_resolve_row hrepB hinv fixed hr
        exact ⟨nm, hdn, hcell, hall⟩)
      ((rowDen o).mono hgrowB) ordinary
      (termClosed_mono (check_closed_ok hrepS.packed.terms.phys.store htypeClosed).toTermClosed hgrowB.2.2.1)
      flags hvalSig
  have hrowsOf : Model.RowsOf k.toK.entries d ([row]) := layout k.toK.entries modelFresh hreserved
  obtain ⟨sp, hspProps, hspIff⟩ := repM_cached_spelled hrepP hinv
  have hallFresh : ∀ key ∈ names.val, g.rows key = none := by
    intro key hmem
    rw [hnamesVal, List.mem_singleton] at hmem
    exact hmem ▸ vacant
  have hrootActive : s.root = true → s.views.current.isSome := fun hr => by
    have hrd := hroot hr hallFresh
    cases hcur : s.views.current with
    | some _ => rfl
    | none =>
      unfold declaration.Input.root_declaration parse.views.Input.in_module at hrd
      simp only [hcur, core.option.Option.is_some, Option.isSome, bind_ok,
        Bool.false_eq_true, ↓reduceIte] at hrd
      unwind hrd
      cases Result.ok_injective hrd
  have hrootView : k.isRoot = true → k.view.isSome := fun hk => by
    have hr : s.root = true := hrepS.views.rootEq.trans hk
    have hcur := hrootActive hr
    cases hkv : k.view with
    | none => rw [hrepS.views.viewMatch.1.mpr hkv] at hcur; cases hcur
    | some _ => rfl
  have hrowNotQuot : ∀ qk fam eq, row.kind ≠ .quotient qk fam eq := fun qk fam eq hk => by
    have hd := (rowDen o).kind; rw [hk] at hd
    cases hk' : rawRow.kind <;> simp [hk', plainKind, DenotesKind] at ordinary hd ⊢
  obtain ⟨hmentBoth, hnatOfDecl, hstrAdmOfDecl⟩ :=
    deferred_mentions hrepS hden hnotImm (rowDen o) htypeMentions hvalMentions
  obtain ⟨hrowNatToDecl, hrowStrToDecl⟩ := deferred_row_literals hden hnotImm (rowDen o)
  have hviewOK : Model.DeclareViewOK k d sp ([row]) := by
    refine ⟨hrootView, hspProps, fun n hn => .inl (hmentBoth n hn),
      fun r hr qk fam eq hq _ => (hrowNotQuot qk fam eq (List.mem_singleton.mp hr ▸ hq)).elim,
      ?_, ?_⟩
    · rintro ⟨r, hr, _, hnat⟩ nm hnm
      rw [List.mem_singleton.mp hr] at hnat
      obtain ⟨⟨r0, hr0, rfl⟩, hvis⟩ := hnatOfDecl (hrowNatToDecl hnat) nm hnm
      exact ⟨List.mem_map_of_mem hr0, hvis⟩
    · rintro ⟨r, hr, _, hstr⟩ nm hnm
      rw [List.mem_singleton.mp hr] at hstr
      obtain ⟨_, n, rawD, _, _, hspell, hdecl, hu, hp, hdn⟩ := hstrAdmOfDecl (hrowStrToDecl hstr) nm hnm
      have hrow : g.rows n = some rawD := Result.ok_injective ((hrepS.packed.envRows.map n).symm.trans hdecl)
      have hvis := (spelling_positive hrepS.packed.envRows hspell).2.2.2
      obtain ⟨⟨r0, hr0, rfl⟩, hvisM⟩ := visible_safe_literal hrepS hdn hrow hu hp hvis
      exact ⟨List.mem_map_of_mem hr0, hvisM⟩
  let entry : Model.MEntry := ⟨⟨d, [row], false, sp⟩, k.view.map (·.module), false⟩
  let k' : Model.KM := { k with entries := k.entries ++ [entry] }
  let g' : RepGhost := { g with rows := Function.update g.rows rowRaw.name (some rowRaw) }
  have hstep : Model.KM.Step blake3 k (.session (.declare d)) .ok k' :=
    .declareDeferred hrepS.notFailed.2 hnotImm hrowsOf hviewOK
  have hquot' : QuotEqNameM6 k' := fun e he r hr qk fam eq hk => by
    rcases List.mem_append.mp he with h | h
    · exact hquot e h r hr qk fam eq hk
    · cases List.mem_singleton.mp h
      cases List.mem_singleton.mp hr
      exact (hrowNotQuot qk fam eq hk).elim
  have hnatSpellP : Model.DeclHasNatTree d → ∀ nm ∈ Model.natLitNames,
      ∃ text h, SpellingText text ∧ parse.views.Input.spelling prep text = .ok (some h) ∧ DenotesName prep h nm := by
    intro hdNat nm hnm
    have hfix : nm ∈ fixedSupportNames := by
      simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl <;> decide
    obtain ⟨hlog, hvis⟩ := hnatOfDecl hdNat nm hnm
    have hpar : ∀ par suf, nm = .str par suf → par ≠ .anonymous →
        ∃ rP ∈ Model.logical k.toK.entries, rP.name = par ∧ Model.Visible k par := by
      intro par suf heq hne
      simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl
      · cases heq; exact (hne rfl).elim
      · cases heq
        obtain ⟨⟨rP, hrP, hrPNm⟩, hvP⟩ := hnatOfDecl hdNat `Nat (by simp [Model.natLitNames])
        exact ⟨rP, hrP, hrPNm, hvP⟩
      · cases heq
        obtain ⟨⟨rP, hrP, hrPNm⟩, hvP⟩ := hnatOfDecl hdNat `Nat (by simp [Model.natLitNames])
        exact ⟨rP, hrP, hrPNm, hvP⟩
    obtain ⟨text, h, hspT, hspell, _, hdn⟩ := visible_fixedSupport_spelling hrepP hinv hfix hlog hvis hpar
    exact ⟨text, h, hspT, hspell, hdn⟩
  obtain ⟨hNatC, hBoolC, hNatL, hStrL⟩ := module_deferred_jobs_support (sp := sp) (d := d) (rs := [row])
    hrepP hinv hspIff (fun nm hm => (hspProps nm hm).2.2.2) (fun nm hm => (hmentBoth nm hm).2)
    hnatSpellP (fun hstr => StringPackageAdmitted.congr hprepEnv hprepViews (hstrAdmOfDecl hstr))
  -- Build the common pre-registration frame at `before`.
  have hwellFormed : PackedDeclOK prep rowRaw :=
    ⟨namesOK, handlesOK, fun _ kind => by rw [kind] at ordinary; exact ordinary.elim⟩
  obtain ⟨_, hpackedIns⟩ := insertDeclPacked hrepP.packed hwellFormed ins
  obtain ⟨hinsRec, hinsProg⟩ := insert_decl_frame ins
  have htermsIns : inserted.t = prep.t := by rw [hinsRec]
  have hviewsIns : inserted.views = prep.views := by rw [hinsRec]
  have hjobsIns : inserted.jobs = prep.jobs := by rw [hinsRec]
  have hinsGrow : ArenasExtend prep inserted :=
    ⟨by rw [htermsIns]; exact Layered.Check.TermsPrefix.refl _,
     ⟨by rw [namesKept], by rw [keysKept]⟩,
     by rw [htermsIns]; exact TermArenasExtend.refl _,
     by rw [htermsIns]; exact ArenaExtends.refl _,
     by rw [namesKept]; exact ArenaExtends.refl _,
     by rw [keysKept]; exact ArenaExtends.refl _⟩
  have hinsBack : ArenasExtend inserted prep :=
    ⟨by rw [htermsIns]; exact Layered.Check.TermsPrefix.refl _,
     ⟨by rw [namesKept], by rw [keysKept]⟩,
     by rw [htermsIns]; exact TermArenasExtend.refl _,
     by rw [htermsIns]; exact ArenaExtends.refl _,
     by rw [namesKept]; exact ArenaExtends.refl _,
     by rw [keysKept]; exact ArenaExtends.refl _⟩
  have hbeforeGrow : ArenasExtend prep before := by rw [hbeforeShape]; exact hinsGrow
  have hpackedBefore : RepPacked before g'.rows :=
    repPacked_of_fields hpackedIns (congrArg (·.t) hbeforeShape) (congrArg (·.env) hbeforeShape)
      (congrArg (·.views) hbeforeShape) (by rw [hbeforeShape]; exact hpackedIns.depsTail)
  have hliveIns : EnvOK inserted.t inserted.env synthetic.Context.LIVE g'.rows := by
    rw [htermsIns]; exact hrepP.live.insert envInsert rowOK
  have hliveBefore : EnvOK before.t before.env synthetic.Context.LIVE g'.rows := by
    rw [congrArg (·.t) hbeforeShape, congrArg (·.env) hbeforeShape]; exact hliveIns
  have hdcIns : DeclsClosed inserted.t inserted.env := by
    have hroots : ∀ root ∈ declRoots rowRaw, RootOK prep rowRaw.name root := by
      intro root hmem
      have hokS := hrepS.packed.terms.phys.store
      have hltTy : rowRaw.ty.val < termLen s.t.scope :=
        (check_closed_ok hokS htypeClosed).toTermClosed.lt (TermArenasExtend.refl _) hokS.terms.store
      cases kd : rawRow.kind with
      | Axiom =>
        simp only [rowRaw, kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rw [hmem]; exact rootOK_mono_terms hokS hgrowFwd.2.2.1 hltTy hprepEnv hprepViews htypeRoot
      | Definition vDef hints =>
        simp only [rowRaw, kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hEq | hEq
        · rw [hEq]; exact rootOK_mono_terms hokS hgrowFwd.2.2.1 hltTy hprepEnv hprepViews htypeRoot
        · rw [hEq]
          have hv := defValue vDef hints kd
          have hltV : vDef.val < termLen s.t.scope :=
            (check_closed_ok hokS (hvalClosed vDef hv)).toTermClosed.lt (TermArenasExtend.refl _) hokS.terms.store
          exact rootOK_mono_terms hokS hgrowFwd.2.2.1 hltV hprepEnv hprepViews (hvalRoot vDef hv)
      | Opaque =>
        simp only [rowRaw, kd, declRoots, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rw [hmem]; exact rootOK_mono_terms hokS hgrowFwd.2.2.1 hltTy hprepEnv hprepViews htypeRoot
      | _ => simp only [kd, plainKind] at ordinary
    have hmeta : declMeta rowRaw = [] := by
      cases kd : rawRow.kind with
      | Axiom | Definition _ _ | Opaque => simp only [rowRaw, kd, declMeta]
      | _ => simp only [kd, plainKind] at ordinary
    exact declsClosed_insert_rootOK hrepP.caches.declsClosed hrepP.packed.envRows ins (fun _ => ordinary) hmeta hroots
  let job : parse.Job := ⟨alloc.sync.Arc.new rowRaw, val, isThm, lim, prep.context⟩
  have hcovered : ∀ j ∈ before.jobs.val, j ∈ prep.jobs.val ∨ j.context = prep.context := by
    intro j hj
    rw [hjobsAppend, hjobsIns, List.mem_append, List.mem_singleton] at hj
    exact hj.imp id (fun heq => congrArg parse.Job.context heq)
  have hcachesJobs : RepCaches { inserted with jobs := before.jobs } g' :=
    insert_decl_caches_jobs_of_routes hrepP.packed.envRows hrepP.packed.keys.keys.tables
      (repM_active_route_total hrepP hinv)
      (fun q => hrepP.packed.nameMapFlat.total q trivial)
      hrepP.caches hliveIns hinsGrow ins before.jobs hcovered hdcIns
  have hcachesBefore : RepCaches before g' :=
    hcachesJobs.of_repStep (hbeforeShape.symm ▸ RepStep.of_count before.count)
  have hmarksBefore : RepMarksM before k' g' ctr :=
    append_insert_marks entry hrepP.marks hrepP.packed.envRows (SPOnly.refl prep) ins hbeforeShape
  have hjobShape : k'.toK = { k.toK with entries := k.toK.entries ++ [entry.toEntry] } := by
    simp [k', Model.KM.toK]
  have hdead : job.context.live = false := hrepP.caches.cached.2.1
  have hctxEnv : EnvOK prep.t prep.env job.context g.rows := by
    apply envOK_change_ctx hrepP.live
    intro text n hresText hres
    have hfixed : SpellingText text := by
      simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at hresText
      rcases hresText with rfl | rfl | rfl | rfl | rfl
      · exact ⟨11, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩
      · exact ⟨13, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩
      · exact ⟨12, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩
      · exact ⟨3, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩
      · exact ⟨2, by rw [synthetic.SPELLINGS, Array.make_val]; rfl⟩
    exact (repM_cached_resolve_row hrepP hinv hfixed hres).choose_spec.2.1
  have hjobGood : JobOK inserted g'.rows job := by
    refine ⟨Function.update_self _ _ _, flags, params,
      ⟨hdead, Nat.le_trans hrepP.caches.cached.2.2.1 hinsProg.1⟩, ?_,
      htermsIns.symm ▸ hctxEnv.insert envInsert rowOK,
      ⟨htermsIns.symm ▸ typeClosedPrep, fun e he => htermsIns.symm ▸
        termClosed_mono (check_closed_ok hrepS.packed.terms.phys.store
          (hvalClosed e (Option.mem_toList.mp he))).toTermClosed hgrowFwd.2.2.1⟩⟩
    intro i text key hs hm
    rw [resolve_nonlive_env hdead text (ev := prep.env)]
    exact hrepP.caches.cached.1 i text key hs hm
  have hbodyS : JobBodyMatches s job d := deferred_job_body hden hnotImm rfl rfl
  have hbodyIns : JobBodyMatches inserted job d := by
    have hgrowSI : ArenasExtend s inserted := hgrowFwd.trans hinsGrow
    cases d <;> try exact hbodyS
    case' «axiom» _ flag => cases flag
    case' definition _ _ _ sf => cases sf
    case' «opaque» _ _ flag => cases flag
    all_goals first
      | exact hbodyS
      | obtain ⟨v, hv, hdn, hthm⟩ := hbodyS; exact ⟨v, hv, hdn.mono hgrowSI, hthm⟩
  have hprefixJobs := insert_decl_keeps_jobs_of_rows (e := { entry.toEntry with checked := true })
    hrepP.packed.envRows hrepP.jobs rfl rowOK hinsGrow ins
  have hjobsBefore : RepJobs before k'.toK g' := by
    have hjb := deferred_jobs_append hprefixJobs rfl hjobsAppend
      (fun j hj hgen => hrepP.jobs.gensCached j (hjobsIns ▸ hj) hgen)
      (fun hgen => by
        rcases hinsProg.2 with hk | hfresh
        · exact hk.symm
        · have hb : job.context.generation.val ≤ prep.generations.val := hrepP.caches.cached.2.2.1
          rw [hgen] at hb; exact (not_lt_of_ge hb hfresh).elim)
      hjobGood ⟨row, rfl, Function.update_self _ _ _, denPrep.mono hinsGrow⟩ hbodyIns
      (fun nm hm => (hmentBoth nm (List.mem_append_left _ hm)).1)
      (fun text fixed h hr => by
        rw [resolve_nonlive_env hdead text (ev := prep.env)] at hr
        obtain ⟨nm, hdn, hcell, hall, _⟩ := repM_cached_resolve_row hrepP hinv fixed hr
        exact ⟨nm, hdn.mono hinsGrow, namesKept ▸ hcell, hall⟩)
      (fun nm hfix => (hspIff nm hfix).trans
        ⟨fun ⟨t, h, hf, hr, hd⟩ => ⟨t, h, hf, (resolve_nonlive_env hdead t).trans hr, hd.mono hinsGrow⟩,
         fun ⟨t, h, hf, hr, hd⟩ => ⟨t, h, hf, (resolve_nonlive_env hdead t).symm.trans hr, hd.mono hinsBack⟩⟩)
      hNatC hBoolC hNatL hStrL
    rw [hjobShape]
    exact hjb.of_repFields (hbeforeShape.symm ▸ RepFieldsEq.of_count before.count)
  have hidentBefore : DeclIdentityOK before k'.toK.entries g'.rows := by
    have hold := hrepP.identityOK.of_arenasExtend hbeforeGrow
    rw [hjobShape]
    intro n raw hit
    change Function.update g.rows rowRaw.name (some rowRaw) n = some raw at hit
    by_cases same : n = rowRaw.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at hit
      subst raw
      have hidPost := (identityOK o hidOK k.toK.entries sp).of_arenasExtend (hgrowFwd.trans hbeforeGrow)
      exact hidPost rowRaw.name rowRaw (Function.update_self _ _ _)
    · have hprev := hold n raw (by simpa only [Function.update_of_ne same] using hit)
      revert hprev
      split <;> intro found
      all_goals first
        | exact found
        | obtain ⟨e0, hm0, rest0⟩ := found; exact ⟨e0, List.mem_append_left _ hm0, rest0⟩
  have hprefixSafe : PrefixSafeRowRefs (k.toK.entries ++ [entry.toEntry]) := by
    intro i e hi ⟨e0, he0, hchk⟩ r hr huns hpar hkind ex hex n hn
    by_cases hlt : i < k.toK.entries.length
    · rw [List.getElem?_append_left hlt] at hi
      have htake : (k.toK.entries ++ [entry.toEntry]).take (i + 1) = k.toK.entries.take (i + 1) :=
        List.take_append_of_le_length (Nat.succ_le_of_lt hlt)
      rw [htake] at he0 ⊢
      exact hrepP.prefixSafeRowRefs i e hi ⟨e0, he0, hchk⟩ r hr huns hpar hkind ex hex n hn
    · have hge : k.toK.entries.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge] at hi
      cases hsub : i - k.toK.entries.length with
      | zero =>
        rw [hsub] at hi
        cases Option.some.inj hi
        cases List.mem_singleton.mp hr
        have hd := (rowDen o).kind
        cases hk' : rawRow.kind <;> cases hrk : row.kind <;>
          simp [hk', hrk, plainKind, DenotesKind, Model.Kind.isFormer] at ordinary hd hkind
      | succ m => rw [hsub] at hi; cases hi
  have hbeforeViews : before.views = prep.views := by rw [hbeforeShape, hviewsIns]
  have hbeforeViewsS : before.views = s.views := hbeforeViews.trans hprepViews
  have hnoFailBefore : before.transaction_failed = false := by
    rw [hbeforeShape, hinsRec]; exact hrepP.notFailed.1
  have hframeBefore :
      ArenasExtend prep before ∧ before.transaction_failed = false ∧ RepPacked before g'.rows ∧
      PartialShape before.env ∧ EnvOK before.t before.env synthetic.Context.LIVE g'.rows ∧
      RepMarksM before k' g' ctr ∧ RepCaches before g' ∧ RepJobs before k'.toK g' ∧
      DeclIdentityOK before k'.toK.entries g'.rows :=
    ⟨hbeforeGrow, hnoFailBefore, hpackedBefore,
     (congrArg (·.env) hbeforeShape).symm ▸ hdcIns.partialShape, hliveBefore,
     hmarksBefore, hcachesBefore, hjobsBefore, hidentBefore⟩
  have hnoMember : ∀ input q fam eq, DenotesKind input rowRaw.kind (.quotient q fam eq) → q = .type :=
    fun _ _ _ _ hd => by cases hk' : rawRow.kind <;> simp [rowRaw, hk', plainKind, DenotesKind] at ordinary hd ⊢
  have hnoRecursor : ∀ np ni nm nmin rules kf ind, rowRaw.kind ≠ .Recursor np ni nm nmin rules kf ind := by
    intro _ _ _ _ _ _ _ hk; rw [hk] at ordinary; exact ordinary
  cases view : k.view with
  | none =>
    have hidle : s.views.current = none := hrepS.views.viewMatch.1.mpr view
    have houtEq : out = before := hregInactive (by rw [hbeforeViewsS, hidle])
    rw [houtEq]
    have hviewsBefore : RepViews before k' g'.rows := by
      apply append_inactive_views hrepP.views hrepP.packed.envRows hrepP.packed.keys.keys hinv view
        hbeforeViews (by rw [hbeforeShape, hinsRec]) (by rw [hbeforeShape, hinsRec])
        (by rw [congrArg (·.env) hbeforeShape]; exact namesKept)
        (by rw [congrArg (·.env) hbeforeShape]; exact keysKept) vacant
        (denPrep.mono hbeforeGrow) (fun _ _ _ kind other => (other (hnoMember before _ _ _ kind)).elim)
        (entry := entry) rfl (by simp [entry, view])
        (by
          cases hr : prep.root
          · rfl
          · have hact := hrootActive (hprepRoot.symm.trans hr)
            rw [hidle] at hact; cases hact)
      obtain ⟨nd, no, rd, ro, count, bound⟩ := hrepP.views.declarationCounts
      obtain ⟨next, nextRead, nextCount⟩ := env_insert_count rd
        (by rw [hrepP.packed.envRows.map, vacant])
        (count.symm ▸ effectiveRows_room_at_fresh_key hrepP hinv vacant namesOK.1) envInsert
      exact ⟨next, no, by rwa [congrArg (·.env) hbeforeShape], hbeforeViews.symm ▸ ro,
        nextCount.trans (congrArg (· + 1) count), by omega⟩
    exact ⟨k', g', rfl, hgrowFwd.trans hbeforeGrow, hquot',
      (fun hact => by simp [hidle] at hact), hstep,
      ⟨⟨hnoFailBefore, hrepS.notFailed.2⟩, hpackedBefore,
       (congrArg (·.env) hbeforeShape).symm ▸ hdcIns.partialShape, hliveBefore,
       hviewsBefore, hmarksBefore, hcachesBefore, hjobsBefore, hidentBefore,
       by simpa [k', Model.KM.toK] using hprefixSafe⟩⟩
  | some v =>
    obtain ⟨ordinal, _, hactive, _⟩ := hrepS.views.viewMatch.2.2.1 v view
    have hreg : parse.views.Input.register_installed before names.deref types.deref = .ok out :=
      hregActive (by rw [hbeforeViewsS, hactive]; rfl) hallFresh g'.rows hpackedBefore hbeforeViewsS
    have hnamesEq : names.deref.val = [rowRaw.name] := by rw [Layered.Check.vec_deref_val]; exact hnamesVal
    have htypesEq : types.deref.val = [] := by rw [Layered.Check.vec_deref_val]; exact htypesVal
    have hnoMask : Model.maskRow k.masked row = row := by
      unfold Model.maskRow
      split
      · rename_i someMask
        obtain ⟨mask, member, same⟩ := List.any_eq_true.mp someMask
        have viewOK := hinv.viewOK
        rw [Model.ViewOK.eq_def, view] at viewOK
        obtain ⟨former, found, _, _, _⟩ := viewOK.2.2.2.2 mask member
        rw [List.take_length] at found
        change Model.findRow k.toK.entries mask.actualName = some former at found
        unfold Model.findRow at found
        have formerMem := List.mem_of_find?_eq_some found
        have formerName := beq_iff_eq.mp
          (List.find?_some (p := fun r : Model.Row => r.name == mask.actualName) found)
        exact (modelFresh.2.1 (List.mem_map.mpr ⟨former, formerMem, formerName.trans (beq_iff_eq.mp same)⟩)).elim
      · rfl
    have hwire : entry.wireRows = [row] := by
      change Model.wireRows d ([row]) = [row]
      cases d <;> first | rfl | exact hden.elim
    have howned : entry.owner = some v.module := by simp [entry, view]
    have hscreenP : parse.views.Input.screen_copy_name prep rowRaw.name = .ok (.Ok ()) := by
      have hs := hscreen rowRaw.name (by rw [hnamesVal]; exact List.mem_singleton_self _)
      unfold parse.views.Input.screen_copy_name at hs ⊢
      rwa [hprepViews, hprepEnv]
    have hrootUnprot : prep.root = true → synthetic.is_protected prep.env rowRaw.name = .ok false := fun hr => by
      rw [hprepEnv]
      exact root_declaration_unprotected (hroot (hprepRoot.symm.trans hr) hallFresh) rowRaw.name
        (hnamesEq.symm ▸ List.mem_singleton_self _)
    obtain ⟨hgrowOut, hrouteP, hpost⟩ := register_checked_single entry hrepP hinv view denPrep
      (fun _ _ _ _ _ kind other => (other (hnoMember out _ _ _ kind)).elim) hnoRecursor hnoMask rfl
      hwire howned (SPOnly.refl prep) ins hbeforeShape hscreenP hrootUnprot
      (fun _ _ hk => (hrowNotQuot _ _ _ hk).elim) hnamesEq htypesEq hreg hprefixSafe hframeBefore
    have hrouteS : EqRoutePreserved s out g.rows := fun hcur hkept disp dst hdn hvc hpres hvis =>
      hrouteP (hprepViews ▸ hcur) (hprepViews ▸ hkept) disp dst (hdn.mono hgrowFwd)
        (by unfold parse.views.Input.visible_constant; rw [hprepViews]; exact hvc)
        hpres (hprepViews ▸ hvis)
    exact ⟨k', g', rfl, hgrowFwd.trans hgrowOut, hquot', hrouteS, hstep, hpost⟩

-- Replaying the unflagged branch of `install` traverses ~15 monadic stages with twin cursors.
private noncomputable def unflaggedCheckPhase (s : parse.Input) (row : env.Decl) (val : Option U32) :
    Body pureSignature ((parse.Input × env.Kind × Option U32) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)) :=
  (Twin.Body.Kernel.parse.Input.check_dependencies s row.ty).bind fun deps =>
    core.result.Result.casesOn deps.1
      (fun _ =>
        (Twin.Body.Kernel.parse.Input.check_universe_scope deps.2 row.ty row.params.deref row.name).bind fun ty =>
        core.result.Result.casesOn ty.1
          (fun _ =>
            Option.casesOn val (Body.lift (.ok (.inl (ty.2, row.kind, none)))) fun value =>
            (Twin.Body.Kernel.parse.Input.check_dependencies ty.2 value).bind fun checked =>
            core.result.Result.casesOn checked.1
              (fun _ =>
                (Body.lift (installValueKind row)).bind fun kind =>
                if _ : kind.2 = true then
                  (Twin.Body.Kernel.parse.Input.check_universe_scope checked.2 value row.params.deref row.name).bind
                    fun result => Body.lift
                      (let (verdict, state) := result
                       match verdict with
                       | .Ok _ => .ok (.inl (state, kind.1, some value))
                       | .Err _ => .ok (.inr (verdict, state)))
                else Body.lift (.ok (.inl (checked.2, kind.1, some value))))
              fun err => Body.lift (.ok (.inr (.Err err, checked.2))))
          fun err => Body.lift (.ok (.inr (.Err err, ty.2))))
      fun err => Body.lift (.ok (.inr (.Err err, deps.2)))

private theorem unflagged_check_phase {s : parse.Input} {row : env.Decl} {val : Option U32}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {o : Option InputId}
    {q5 rest : Cursor pureSignature} {phase} {ty : Model.Term}
    (hrep : RepM s k g ctr) (denTy : DenotesTerm s row.ty ty)
    (hdenVal : ∀ v, val = some v → ∃ tm, DenotesTerm s v tm)
    (hq5 : AllReplies (LegalReply pureClosures o) q5)
    (hphaseRun : (unflaggedCheckPhase s row val).eval (unflaggedCheckPhase s row val).entry q5 =
      .ok (phase, rest)) :
    (∃ e a, phase = .inr (.Err e, a) ∧ ArenasExtend s a ∧
      RepMFailed { a with transaction_failed := true } { k with failed := true } g ctr) ∨
    ∃ a, phase = .inl (a, row.kind, val) ∧ RepM a k g ctr ∧
      a.t = s.t ∧ a.env = s.env ∧ a.views = s.views ∧ a.root = s.root ∧ a.root_view = s.root_view ∧
      RootOK s row.name row.ty ∧ (∀ v, val = some v → RootOK s row.name v) ∧
      (∀ tm, DenotesTerm s row.ty tm →
        (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
        (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
        (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
          ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true)) ∧
      (∀ v, val = some v → ∀ tm, DenotesTerm s v tm →
        (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
        (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
        (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
          ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true)) := by
  have hdepCall : ∀ {a b : parse.Input} {e0 : U32} {r0 : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      {q0 rest0 : Cursor pureSignature},
      RepM a k g ctr → AllReplies (LegalReply pureClosures o) q0 →
      (Twin.Body.Kernel.parse.Input.check_dependencies a e0).eval
        (Twin.Body.Kernel.parse.Input.check_dependencies a e0).entry q0 = .ok ((r0, b), rest0) →
      a.check_dependencies e0 = .ok (r0, b) := fun {a b e0 r0 q0 rest0} hrepA hq0 h0 =>
    Leap.Host.Transfer.parse.Input.check_dependencies_src
      hrepA.packed.terms.phys.store.terms.store.packed hrepA.packed.terms.phys.store.terms.store.extra
      hrepA.packed.terms.phys.store.terms.store.level_args hrepA.packed.terms.phys.levels.mem
      hrepA.packed.keys.keys.tables.1
      (fun fm hf => (hrepA.packed.nameMapFlat.flatOK fm hf).1)
      (fun fm hf => (hrepA.packed.declsFlat.flatOK fm hf).1)
      (fun _ _ => hrepA.views.viewsBases.2) hq0 h0
  have hscopeCall : ∀ {a b : parse.Input} {e0 nm0 : U32} {ps0 : Slice U32}
      {r0 : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      {q0 rest0 : Cursor pureSignature},
      RepM a k g ctr → AllReplies (LegalReply pureClosures o) q0 →
      (Twin.Body.Kernel.parse.Input.check_universe_scope a e0 ps0 nm0).eval
        (Twin.Body.Kernel.parse.Input.check_universe_scope a e0 ps0 nm0).entry q0 = .ok ((r0, b), rest0) →
      a.check_universe_scope e0 ps0 nm0 = .ok (r0, b) := fun {a b e0 nm0 ps0 r0 q0 rest0} hrepA hq0 h0 =>
    Leap.Host.Transfer.parse.Input.check_universe_scope_of_params_src
      hrepA.packed.terms.phys.store.terms.store hrepA.packed.terms.phys.levels.mem
      hrepA.packed.keys.keys.tables.1
      (fun fm hf => (hrepA.packed.nameMapFlat.flatOK fm hf).1)
      (fun fm hf => (hrepA.packed.declsFlat.flatOK fm hf).1)
      (fun _ _ => hrepA.views.viewsBases.2)
      (Leap.Host.Transfer.parse.Input.params_within_fast_idle_src hrepA.caches.constant.1
        hrepA.packed.terms.phys.store.terms.store hrepA.packed.terms.phys.levels.mem)
      hq0 h0
  unfold unflaggedCheckPhase installValueKind at hphaseRun
  obtain ⟨⟨rTyDep, sTyDep⟩, _, htyDepRun, hphaseRun⟩ := body_bind_ok hphaseRun
  have htyDepSrc := hdepCall hrep hq5 htyDepRun
  obtain ⟨ht1, he1, hv1, hrt1, hrv1, htyDepOk, htyDepErr⟩ :=
    check_dependencies_repM_frame (self := row.name) hrep denTy htyDepSrc
  have hgrow1 : ArenasExtend s sTyDep := by
    unfold ArenasExtend NamesPrefix; rw [ht1, he1]; exact ArenasExtend.refl s
  cases rTyDep with
  | Err e =>
    exact .inl ⟨e, sTyDep, (Result.ok_injective (body_lift_ok hphaseRun).1).symm,
      hgrow1, htyDepErr e rfl⟩
  | Ok uTyDep =>
    cases uTyDep
    obtain ⟨hrep1, htyRoot, htyMent, htyStr, htyNat⟩ := htyDepOk rfl
    have htyAll : ∀ tm, DenotesTerm s row.ty tm →
        (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
        (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
        (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
          ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true) :=
      fun tm htm => by
        have heq := DenotesTerm.functional denTy htm
        subst heq; exact ⟨htyMent, htyStr, htyNat⟩
    obtain ⟨_, hpre6a⟩ := body_prefix _ _ htyDepRun
    have hq6a := allReplies_suffix (hpre6a ▸ hq5)
    obtain ⟨⟨rTySc, sTySc⟩, _, htyScRun, hphaseRun⟩ := body_bind_ok hphaseRun
    have htyScSrc := hscopeCall hrep1 hq6a htyScRun
    have hstep2 := check_universe_scope_repStep hrep1.packed.keys.keys.tables htyScSrc
    have hrv2 := check_universe_scope_root_view htyScSrc
    have hrep2 := repM_of_repStep hrep1 hstep2 hrv2
    have ht2 : sTySc.t = s.t := hstep2.fields.t.trans ht1
    have he2 : sTySc.env = s.env := hstep2.fields.env.trans he1
    have hv2 : sTySc.views = s.views := hstep2.fields.views.trans hv1
    have hrt2 : sTySc.root = s.root := hstep2.fields.root.trans hrt1
    have hrv2' : sTySc.root_view = s.root_view := hrv2.trans hrv1
    have hgrow2 : ArenasExtend s sTySc := by
      unfold ArenasExtend NamesPrefix; rw [ht2, he2]; exact ArenasExtend.refl s
    cases rTySc with
    | Err e =>
      exact .inl ⟨e, sTySc, (Result.ok_injective (body_lift_ok hphaseRun).1).symm,
        hgrow2, by simpa only using poisonRepM hrep2 sTySc.string_package⟩
    | Ok uTySc =>
      cases uTySc
      obtain ⟨_, hpre6b⟩ := body_prefix _ _ htyScRun
      have hq6b := allReplies_suffix (hpre6b ▸ hq6a)
      dsimp only at hphaseRun
      cases val with
      | none =>
        exact .inr ⟨sTySc, (Result.ok_injective (body_lift_ok hphaseRun).1).symm, hrep2,
          ht2, he2, hv2, hrt2, hrv2', htyRoot, (fun _ h => by cases h), htyAll, (fun _ h => by cases h)⟩
      | some v =>
        obtain ⟨vTm, hvDen⟩ := hdenVal v rfl
        obtain ⟨⟨rVDep, sVDep⟩, _, hvDepRun, hphaseRun⟩ := body_bind_ok hphaseRun
        have hvDepSrc := hdepCall hrep2 hq6b hvDepRun
        obtain ⟨ht3, he3, hv3, hrt3, hrv3, hvDepOk, hvDepErr⟩ :=
          check_dependencies_repM_frame (self := row.name) hrep2 (hvDen.mono hgrow2) hvDepSrc
        have ht3' : sVDep.t = s.t := ht3.trans ht2
        have he3' : sVDep.env = s.env := he3.trans he2
        have hv3' : sVDep.views = s.views := hv3.trans hv2
        have hrt3' : sVDep.root = s.root := hrt3.trans hrt2
        have hrv3' : sVDep.root_view = s.root_view := hrv3.trans hrv2'
        have hgrow3 : ArenasExtend s sVDep := by
          unfold ArenasExtend NamesPrefix; rw [ht3', he3']; exact ArenasExtend.refl s
        cases rVDep with
        | Err e =>
          exact .inl ⟨e, sVDep, (Result.ok_injective (body_lift_ok hphaseRun).1).symm,
            hgrow3, hvDepErr e rfl⟩
        | Ok uVDep =>
          cases uVDep
          obtain ⟨hrep3, hvRoot2, hvMent2, hvStr2, hvNat2⟩ := hvDepOk rfl
          have hvRoot : ∀ w, some v = some w → RootOK s row.name w := fun w hw => by
            cases Option.some.inj hw
            refine ⟨fun n hr => ?_, fun nm hlit => he2 ▸ hvRoot2.2 nm (ht2.symm ▸ hlit)⟩
            rcases hvRoot2.1 n (ht2.symm ▸ hr) with hdec | hself
            · exact .inl ((declared_congr (inp := s) hv2 he2).mp hdec)
            · exact .inr hself
          have hvAll : ∀ w, some v = some w → ∀ tm, DenotesTerm s w tm →
              (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
              (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
              (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
                ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true) :=
            fun w hw tm htm => by
              cases Option.some.inj hw
              have heq := DenotesTerm.functional hvDen htm
              subst heq
              refine ⟨fun n hn => ?_,
                fun hstr => StringPackageAdmitted.congr he2.symm hv2.symm (hvStr2 hstr),
                fun hnat nm hnm => ?_⟩
              · obtain ⟨h, hdn, hdec⟩ := hvMent2 n hn
                have hgrow2Rev : ArenasExtend sTySc s := by
                  unfold ArenasExtend NamesPrefix; rw [ht2, he2]; exact ArenasExtend.refl s
                exact ⟨h, hdn.mono hgrow2Rev, (declared_congr (inp := s) hv2 he2).mp hdec⟩
              · obtain ⟨h, rawD, hdn, hrow, hvis⟩ := hvNat2 hnat nm hnm
                have hgrow2Rev : ArenasExtend sTySc s := by
                  unfold ArenasExtend NamesPrefix; rw [ht2, he2]; exact ArenasExtend.refl s
                exact ⟨h, rawD, hdn.mono hgrow2Rev, hrow, by rwa [← hv2]⟩
          obtain ⟨_, hpre6c⟩ := body_prefix _ _ hvDepRun
          have hq6c := allReplies_suffix (hpre6c ▸ hq6b)
          obtain ⟨⟨k0, bDef⟩, hk0Lift, hphaseRun⟩ := body_bind_lift_ok hphaseRun
          have hk0Eq : k0 = row.kind := by
            cases hk : row.kind <;> simp only [hk] at hk0Lift <;>
              exact (Prod.mk.inj (Result.ok_injective hk0Lift)).1.symm
          subst hk0Eq
          by_cases hbDef : bDef = true
          · replace hphaseRun := (body_dite_pos hbDef).symm.trans hphaseRun
            obtain ⟨⟨rVSc, sVSc⟩, _, hvScRun, hphaseRun⟩ := body_bind_ok hphaseRun
            have hvScSrc := hscopeCall hrep3 hq6c hvScRun
            have hstep4 := check_universe_scope_repStep hrep3.packed.keys.keys.tables hvScSrc
            have hrv4 := check_universe_scope_root_view hvScSrc
            have hrep4 := repM_of_repStep hrep3 hstep4 hrv4
            have ht4 : sVSc.t = s.t := hstep4.fields.t.trans ht3'
            have he4 : sVSc.env = s.env := hstep4.fields.env.trans he3'
            have hv4 : sVSc.views = s.views := hstep4.fields.views.trans hv3'
            have hrt4 : sVSc.root = s.root := hstep4.fields.root.trans hrt3'
            have hrv4' : sVSc.root_view = s.root_view := hrv4.trans hrv3'
            have hgrow4 : ArenasExtend s sVSc := by
              unfold ArenasExtend NamesPrefix; rw [ht4, he4]; exact ArenasExtend.refl s
            cases rVSc with
            | Err e =>
              exact .inl ⟨e, sVSc, (Result.ok_injective (body_lift_ok hphaseRun).1).symm,
                hgrow4, by simpa only using poisonRepM hrep4 sVSc.string_package⟩
            | Ok uVSc =>
              cases uVSc
              exact .inr ⟨sVSc, (Result.ok_injective (body_lift_ok hphaseRun).1).symm, hrep4,
                ht4, he4, hv4, hrt4, hrv4', htyRoot, hvRoot, htyAll, hvAll⟩
          · replace hphaseRun := (body_dite_neg hbDef).symm.trans hphaseRun
            exact .inr ⟨sVDep, (Result.ok_injective (body_lift_ok hphaseRun).1).symm, hrep3,
              ht3', he3', hv3', hrt3', hrv3', htyRoot, hvRoot, htyAll, hvAll⟩


/-- Replay `Twin.Body.Kernel.parse.Input.install` for an unflagged single declaration
(`row.unsafe_ = false ∧ row.partial = false`) under `RepM`, returning either `RepMFailed` on
refusal or the full validated/inserted/queued package on acceptance. -/
private theorem install_unflagged_packed_run {s s₁ : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {row : env.Decl} {val : Option U32} {isThm fp : Bool} {d : Model.Decl}
    {o : Option InputId} {q : Cursor pureSignature} {rest : Cursor pureSignature}
    {answer : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hden : DenotesInstallInput s row val isThm d)
    (hnotImm : ¬ Model.Immediate d)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : (Twin.Body.Kernel.parse.Input.install s row val isThm fp).eval
      (Twin.Body.Kernel.parse.Input.install s row val isThm fp).entry q = .ok ((answer, s₁), rest)) :
    (∀ err, answer = .Err err →
      ArenasExtend s s₁ ∧ RepMFailed { s₁ with transaction_failed := true } { k with failed := true } g ctr) ∧
    (answer = .Ok () →
      ∃ b prep inserted oId lim t₁,
        RepM b k g ctr ∧ RepM prep k g ctr ∧
        ArenasExtend s b ∧ ArenasExtend s prep ∧
        prep.env = s.env ∧ prep.views = s.views ∧ prep.root = s.root ∧
        s.check_closed row.name row.ty = .ok (.Ok ()) ∧
        (∀ v, val = some v → s.check_closed row.name v = .ok (.Ok ())) ∧
        RootOK s row.name row.ty ∧ (∀ v, val = some v → RootOK s row.name v) ∧
        (∀ tm, DenotesTerm s row.ty tm →
          (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
          (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
          (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
            ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true)) ∧
        (∀ v, val = some v → ∀ tm, DenotesTerm s v tm →
          (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
          (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
          (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
            ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true)) ∧
        OpaqueIdentityOK row.kind val isThm fp oId ∧
        builtins.validate b.t b.env b.context { row with identity := oId } = .ok (.Ok (), t₁) ∧
        prep.insert_decl_arc (alloc.sync.Arc.new { row with identity := oId }) = .ok (.Ok (), inserted) ∧
        s₁.jobs.val = inserted.jobs.val ++
          [⟨alloc.sync.Arc.new { row with identity := oId }, val, isThm, lim, prep.context⟩] ∧
        s₁ = { inserted with count := s₁.count, jobs := s₁.jobs }) := by
  obtain ⟨flags, hidNone, ordinary, _, _, hopaqueVal, sig, denSig, hdenVal⟩ :=
    deferred_install_inputs hden hnotImm
  have hp := hrep.packed
  have hwf := hp.terms.phys.store.terms.store
  have hnm := hp.keys.keys.tables.1
  let Post : Prop :=
    (∀ err, answer = .Err err →
      ArenasExtend s s₁ ∧ RepMFailed { s₁ with transaction_failed := true } { k with failed := true } g ctr) ∧
    (answer = .Ok () →
      ∃ b prep inserted oId lim t₁,
        RepM b k g ctr ∧ RepM prep k g ctr ∧
        ArenasExtend s b ∧ ArenasExtend s prep ∧
        prep.env = s.env ∧ prep.views = s.views ∧ prep.root = s.root ∧
        s.check_closed row.name row.ty = .ok (.Ok ()) ∧
        (∀ v, val = some v → s.check_closed row.name v = .ok (.Ok ())) ∧
        RootOK s row.name row.ty ∧ (∀ v, val = some v → RootOK s row.name v) ∧
        (∀ tm, DenotesTerm s row.ty tm →
          (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
          (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
          (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
            ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true)) ∧
        (∀ v, val = some v → ∀ tm, DenotesTerm s v tm →
          (∀ n ∈ tm.mentions, ∃ h, DenotesName s h n ∧ Declared s h) ∧
          (Model.TermHasStrTree tm → StringPackageAdmitted s) ∧
          (Model.TermHasNatTree tm → ∀ nm ∈ Model.natLitNames,
            ∃ h rawD, DenotesName s h nm ∧ g.rows h = some rawD ∧ s.views.visible h = .ok true)) ∧
        OpaqueIdentityOK row.kind val isThm fp oId ∧
        builtins.validate b.t b.env b.context { row with identity := oId } = .ok (.Ok (), t₁) ∧
        prep.insert_decl_arc (alloc.sync.Arc.new { row with identity := oId }) = .ok (.Ok (), inserted) ∧
        s₁.jobs.val = inserted.jobs.val ++
          [⟨alloc.sync.Arc.new { row with identity := oId }, val, isThm, lim, prep.context⟩] ∧
        s₁ = { inserted with count := s₁.count, jobs := s₁.jobs })
  have hRef : ∀ {a : parse.Input} {e : error_ast.Error error.Diagnostic},
      ArenasExtend s a → RepMFailed { a with transaction_failed := true } { k with failed := true } g ctr →
      answer = .Err e → s₁ = a → Post := fun {a e} hgrow hfail hans hs1 =>
    ⟨fun _ _ => ⟨hs1 ▸ hgrow, hs1 ▸ hfail⟩, fun h => by rw [hans] at h; cases h⟩
  have hRefRep : ∀ {a : parse.Input} {e : error_ast.Error error.Diagnostic},
      ArenasExtend s a → RepM a k g ctr → answer = .Err e → s₁ = a → Post := fun {a e} hgrow hrepA hans hs1 =>
    hRef hgrow (by simpa only using poisonRepM hrepA a.string_package) hans hs1
  rw [Twin.Body.Kernel.parse.Input.install.eq_body] at hrun
  obtain ⟨rScr, _, hscrRun, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, hpre1⟩ := body_prefix _ _ hscrRun
  have hq1 := allReplies_suffix (hpre1 ▸ hq)
  cases rScr with
  | Err e =>
    obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
    exact hRefRep (ArenasExtend.refl s) hrep hans.symm hs1.symm
  | Ok _ =>
    obtain ⟨bRoot, _, hrootRun, hrun⟩ := body_bind_ok hrun
    obtain ⟨_, hpre2⟩ := body_prefix _ _ hrootRun
    have hq2 := allReplies_suffix (hpre2 ▸ hq1)
    by_cases hbRoot : bRoot = true
    · subst hbRoot
      replace hrun := (body_dite_pos rfl).symm.trans hrun
      obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
      obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
      have hok := (body_lift_ok hrun).1
      unwind hok
      obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective hok)
      exact hRefRep (ArenasExtend.refl s) hrep hans.symm hs1.symm
    · replace hrun := (body_dite_neg hbRoot).symm.trans hrun
      obtain ⟨bTaken, _, htakenRun, hrun⟩ := body_bind_ok hrun
      obtain ⟨_, hpre3⟩ := body_prefix _ _ htakenRun
      have hq3 := allReplies_suffix (hpre3 ▸ hq2)
      by_cases hbTaken : bTaken = true
      · subst hbTaken
        replace hrun := (body_dite_pos rfl).symm.trans hrun
        obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨_, _, hrun⟩ := body_bind_lift_ok hrun
        obtain ⟨_, _, _, hrun⟩ := body_bind_ok hrun
        have hok := (body_lift_ok hrun).1
        unwind hok
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective hok)
        exact hRefRep (ArenasExtend.refl s) hrep hans.symm hs1.symm
      · replace hrun := (body_dite_neg hbTaken).symm.trans hrun
        obtain ⟨rTyCl, _, htyClRun, hrun⟩ := body_bind_ok hrun
        have htyClSrc := Leap.Host.Transfer.parse.Input.check_closed_src hnm hwf.packed hq3 htyClRun
        obtain ⟨_, hpre4⟩ := body_prefix _ _ htyClRun
        have hq4 := allReplies_suffix (hpre4 ▸ hq3)
        cases rTyCl with
        | Err e =>
          obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
          exact hRefRep (ArenasExtend.refl s) hrep hans.symm hs1.symm
        | Ok uTyCl =>
          cases uTyCl
          obtain ⟨vChk, _, hvChkRun, hrun⟩ := body_bind_ok hrun
          obtain ⟨_, hpre5⟩ := body_prefix _ _ hvChkRun
          have hq5 := allReplies_suffix (hpre5 ▸ hq4)
          have hvStep : (∃ e, vChk = .inr (.Err e, s)) ∨
              (vChk = .inl val ∧ ∀ v, val = some v → s.check_closed row.name v = .ok (.Ok ())) := by
            cases val with
            | none => exact .inr ⟨(Result.ok_injective (body_lift_ok hvChkRun).1).symm, fun _ h => by cases h⟩
            | some v =>
              obtain ⟨rv, _, hvClRun, hvChkRun⟩ := body_bind_ok hvChkRun
              have hvClSrc := Leap.Host.Transfer.parse.Input.check_closed_src hnm hwf.packed hq4 hvClRun
              cases rv with
              | Err e => exact .inl ⟨e, (Result.ok_injective (body_lift_ok hvChkRun).1).symm⟩
              | Ok uv =>
                cases uv
                exact .inr ⟨(Result.ok_injective (body_lift_ok hvChkRun).1).symm,
                  fun w hw => Option.some.inj hw ▸ hvClSrc⟩
          rcases hvStep with ⟨e, hvEq⟩ | ⟨hvEq, hvClSrc⟩
          · rw [hvEq] at hrun
            obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
            exact hRefRep (ArenasExtend.refl s) hrep hans.symm hs1.symm
          · rw [hvEq] at hrun
            obtain ⟨flagged, hflLift, hrun⟩ := body_bind_lift_ok hrun
            have hflFalse : flagged = false := by
              rw [flags.1, flags.2] at hflLift
              simpa only [Bool.false_eq_true, ↓reduceIte] using (Result.ok_injective hflLift).symm
            subst hflFalse
            obtain ⟨phase, _, hphaseRun, hrun⟩ := body_bind_ok hrun
            obtain ⟨_, hpre6⟩ := body_prefix _ _ hphaseRun
            have hq6 := allReplies_suffix (hpre6 ▸ hq5)
            replace hphaseRun := (body_dite_neg Bool.false_ne_true).symm.trans hphaseRun
            have hphaseRes := unflagged_check_phase (row := row) hrep denSig.2.2 hdenVal hq5 hphaseRun
            rcases hphaseRes with ⟨e, a, hphEq, hgrowA, hfailA⟩ |
                ⟨a, hphEq, hrepA, htA, heA, hvA, hrtA, _, htyRoot, hvRoot, htyAll, hvAll⟩
            · rw [hphEq] at hrun
              obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
              exact hRef hgrowA hfailA hans.symm hs1.symm
            · rw [hphEq] at hrun
              dsimp only at hrun
              have hgrowA : ArenasExtend s a := by
                unfold ArenasExtend NamesPrefix; rw [htA, heA]; exact ArenasExtend.refl s
              obtain ⟨isOp, hisOp, hrun⟩ := body_bind_lift_ok hrun
              have hisOpIff : isOp = true ↔ row.kind = .Opaque := by
                cases hk : row.kind <;> simp only [hk] at hisOp <;>
                  have := Result.ok_injective hisOp <;> subst this <;> simp
              obtain ⟨sId, _, hidRun, hrun⟩ := body_bind_ok hrun
              obtain ⟨_, hpre7⟩ := body_prefix _ _ hidRun
              have hq7 := allReplies_suffix (hpre7 ▸ hq6)
              have hidStep :
                  (∃ e b, sId = .inr (.Err e, b) ∧ ArenasExtend s b ∧ RepM b k g ctr) ∨
                  ∃ b oId, sId = .inl (b, oId) ∧ RepM b k g ctr ∧
                    ArenasExtend s b ∧
                    b.env = s.env ∧ b.views = s.views ∧ b.root = s.root ∧
                    OpaqueIdentityOK row.kind val isThm fp oId := by
                by_cases hop : isOp = true
                · replace hidRun := (body_dite_pos hop).symm.trans hidRun
                  have hkindOp : row.kind = .Opaque := hisOpIff.mp hop
                  have hnoneT : core.option.Option.is_none row.identity = true := by rw [hidNone]; rfl
                  replace hidRun := (body_dite_pos hnoneT).symm.trans hidRun
                  obtain ⟨v3, hvalEq⟩ := hopaqueVal hkindOp
                  rw [hvalEq] at hidRun
                  obtain ⟨v3', hv3', hidRun1⟩ := body_bind_lift_ok hidRun
                  have hv3Eq : v3' = v3 := (Result.ok_injective hv3').symm
                  subst v3'
                  obtain ⟨s3, _, hs3Run, hidRun2⟩ := body_bind_ok hidRun1
                  by_cases hfpT : fp = true
                  · replace hs3Run := (body_dite_pos hfpT).symm.trans hs3Run
                    obtain ⟨⟨rFp, b⟩, _, hfpRun, hs3Run⟩ := body_bind_ok hs3Run
                    obtain ⟨hbShape, hrepB⟩ := fingerprint_of_repM_frame hrepA hq6 hfpRun
                    have hgrowB : ArenasExtend s b := by rw [hbShape]; exact hgrowA
                    cases rFp with
                    | Err e =>
                      cases Result.ok_injective (body_lift_ok hs3Run).1
                      exact .inl ⟨e, b, (Result.ok_injective (body_lift_ok hidRun2).1).symm, hgrowB, hrepB⟩
                    | Ok fpv =>
                      cases Result.ok_injective (body_lift_ok hs3Run).1
                      have hfin := (body_lift_ok hidRun2).1
                      dsimp only [lift, Aeneas.Std.uncurry, Function.uncurry] at hfin
                      simp only [bind_ok] at hfin
                      exact .inr ⟨b, some (alloc.sync.Arc.new (.Theorem fpv)), (Result.ok_injective hfin).symm,
                        hrepB, hgrowB,
                        by rw [hbShape]; exact heA, by rw [hbShape]; exact hvA,
                        by rw [hbShape]; exact hrtA,
                        by simp only [OpaqueIdentityOK, hkindOp, hvalEq, hfpT, ↓reduceIte]; exact ⟨fpv, rfl⟩⟩
                  · have hfpF : fp = false := Bool.eq_false_iff.mpr hfpT
                    replace hs3Run := (body_dite_neg hfpT).symm.trans hs3Run
                    cases Result.ok_injective (body_lift_ok hs3Run).1
                    have hfin := (body_lift_ok hidRun2).1
                    dsimp only [lift, Aeneas.Std.uncurry, Function.uncurry] at hfin
                    simp only [bind_ok] at hfin
                    exact .inr ⟨a, some (alloc.sync.Arc.new (.Body v3 isThm)), (Result.ok_injective hfin).symm,
                      hrepA, hgrowA, heA, hvA, hrtA,
                      by simp [OpaqueIdentityOK, hkindOp, hvalEq, hfpF]⟩
                · replace hidRun := (body_dite_neg hop).symm.trans hidRun
                  have hnotOp : row.kind ≠ .Opaque := fun h => hop (hisOpIff.mpr h)
                  have hidEq := (Result.ok_injective (body_lift_ok hidRun).1).symm
                  rw [hidNone] at hidEq
                  exact .inr ⟨a, none, hidEq, hrepA, hgrowA, heA, hvA, hrtA,
                    by cases hk : row.kind <;> simp [OpaqueIdentityOK, hk] at hnotOp ⊢⟩
              rcases hidStep with ⟨e, b, hidEq, hgrowB, hrepB⟩ |
                  ⟨b, oId, hidEq, hrepB, hgrowB, heB, hvB, hrtB, hidProp⟩
              · rw [hidEq] at hrun
                obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                exact hRefRep hgrowB hrepB hans.symm hs1.symm
              · rw [hidEq] at hrun
                dsimp only at hrun
                obtain ⟨cap, hcapRun, hrun⟩ := body_bind_lift_ok hrun
                have hcapEq : cap = b.context := by
                  simpa [parse.views.Input.context, alloc.sync.Arc.clone, lift, bind_ok] using
                    (Result.ok_injective hcapRun).symm
                subst hcapEq
                obtain ⟨ctx, hctxRun, hrun⟩ := body_bind_lift_ok hrun
                have hctxEq : ctx = b.context := (Result.ok_injective hctxRun).symm
                subst hctxEq
                obtain ⟨⟨vVal, tVal⟩, _, hvalRun, hrun⟩ := body_bind_ok hrun
                have hvalSrc : parse.validate_signature b.t b.env b.context { row with identity := oId } =
                    .ok (vVal, tVal) :=
                  Leap.Host.Transfer.parse.validate_signature_flat_src
                    hrepB.packed.keys.keys.tables.1
                    (fun fm hf => (hrepB.packed.nameMapFlat.flatOK fm hf).1)
                    (fun fm hf => (hrepB.packed.declsFlat.flatOK fm hf).1)
                    hrepB.packed.terms.phys
                    (fun fm hf => (hrepB.packed.levelMapFlat.flatOK fm hf).1)
                    hq7 hvalRun
                obtain ⟨hgrowT, hrepPrep, hvalOk⟩ := validate_signature_repM_frame hrepB hvalSrc
                let prep : parse.Input := { b with t := tVal }
                have hgrowPrep : ArenasExtend s prep := hgrowB.trans hgrowT
                cases vVal with
                | Err e =>
                  obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                  exact hRefRep hgrowPrep hrepPrep hans.symm hs1.symm
                | Ok uVal =>
                  cases uVal
                  obtain ⟨t₁, hbv⟩ := hvalOk rfl
                  dsimp only at hrun
                  obtain ⟨_, hpre8⟩ := body_prefix _ _ hvalRun
                  have hq8 := allReplies_suffix (hpre8 ▸ hq7)
                  replace hrun := (body_dite_neg Bool.false_ne_true).symm.trans hrun
                  obtain ⟨arc, harcLift, hrun⟩ := body_bind_lift_ok hrun
                  have harcEq : arc = alloc.sync.Arc.new { row with identity := oId } :=
                    (Result.ok_injective harcLift).symm
                  subst harcEq
                  obtain ⟨cl, hclLift, hrun⟩ := body_bind_lift_ok hrun
                  have hclEq : cl = alloc.sync.Arc.new { row with identity := oId } :=
                    (Result.ok_injective hclLift).symm
                  subst hclEq
                  obtain ⟨⟨rIns, inserted⟩, _, hinsRun, hrun⟩ := body_bind_ok hrun
                  have hinsSrc : prep.insert_decl_arc (alloc.sync.Arc.new { row with identity := oId }) =
                      .ok (rIns, inserted) :=
                    Leap.Host.Transfer.parse.Input.insert_decl_arc_src
                      hrepPrep.packed.keys.keys.tables.1
                      (fun fm hf => (hrepPrep.packed.nameMapFlat.flatOK fm hf).1)
                      (fun fm hf => (hrepPrep.packed.declsFlat.flatOK fm hf).1)
                      (fun _ _ => hrepPrep.views.viewsBases.2) hq8 hinsRun
                  cases rIns with
                  | Err e =>
                    have hinsDecl : prep.insert_decl { row with identity := oId } = .ok (.Err e, inserted) := by
                      unfold parse.Input.insert_decl; simpa only [lift, bind_ok] using hinsSrc
                    have hinsEq : inserted = prep := insert_decl_refused hinsDecl
                    obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok hrun).1)
                    exact hRefRep hgrowPrep hrepPrep hans.symm (hs1.symm.trans hinsEq)
                  | Ok uIns =>
                    cases uIns
                    obtain ⟨lim, _, _, hrun⟩ := body_bind_ok hrun
                    have hfin := (body_lift_ok hrun).1
                    obtain ⟨jobs', happend, hfin⟩ := bind_eq_ok hfin
                    obtain ⟨cnt, _, hfin⟩ := bind_eq_ok hfin
                    obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective hfin)
                    refine ⟨(fun _ h => by rw [← hans] at h; cases h), fun _ => ?_⟩
                    exact ⟨b, prep, inserted, oId, lim, t₁, hrepB, hrepPrep, hgrowB, hgrowPrep,
                      heB, hvB, hrtB, htyClSrc, hvClSrc, htyRoot, hvRoot, htyAll, hvAll,
                      hidProp, hbv, hinsSrc, by rw [← hs1]; exact Layered.Nbe.vec_push_eq happend,
                      by rw [← hs1]⟩

/-- Replay `Twin.Body.Kernel.declaration.Input.declare_inner` for an unflagged single declaration
(`Axiom false`, `Definition Safe`, `Theorem`, `Opaque false`) under `RepM`. -/
private theorem declare_unflagged_inner_run {blake3 : List UInt8 → Model.Digest}
    {s s₁ s₂ s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {names types : alloc.vec.Vec U32} {taken : Bool}
    {o : Option InputId} {q₁ : Cursor pureSignature}
    {answer r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hunflagged : (∃ sig, raw = .Axiom sig false) ∨
      (∃ sig v h, raw = .Definition sig v h .Safe) ∨
      (∃ sig v, raw = .Theorem sig v) ∨
      (∃ sig v, raw = .Opaque sig v false))
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hnames : declaration.Declaration.names raw = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, g.rows key = none)
    (hroot : s.root = true → declaration.Input.root_declaration s names.deref (!taken) = .ok (.Ok ()))
    (hscreen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureClosures o) q₁)
    (hinner : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q₁ = .ok (answer, s₁))
    (hregOk : answer = .Ok () → taken = false → s₁.views.current.isSome → RegisterBacking s₁ →
      parse.views.Input.register_installed s₁ names.deref types.deref = .ok s₂)
    (hregSkip : (answer ≠ .Ok () ∨ taken = true ∨ s₁.views.current = none) → s₂ = s₁)
    (htx : parse.transaction.Input.transaction_result s₂ answer = .ok (r, s')) :
    ∃ k' g', g'.marks = g.marks ∧ ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧ EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  have hp := hrep.packed
  have hwf := hp.terms.phys.store.terms.store
  have hnm := hp.keys.keys.tables.1
  have hda : DenotationArenasOK s := ⟨hp.keys.keys, hp.terms.phys, hp.termNames⟩
  obtain ⟨hrEq, hs'Eq⟩ := transaction_result_eq htx
  obtain ⟨rest, run⟩ := of_bodyAt hinner
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨idAns, _, hdup, run⟩ := body_bind_ok run
  have hidSrc := identical_redeclaration_reads_src (IdenticalReads.of_repM hrep) hq hdup
  have hidEq : idAns = .Ok false := Result.ok_injective (hidSrc.symm.trans hid)
  subst hidEq
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  obtain ⟨_, hpreId⟩ := body_prefix _ _ hdup
  have hqMid := allReplies_suffix (hpreId ▸ hq)
  let Post : Prop :=
    ∃ k' g', g'.marks = g.marks ∧ ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧ EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr))
  have hfinishErr : ∀ {err}, answer = .Err err → ArenasExtend s s₁ →
      RepMFailed { s₁ with transaction_failed := true } { k with failed := true } g ctr → Post :=
    fun {err} hans hgrow hfail => by
      subst hans; subst hrEq
      have hs2Eq : s₂ = s₁ := hregSkip (.inl (fun h => by cases h))
      have hs'Shape : s' = { s₁ with transaction_failed := true } := by rw [hs'Eq, hs2Eq]; rfl
      change ∃ (k' : Model.KM) (g' : RepGhost), g'.marks = g.marks ∧ ArenasExtend s s' ∧ _
      rw [hs'Shape]
      exact ⟨{ k with failed := true }, g, rfl, hgrow, (fun h => by cases h), fun _ _ =>
        ⟨⟨.axiom ⟨.anonymous, [], .sort .zero⟩ false, .declareRefused⟩,
         fun hf => Bool.noConfusion hf, fun _ => ⟨rfl, hfail⟩⟩⟩
  have hfinishLower : ∀ {d : Model.Decl} {row : env.Decl} {val : Option U32} {isThm fp : Bool}
      {qI restI : Cursor pureSignature},
      DenotesDeclaration s raw d → DenotesInstallInput s row val isThm d →
      ¬ Model.Immediate d → (fp = true → isThm = true) →
      names.val = [row.name] → types.val = [] →
      AllReplies (LegalReply pureClosures o) qI →
      (Twin.Body.Kernel.parse.Input.install s row val isThm fp).eval
        (Twin.Body.Kernel.parse.Input.install s row val isThm fp).entry qI = .ok ((answer, s₁), restI) → Post :=
    fun {d row val isThm fp qI restI} hdenD hdenI hnotImm hfp hnv htv hqI hinst => by
      obtain ⟨herr, hok⟩ := install_unflagged_packed_run hrep hdenI hnotImm hqI hinst
      cases answer with
      | Err err =>
        obtain ⟨hgrow, hfail⟩ := herr err rfl
        exact hfinishErr rfl hgrow hfail
      | Ok u =>
        cases u; subst hrEq
        have hs'Eq2 : s' = s₂ := by simpa only [failOn] using hs'Eq
        change ∃ (k' : Model.KM) (g' : RepGhost), g'.marks = g.marks ∧ ArenasExtend s s' ∧ _
        rw [hs'Eq2]
        obtain ⟨b, prep, inserted, oId, lim, t₁, hrepB, hrepP, hgrowB, hgrowF, heP, hvP, hrtP,
          htyCl, hvCl, htyRt, hvRt, htyM, hvM, hidProp, hbv, hins, hjobsAp, hs1Sh⟩ := hok rfl
        obtain ⟨k', g', hmarks, hgrow, hquot', hroute, hstep, hrep'⟩ :=
          deferred_single_install_repM (blake3 := blake3) hrep hinv hquot hrepB hrepP hgrowB hgrowF
            heP hvP hrtP hdenI hnotImm hfp htyCl hvCl htyRt hvRt htyM hvM hidProp hbv hins
            hjobsAp hs1Sh hnv htv
            (fun hr hallF => by simpa only [htaken.mpr hallF, Bool.not_false] using hroot hr)
            hscreen
            (fun hcur hallF rows' hpk hvw =>
              hregOk rfl (htaken.mpr hallF) hcur (RegisterBacking.of_repM_unchanged hrep hpk hvw))
            (fun hnone => hregSkip (.inr (.inr hnone)))
        exact ⟨k', g', hmarks, hgrow, fun _ => ⟨d, hdenD, hquot', hroute, hstep, hrep'⟩,
          fun _ h => by cases h⟩
  have hsingleNames : ∀ {sig : declaration.Signature},
      declaration.Declaration.names raw = .ok (names, types) →
      (raw = .Axiom sig false ∨ (∃ v h, raw = .Definition sig v h .Safe) ∨
       (∃ v, raw = .Theorem sig v) ∨ (∃ v, raw = .Opaque sig v false)) →
      names.val = [sig.name] ∧ types.val = [] := by
    intro sig hn hcase
    rcases hcase with rfl | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      · unfold declaration.Declaration.names at hn
        obtain ⟨v1, hv1, hn⟩ := bind_eq_ok hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hn)
        exact ⟨Layered.Nbe.vec_push_eq hv1, rfl⟩
  have hintoName : ∀ {sig : declaration.Signature} {kind : env.Kind} {u p : Bool} {row : env.Decl},
      declaration.Signature.into_decl sig s kind u p = .ok (.Ok row) → row.name = sig.name := by
    intro sig kind u p row hlow
    unfold declaration.Signature.into_decl at hlow
    obtain ⟨r, _, h1⟩ := bind_eq_ok hlow
    cases r with
    | Err _ => cases Result.ok_injective h1
    | Ok u0 =>
      cases u0; simp only at h1
      obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
      cases Result.ok_injective hiter
      obtain ⟨sres, hs, h3⟩ := bind_eq_ok h2
      cases sres with
      | inl _ =>
        cases Result.ok_injective h3
        obtain ⟨_, he⟩ := Layered.Check.into_decl_loop_err sig s u p _ _ hs
        cases he
      | inr t =>
        rcases t with ⟨_, _, _, _⟩
        cases Result.ok_injective h3
        obtain ⟨_, _, _, rfl, _, _, _⟩ := Layered.Check.into_decl_loop_ok sig s u p _ _ _ _ _ hs
        rfl
  rcases hunflagged with ⟨sig, rfl⟩ | ⟨sig, val, hints, rfl⟩ | ⟨sig, val, rfl⟩ | ⟨sig, val, rfl⟩
  · obtain ⟨r1, _, hlowRun, run⟩ := body_bind_ok run
    have hlowSrc := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src hnm hwf.packed.base hwf.extra.base
      hwf.wide_masks.base hwf.free_bounds.base hqMid hlowRun
    cases r1 with
    | Err e =>
      obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact hfinishErr hans.symm (hs1 ▸ ArenasExtend.refl s) (hs1 ▸ poisonRepM hrep s.string_package)
    | Ok row =>
      obtain ⟨msig, hrawSig, hrowSig, hnd, hkd, hu, hp', hidN⟩ := into_decl_denotes_of_arenas hda hlowSrc
      obtain ⟨_, hpreL⟩ := body_prefix _ _ hlowRun
      dsimp only at run
      rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at run
      have ⟨hnv, htv⟩ := hsingleNames hnames (.inl rfl)
      have hrn : row.name = sig.name := hintoName hlowSrc
      exact hfinishLower (d := .«axiom» msig false) ⟨hrawSig, rfl⟩ ⟨hrowSig, hnd, hkd, hu, hp', hidN, rfl, rfl⟩
        (by simp [Model.Immediate]) (fun h => by cases h) (hrn ▸ hnv) htv (allReplies_suffix (hpreL ▸ hqMid)) run
  · obtain ⟨vChk, _, hvRun, run⟩ := body_bind_ok run
    have hvSrc := Leap.Host.Transfer.declaration.Input.valid_expr_src hwf hqMid hvRun
    cases vChk with
    | Err e =>
      obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact hfinishErr hans.symm (hs1 ▸ ArenasExtend.refl s) (hs1 ▸ poisonRepM hrep s.string_package)
    | Ok uV =>
      cases uV
      have ⟨vTm, hvDen⟩ := valid_expr_denotes_of_arenas hda hvSrc
      obtain ⟨bU, hbU, run⟩ := body_bind_lift_ok run
      obtain ⟨bP, hbP, run⟩ := body_bind_lift_ok run
      have hbUF : bU = false := (Result.ok_injective hbU).symm
      have hbPF : bP = false := (Result.ok_injective hbP).symm
      subst hbUF; subst hbPF
      obtain ⟨_, hpreV⟩ := body_prefix _ _ hvRun
      have hqV := allReplies_suffix (hpreV ▸ hqMid)
      obtain ⟨r1, _, hlowRun, run⟩ := body_bind_ok run
      have hlowSrc := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src hnm hwf.packed.base hwf.extra.base
        hwf.wide_masks.base hwf.free_bounds.base hqV hlowRun
      cases r1 with
      | Err e =>
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact hfinishErr hans.symm (hs1 ▸ ArenasExtend.refl s) (hs1 ▸ poisonRepM hrep s.string_package)
      | Ok row =>
        obtain ⟨msig, hrawSig, hrowSig, hnd, hkd, hu, hp', hidN⟩ := into_decl_denotes_of_arenas hda hlowSrc
        obtain ⟨_, hpreL⟩ := body_prefix _ _ hlowRun
        dsimp only at run
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at run
        have ⟨hnv, htv⟩ := hsingleNames hnames (.inr (.inl ⟨val, hints, rfl⟩))
        have hrn : row.name = sig.name := hintoName hlowSrc
        exact hfinishLower (d := .definition msig vTm (hintsOfRaw hints) .safe)
          ⟨hrawSig, hvDen, rfl, rfl⟩
          ⟨val, hints, hrowSig, hnd, hvDen, rfl, hkd, hu, hp', hidN, rfl, rfl⟩
          (by simp [Model.Immediate]) (fun h => by cases h) (hrn ▸ hnv) htv (allReplies_suffix (hpreL ▸ hqV)) run
  · obtain ⟨vChk, _, hvRun, run⟩ := body_bind_ok run
    have hvSrc := Leap.Host.Transfer.declaration.Input.valid_expr_src hwf hqMid hvRun
    cases vChk with
    | Err e =>
      obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact hfinishErr hans.symm (hs1 ▸ ArenasExtend.refl s) (hs1 ▸ poisonRepM hrep s.string_package)
    | Ok uV =>
      cases uV
      have ⟨vTm, hvDen⟩ := valid_expr_denotes_of_arenas hda hvSrc
      obtain ⟨_, hpreV⟩ := body_prefix _ _ hvRun
      have hqV := allReplies_suffix (hpreV ▸ hqMid)
      obtain ⟨r1, _, hlowRun, run⟩ := body_bind_ok run
      have hlowSrc := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src hnm hwf.packed.base hwf.extra.base
        hwf.wide_masks.base hwf.free_bounds.base hqV hlowRun
      cases r1 with
      | Err e =>
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact hfinishErr hans.symm (hs1 ▸ ArenasExtend.refl s) (hs1 ▸ poisonRepM hrep s.string_package)
      | Ok row =>
        obtain ⟨msig, hrawSig, hrowSig, hnd, hkd, hu, hp', hidN⟩ := into_decl_denotes_of_arenas hda hlowSrc
        obtain ⟨_, hpreL⟩ := body_prefix _ _ hlowRun
        dsimp only at run
        rw [Twin.Body.Kernel.parse.Input.typed_theorem.eq_body] at run
        have ⟨hnv, htv⟩ := hsingleNames hnames (.inr (.inr (.inl ⟨val, rfl⟩)))
        have hrn : row.name = sig.name := hintoName hlowSrc
        exact hfinishLower (d := .«theorem» msig vTm)
          ⟨hrawSig, hvDen⟩
          ⟨val, hrowSig, hnd, hvDen, hkd, hu, hp', hidN, rfl, rfl⟩
          (by simp [Model.Immediate]) (fun _ => rfl) (hrn ▸ hnv) htv (allReplies_suffix (hpreL ▸ hqV)) run
  · obtain ⟨vChk, _, hvRun, run⟩ := body_bind_ok run
    have hvSrc := Leap.Host.Transfer.declaration.Input.valid_expr_src hwf hqMid hvRun
    cases vChk with
    | Err e =>
      obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
      exact hfinishErr hans.symm (hs1 ▸ ArenasExtend.refl s) (hs1 ▸ poisonRepM hrep s.string_package)
    | Ok uV =>
      cases uV
      have ⟨vTm, hvDen⟩ := valid_expr_denotes_of_arenas hda hvSrc
      obtain ⟨_, hpreV⟩ := body_prefix _ _ hvRun
      have hqV := allReplies_suffix (hpreV ▸ hqMid)
      obtain ⟨r1, _, hlowRun, run⟩ := body_bind_ok run
      have hlowSrc := Leap.Host.Transfer.declaration.Signature.into_decl_flat_src hnm hwf.packed.base hwf.extra.base
        hwf.wide_masks.base hwf.free_bounds.base hqV hlowRun
      cases r1 with
      | Err e =>
        obtain ⟨hans, hs1⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
        exact hfinishErr hans.symm (hs1 ▸ ArenasExtend.refl s) (hs1 ▸ poisonRepM hrep s.string_package)
      | Ok row =>
        obtain ⟨msig, hrawSig, hrowSig, hnd, hkd, hu, hp', hidN⟩ := into_decl_denotes_of_arenas hda hlowSrc
        obtain ⟨_, hpreL⟩ := body_prefix _ _ hlowRun
        dsimp only at run
        rw [Twin.Body.Kernel.parse.Input.declaration.eq_body] at run
        have ⟨hnv, htv⟩ := hsingleNames hnames (.inr (.inr (.inr ⟨val, rfl⟩)))
        have hrn : row.name = sig.name := hintoName hlowSrc
        exact hfinishLower (d := .opaque msig vTm false)
          ⟨hrawSig, hvDen, rfl⟩
          ⟨val, hrowSig, hnd, hvDen, hkd, hu, hp', hidN, rfl, rfl⟩
          (by simp [Model.Immediate]) (fun h => by cases h) (hrn ▸ hnv) htv (allReplies_suffix (hpreL ▸ hqV)) run

/-- A generated quotient arm of `declare_inner` on a module input that accepts lowers the signature and runs the source
`quotient::declare` at the configuration its read returned; a refusal keeps the input or follows a quotient refusal
trace. -/
private theorem quotient_declare_inner_twin {s before : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Signature} {qk : declaration.QuotientKind} {answer : DeclareVerdict}
    {o : Option InputId} {q : Cursor pureSignature}
    (rep : RepM s k g ctr)
    (fresh : declaration.identical.Input.identical_redeclaration s (.Quotient raw qk) = .ok (.Ok false))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s (.Quotient raw qk)) q = .ok (answer, before)) :
    (answer = .Ok () → QuotientInnerAccepted s raw qk before) ∧
      (∀ err, answer = .Err err → before = s ∨
        ∃ (d : env.Decl) (sig : Model.Signature) (tag : String) (spelling : Str),
          DenotesSig s d sig ∧ d.kind = .Quot tag ∧ (quotKindOfStr? tag).isSome ∧
          QuotientRefusalTrace s d spelling before) := by
  obtain ⟨rest, run⟩ := of_bodyAt run
  rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
  obtain ⟨idAns, mid, duplicate, run⟩ := body_bind_ok run
  have same : idAns = .Ok false :=
    Result.ok_injective ((identical_redeclaration_reads_src (IdenticalReads.of_repM rep) legal duplicate).symm.trans fresh)
  subst same
  replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
  have legalMid := QuotientReplay.quotientSourceRest legal duplicate
  obtain ⟨spelling, spelled, run⟩ := body_bind_lift_ok run
  obtain ⟨tag, converted, run⟩ := body_bind_lift_ok run
  obtain ⟨lowered, q₁, lower, run⟩ := body_bind_ok run
  have hp := rep.packed
  have wf := hp.terms.phys.store.terms.store
  have sourceLower := declaration.Signature.into_decl_flat_src hp.keys.keys.tables.1 wf.packed.base wf.extra.base
    wf.wide_masks.base wf.free_bounds.base legalMid lower
  have legal₁ := QuotientReplay.quotientSourceRest legalMid lower
  cases lowered with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨(fun refused => nomatch refused), fun _ _ => .inl rfl⟩
  | Ok row =>
  have arenas : DenotationArenasOK s := ⟨hp.keys.keys, hp.terms.phys, hp.termNames⟩
  obtain ⟨sig, rawSig, rowSig, nodup, kindEq, safe, total, noId⟩ := into_decl_denotes_of_arenas arenas sourceLower
  have rawName := DenotesName.inj arenas.keys rowSig.1 rawSig.1
  have valid : (quotKindOfStr? tag).isSome := by rw [lowered_quotient_tag spelled converted]; rfl
  obtain ⟨⟨res, s₁⟩, q₂, declareRun, finishRun⟩ := body_bind_ok run
  obtain ⟨settledDecls, refused⟩ := quotient_declare_twin_repM rep rowSig kindEq valid legal₁ declareRun
  have fin : parse.Input.finish_package s₁ res = .ok (answer, before) := (body_lift_ok finishRun).1
  have shape := fin
  unfold parse.Input.finish_package at shape
  cases res with
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective shape)
    exact ⟨(fun impossible => nomatch impossible),
      fun _ _ => .inr ⟨row, sig, tag, spelling, rowSig, kindEq, valid, refused e rfl⟩⟩
  | Ok u =>
    cases u
    simp only [lift, bind_ok] at shape
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective shape)
    obtain ⟨cfg, ran⟩ := settledDecls rfl
    exact ⟨fun _ => ⟨row, sig, spelling, tag, s₁, cfg, rawSig, rowSig, nodup, rawName, kindEq, safe, total, noId,
      spelled, converted, ran, rfl⟩, fun _ impossible => nomatch impossible⟩

/-- Remaining open leaf for the fresh generated `.Quotient` declaration arm under `RepM`.
Identical redeclaration, early refusals, failed-input refusal, fresh `.Inductive` blocks, fresh
`.MutualDefinitions` blocks, and ALL single-constant arms (`Axiom`, `Definition`, `Theorem`,
`Opaque`, both flagged and unflagged) are proved directly. -/
theorem declare_noninductive_repM_runP {blake3 : List UInt8 → Model.Digest}
    {s s₁ s₂ s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {names types : alloc.vec.Vec U32} {taken : Bool}
    {o : Option InputId} {q₁ : Cursor pureSignature}
    {answer r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hnonInd : ∀ block, raw ≠ .Inductive block)
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hnames : declaration.Declaration.names raw = .ok (names, types))
    (htaken : taken = false ↔ ∀ key ∈ names.val, g.rows key = none)
    (hroot : s.root = true → declaration.Input.root_declaration s names.deref (!taken) = .ok (.Ok ()))
    (hscreen : ∀ key ∈ names.val, parse.views.Input.screen_copy_name s key = .ok (.Ok ()))
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hq : AllReplies (LegalReply pureClosures o) q₁)
    (hinner : bodyAt (Twin.Body.Kernel.declaration.Input.declare_inner s raw) q₁ = .ok (answer, s₁))
    (hregOk : answer = .Ok () → taken = false → s₁.views.current.isSome → RegisterBacking s₁ →
      parse.views.Input.register_installed s₁ names.deref types.deref = .ok s₂)
    (hregSkip : (answer ≠ .Ok () ∨ taken = true ∨ s₁.views.current = none) → s₂ = s₁)
    (htx : parse.transaction.Input.transaction_result s₂ answer = .ok (r, s')) :
    ∃ k' g', g'.marks = g.marks ∧ ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧ EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  by_cases hflagged : FlaggedSingle raw
  · obtain ⟨herrSP, hokSrc⟩ := declare_flagged_inner_run hrep hflagged hid hq hinner
    obtain ⟨hrEq, hs'Eq⟩ := transaction_result_eq htx
    cases answer with
    | Err err =>
      subst hrEq
      have hs2Eq : s₂ = s₁ := hregSkip (.inl (fun h => by cases h))
      obtain ⟨sp, hsp⟩ := herrSP err rfl
      have hs'Shape : s' = { s with transaction_failed := true, string_package := sp } := by
        rw [hs'Eq, hs2Eq, hsp]; rfl
      rw [hs'Shape]
      exact ⟨{ k with failed := true }, g, rfl, ArenasExtend.refl s, (fun h => by cases h), fun _ _ =>
        ⟨⟨.axiom ⟨.anonymous, [], .sort .zero⟩ false, .declareRefused⟩,
         fun hf => Bool.noConfusion hf, fun _ => ⟨rfl, poisonRepM hrep sp⟩⟩⟩
    | Ok u =>
      cases u
      subst hrEq
      have hs'Eq2 : s' = s₂ := by simpa only [failOn] using hs'Eq
      rw [hs'Eq2]
      obtain ⟨k', g', d, hmarksEq, hden, hstep, hgrow, hquot', hroute, hrep'⟩ :=
        flagged_declaration_inner_success_repM (blake3 := blake3) hrep hinv hquot hflagged hid hnames
          (fun hr hallF => by simpa only [htaken.mpr hallF, Bool.not_false] using hroot hr)
          hscreen (hokSrc rfl)
          (fun hcur hallF rows' hpk hvw =>
            hregOk rfl (htaken.mpr hallF) hcur (RegisterBacking.of_repM_unchanged hrep hpk hvw))
          (fun hnone => hregSkip (.inr (.inr hnone)))
      exact ⟨k', g', hmarksEq, hgrow, fun _ => ⟨d, hden, hquot', hroute, hstep, hrep'⟩,
        fun _ h => by cases h⟩
  · cases raw with
    | Inductive block => exact (hnonInd block rfl).elim
    | MutualDefinitions defs safety =>
      obtain ⟨rest, run⟩ := of_bodyAt hinner
      rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at run
      obtain ⟨idAns, midId, hdup, run⟩ := body_bind_ok run
      have hidSrc := identical_redeclaration_reads_src (IdenticalReads.of_repM hrep) hq hdup
      have hidEq : idAns = .Ok false := Result.ok_injective (hidSrc.symm.trans hid)
      subst hidEq
      replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
      obtain ⟨_, hpreId⟩ := body_prefix _ _ hdup
      have hp := hrep.packed
      have hmutSrc : declaration.Input.mutual_definition_block s defs safety = .ok (answer, s₁) :=
        mutual_definition_block_packed_src
          hp.keys.keys.tables.1 hp.keys.keys.tables.2.1 hp.terms.phys.store.terms.store hp.terms.phys.levels.mem
          (fun fm hf => (hp.nameMapFlat.flatOK fm hf).1)
          (fun fm hf => (hp.declsFlat.flatOK fm hf).1)
          (fun _ _ => hrep.views.viewsBases.2)
          (allReplies_suffix (hpreId ▸ hq)) run
      obtain ⟨hrEq, hs'Eq⟩ := transaction_result_eq htx
      cases answer with
      | Err err =>
        subst hrEq
        have hs2Eq : s₂ = s₁ := hregSkip (.inl (fun h => by cases h))
        obtain ⟨g', hmarksEq, hgrow, hfail⟩ := mutual_declaration_inner_refusal hrep hmutSrc
        have hs'Shape : s' = { s₁ with transaction_failed := true } := by rw [hs'Eq, hs2Eq]; rfl
        rw [hs'Shape]
        exact ⟨{ k with failed := true }, g', hmarksEq, hgrow, (fun h => by cases h), fun _ _ =>
          ⟨⟨.mutualDefs [] (safetyOfRaw safety), .declareRefused⟩,
           fun hf => Bool.noConfusion hf, fun _ => ⟨rfl, hfail⟩⟩⟩
      | Ok u =>
        cases u
        subst hrEq
        have hs'Eq2 : s' = s₂ := by simpa only [failOn] using hs'Eq
        rw [hs'Eq2]
        obtain ⟨k', g', d, hmarksEq, hden, hstep, hgrow, hquot', hroute, hrep'⟩ :=
          mutual_declaration_inner_success (blake3 := blake3) hrep hinv hquot hnames
            (fun hr hallF => by simpa only [htaken.mpr hallF, Bool.not_false] using hroot hr)
            hscreen hmutSrc
            (fun hcur hallF rows' hpk hvw =>
              hregOk rfl (htaken.mpr hallF) hcur (RegisterBacking.of_repM_unchanged hrep hpk hvw))
            (fun hnone => hregSkip (.inr (.inr hnone)))
        exact ⟨k', g', hmarksEq, hgrow, fun _ => ⟨d, hden, hquot', hroute, hstep, hrep'⟩,
          fun _ h => by cases h⟩
    | Axiom sig u =>
      cases u with
      | true => exact (hflagged trivial).elim
      | false =>
        exact declare_unflagged_inner_run (blake3 := blake3) (.inl ⟨sig, rfl⟩)
          hrep hinv hquot hnames htaken hroot hscreen hid hq hinner hregOk hregSkip htx
    | Definition sig val hints sf =>
      cases sf with
      | Safe =>
        exact declare_unflagged_inner_run (blake3 := blake3) (.inr (.inl ⟨sig, val, hints, rfl⟩))
          hrep hinv hquot hnames htaken hroot hscreen hid hq hinner hregOk hregSkip htx
      | Unsafe => exact (hflagged trivial).elim
      | Partial => exact (hflagged trivial).elim
    | Theorem sig val =>
      exact declare_unflagged_inner_run (blake3 := blake3) (.inr (.inr (.inl ⟨sig, val, rfl⟩)))
        hrep hinv hquot hnames htaken hroot hscreen hid hq hinner hregOk hregSkip htx
    | Opaque sig val u =>
      cases u with
      | true => exact (hflagged trivial).elim
      | false =>
        exact declare_unflagged_inner_run (blake3 := blake3) (.inr (.inr (.inr ⟨sig, val, rfl⟩)))
          hrep hinv hquot hnames htaken hroot hscreen hid hq hinner hregOk hregSkip htx
    | Quotient _ _ =>
      obtain ⟨settledDecls, refused⟩ := quotient_declare_inner_twin hrep hid hq hinner
      obtain ⟨hrEq, hs'Eq⟩ := transaction_result_eq htx
      cases answer with
      | Err err =>
        subst hrEq
        have hs2Eq : s₂ = s₁ := hregSkip (.inl (fun h => by cases h))
        obtain ⟨hgrow, hfail⟩ := quotient_declaration_inner_refusal hrep (refused err rfl)
        have hs'Shape : s' = { s₁ with transaction_failed := true } := by rw [hs'Eq, hs2Eq]; rfl
        rw [hs'Shape]
        exact ⟨{ k with failed := true }, g, rfl, hgrow, (fun h => by cases h), fun _ _ =>
          ⟨⟨.axiom ⟨.anonymous, [], .sort .zero⟩ false, .declareRefused⟩,
           fun hf => Bool.noConfusion hf, fun _ => ⟨rfl, hfail⟩⟩⟩
      | Ok u =>
        cases u
        subst hrEq
        have hs'Eq2 : s' = s₂ := by simpa only [failOn] using hs'Eq
        rw [hs'Eq2]
        obtain ⟨k', g', d, hmarksEq, hden, hstep, hgrow, hquot', hroute, hrep'⟩ :=
          quotient_declaration_inner_success (blake3 := blake3) hrep hinv hquot hnames htaken hroot hscreen hid
            (settledDecls rfl) (hregOk rfl) (fun hskip => hregSkip (.inr hskip))
        exact ⟨k', g', hmarksEq, hgrow, fun _ => ⟨d, hden, hquot', hroute, hstep, hrep'⟩,
          fun _ h => by cases h⟩

/-- Generated-run declaration simulation under `RepM` (live DAG caller):
- proves early refusals, identical redeclaration, and the full fresh `.Inductive` path
  (refusal, inactive acceptance, and active-view registration via `inductive_add_typed_repM_runP`);
- delegates only fresh non-inductive arms to `declare_noninductive_repM_runP`. -/
theorem declare_repM_runP {blake3 : List UInt8 → Model.Digest}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {o : Option InputId} {q : Cursor pureSignature} {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : RepM s k g ctr) (hinv : Model.KM.Inv k) (hquot : QuotEqNameM6 k)
    (hq : AllReplies (LegalReply pureClosures o) q)
    (hrun : bodyAt (Twin.Body.Kernel.declaration.Input.declare s raw) q = .ok (r, s')) :
    ∃ k' g', g'.marks = g.marks ∧ ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          QuotEqNameM6 k' ∧ EqRoutePreserved s s' g.rows ∧
          Model.KM.Step blake3 k (.session (.declare d)) .ok k' ∧
          RepM s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.KM.Step blake3 k (.session (.declare d)) .err k') ∧
        (k'.failed = false → k' = k ∧ RepM s' k' g' ctr) ∧
        (k'.failed = true → k' = { k with failed := true } ∧ RepMFailed s' k' g' ctr)) := by
  have hpoison : RepMFailed { s with transaction_failed := true } { k with failed := true } g ctr :=
    poisonRepM hrep s.string_package
  rcases declare_wrapper_repM_P hrep hq hrun with
    ⟨err, rfl, href⟩ |
    ⟨names, types, taken, answer, s₁, s₂, pre, q₁, hnames, htaken, hroot, hscreen, hqEq, hinner, hregOk, hregSkip, htx⟩
  · rcases href with hs' | hs'
    · rw [hs']
      exact ⟨k, g, rfl, ArenasExtend.refl s, (fun h => by cases h), fun _ _ =>
        ⟨⟨.axiom ⟨.anonymous, [], .sort .zero⟩ false, .sessionRefusedBefore (.inl ⟨_, rfl⟩)⟩,
         fun _ => ⟨rfl, hrep⟩, fun hf => Bool.noConfusion (hrep.notFailed.2.symm.trans hf)⟩⟩
    · rw [hs']
      exact ⟨{ k with failed := true }, g, rfl, ArenasExtend.refl s, (fun h => by cases h), fun _ _ =>
        ⟨⟨.axiom ⟨.anonymous, [], .sort .zero⟩ false, .declareRefused⟩,
         fun h => Bool.noConfusion h, fun _ => ⟨rfl, hpoison⟩⟩⟩
  · have hq₁ : AllReplies (LegalReply pureClosures o) q₁ := allReplies_suffix (hqEq ▸ hq)
    obtain ⟨rest₁, hinnerRun⟩ := of_bodyAt hinner
    rw [Twin.Body.Kernel.declaration.Input.declare_inner.eq_body] at hinnerRun
    obtain ⟨idAns, midId, hdup, hinnerRun⟩ := body_bind_ok hinnerRun
    have hidSrc := identical_redeclaration_reads_src (IdenticalReads.of_repM hrep) hq₁ hdup
    cases idAns with
    | Err err =>
      dsimp only at hinnerRun
      obtain ⟨eq, _⟩ := body_lift_ok hinnerRun
      obtain ⟨hans, hs1Eq⟩ := Prod.mk.inj (Result.ok_injective eq)
      subst hans
      have hs₂ : s₂ = s := (hregSkip (.inl (fun h => by cases h))).trans hs1Eq.symm
      rw [hs₂] at htx
      obtain ⟨rfl, hs'⟩ := transaction_result_eq htx
      have hs'Eq : s' = { s with transaction_failed := true } := by simpa only [failOn] using hs'
      rw [hs'Eq]
      exact ⟨{ k with failed := true }, g, rfl, ArenasExtend.refl s, (fun h => by cases h), fun _ _ =>
        ⟨⟨.axiom ⟨.anonymous, [], .sort .zero⟩ false, .declareRefused⟩,
         fun h => Bool.noConfusion h, fun _ => ⟨rfl, hpoison⟩⟩⟩
    | Ok same =>
      dsimp only at hinnerRun
      cases same with
      | true =>
        replace hinnerRun := (body_dite_pos (show (true : Bool) = true from rfl)).symm.trans hinnerRun
        obtain ⟨eq, _⟩ := body_lift_ok hinnerRun
        obtain ⟨hans, hs1Eq⟩ := Prod.mk.inj (Result.ok_injective eq)
        subst hans
        obtain ⟨d, hden, hident⟩ := identical_redeclaration_repM hrep hidSrc
        have htakenTrue : taken = true := by
          cases ht : taken with
          | true => rfl
          | false =>
            obtain ⟨key, hlisted, hpres⟩ := identical_redeclaration_taken hidSrc hnames
            have hnone : lookupDeclInMap s.env.decls key = .ok none := by
              rw [hrep.packed.envRows.map, htaken.mp ht key hlisted]
            exact (hpres hnone).elim
        have hs₂ : s₂ = s := (hregSkip (.inr (.inl htakenTrue))).trans hs1Eq.symm
        rw [hs₂] at htx
        obtain ⟨rfl, hs'⟩ := transaction_result_eq htx
        have hs'Eq : s' = s := by simpa only [failOn] using hs'
        rw [hs'Eq]
        exact ⟨k, g, rfl, ArenasExtend.refl s,
          fun _ => ⟨d, hden, hquot, (fun _ _ _ _ _ hit _ _ => hit), .declareIdentical hrep.notFailed.2 hident, hrep⟩,
          fun _ h => by cases h⟩
      | false =>
        cases raw with
        | Inductive block =>
          replace hinnerRun := (body_dite_neg Bool.false_ne_true).symm.trans hinnerRun
          obtain ⟨preDup, hpreDup⟩ := body_prefix _ _ hdup
          have hqAdd : AllReplies (LegalReply pureClosures o) midId := allReplies_suffix (hpreDup ▸ hq₁)
          obtain ⟨⟨res, sMid⟩, _, haddRun, hfinRun⟩ := body_bind_ok hinnerRun
          have hfin : parse.Input.finish_package sMid res = .ok (answer, s₁) := (body_lift_ok hfinRun).1
          obtain ⟨_, hgrow, k', g', hmarksEq, hok, herr⟩ :=
            inductive_add_typed_repM_runP (blake3 := blake3) hrep hinv hquot hnames
              (fun _ => hscreen)
              (fun hrt hallFresh => by simpa only [htaken.mpr hallFresh, Bool.not_false] using hroot hrt)
              hqAdd (bodyAt_of haddRun) hfin
              (fun hans hcur hallFresh hbk => hregOk hans (htaken.mpr hallFresh) hcur hbk)
              (fun hskip => hregSkip (hskip.imp id (fun h => .inr h)))
              htx
          refine ⟨k', g', hmarksEq, hgrow, hok, fun err herr' => ?_⟩
          obtain ⟨hstep, hk'Eq, hrepF⟩ := herr err herr'
          exact ⟨⟨_, hstep⟩, (fun hf => by rw [hk'Eq] at hf; cases hf), fun _ => ⟨hk'Eq, hrepF⟩⟩
        | Axiom _ _ | Definition _ _ _ _ | Theorem _ _ | Opaque _ _ _ | MutualDefinitions _ _ | Quotient _ _ =>
          exact declare_noninductive_repM_runP (fun _ h => by cases h) hrep hinv hquot
            hnames htaken hroot hscreen hidSrc hq₁ hinner hregOk hregSkip htx

end DeclareRunM6

end InductiveRunM6

end Layered.Stateful

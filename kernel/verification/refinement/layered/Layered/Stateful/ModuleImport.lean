import Model.ProofParts
import SessionTheory.ListLemmas
import LeapRefinement.Transfer.Twin.ParseArtifact
import LeapRefinement.Transfer.Twin.ParseArtifactPublish
import LeapRefinement.Transfer.Twin.InductiveDeclare
import LeapRefinement.Transfer.Twin.ParseViewsLoops
import LeapRefinement.Transfer.Twin.Quotient
import Layered.Check.ModuleReplayNames
import Layered.Check.ModuleBinds
import Layered.Check.ModuleDeclareFacts
import Layered.Check.ModuleReader
import Layered.Check.ModuleTermReads
import Layered.Check.ModuleOwnerTrace
import Layered.Stateful.EngineFrame
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.QuotientDeclareSound
import Layered.Check.ModuleQuotients
import Model.Module.Corresp
import Model.Restrict
import Layered.Stateful.Module
import Layered.Check.ModuleTableDecode
import Layered.Check.ModuleDirectory
import Layered.Check.ModulePayloadReads
import Layered.Check.ModulePayloadStore
import Layered.Check.Unwind
import Layered.Terms.Hints
import Layered.Check.ModuleDeclarationReads
import Layered.Check.ModulePublicationCursor
import Layered.Check.QuotientCalls
import Layered.Session.TermsGrow
import Layered.Stateful.Declare
import Layered.Stateful.DeclareMutualP
import Layered.Stateful.EvalPollSimCancel
import Layered.Stateful.EvalPollSimTermFrame
import Layered.Stateful.WorkerPhysWiringP
import Layered.Stateful.EvalPollSimEntry
import Layered.Stateful.DeclareSignatureP
import LeapRefinement.Transfer.Twin.NbeStore
import Layered.Stateful.EvalPollSimIndHelpers
import LeapRefinement.Transfer.Twin.BuiltinsM4
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.ArtifactEncode

/-!
# Milestone 6 artifact reader simulation

Artifact reader, replay and rollback frames for `replayAt`. The native module import wrappers are in
`Layered.Stateful.ModuleOpenImport`.
-/

set_option autoImplicit false

namespace Layered.Stateful

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement Leap.SessionTheory Leap.Refinement.Terms
open Layered.Sim Layered.Check Layered.Session
open Leap.Host (Cursor)
open Leap.Statement hiding Declared

/-! ### Reader helpers R2–R8 (`manifest`, `arena`, `decls`) -/

/-- Model-level open-import invariant for `openModuleArtifactDraw` → `replay` → `rollback_module_artifact`:
`k` is obtained from a valid (`KM.Inv`) pre-open state `k₀` (which may be either a regular session
input or an import root, since `open_module_artifact` does not call `ensure_publishes`) by flushing
`k₀`, pushing the paired `(modInner, modOuter)` checkpoints, and entering `M`'s module view.
Holding `KM.Inv` on `k₀` rather than `k` avoids `KM.Inv.rootNoModMarks` on root importers. -/
def OpenImportInv (k₀ k : Model.KM) (M : Model.ModuleArg) : Prop :=
  Model.KM.Inv k₀ ∧
  k₀.failed = false ∧ k₀.view = none ∧ Model.NoUnowned k₀ ∧
  k₀.nativeNameOf M.index = some M.name ∧ k₀.artifactOf M.index = none ∧
  k₀.toK.FlushOK ∧
  k = { k₀.flushed with
    view := some ⟨M.index, Model.closureOf k₀ M, false⟩
    masked := Model.maskOf k₀.flushed M.partialAxioms
    marks :=
      { len := k₀.entries.length, artLen := k₀.artifacts.length, kind := .modInner, view := k₀.view, masked := k₀.masked } ::
      { len := k₀.entries.length, artLen := k₀.artifacts.length, kind := .modOuter, view := k₀.view, masked := k₀.masked } ::
      k₀.marks }

namespace ImportManifestRefsProof
open Leap.Refinement.Fixpoint
open Layered.Check.ModuleCodec
open Leap.EndStatement (arenaLen lookupDeclInMap)
open Leap.Refinement.Models (vec_push_val vec_index_val slice_index_val usize_wrapping_succ_val)
attribute [local instance] Classical.propDecidable

/-! ### Generic list helpers -/

/-- Pointwise relation on two images of one list. -/
theorem forall2_map_map {α β γ : Type} {R : β → γ → Prop} {l : List α} {f : α → β} {g : α → γ}
    (h : ∀ x ∈ l, R (f x) (g x)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    refine List.Forall₂.cons (h a (by simp)) (ih ?_)
    intro x hx
    exact h x (by simp [hx])

/-- In a list whose second components are pairwise distinct, the second component determines the
entry. -/
theorem nodup_snd_inj {α β : Type} :
    ∀ {l : List (α × β)}, (l.map Prod.snd).Nodup →
      ∀ {p q : α × β}, p ∈ l → q ∈ l → p.2 = q.2 → p = q
  | [], _, _, _, hp, _, _ => absurd hp (by simp)
  | a :: t, h, p, q, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hnot, htail⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (he.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.snd) hq') hnot
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd (he.symm.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.snd) hp') hnot
      · exact nodup_snd_inj htail hp' hq' he

/-- In a list whose first components are pairwise distinct, the first component determines the
entry. -/
theorem nodup_fst_inj {α β : Type} :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ {p q : α × β}, p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => absurd hp (by simp)
  | a :: t, h, p, q, hp, hq, he => by
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hnot, htail⟩ := h
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd (he.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.fst) hq') hnot
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd (he.symm.trans (by rfl) ▸ List.mem_map_of_mem (f := Prod.fst) hp') hnot
      · exact nodup_fst_inj htail hp' hq' he

/-! ### Model accessor shapes -/

theorem artifactOf_eq_some {k : Model.KM} {i : Model.ModIdx} {inst : Model.Installed}
    (h : k.artifactOf i = some inst) : ∃ p ∈ k.artifacts, p.1 = i ∧ p.2.2 = inst := by
  unfold Model.KM.artifactOf at h
  obtain ⟨p, hp, hpa⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p, List.mem_of_find?_eq_some hp, ?_, hpa⟩
  have hbeq : (fun q : Model.ModIdx × Nat × Model.Installed => q.1 == i) p = true :=
    List.find?_some (l := k.artifacts) (p := fun q => q.1 == i) (a := p) hp
  exact beq_iff_eq.mp hbeq

theorem nativeNameOf_eq_some {k : Model.KM} {i : Model.ModIdx} {n : String}
    (h : k.nativeNameOf i = some n) : ∃ p ∈ k.natives, p.1 = i ∧ p.2 = n := by
  unfold Model.KM.nativeNameOf at h
  obtain ⟨p, hp, hpn⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p, List.mem_of_find?_eq_some hp, ?_, hpn⟩
  have hbeq : (fun q : Model.ModIdx × String => q.1 == i) p = true :=
    List.find?_some (l := k.natives) (p := fun q => q.1 == i) (a := p) hp
  exact beq_iff_eq.mp hbeq

theorem nativeIdxOf_eq_some {k : Model.KM} {n : String} {i : Model.ModIdx}
    (h : k.nativeIdxOf n = some i) : ∃ p ∈ k.natives, p.2 = n ∧ p.1 = i := by
  unfold Model.KM.nativeIdxOf at h
  obtain ⟨p, hp, hpn⟩ := Option.map_eq_some_iff.mp h
  refine ⟨p, List.mem_of_find?_eq_some hp, ?_, hpn⟩
  have hbeq : (fun q : Model.ModIdx × String => q.2 == n) p = true :=
    List.find?_some (l := k.natives) (p := fun q => q.2 == n) (a := p) hp
  exact beq_iff_eq.mp hbeq

theorem artifactOf_congr {k k' : Model.KM} (h : k.artifacts = k'.artifacts) :
    k.artifactOf = k'.artifactOf := by
  funext i
  simp only [Model.KM.artifactOf, h]

theorem nativeNameOf_congr {k k' : Model.KM} (h : k.natives = k'.natives) :
    k.nativeNameOf = k'.nativeNameOf := by
  funext i
  simp only [Model.KM.nativeNameOf, h]

theorem nativeIdxOf_congr {k k' : Model.KM} (h : k.natives = k'.natives) :
    k.nativeIdxOf = k'.nativeIdxOf := by
  funext i
  simp only [Model.KM.nativeIdxOf, h]

theorem closureOf'_congr {k k' : Model.KM} (h : k.artifacts = k'.artifacts) :
    Model.closureOf' k = Model.closureOf' k' := by
  funext i
  simp only [Model.closureOf', Model.closureReach, h]

/-- Strip a duplicate at a name position: if the wire indices name a `Nodup` list, so do the wire
names. -/
theorem nodup_names_of {l : List SparseRef} (h : (l.map (·.2.1)).Nodup)
    (key : ∀ p ∈ l, ∀ q ∈ l, p.1.1 = q.1.1 → p.2.1 = q.2.1) :
    (l.map (fun r => r.1.1)).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hnot, htail⟩ := h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih htail (fun p hp q hq he => key p (by simp [hp]) q (by simp [hq]) he)⟩
    intro hmem
    obtain ⟨b, hb, hbname⟩ := List.mem_map.mp hmem
    have hstep : b.2.1 = a.2.1 := key b (by simp [hb]) a (by simp) hbname
    exact hnot (by rw [← hstep]; exact List.mem_map_of_mem (f := fun r : SparseRef => r.2.1) hb)
end ImportManifestRefsProof

section
open Leap.Host Leap.Host.PureRun Leap.Refinement.Fixpoint
open Leap.Host.Occurrence (Body MBody)

open Leap.Statement (pureClosures)

namespace ImportAccess
open scoped Model.ProofParts

open Leap.Host.Accessors Leap.Host.Transfer in
section
private theorem registration_replies {owner : Option InputId} {α : Type}
    {body : Body pureSignature α} {q rest : Cursor pureSignature} {out : α}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : body.eval body.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureClosures owner) rest := by
  obtain ⟨_, split⟩ := body_prefix _ _ run
  exact allReplies_suffix (split ▸ legal)

private structure ReplayViewBacking (s : parse.Input) : Prop where
  identities : FlatBaseOK GetKind.OptionArcStr.kind.record s.views.identities
  closures : FlatBaseOK GetKind.VecU64.kind.record s.views.closures
  localFlat : s.views.«local».flat = none

private theorem views_register_backing {before after : parse.views.ModuleViews}
    {key display : U32} {ev : env.Environment} {changed : Bool}
    (call : before.register key display ev = .ok (changed, after)) :
    after.identities = before.identities ∧ after.closures = before.closures ∧
      after.«local».flat = before.«local».flat := by
  unfold parse.views.ModuleViews.register at call
  unwind call
  all_goals
    cases Result.ok_injective call
    refine ⟨rfl, rfl, ?_⟩
    first | rfl | exact map_insert_flat (by assumption)

private theorem ReplayViewBacking.congr {s out : parse.Input}
    (prior : ReplayViewBacking s) (views : out.views = s.views) : ReplayViewBacking out :=
  ⟨views.symm ▸ prior.identities, views.symm ▸ prior.closures, views.symm ▸ prior.localFlat⟩

private theorem register_artifact_backing {s out : parse.Input} {key display : U32}
    (backing : ReplayViewBacking s)
    (call : parse.views.Input.register_artifact_declaration s key display = .ok out) :
    ReplayViewBacking out := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨changed, ready⟩, regEq, tail⟩ := bind_eq_ok call
  obtain ⟨ids, cls, loc⟩ := views_register_backing regEq
  have staged : ReplayViewBacking { s with views := ready } :=
    ⟨ids.symm ▸ backing.identities, cls.symm ▸ backing.closures, loc.trans backing.localFlat⟩
  simp only [Aeneas.Std.uncurry_apply_pair] at tail
  cases changed with
  | true =>
    simp only [↓reduceIte] at tail
    exact staged.congr (congrArg (·.views) (refresh_context_progress tail).1)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at tail
    cases Result.ok_injective tail
    exact staged

private theorem read_block_loop0_loop0_backing
    {br : parse.artifact.decls.BlockReader}
    {iter : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter U32)}
    {number : U32} {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {group partialGroup : parse.artifact.decls.Group} {size start index : Usize}
    {out : parse.Input × parse.artifact.wire.Reader}
    (views : ReplayViewBacking s)
    (call : br.read_block_loop0_loop0 iter number s reader group size start index partialGroup = .ok out) :
    ReplayViewBacking out.1 := by
  revert iter s out views call
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro loop ih iter s out views call
  obtain ⟨⟨item, nextIter⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact views
  | some pair =>
    obtain ⟨_, _⟩ := pair
    simp only [lift, bind_ok] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨next, registered, call⟩ := bind_eq_ok call
    exact ih (register_artifact_backing views registered) call

private theorem read_block_loop0_loop1_backing
    {d : parse.artifact.decls.Directory} {decls : alloc.vec.Vec env.Decl}
    {s : parse.Input} {reader : parse.artifact.wire.Reader} {start index : Usize}
    {out : (parse.Input × parse.artifact.wire.Reader) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader)}
    (views : ReplayViewBacking s)
    (call : parse.artifact.decls.BlockReader.read_block_loop0_loop1 d decls s reader start index = .ok out) :
    ReplayViewBacking (Sum.elim Prod.fst (fun stopped => stopped.2.1) out) := by
  revert decls s index out views call
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih decls s index out views call
  obtain ⟨⟨item, remaining⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact views
  | some row =>
    obtain ⟨⟨status, after⟩, inserted, call⟩ := bind_eq_ok call
    have afterViews : after.views = s.views := congrArg (·.views) (insert_decl_frame inserted).1
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      exact views.congr afterViews
    | Ok u =>
      cases u
      simp only [lift, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨next, registered, call⟩ := bind_eq_ok call
      exact ih (register_artifact_backing (views.congr afterViews) registered) call

private theorem read_directory_view_backing {r tail : parse.artifact.wire.Reader}
    {imported : Slice parse.artifact.InstalledRows}
    {input output : parse.Input} {rows rows' : parse.artifact.arena.Rows}
    {provenance : parse.artifact.manifest.Provenance}
    {status : core.result.Result parse.artifact.decls.Directory (error_ast.Error error.Diagnostic)}
    (loc : input.views.«local».flat = none)
    (closures : FlatBaseOK GetKind.VecU64.kind.record input.views.closures)
    (call : parse.artifact.decls.read_directory input r imported rows provenance =
      .ok (status, output, tail, rows')) :
    output.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record output.views.closures := by
  have hNameRead : ∀ {s out : parse.Input} {displays keys : List U32}
      {start : Usize} {position : Nat} {display key : U32} {parent : Option Nat},
      s.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record s.views.closures →
      Layered.Check.ModuleCodec.DirectoryNameRead s displays keys start position display key parent out →
      out.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record out.views.closures := by
    intro s out displays keys start position display key parent ⟨hLoc, hClos⟩ read
    cases read with
    | replay h =>
      unfold parse.views.Input.replay_declaration_name at h
      have hMap := (Layered.Check.ModuleCodec.view_declaration_name_map_backing h).1
      have hCl : out.views.closures = s.views.closures :=
        congrArg (·.2.2.2.1) (Layered.Check.ModuleCodec.view_declaration_name_frame h).1.owners
      exact ⟨hMap.trans hLoc, hCl.symm ▸ hClos⟩
    | generated _ _ _ _ _ => exact ⟨hLoc, hClos⟩
  have hSteps : ∀ {s out : parse.Input} {displays keys : List U32}
      {start : Usize} {position : Nat} {placed : List Layered.Check.ModuleCodec.DirectoryMemberRead},
      s.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record s.views.closures →
      Layered.Check.ModuleCodec.DirectoryPlacementSteps start s displays keys position placed out →
      out.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record out.views.closures := by
    intro s out displays keys start position placed prior steps
    induction steps with
    | nil => exact prior
    | cons _ _ named _ _ ih => exact ih (hNameRead prior named)
  have hNameEff : ∀ {s out : parse.Input} {names : alloc.vec.Vec U32}
      {start : Usize} {displays keys : List U32} {position : Nat},
      s.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record s.views.closures →
      Layered.Check.ModuleCodec.DirectoryNameEffects imported names start s displays keys position out →
      out.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record out.views.closures := by
    intro s out names start displays keys position prior eff
    induction eff with
    | nil => exact prior
    | last _ named => exact hNameRead prior named
    | cons _ named _ ih => exact ih (hNameRead prior named)
  have hEff : ∀ {s out : parse.Input} {dir : parse.artifact.decls.Directory} {rows : parse.artifact.arena.Rows},
      s.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record s.views.closures →
      Layered.Check.ModuleCodec.DirectoryReadEffects imported s dir rows out →
      out.views.«local».flat = none ∧ FlatBaseOK GetKind.VecU64.kind.record out.views.closures := by
    intro s out dir rows prior eff
    induction eff with
    | nil => exact prior
    | rejected rej => exact hNameEff prior rej
    | accepted steps _ _ _ _ ih => exact ih (hSteps prior steps)
  exact hEff ⟨loc, closures⟩ (Layered.Check.ModuleCodec.read_directory_effects call)

private def ReplayTransfer (owner : Option InputId) {α : Type}
    (body : Body pureSignature α) (src : Result α) : Prop :=
  ∀ q rest out, AllReplies (LegalReply pureClosures owner) q →
    body.eval body.entry q = .ok (out, rest) → src = .ok out

abbrev QuotientDeclBacking (input : parse.Input) :=
  ∀ fm, input.env.decls.deref.flat = some fm →
    FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord fm.deref.entries

private theorem replay_quotient_members_src {owner : Option InputId} {s : parse.Input}
    {candidates : Slice U32} {kind : Str} {family : U32} {index : Usize}
    (terms : TermStoreWF s.t.scope) (decls : QuotientDeclBacking s) :
    ReplayTransfer owner
      (Twin.Body.Kernel.parse.views.Input.quotient_member_among_loop candidates kind s family index)
      (parse.views.Input.quotient_member_among_loop candidates kind s family index) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.parse.views.Input.quotient_member_among_loop.eq_body] at run
  refine (Body.mutual_spec (spec := fun _ (a : Slice U32 × Str × parse.Input × U32 × Usize) q result rest =>
    (∃ front, q = front ++ rest) ∧ (TermStoreWF a.2.2.1.t.scope → QuotientDeclBacking a.2.2.1 →
      AllReplies (LegalReply pureClosures owner) q →
      parse.views.Input.quotient_member_among_loop a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 =
        .ok result)) _ ?_ () (candidates, kind, s, family, index) q out rest run).2 terms decls legal
  intro _ ⟨candidates, kind, s, family, i⟩ calls ih q result rest run
  have prefixOf := fun c a q r tail run => (ih c a q r tail run).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro terms decls legal
  rw [parse.views.Input.quotient_member_among_loop.eq_def]
  dsimp only at run ⊢
  by_cases more : i < candidates.len
  · rw [ite_eq_left more]
    replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨map, mapAt, run⟩ := bind_lift_ok run
    have mapEq : map = s.env.decls := (Result.ok_injective mapAt).symm
    subst map
    obtain ⟨_, candidateAt, run⟩ := bind_lift_ok run
    obtain ⟨row, _, lookup, run⟩ := bind_body_ok run
    have source := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl decls legal lookup
    have legal := registration_replies legal lookup
    refine Layered.Check.bind_ok_of mapAt (Layered.Check.bind_ok_of candidateAt (Layered.Check.bind_ok_of source ?_))
    obtain ⟨step, mid, inspect, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, split⟩ := member_prefix prefixOf _ _ inspect
    have later := allReplies_suffix (split ▸ legal)
    refine Layered.Check.bind_ok_of (a := step) ?_ ?_
    · cases row with
      | none => exact (MBody.evalWith_lift_ok inspect).1
      | some raw =>
        obtain ⟨_, derefAt, inspect⟩ := bind_lift_ok inspect
        obtain ⟨same, kindAt, inspect⟩ := bind_lift_ok inspect
        refine Layered.Check.bind_ok_of derefAt (Layered.Check.bind_ok_of kindAt ?_)
        obtain ⟨found, _, test, finish⟩ := MBody.evalWith_bind_ok inspect
        refine Layered.Check.bind_ok_of (a := found) ?_ (MBody.evalWith_lift_ok finish).1
        by_cases wanted : same = true
        · rw [ite_eq_left wanted]
          replace test := (evalWith_dite_pos wanted).symm.trans test
          obtain ⟨_, derefAt, test⟩ := bind_lift_ok test
          obtain ⟨_, _, family, test⟩ := bind_body_ok test
          exact Layered.Check.bind_ok_of derefAt (Layered.Check.bind_ok_of
            (Leap.Host.Transfer.quotient.family_src terms.packed terms.extra decls legal family)
            (MBody.evalWith_lift_ok test).1)
        · rw [ite_eq_right wanted]
          exact (MBody.evalWith_lift_ok ((evalWith_dite_neg wanted).symm.trans test)).1
    · cases step with
      | inr found => exact (MBody.evalWith_lift_ok run).1
      | inl proceed =>
        cases proceed
        obtain ⟨_, advance, run⟩ := bind_lift_ok run
        exact Layered.Check.bind_ok_of advance ((ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 terms decls later)
  · rw [ite_eq_right more]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1

private theorem replay_quotient_member_src {owner : Option InputId} {s : parse.Input}
    {family display : U32} {kind : Str}
    (terms : TermStoreWF s.t.scope) (decls : QuotientDeclBacking s) :
    ReplayTransfer owner
      (Twin.Body.Kernel.parse.views.Input.quotient_member s family kind display)
      (parse.views.Input.quotient_member s family kind display) := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.parse.views.Input.quotient_member.eq_body] at run
  unfold parse.views.Input.quotient_member
  obtain ⟨copies, _, lookup, run⟩ := body_bind_ok run
  have lookupAt := Leap.Host.Accessors.mapGet_U32_Vec_EqU32_Blanket_PairU32VecU32 legal lookup
  have legal := registration_replies legal lookup
  refine Layered.Check.bind_ok_of lookupAt ?_
  cases copies <;>
    (obtain ⟨_, toSlice, run⟩ := body_bind_lift_ok run
     exact Layered.Check.bind_ok_of toSlice (replay_quotient_members_src terms decls _ _ _ legal run))

theorem replay_check_member_src {owner : Option InputId} {s : parse.Input}
    {family display : U32} {kind : Str}
    (terms : TermStoreWF s.t.scope) (decls : QuotientDeclBacking s) :
    ∀ q rest out, AllReplies (LegalReply pureClosures owner) q →
      (Twin.Body.Kernel.parse.views.Input.check_quotient_member s family kind display).eval
        (Twin.Body.Kernel.parse.views.Input.check_quotient_member s family kind display).entry q =
        .ok (out, rest) →
      parse.views.Input.check_quotient_member s family kind display = .ok out := by
  intro q rest out legal run
  rw [Twin.Body.Kernel.parse.views.Input.check_quotient_member.eq_body] at run
  unfold parse.views.Input.check_quotient_member
  obtain ⟨_, ownerAt, run⟩ := body_bind_lift_ok run
  obtain ⟨different, compareAt, run⟩ := body_bind_lift_ok run
  refine Layered.Check.bind_ok_of ownerAt (Layered.Check.bind_ok_of compareAt ?_)
  by_cases outside : different = true
  · rw [ite_eq_left outside]
    exact (body_lift_ok ((body_dite_pos outside).symm.trans run)).1
  · rw [ite_eq_right outside]
    replace run := (body_dite_neg outside).symm.trans run
    obtain ⟨_, _, member, run⟩ := body_bind_ok run
    exact Layered.Check.bind_ok_of (replay_quotient_member_src terms decls _ _ _ legal member) (body_lift_ok run).1

end

end ImportAccess


end


section
open ImportManifestRefsProof
open Leap.Refinement.Fixpoint
open Layered.Check.ModuleCodec
open Leap.EndStatement (arenaLen lookupDeclInMap)
open Leap.Refinement.Models (vec_push_val vec_index_val slice_index_val usize_wrapping_succ_val)
attribute [local instance] Classical.propDecidable

/-- Reader helper R2 (`manifest.read_references`, `artifact/manifest.rs:85-130`): consumes the sparse
referenced-module vector (`ModuleWire.readVec 36 ModuleWire.readDependency`), verifying distinctness
(`Nodup`), closure membership (`closureOf' k (M.imports.map Prod.fst)`), and matching installed
name, toolchain, and hash (`RefsInstalled`). Takes `OpenImportInv k₀ k M` (valid on both session
and root importers, supplying `KM.Inv k₀` and `M`'s open view/closure). -/
theorem import_manifest_references_sim {s : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd rd' : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (htool : MultiProcess.digestOfArray rawMod.toolchain = M.toolchain)
    (hcall : parse.artifact.manifest.read_references rd s rawMod = .ok (.Ok refs, rd')) :
    ∃ sparse,
      ModuleWire.readVec 36 ModuleWire.readDependency (MultiProcess.bytesOfU8List rd.remaining.val) =
        some (sparse, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
      (sparse.map Prod.fst).Nodup ∧
      List.Forall₂
        (fun art pair =>
          ∃ (idx32 : U32) (idx : Model.ModIdx) (mArt : Model.Installed),
            UInt32.ofNat idx32.val = idx ∧
            lookupArtifactMap s.views.artifacts idx32 = .ok (some art) ∧
            idx ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
            k.artifactOf idx = some mArt ∧
            strToUTF8? art.«name» = some pair.1 ∧
            MultiProcess.digestOfArray art.hash = pair.2 ∧
            mArt.name = pair.1 ∧ mArt.hash = pair.2 ∧ mArt.toolchain = M.toolchain)
        refs.val sparse := by
  obtain ⟨refsL, hreads, hout, hdistinct, hrefAt⟩ := read_references_fields hcall
  obtain ⟨hinv₀, hfailed₀, hviewNone₀, hnoun₀, hnat₀, hart₀, hflush₀, hk⟩ := hinv
  -- reduction facts for the open view state `k`
  have hartsK : k.artifacts = k₀.artifacts := by rw [hk]; rfl
  have hnatsK : k.natives = k₀.natives := by rw [hk]; rfl
  have hviewK : k.view = some ⟨M.index, Model.closureOf k₀ M, false⟩ := by rw [hk]
  have hartM : k.artifactOf M.index = none := by
    rw [artifactOf_congr hartsK]
    exact hart₀
  have hclosK : Model.closureOf' k (M.imports.map Prod.fst) =
      Model.closureOf' k₀ (M.imports.map Prod.fst) := by
    rw [closureOf'_congr hartsK]
  refine ⟨refsL.map Prod.fst, hreads, ?_, ?_⟩
  · -- distinctness of the wire names
    have key : ∀ p ∈ refsL, ∀ q ∈ refsL, p.1.1 = q.1.1 → p.2.1 = q.2.1 := by
      intro p hp q hq he
      obtain ⟨sp, hsp, hidxp, -, -, -, -⟩ := hrefAt p hp
      obtain ⟨sq, hsq, hidxq, -, -, -, -⟩ := hrefAt q hq
      have hsq' : strToUTF8? sq = some p.1.1 := by rw [hsq, he]
      have hspell : sp = sq := strToUTF8?_inj hsp hsq'
      have e : (Result.ok (some p.2.1) : Result (Option U32)) = Result.ok (some q.2.1) := by
        rw [← hidxp, ← hidxq, hspell]
      exact Option.some.inj (Result.ok_injective e)
    have hnames := nodup_names_of hdistinct key
    have hshape : (List.map Prod.fst (List.map Prod.fst refsL))
        = List.map (fun r : SparseRef => r.1.1) refsL := by
      rw [List.map_map]
      rfl
    rw [hshape]
    exact hnames
  · rw [hout]
    refine forall2_map_map ?_
    intro ref hmem
    -- wire decoding facts
    obtain ⟨spelling, hspell, hidxOf, himport, hart, htoolArt, hhash⟩ := hrefAt ref hmem
    -- native registration of the referenced name
    obtain ⟨oname, hnameCall, hnameMap⟩ := hrep.views.nativesByName spelling ref.1.1 hspell
    have honame : oname = some ref.2.1 := by
      have : (Result.ok oname) = (Result.ok (some ref.2.1)) := by rw [← hnameCall, hidxOf]
      exact Result.ok_injective this
    have hnatIdx : k.nativeIdxOf ref.1.1 = some (UInt32.ofNat ref.2.1.val) := by
      rw [honame] at hnameMap
      exact hnameMap.symm
    rw [nativeIdxOf_congr hnatsK] at hnatIdx
    -- installed artifact of the referenced index
    obtain ⟨oart, hartLookup, hisSome, hmatches⟩ := hrep.views.artifactsMatch ref.2.1
    have e1 : moduleMapGet s.views.artifacts ref.2.1 = Result.ok oart := hartLookup
    have e2 : Result.ok oart = Result.ok (some ref.2.2) := by rw [← e1, hart]
    have hoart : oart = some ref.2.2 := Result.ok_injective e2
    have hsome : (k.artifactOf (UInt32.ofNat ref.2.1.val)).isSome = true := by
      have htrue : oart.isSome = true := by rw [hoart]; rfl
      exact hisSome.mp htrue
    obtain ⟨mArt, hmArt⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hiamName, hiamHash, hiamTool, -, -, -⟩ := hmatches ref.2.2 mArt hoart hmArt
    -- the model artifact carries the wire name
    have hnatArt : k.nativeNameOf (UInt32.ofNat ref.2.1.val) = some mArt.name := by
      obtain ⟨p, hp, hpIdx, hpArt⟩ := artifactOf_eq_some hmArt
      have hrow := hinv₀.artifactsNodup.2.2 p (by rw [← hartsK]; exact hp)
      rw [← nativeNameOf_congr hnatsK, hpIdx, hpArt] at hrow
      exact hrow
    have hnameEq : mArt.name = ref.1.1 := by
      obtain ⟨p, hp, hpIdx, hpName⟩ := nativeNameOf_eq_some hnatArt
      obtain ⟨q, hq, hqName, hqIdx⟩ := nativeIdxOf_eq_some hnatIdx
      have hp' : p ∈ k₀.natives := by rw [hnatsK] at hp; exact hp
      have hpq : p = q := nodup_fst_inj hinv₀.nativesNodup.1 hp' hq (by rw [hpIdx, hqIdx])
      rw [← hpName, hpq, hqName]
    -- closure membership of the referenced index
    obtain ⟨src, dst, hsrc, hdst, hne, hincl⟩ := artifact_imports_fields himport
    obtain ⟨rg1, rg2, rg3, rg4, rg5, rg6, rg7, rg8, _⟩ := hrep.views.registryMatch
    have hsrc' : lookupModU32 s.views.modules rawMod.index = Result.ok (some src) := hsrc
    have hdst' : lookupModU32 s.views.modules ref.2.1 = Result.ok (some dst) := hdst
    have hinClosure : UInt32.ofNat ref.2.1.val ∈
        Model.closureOfAt k (UInt32.ofNat rawMod.index.val) :=
      ((rg7 rawMod.index ref.2.1 src dst hsrc' hdst').2).mp hincl
    rw [hidx] at hinClosure
    rw [Model.closureOfAt_of_view_some hviewK M.index] at hinClosure
    rw [ite_eq_left rfl] at hinClosure
    have hnotIdx : UInt32.ofNat ref.2.1.val ≠ M.index := by
      intro same
      rw [same, hartM] at hmArt
      cases hmArt
    rw [show Model.closureOf k₀ M = M.index :: Model.closureOf' k₀ (M.imports.map Prod.fst)
      from rfl] at hinClosure
    have htail : UInt32.ofNat ref.2.1.val ∈
        Model.closureOf' k₀ (M.imports.map Prod.fst) := by
      rcases List.mem_cons.mp hinClosure with same | rest
      · exact absurd same hnotIdx
      · exact rest
    have heqv : MultiProcess.digestOfArray ref.2.2.hash = ref.1.2 := by
      have harr : (MultiProcess.digestOfArray ref.2.2.hash).toArray = ref.1.2.toArray := hhash.symm
      exact (Vector.toArray_inj (xs := MultiProcess.digestOfArray ref.2.2.hash) (ys := ref.1.2)).mp harr
    refine ⟨ref.2.1, UInt32.ofNat ref.2.1.val, mArt, rfl, hart, ?_, hmArt, ?_, heqv, hnameEq,
      hiamHash.symm.trans heqv, ?_⟩
    · rw [hclosK]
      exact htail
    · rw [hiamName, hnameEq]
    · have htc : ref.2.2.toolchain = rawMod.toolchain := htoolArt
      rw [← hiamTool, htc, htool]
end

open Lean.Parser.Tactic in
local macro "open_block_finish " h:ident : tactic => `(tactic|
  (try dsimp! only at $h:ident
   try simp only [lift, bind_ok, Aeneas.Std.bind_assoc] at $h:ident
   try dsimp! only at $h:ident))

section
open KernelModel
open Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

/-! #### Packed backing across structural table reads -/

open Classical in
private theorem lawfulEq_universe : LawfulEq level_ast.Univ.Insts.CoreCmpEq := by
  intro a b
  cases a <;> cases b <;>
    simp [level_ast.Univ.Insts.CoreCmpPartialEqUniv.eq, level_ast.Univ.read_discriminant,
      lift, core.cmp.impls.PartialEqU32.eq]
  all_goals split <;> simp_all

private theorem internerInsertBase {K V : Type} {P : storage.PageRecord (K × V)}
    {H : core.hash.Hash K} {E : core.cmp.Eq K} {S : storage.StableHash K}
    {C : core.clone.Clone K} {before after : verified_interner.Interner K V} {key : K} {value : V}
    (call : verified_interner.Interner.insert H E S C P before key value = .ok after) :
    after.base = before.base ∨ storage.Map.insert H E S C P before.base key value = .ok after.base := by
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .inl rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .inl rfl
      · obtain ⟨⟨_, back⟩, baseRun, call⟩ := bind_eq_ok call
        obtain ⟨rfl, equal⟩ := arc_exclusive_mut_eq baseRun
        obtain ⟨_, insert, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact .inr (by simpa only [equal] using insert)
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact .inl rfl

private theorem levelInternWrites {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {o : Option U32}
    (h : verified_level_store.intern a m n = Result.ok (o, a', m')) :
    m' = m ∨ ∃ key : U32,
      o = some key ∧ verified_interner.Interner.insert level_ast.Univ.Insts.CoreHashHash
        level_ast.Univ.Insts.CoreCmpEq level_ast.Univ.Insts.Leap_kernelStorageStableHash
        level_ast.Univ.Insts.CoreCloneClone PairUnivU32.Insts.Leap_kernelStoragePageRecord
        m n key = .ok m' := by
  unfold verified_level_store.intern at h
  obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  split at h
  · obtain ⟨o0, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨s, hs, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    have hsEq : ∀ p, s = Sum.inr p → p.2.1 = a ∧ p.2.2 = m := by
      intro p hsp
      cases o0 with
      | none => rw [hsp] at hs; cases Result.ok_injective hs
      | some idx =>
        obtain ⟨_, _, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        obtain ⟨o1, _, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs
        cases s1 with
        | inl _ => rw [hsp] at hs; cases Result.ok_injective hs
        | inr p1 =>
          have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hs).trans hsp)
          subst hp1
          cases o1 with
          | none => cases Result.ok_injective hs1
          | some old =>
            obtain ⟨b1, _, hs1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hs1
            split at hs1
            · cases Sum.inr.inj (Result.ok_injective hs1); exact ⟨rfl, rfl⟩
            · cases Result.ok_injective hs1
    cases s with
    | inl _ =>
      dsimp only at h
      split at h
      · cases Result.ok_injective h; exact .inl rfl
      · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
        split at h
        · cases Result.ok_injective h; exact .inl rfl
        · obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨a1, ha1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          obtain ⟨m1, hm1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
          cases Result.ok_injective h
          exact .inr ⟨_, rfl, hm1⟩
    | inr p =>
      obtain ⟨hp1, hp2⟩ := hsEq p rfl
      cases Result.ok_injective h
      simp only at hp1 hp2
      subst hp1 hp2
      exact .inl rfl
  · cases Result.ok_injective h; exact .inl rfl

open Classical in
private theorem levelInternFlat {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : verified_interner.Interner level_ast.Univ U32} {n : level_ast.Univ} {key : U32}
    (prior : FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m.base false (fun _ => True))
    (call : verified_level_store.intern a m n = .ok (some key, a', m')) :
    m'.base.flat = m.base.flat ∧
    FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m'.base false (fun _ => True) := by
  have same (eq : m'.base = m.base) : m'.base.flat = m.base.flat ∧
      FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap m'.base false (fun _ => True) :=
    ⟨congrArg storage.Map.flat eq, eq.symm ▸ prior⟩
  rcases levelInternWrites call with rfl | ⟨found, eq, insert⟩
  · exact same rfl
  cases Option.some.inj eq
  rcases internerInsertBase insert with eq | put
  · exact same eq
  · exact ⟨map_insert_flat put, prior.insert lawfulEq_universe lawfulEq_universe (fun _ => rfl) put⟩


private theorem recordNameFlatMap {ev ev' : env.Environment} {key : env.NameKey}
    {n n' : U32} {display : alloc.sync.Arc Str}
    (prior : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev.name_map false (fun _ => True))
    (call : env.Environment.record_new_name ev n key display true = .ok (n', ev')) :
    FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev'.name_map false (fun _ => True) := by
  cases mapped : ev.name_map.flat with
  | none =>
    obtain ⟨_, _, m, _, _, shape, _, _, _, _, flat, _⟩ := record_new_name_frame call
    rw [shape]
    exact FlatMapOK.of_unmapped lawfulEq_str (fun _ => rfl) (flat.trans mapped)
  | some fa =>
    unfold env.Environment.record_new_name at call
    simp only [↓reduceIte, lift, bind_ok, alloc.sync.Arc.clone, alloc.sync.Arc.deref] at call
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · cases Result.ok_injective call
        exact prior
      · obtain ⟨⟨_, back⟩, mutate, call⟩ := bind_eq_ok call
        obtain ⟨_, put, call⟩ := bind_eq_ok call
        obtain ⟨same, lowered⟩ := name_map_mut_eq mutate
        cases Result.ok_injective call
        rw [(lowered _).1]
        rw [same] at put
        exact prior.insert lawfulEq_arcStr lawfulEq_str (fun _ => rfl) put
    · obtain ⟨⟨option, back⟩, got, call⟩ := bind_eq_ok call
      rw [alloc.sync.Arc.get_mut.eq_source] at got
      simp only [alloc.sync.Arc.get_mut.source] at got
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective got)
      obtain ⟨⟨flag, mapOut⟩, inserted, call⟩ := bind_eq_ok call
      have kept := prior.insertIfAbsent_mapped lawfulEq_arcStr lawfulEq_str (fun _ => rfl) mapped inserted
      cases flag with
      | false =>
        cases Result.ok_injective call
        exact kept
      | true =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact kept

private theorem internEntryOccupied {before : storage.Map env.NameKey U32}
    {key : env.NameKey} {found : U32} {back : storage.Entry env.NameKey U32 → storage.Map env.NameKey U32}
    {fa : alloc.sync.Arc (storage.FlatMap env.NameKey U32)} (flat : before.flat = some fa)
    (entry : storage.Map.entry env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord before key = .ok (.Occupied found, back)) :
    back (.Occupied found) = before := by
  unfold storage.Map.entry at entry
  simp only [flat, core.option.Option.is_none] at entry
  unfold storage.Map.overlay_entry at entry
  obtain ⟨hit, _, entry⟩ := bind_eq_ok entry
  cases hit with
  | none => cases (Prod.mk.inj (Result.ok_injective entry)).1
  | some _ =>
    obtain ⟨_, _, entry⟩ := bind_eq_ok entry
    cases (Prod.mk.inj (Result.ok_injective entry)).2
    rfl

private theorem internEntryVacant {before : storage.Map env.NameKey U32}
    {key key' : env.NameKey} {n : U32}
    {ve ve' ve'' : storage.VacantEntry env.NameKey U32}
    {back : storage.Entry env.NameKey U32 → storage.Map env.NameKey U32}
    {backKey : storage.VacantEntry env.NameKey U32 → storage.VacantEntry env.NameKey U32}
    {fa : alloc.sync.Arc (storage.FlatMap env.NameKey U32)} (flat : before.flat = some fa)
    (entry : storage.Map.entry env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone core.clone.CloneU32
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord before key = .ok (.Vacant ve, back))
    (withKey : storage.VacantEntry.with_key env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone ve =
        .ok ((key', ve'), backKey))
    (put : storage.VacantEntry.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord ve' n = .ok ve'') :
    storage.Map.insert env.NameKey.Insts.CoreHashHash env.NameKey.Insts.CoreCmpEq
      env.NameKey.Insts.Leap_kernelStorageStableHash env.NameKey.Insts.CoreCloneClone
      PairNameKeyU32.Insts.Leap_kernelStoragePageRecord before key n =
        .ok (back (.Vacant (backKey ve''))) := by
  unfold storage.Map.entry at entry
  simp only [flat, core.option.Option.is_none] at entry
  unfold storage.Map.overlay_entry at entry
  obtain ⟨hit, _, entry⟩ := bind_eq_ok entry
  cases hit with
  | some _ =>
    obtain ⟨_, _, entry⟩ := bind_eq_ok entry
    cases (Prod.mk.inj (Result.ok_injective entry)).1
  | none =>
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective entry)
    cases same
    unfold storage.VacantEntry.with_key at withKey
    obtain ⟨_, _, withKey⟩ := bind_eq_ok withKey
    obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective withKey)
    cases same
    unfold storage.VacantEntry.insert at put
    obtain ⟨_, inserted, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    exact inserted

private theorem internNameFlatMaps {ev ev' : env.Environment} {key : env.NameKey}
    {n : U32} {buf buf' : String} (nonroot : key ≠ .Root)
    (display : FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev.name_map false (fun _ => True))
    (structural : FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap
      ev.name_intern true NameKeyHashable)
    (call : env.Environment.intern_name_in ev key buf true = .ok (n, ev', buf')) :
    FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 ev'.name_map false (fun _ => True) ∧
    FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap ev'.name_intern true NameKeyHashable := by
  have displayPost (x : env.Environment) (same : x.name_map = ev.name_map) :
      FlatMapOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord lookupStrU32 x.name_map false (fun _ => True) := by
    rwa [same]
  have structuralPost (x : env.Environment) {map : storage.Map env.NameKey U32} (same : x.name_intern = map)
      (stable : map.flat = ev.name_intern.flat)
      (written : ∀ fa, ev.name_intern.flat = some fa →
        FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap map true NameKeyHashable) :
      FlatMapOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord lookupNameKeyMap x.name_intern true NameKeyHashable := by
    rw [same]
    cases flat : ev.name_intern.flat with
    | none => exact FlatMapOK.of_unmapped lawfulEq_nameKey (fun _ => rfl) (stable.trans flat)
    | some fa => exact written fa flat
  unfold env.Environment.intern_name_in at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨entry, back⟩, probe, call⟩ := bind_eq_ok call
  cases entry with
  | Occupied found =>
    cases Result.ok_injective call
    exact ⟨displayPost _ rfl, structuralPost _ rfl (map_entry_occupied_flat probe)
      (fun _ flat => by rwa [internEntryOccupied flat probe])⟩
  | Vacant vacancy =>
    obtain ⟨⟨⟨actualKey, opened⟩, backKey⟩, destruct, call⟩ := bind_eq_ok call
    have same := map_entry_with_key (hC := nameKey_clone) (he := probe) (hwk := destruct)
    obtain ⟨branch, formatted, call⟩ := bind_eq_ok call
    cases branch with
    | inr impossible =>
      exfalso
      cases actualKey
      · exact nonroot same.symm
      · obtain ⟨_, _, formatted⟩ := bind_eq_ok formatted
        cases Result.ok_injective formatted
      · obtain ⟨_, _, formatted⟩ := bind_eq_ok formatted
        cases Result.ok_injective formatted
    | inl fields =>
      obtain ⟨_, _, pretty⟩ := fields
      simp only [lift, bind_ok] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, inserted, call⟩ := bind_eq_ok call
      obtain ⟨⟨_, _⟩, recorded, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨_, _, _, _, _, shape, _, _, _, _, _, _⟩ := record_new_name_frame recorded
      refine ⟨recordNameFlatMap (call := recorded) (by exact display), structuralPost _ (by rw [shape])
        (map_entry_vacant_flat probe destruct inserted) ?_⟩
      intro fa flat
      exact structural.insert lawfulEq_nameKey lawfulEq_nameKey (fun _ => rfl)
        (internEntryVacant flat probe destruct inserted)


open Layered.Sim Layered.Terms Leap.Refinement.Levels

private theorem levelArenaStep {s : parse.Input} {u : term.Universes}
    (wf : LevelArenaWF s.t.u.levels) (wf' : LevelArenaWF u.levels)
    (grow : ArenaExtends s.t.u.levels u.levels) :
    ArenasExtend s { s with t := { s.t with u := u } } := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, arenaVals_prefix_of_extends wf.mem wf'.mem grow⟩, ?_,
    TermArenasExtend.refl _, grow, ArenaExtends.refl _, ArenaExtends.refl _⟩
  all_goals first | exact List.prefix_rfl | exact ⟨List.prefix_rfl, List.prefix_rfl⟩

private theorem packedNameKeys_of_keys {ev : env.Environment} (keys : NameKeysOK ev) :
    PackedNameKeysOK ev :=
  ⟨keys, displaysUtf8_of_keys keys⟩

private theorem tableBaseCoherence {s s' : parse.Input} {img : Option (alloc.sync.Arc flat.Image)}
    (prior : SingleBaseImage s img) (witness : ∀ i, img = some i → ExtendingBaseOK s i)
    (scope : s'.t.scope = s.t.scope) (decls : s'.env.decls = s.env.decls)
    (nameBase : s'.env.names.base = s.env.names.base)
    (keyBase : s'.env.name_keys.base = s.env.name_keys.base)
    (levelBase : s'.t.u.levels.base = s.t.u.levels.base)
    (display : s'.env.name_map.flat = s.env.name_map.flat)
    (keyMap : s'.env.name_intern.flat = s.env.name_intern.flat)
    (levelMap : s'.t.u.map.base.flat = s.t.u.map.base.flat)
    (grow : ArenasExtend s s')
    (namesLe : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (levelsLe : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels) :
    SingleBaseImage s' img ∧ ∀ i, img = some i → ExtendingBaseOK s' i := by
  refine ⟨?_, ?_⟩
  · simpa only [SingleBaseImage, scope, decls, nameBase, keyBase, levelBase, display, keyMap,
      levelMap] using prior
  · intro i eq
    obtain ⟨w⟩ := witness i eq
    refine ⟨{
      all := w.all
      baseFmt := w.baseFmt
      baseDir := w.baseDir
      baseV := w.baseV
      loaded := w.loaded
      decoded := w.decoded
      derived := w.derived
      tables := w.tables
      packedLe := by rw [scope]; exact w.packedLe
      extraLe := by rw [scope]; exact w.extraLe
      levelArgsLe := by rw [scope]; exact w.levelArgsLe
      wideMasksLe := by rw [scope]; exact w.wideMasksLe
      natsLe := by rw [scope]; exact w.natsLe
      strsLe := by rw [scope]; exact w.strsLe
      namesLe := w.namesLe.trans namesLe
      levelsLe := w.levelsLe.trans levelsLe
      prefixKeys := ?_
      prefixDisplay := ?_
      prefixLevels := ?_
      prefixNodes := by rw [scope]; exact w.prefixNodes
      prefixPacked := by rw [scope]; exact w.prefixPacked
      prefixExtra := by rw [scope]; exact w.prefixExtra
      prefixLevelArgs := by rw [scope]; exact w.prefixLevelArgs
      prefixWideMasks := by rw [scope]; exact w.prefixWideMasks
      prefixNats := by rw [scope]; exact w.prefixNats
      prefixStrs := by rw [scope]; exact w.prefixStrs
      declsFlat := by rw [decls]; exact w.declsFlat }⟩
    · intro j hj
      obtain ⟨key, read, dec⟩ := Option.bind_eq_some_iff.mp (w.prefixKeys j hj)
      rw [grow.2.2.2.2.2 _ _ read]
      exact dec
    · intro j hj
      obtain ⟨key, read, dec⟩ := Option.bind_eq_some_iff.mp (w.prefixDisplay j hj)
      rw [grow.2.2.2.2.1 _ _ read]
      exact dec
    · intro j hj
      obtain ⟨level, read, dec⟩ := Option.map_eq_some_iff.mp (w.prefixLevels j hj)
      rw [grow.2.2.2.1 _ _ read, Option.map_some, dec]

private theorem tableNamePacked {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {key : env.NameKey} {used : U32} {buf buf' : String}
    (prior : RepPacked s rows) (keys : NameKeysOK ev)
    (grow : ArenasExtend s { s with env := ev }) (nonroot : key ≠ .Root)
    (call : env.Environment.intern_name_in s.env key buf true = .ok (used, ev, buf')) :
    ev.decls = s.env.decls ∧ RepPacked { s with env := ev } rows := by
  obtain ⟨_, _, _, _, _, _, _, rfl, cache, nameLease, nameBase, keyLease, keyBase,
    nameFlat, keyFlat, holders⟩ := intern_name_in_frame nonroot call
  obtain ⟨displayMap, keyMap⟩ := internNameFlatMaps nonroot prior.nameMapFlat prior.nameInternFlat call
  have namesLe := arenaLen_le_of_extends prior.keys.keys.tables.1 keys.tables.1 grow.2.2.2.2.1
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  refine ⟨rfl, { prior with
    envRows := prior.envRows.kept ⟨rfl, cache⟩
    keys := packedNameKeys_of_keys keys
    bounded := { prior.bounded with names := keys.tables.1.bounded, nameKeys := keys.tables.2.1.bounded }
    termNames := termNamesIn_mono_names prior.keys.keys.tables.1 keys.tables.1 prior.termNames grow.2.1
    envNames := envNamesIn_mono_names prior.keys.keys.tables.1 keys.tables.1 prior.envNames grow.2.1
    unleased := prior.unleased.of_backing
      ⟨rfl, holders, nameLease, keyLease, congrArg (fun b => b.flat.isNone) nameBase,
        congrArg (fun b => b.flat.isNone) keyBase, congrArg Option.isNone nameFlat,
        congrArg Option.isNone keyFlat, rfl, rfl, rfl, rfl⟩
      (by unfold TermsBackingKept; repeat' (first | exact fun h => h | apply And.intro | rfl))
    compactNone := prior.compactNone
    namesBase := nameBase.symm ▸ prior.namesBase
    nameKeysBase := keyBase.symm ▸ prior.nameKeysBase
    nameMapFlat := displayMap
    nameInternFlat := keyMap
    baseCoherence := ⟨img, tableBaseCoherence paired base rfl rfl nameBase keyBase rfl nameFlat
      keyFlat rfl grow namesLe le_rfl⟩
    hintsOK := fun hi has => by
      obtain ⟨n, names, count⟩ := prior.hintsOK hi has
      exact ⟨n, names.trans namesLe, count⟩ }⟩

private theorem tableLevelPacked {s : parse.Input} {u : term.Universes}
    {node : level_ast.Univ} {key : U32} {rows : U32 → Option env.Decl}
    (prior : RepPacked s rows) (names : UnivNamesIn (arenaLen s.env.names) node)
    (call : verified_level_store.intern s.t.u.levels s.t.u.map node = .ok (some key, u.levels, u.map)) :
    RepPacked { s with t := { s.t with u := u } } rows := by
  have termsCall : term.Terms.level s.t node = .ok (key, { s.t with u := u }) := by
    unfold term.Terms.level term.Universes.level
    cases u
    simp [call, core.option.Option.expect]
  obtain ⟨phys, termNames, pref, _⟩ := terms_level_phys_frame prior.terms.phys prior.termNames names termsCall
  obtain ⟨_, termLease⟩ := terms_level_backing termsCall
  obtain ⟨_, levelBase, _, _⟩ := level_intern_backing call
  obtain ⟨mapFlat, mapPost⟩ :=
    levelInternFlat prior.levelMapFlat call
  obtain ⟨_, levelGrowth, _⟩ := Leap.Refinement.Levels.intern_spec prior.terms.phys.levels call
  have grow := levelArenaStep prior.terms.phys.levels phys.levels levelGrowth
  have levelsLe := arenaLen_le_of_extends prior.terms.phys.levels.mem phys.levels.mem levelGrowth
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  exact { prior with
    bounded := { prior.bounded with levels := phys.levels.mem.bounded }
    terms := ⟨phys, prior.terms.strsUtf8⟩
    termNames := termNames
    envHandles := envHandlesIn_mono_terms prior.terms.phys.store.terms.store phys.store.terms.store
      prior.terms.phys.levels.mem phys.levels.mem prior.envHandles pref
    unleased := prior.unleased.of_backing (by unfold EnvBackingKept; repeat' constructor) termLease
    levelsBase := levelBase.symm ▸ prior.levelsBase
    levelMapFlat := mapPost
    baseCoherence := ⟨img, tableBaseCoherence paired base rfl rfl rfl rfl levelBase rfl rfl mapFlat
      grow le_rfl levelsLe⟩ }


/-! #### Views across structural table reads -/

private theorem artifactMatches_grow {s s' : parse.Input} {raw : parse.artifact.Installed}
    {art : Model.Installed} (h : InstalledArtifactMatches s raw art) (grow : ArenasExtend s s')
    (views : s'.views = s.views)
    (names : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (levels : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels) :
    InstalledArtifactMatches s' raw art := by
  obtain ⟨hn, hh, ht, hp, hd, ⟨cnt, hcnt, n, forward, backward, named, leveled⟩,
    bs, ns, ls, ts, rows, payload, decoded, rowCount, rowAt, closed⟩ := h
  refine ⟨hn, hh, ht, hp, hd, ⟨cnt, hcnt, n, ?_, ?_,
    fun i h get => (named i h get).trans_le names, ?_⟩,
    bs, ns, ls, ts, rows, payload, decodeArtifactTables_mono names decoded, rowCount, ?_, ?_⟩
  · intro j nm inside row
    obtain ⟨h, atRow, dn⟩ := forward j nm inside row
    exact ⟨h, atRow, dn.mono grow⟩
  · intro j h atRow
    obtain ⟨nm, row, dn, inside⟩ := backward j h atRow
    exact ⟨nm, row, dn.mono grow, inside.trans_le names⟩
  · intro i h p get
    obtain ⟨inBounds, closed⟩ := leveled i h p get
    exact ⟨inBounds.trans_le levels, fun flag => (closed flag).mono grow.2.2.2.1⟩
  · rw [views]; exact rowAt
  · intro e mem zero
    obtain ⟨l, hl, hclosed⟩ := closed e mem zero
    exact ⟨l, hl, hclosed.mono grow.2.2.2.1⟩

/-- Transport the view relation when the handle arenas grow and declaration reads stay equal. -/
theorem RepViews.tables_grow_of_reads {s s' : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} (h : RepViews s k rows) (grow : ArenasExtend s s')
    (views : s'.views = s.views) (root : s'.root = s.root) (rootView : s'.root_view = s.root_view)
    (decls : ∀ n, lookupDeclInMap s'.env.decls n = lookupDeclInMap s.env.decls n)
    (declCount : Layered.Session.mapLen s'.env.decls = Layered.Session.mapLen s.env.decls)
    (nameKeep : ∀ q n, nameGet s.env q = .ok (some n) → nameGet s'.env q = .ok (some n))
    (rowNames : ∀ h raw, rows h = some raw → raw.«name» = h)
    (names : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (levels : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels) :
    RepViews s' k rows := by
  have nameBefore : ∀ h nm, (rows h).isSome → DenotesName s' h nm → DenotesName s h nm := by
    intro hKey nm present denotes
    obtain ⟨raw, atRow⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨model, _, den⟩ := h.effectiveBackward hKey raw atRow
    have old : DenotesName s hKey model.name := rowNames hKey raw atRow ▸ den.name
    have eq := (old.mono grow).functional denotes
    exact eq ▸ old
  refine {
    rootEq := root.trans h.rootEq
    nativesByIdx := ?_
    nativesByName := ?_
    artifactsMatch := ?_
    registryMatch := ?_
    ownersMatch := ?_
    viewMatch := ?_
    displayRouting := ?_
    quotientDisplay := ?_
    quotientCopyOwners := ⟨
      fun key cs hget => by
        rw [views] at hget
        obtain ⟨hb, dn, hdn, hnr⟩ := h.quotientCopyOwners.1 key cs hget
        exact ⟨Nat.lt_of_lt_of_le hb names, dn, hdn.mono grow, fun hr qk hq heq => hnr (root.symm.trans hr) qk hq heq⟩,
      fun hr disp actual qk hrt hne hden => by
        rw [views] at hrt
        have hdispOld : ∃ dn, DenotesName s disp dn := by
          rcases hrt with h1 | h2 | h3
          · rcases (h.displayRouting.2.1 disp actual h1).2.1 with rfl | hc | hm
            · exact (hne rfl).elim
            · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 actual disp hc; exact ⟨dn, hdn⟩
            · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.2.2.1 actual disp hm; exact ⟨dn, hdn⟩
          · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.2.2.1 actual disp h2; exact ⟨dn, hdn⟩
          · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 actual disp h3; exact ⟨dn, hdn⟩
        obtain ⟨dn, hdn⟩ := hdispOld
        exact h.quotientCopyOwners.2 (root.symm.trans hr) disp actual qk hrt hne
          ((hdn.mono grow).functional hden ▸ hdn)⟩
    eqCopyIsEqName := fun c disp cn hrt hdisp hc => by
      rw [views] at hrt
      rcases hrt with hcof | hmin | hloc
      · obtain ⟨_, _, cn0, dn0, hcn0, hdn0, _⟩ := h.displayRouting.1 c disp hcof
        have h1 := (hdn0.mono grow).functional hdisp
        have h2 := (hcn0.mono grow).functional hc
        exact h.eqCopyIsEqName c disp cn (.inl hcof) (h1 ▸ hdn0) (h2 ▸ hcn0)
      · obtain ⟨_, _, cn0, dn0, hcn0, hdn0, _⟩ := h.displayRouting.2.2.1 c disp hmin
        have h1 := (hdn0.mono grow).functional hdisp
        have h2 := (hcn0.mono grow).functional hc
        exact h.eqCopyIsEqName c disp cn (.inr (.inl hmin)) (h1 ▸ hdn0) (h2 ▸ hcn0)
      · rcases (h.displayRouting.2.1 disp c hloc).2.1 with rfl | hcof | hmin
        · exact .inl (hc.functional hdisp)
        · obtain ⟨_, _, cn0, dn0, hcn0, hdn0, _⟩ := h.displayRouting.1 c disp hcof
          have h1 := (hdn0.mono grow).functional hdisp
          have h2 := (hcn0.mono grow).functional hc
          exact h.eqCopyIsEqName c disp cn (.inl hcof) (h1 ▸ hdn0) (h2 ▸ hcn0)
        · obtain ⟨_, _, cn0, dn0, hcn0, hdn0, _⟩ := h.displayRouting.2.2.1 c disp hmin
          have h1 := (hdn0.mono grow).functional hdisp
          have h2 := (hcn0.mono grow).functional hc
          exact h.eqCopyIsEqName c disp cn (.inr (.inl hmin)) (h1 ▸ hdn0) (h2 ▸ hcn0)
    anonNotCopied := fun disp actual hrt hne hden => by
      rw [views] at hrt
      have hdispOld : ∃ dn, DenotesName s disp dn := by
        rcases hrt with h1 | h2 | h3
        · rcases (h.displayRouting.2.1 disp actual h1).2.1 with rfl | hc | hm
          · exact (hne rfl).elim
          · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 actual disp hc; exact ⟨dn, hdn⟩
          · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.2.2.1 actual disp hm; exact ⟨dn, hdn⟩
        · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.2.2.1 actual disp h2; exact ⟨dn, hdn⟩
        · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 actual disp h3; exact ⟨dn, hdn⟩
      obtain ⟨dn, hdn⟩ := hdispOld
      exact h.anonNotCopied disp actual hrt hne ((hdn.mono grow).functional hden ▸ hdn)
    rootQuotEqTether := fun hr fam eqName hlog hown => by
      obtain ⟨disp, key, dEq, hdisp, hkey, hvc, hrow, hnoAx, hnoOp, hvis, hco⟩ :=
        h.rootQuotEqTether (root.symm.trans hr) fam eqName hlog hown
      refine ⟨disp, key, dEq, hdisp.mono grow, hkey.mono grow, ?_, hrow, hnoAx, hnoOp,
        by rw [views]; exact hvis, fun hne => by rw [views]; exact hco hne⟩
      unfold parse.views.Input.visible_constant at hvc ⊢
      rw [views]; exact hvc
    eqMintedInstalledCopyOf := fun c disp hmi hdisp hrow => by
      rw [views] at hmi ⊢
      obtain ⟨_, _, _, nm, _, denOld, _⟩ := h.displayRouting.2.2.1 c disp hmi
      exact h.eqMintedInstalledCopyOf c disp hmi ((denOld.mono grow).functional hdisp ▸ denOld) hrow
    repeatedFlatOK := by rw [views]; exact h.repeatedFlatOK
    copiesRepeated := by rw [views]; exact h.copiesRepeated
    inactiveLocalEmpty := by rw [views]; exact h.inactiveLocalEmpty
    rootEqCandidates := fun hr disp key hdisp hrow hrt => by
      rw [views] at hrt ⊢
      have hdispOld : DenotesName s disp `Eq := by
        rcases hrt with rfl | hco
        · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hrow
          obtain ⟨r, _, hdr⟩ := h.effectiveBackward key d hd
          have hdn : DenotesName s key r.name := rowNames key d hd ▸ hdr.name
          exact (hdn.mono grow).functional hdisp ▸ hdn
        · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 key disp hco
          exact (hdn.mono grow).functional hdisp ▸ hdn
      exact h.rootEqCandidates (root.symm.trans hr) disp key hdispOld hrow hrt
    effectiveForward := ?_
    effectiveBackward := ?_
    maskedExact := ?_
    maskOwners := h.maskOwners
    fixedUnrelocated := h.fixedUnrelocated
    writerDisplay := ?_
    viewsBases := views.symm ▸ h.viewsBases
    localFlatNone := by rw [views]; exact h.localFlatNone
    copyMapsUnpacked := by rw [views]; exact h.copyMapsUnpacked
    nativeIndicesFlatNone := by rw [views]; exact h.nativeIndicesFlatNone
    ordinalsByNameFlatNone := by rw [views]; exact h.ordinalsByNameFlatNone
    identitiesFlatOK := by rw [views]; exact h.identitiesFlatOK
    closureSupport := by rw [views]; exact h.closureSupport
    copyOfInstalled := by rw [views]; exact h.copyOfInstalled
    copyOfMintedAgree := by rw [views]; exact h.copyOfMintedAgree
    mintedStrRelocated := h.mintedStrRelocated_transport grow
      (fun _ _ hc => by rwa [views]) (fun _ _ hm => by rwa [views] at hm) (fun _ _ hm => by rwa [views])
    mintedDirtyDirect := h.mintedDirtyDirect_transport grow (fun _ _ hm => by rwa [views] at hm)
    recDisplaySuffix := h.recDisplaySuffix_transport grow
      (fun _ hx => by rwa [views] at hx)
      (fun _ _ h _ => h) (fun _ h => h)
      (fun x d hx => by
        obtain ⟨r, _, hr⟩ := h.effectiveBackward x d hx
        exact ⟨r.name, rowNames x d hx ▸ hr.name⟩)
      (fun x _ ox' hox => ⟨ox', by rwa [views] at hox, rfl⟩)
    copyRoutesDistinct := by rw [views]; exact h.copyRoutesDistinct
    activeIdentity := by simpa only [views] using h.activeIdentity
    declarationCounts := by simpa only [views, declCount] using h.declarationCounts
    ownerSupport := by simpa only [views] using h.ownerSupport
    eqMintedLocal := by
      intro c disp route den
      rw [views] at route ⊢
      obtain ⟨_, _, _, nm, _, denOld, _⟩ := h.displayRouting.2.2.1 c disp route
      exact h.eqMintedLocal c disp route ((denOld.mono grow).functional den ▸ denOld)
    rootViewMatch := fun v hv hrt => by
      obtain ⟨idx, curOrd, h1, h2, h3, h4⟩ := h.rootViewMatch v hv hrt
      exact ⟨idx, curOrd, h1, rootView.trans h2, by rw [views]; exact h3, by rw [views]; exact h4⟩
    maskedNodup := by rw [views]; exact h.maskedNodup
    maskedDeclOK := fun d hd => by
      rw [views] at hd
      refine (h.maskedDeclOK d hd).mono grow (fun _ x => x) (fun nm ⟨i, d0, hng, hnk, hld⟩ => ?_)
      exact ⟨i, d0, nameKeep _ i hng, NameKeyDenotes.mono grow.2.2.2.2.2 hnk, (decls i).trans hld⟩
    nativesValid := fun idx raw hraw => by
      unfold parse.views.Input.native_module_name at hraw
      rw [views] at hraw
      exact h.nativesValid idx raw hraw
    fixedSupportLocal := fun disp actual nm hroute hne hden hmem => by
      rw [views] at hroute ⊢
      have hdenOld : DenotesName s disp nm := by
        have hdispOld : ∃ dn, DenotesName s disp dn := by
          rcases hroute with h1 | h2 | ⟨h3, _⟩
          · rcases (h.displayRouting.2.1 disp actual h1).2.1 with rfl | hc | hm
            · exact (hne rfl).elim
            · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 actual disp hc
              exact ⟨dn, hdn⟩
            · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.2.2.1 actual disp hm
              exact ⟨dn, hdn⟩
          · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.2.2.1 actual disp h2
            exact ⟨dn, hdn⟩
          · obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 actual disp h3
            exact ⟨dn, hdn⟩
        obtain ⟨dn, hdn⟩ := hdispOld
        exact (hdn.mono grow).functional hden ▸ hdn
      obtain ⟨hcs, hrt, hnr⟩ := h.fixedSupportLocal disp actual nm hroute hne hdenOld hmem
      refine ⟨hcs, fun hr => hrt (root.symm.trans hr), fun hr => ?_⟩
      obtain ⟨hneA, hnr'⟩ := hnr (root.symm.trans hr)
      refine ⟨hneA, ?_⟩
      rcases hnr' with h1 | ⟨par, suf, hPar, heq, hparNe, hdp, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨par, suf, hPar, heq, hparNe, hdp.mono grow, h1, h2⟩
    fixedSupportCopyOwner := fun disp actual nm hco hne hden hmem => by
      rw [views] at hco
      obtain ⟨_, _, _, dn, _, hdn, _⟩ := h.displayRouting.1 actual disp hco
      have hdenOld : DenotesName s disp nm := (hdn.mono grow).functional hden ▸ hdn
      obtain ⟨v, cn, hkv, hcn, hown⟩ := h.fixedSupportCopyOwner disp actual nm hco hne hdenOld hmem
      exact ⟨v, cn, hkv, hcn.mono grow, hown⟩
  }
  · intro idx
    simpa only [parse.views.Input.native_module_name, views] using h.nativesByIdx idx
  · intro raw nm showNm
    simpa only [parse.views.Input.native_module_index, views] using h.nativesByName raw nm showNm
  · intro idx
    obtain ⟨entry, get, existsIff, coupled⟩ := h.artifactsMatch idx
    refine ⟨entry, by rwa [views], existsIff, ?_⟩
    intro raw art got matched
    exact artifactMatches_grow (coupled raw art got matched) grow views names levels
  · rw [views]
    exact h.registryMatch
  · refine ⟨?_, ?_⟩
    · simpa only [parse.views.Input.has_unowned_declarations, env.Environment.impl.decls, bind_ok, alloc.sync.Arc.deref, declCount,
        views] using h.ownersMatch.1
    · intro hd raw r row dr
      obtain ⟨r₀, _, d₀⟩ := h.effectiveBackward hd raw row
      have namesEq := (d₀.name.mono grow).functional dr.name
      rw [views, ← namesEq]
      exact h.ownersMatch.2 _ _ _ row d₀
  · rw [views]
    refine ⟨h.viewMatch.1, h.viewMatch.2.1, ?_, ?_⟩
    · intro v current
      obtain ⟨ord, idx, atOrd, isIdx, atIdx, closure, imports, reached, blocks⟩ :=
        h.viewMatch.2.2.1 v current
      refine ⟨ord, idx, atOrd, isIdx, atIdx, closure, imports, reached, ?_⟩
      intro native
      obtain ⟨lens, den⟩ := blocks native
      exact ⟨lens, den.imp (fun _ _ block => block.imp (fun _ _ dn => dn.mono grow))⟩
    · intro x nm row dn
      exact h.viewMatch.2.2.2 x nm row (nameBefore x nm row dn)
  · rw [views]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c disp get
      obtain ⟨hc, hd, cn, dn, n1, n2, place⟩ := h.displayRouting.1 c disp get
      exact ⟨hc.trans_le names, hd.trans_le names, cn, dn, n1.mono grow, n2.mono grow, place⟩
    · intro d actual get
      obtain ⟨ha, r, vis⟩ := h.displayRouting.2.1 d actual get
      exact ⟨ha.trans_le names, r, vis⟩
    · intro c disp get
      obtain ⟨hc, hd, cn, dn, n1, n2, place⟩ := h.displayRouting.2.2.1 c disp get
      exact ⟨hc.trans_le names, hd.trans_le names, cn, dn, n1.mono grow, n2.mono grow, place⟩
    · intro disp cs get c member
      obtain ⟨inside, route⟩ := h.displayRouting.2.2.2 disp cs get c member
      exact ⟨inside.trans_le names, route⟩
  · intro x raw r q fam eqNm row dr kind notType
    obtain ⟨r₀, _, d₀⟩ := h.effectiveBackward x raw row
    have rawQuot : ∃ tag, raw.kind = .Quot tag ∧ quotKindOfStr? tag = some q := by
      have hd := dr.kind
      rw [kind] at hd
      cases hk : raw.kind <;> rw [hk] at hd <;> try contradiction
      exact ⟨_, rfl, hd⟩
    obtain ⟨tag, tagEq, named⟩ := rawQuot
    have oldQuot : ∃ fam' eq', r₀.kind = .quotient q fam' eq' := by
      have hd := d₀.kind
      rw [tagEq] at hd
      cases hk : r₀.kind <;> rw [hk] at hd <;> try contradiction
      have qeq := Option.some.inj (named.symm.trans hd)
      cases qeq
      exact ⟨_, _, rfl⟩
    obtain ⟨fam', eq', k₀⟩ := oldQuot
    rw [views]
    rcases h.quotientDisplay x raw r₀ q fam' eq' row d₀ k₀ notType with ⟨dn, hnone⟩ | ⟨disp, cs, dn, got, member⟩
    · exact .inl ⟨dn.mono grow, hnone⟩
    · exact .inr ⟨disp, cs, dn.mono grow, got, member⟩
  · intro r hr
    obtain ⟨n, raw, hn, dr⟩ := h.effectiveForward r hr
    exact ⟨n, raw, hn, dr.mono grow⟩
  · intro n raw hr
    obtain ⟨r, mem, dr⟩ := h.effectiveBackward n raw hr
    exact ⟨r, mem, dr.mono grow⟩
  · rw [views]
    exact h.maskedExact.imp (fun _ _ ⟨dr, d', atRow, dn, kind, unsafeEq, tyEq⟩ =>
      ⟨dr.mono grow, d', atRow, dn.mono grow, kind, unsafeEq, tyEq⟩)
  · intro v present native x raw nm atRow dn owned fn fixed copy
    obtain ⟨d, dAt, display⟩ := h.writerDisplay v present native x raw nm atRow
      (nameBefore x nm (by simp [atRow]) dn) owned fn fixed copy
    exact ⟨d, by rwa [views], display.mono grow⟩


theorem RepViews.tables_grow {s s' : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} (h : RepViews s k rows) (grow : ArenasExtend s s')
    (views : s'.views = s.views) (root : s'.root = s.root) (rootView : s'.root_view = s.root_view)
    (decls : s'.env.decls = s.env.decls)
    (nameKeep : ∀ q n, nameGet s.env q = .ok (some n) → nameGet s'.env q = .ok (some n))
    (rowNames : ∀ h raw, rows h = some raw → raw.«name» = h)
    (names : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (levels : arenaLen s.t.u.levels ≤ arenaLen s'.t.u.levels) :
    RepViews s' k rows :=
  h.tables_grow_of_reads grow views root rootView (fun n => congrArg (lookupDeclInMap · n) decls)
    (congrArg Layered.Session.mapLen decls) nameKeep rowNames names levels

/-! #### Denotation of decoded structural records -/

private theorem selfSlot_of_lookupSelf {α : Type} {xs : Array α}
    {ref : parse.artifact.wire.Row} {value : α}
    (read : Model.lookupSelf xs (wireRow ref) = some value) :
    ref.slot = parse.artifact.wire.SELF_SLOT ∧ xs.toList[ref.index.val]? = some value := by
  unfold Model.lookupSelf at read
  split at read
  · rename_i same
    have same := beq_iff_eq.mp same
    have index : (wireRow ref).index.toNat = ref.index.val := by
      change ref.index.val % (2 ^ 32) = ref.index.val
      apply Nat.mod_eq_of_lt
      scalar_tac
    refine ⟨?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      have val := congrArg UInt32.toNat same
      change ref.slot.val % (2 ^ 32) = 4294967295 at val
      have bound : ref.slot.val < 2 ^ 32 := by scalar_tac
      rw [Nat.mod_eq_of_lt bound] at val
      simpa [parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, U32.rMax] using val
    · simpa only [index, Array.getElem?_toList] using read
  · cases read

private theorem tableDenotes {α : Type} {keys : List U32} {values : Array α} {R : U32 → α → Prop}
    (prior : List.Forall₂ R keys values.toList)
    {i : Nat} {n : U32} {v : α} (hk : keys[i]? = some n)
    (hv : values.toList[i]? = some v) : R n v := by
  obtain ⟨hi, hki⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hj, hvj⟩ := List.getElem?_eq_some_iff.mp hv
  rw [← hki, ← hvj]
  exact (List.forall₂_iff_get.mp prior).2 i hi hj

private theorem localNameDenotes {s : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : parse.artifact.wire.Row}
    {names : Array Model.Name} {key : U32} {nm : Model.Name}
    (prior : List.Forall₂ (DenotesName s) rows.names.val names.toList)
    (resolved : parse.artifact.arena.resolve ref rows imports .Names = .ok (.Ok key))
    (decoded : Model.lookupSelf names (wireRow ref) = some nm) : DenotesName s key nm := by
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decoded
  rcases resolve_fields resolved with ⟨_, localRows, table, atKey⟩ | ⟨other, _⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    exact tableDenotes prior (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey) atModel
  · exact (other self).elim

private theorem localLevelSlot {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : parse.artifact.wire.Row}
    {level : U32} {flag : Bool} (self : ref.slot = parse.artifact.wire.SELF_SLOT)
    (resolved : LevelRowAt rows imports ref level flag) :
    rows.levels.val[ref.index.val]? = some level ∧
    rows.level_parameters.val[ref.index.val]? = some flag := by
  simp only [LevelRowAt, self, ↓reduceIte] at resolved
  unfold parse.artifact.arena.Rows.level at resolved
  obtain ⟨hit, atLevel, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok resolved
  obtain ⟨levelFound, rfl⟩ : ∃ key, hit = some key := by
    cases hit with
    | none => cases Result.ok_injective call
    | some key => exact ⟨key, rfl⟩
  obtain ⟨hitFlag, atFlag, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  obtain ⟨f, rfl⟩ : ∃ f, hitFlag = some f := by
    cases hitFlag with
    | none => cases Result.ok_injective call
    | some f => exact ⟨f, rfl⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective call))
  have pos : (UScalar.cast .Usize ref.index).val = ref.index.val := by scalar_tac
  simp only [Leap.Refinement.Models.slice_get_usize_spec, alloc.vec.Vec.deref,
    Slice.from_val, pos] at atLevel atFlag
  exact ⟨Result.ok_injective atLevel, Result.ok_injective atFlag⟩

private theorem localLevelDenotes {s : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : parse.artifact.wire.Row}
    {levels : Array Model.ULevel} {key : U32} {flag : Bool} {u : Model.ULevel}
    (prior : List.Forall₂ (DenotesLevel s) rows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels rows)
    (resolved : LevelRowAt rows imports ref key flag)
    (decoded : Model.lookupSelf levels (wireRow ref) = some u) :
    DenotesLevel s key u ∧ UniverseRowOK s.t.u.levels key flag := by
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decoded
  obtain ⟨slot, poly⟩ := localLevelSlot self resolved
  exact ⟨tableDenotes prior slot atModel, flags.2 _ _ _ slot poly⟩

private def decodeLevelRecord (names : Array Model.Name) (levels : Array Model.ULevel)
    (rec : ModuleWire.LevelRec) : Option Model.ULevel :=
  match rec with
  | .zero => some .zero
  | .param n => do
      let nm ← Model.lookupSelf names n
      some (.param nm)
  | .succ u => do
      let u' ← Model.lookupSelf levels u
      some (.succ u')
  | .max u v => do
      let u' ← Model.lookupSelf levels u
      let v' ← Model.lookupSelf levels v
      some (.max u' v')
  | .imax u v => do
      let u' ← Model.lookupSelf levels u
      let v' ← Model.lookupSelf levels v
      some (.imax u' v')

private theorem levelRecord_consistent {s : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : ModuleWire.LevelRec} {node : level_ast.Univ}
    {names : Array Model.Name} {levels : Array Model.ULevel} {key : U32} {flag : Bool} {u : Model.ULevel}
    (hnames : List.Forall₂ (DenotesName s) rows.names.val names.toList)
    (hlevels : List.Forall₂ (DenotesLevel s) rows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels rows)
    (wf : LevelArenaWF s.t.u.levels)
    (hrec : LevelRecordAt rows imports flag rec node)
    (decoded : decodeLevelRecord names levels rec = some u)
    (cell : arenaCell s.t.u.levels key.val = some node) :
    DenotesLevel s key u ∧ UniverseRowOK s.t.u.levels key flag := by
  have inside := wf.mem.some_lt cell
  cases rec <;> cases node <;> try exact hrec.elim
  case zero.Zero =>
    cases Option.some.inj decoded
    exact ⟨.zero cell, inside, fun _ => .zero cell⟩
  case param.Param =>
    obtain ⟨rfl, ref, rfl, selected⟩ := hrec
    obtain ⟨nm, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    exact ⟨.param cell (localNameDenotes hnames selected read), inside, fun h => by cases h⟩
  case succ.Succ =>
    obtain ⟨ref, rfl, selected⟩ := hrec
    obtain ⟨v, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    obtain ⟨den, justified⟩ := localLevelDenotes hlevels flags selected read
    exact ⟨.succ cell den, inside, fun nonpoly => .succ cell (justified.2 nonpoly)⟩
  case max.Max =>
    obtain ⟨ra, rb, fa, fb, rfl, rfl, rfl, ha, hb⟩ := hrec
    obtain ⟨a, readA, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨b, readB, hu⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj hu
    obtain ⟨da, ca⟩ := localLevelDenotes hlevels flags ha readA
    obtain ⟨db, cb⟩ := localLevelDenotes hlevels flags hb readB
    exact ⟨.max cell da db, inside, fun closed =>
      .max cell (ca.2 (Bool.or_eq_false_iff.mp closed).1) (cb.2 (Bool.or_eq_false_iff.mp closed).2)⟩
  case imax.IMax =>
    obtain ⟨ra, rb, fa, fb, rfl, rfl, rfl, ha, hb⟩ := hrec
    obtain ⟨a, readA, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨b, readB, hu⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj hu
    obtain ⟨da, ca⟩ := localLevelDenotes hlevels flags ha readA
    obtain ⟨db, cb⟩ := localLevelDenotes hlevels flags hb readB
    exact ⟨.imax cell da db, inside, fun closed =>
      .imax cell (ca.2 (Bool.or_eq_false_iff.mp closed).1) (cb.2 (Bool.or_eq_false_iff.mp closed).2)⟩

private def decodeLevelsFrom (names : Array Model.Name) (prior : Array Model.ULevel)
    (recs : List ModuleWire.LevelRec) : Option (Array Model.ULevel) :=
  recs.foldlM (init := prior) fun levels rec => do
    let u ← decodeLevelRecord names levels rec
    some (levels.push u)

private theorem decodeLevelsFrom_step (names : Array Model.Name) (recs : List ModuleWire.LevelRec)
    (accumulated : Array Model.ULevel) :
    decodeLevelsFrom names accumulated recs = recs.foldlM (init := accumulated) (fun acc rec =>
      match rec with
      | .zero => some (acc.push .zero)
      | .param n => do let nm ← Model.lookupSelf names n; some (acc.push (.param nm))
      | .succ u => do let ul ← Model.lookupSelf acc u; some (acc.push (.succ ul))
      | .max u v => do
          let ul ← Model.lookupSelf acc u
          let vl ← Model.lookupSelf acc v
          some (acc.push (.max ul vl))
      | .imax u v => do
          let ul ← Model.lookupSelf acc u
          let vl ← Model.lookupSelf acc v
          some (acc.push (.imax ul vl))) := by
  unfold decodeLevelsFrom
  congr 1
  funext acc rec
  cases rec <;> simp [decodeLevelRecord, Bind.bind, Option.bind_assoc]


private theorem denotedNameIn {s : parse.Input} {key : U32} {nm : Model.Name}
    (keys : NameKeysOK s.env) (den : DenotesName s key nm) :
    key.val < arenaLen s.env.names := by
  obtain ⟨raw, cell⟩ : ∃ raw, arenaCell s.env.name_keys key.val = some raw := by
    cases den <;> exact ⟨_, ‹_›⟩
  rw [keys.tables.2.2.1]
  exact keys.tables.2.1.some_lt cell

private theorem namesArenaStep {s : parse.Input} {ev : env.Environment}
    (keys : NameKeysOK s.env) (keys' : NameKeysOK ev)
    (names : ArenaExtends s.env.names ev.names)
    (structural : ArenaExtends s.env.name_keys ev.name_keys) : ArenasExtend s { s with env := ev } :=
  ⟨Layered.Check.TermsPrefix.refl _, ⟨arenaVals_prefix_of_extends keys.tables.1 keys'.tables.1 names,
    arenaVals_prefix_of_extends keys.tables.2.1 keys'.tables.2.1 structural⟩,
    TermArenasExtend.refl _, ArenaExtends.refl _, names, structural⟩

private def decodeNameRecord (names : Array Model.Name) (rec : ModuleWire.NameRec) : Option Model.Name :=
  match rec with
  | .root => some .anonymous
  | .str parent suffix => do
      let p ← Model.lookupSelf names parent
      some (.str p suffix)
  | .num parent limbs => do
      let p ← Model.lookupSelf names parent
      some (.num p (Model.bigUintVal limbs))

private theorem nameRecord_consistent {s s' : parse.Input} {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : ModuleWire.NameRec}
    {prior : Array Model.Name} {key : U32} {nm : Model.Name}
    (hnames : List.Forall₂ (DenotesName s) rows.names.val prior.toList)
    (keys : NameKeysOK s.env) (compact : s.env.compact_name_intern = none)
    (hrec : NameRecordAt rows imports s s' key rec)
    (decoded : decodeNameRecord prior rec = some nm) :
    NameKeysOK s'.env ∧ s'.env.compact_name_intern = none ∧
    ArenasExtend s s' ∧ DenotesName s' key nm ∧
    (∀ q n, nameGet s.env q = .ok (some n) → nameGet s'.env q = .ok (some n)) := by
  cases rec with
  | root =>
    obtain ⟨rfl, rfl⟩ := hrec
    cases Option.some.inj decoded
    exact ⟨keys, compact, .refl _, .root keys.tables.2.2.2.1, fun _ _ h => h⟩
  | str parent suffix =>
    obtain ⟨ref, pre, raw, ev, rfl, selected, utf8, call, rfl⟩ := hrec
    obtain ⟨p, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    have den := localNameDenotes hnames selected read
    obtain ⟨keys', names, structural, cell, _, keepGet⟩ :=
      str_name_keys keys compact (denotedNameIn keys den) ⟨_, utf8⟩ call
    have grow := namesArenaStep keys keys' names structural
    exact ⟨keys', str_name_compact compact call, grow, .str cell utf8 (den.mono grow), keepGet⟩
  | num parent words =>
    obtain ⟨ref, pre, limbs, num, ev, rfl, selected, rfl, made, call, rfl⟩ := hrec
    obtain ⟨p, read, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    have den := localNameDenotes hnames selected read
    obtain ⟨keys', names, structural, cell, _, keepGet⟩ :=
      num_name_keys keys compact (denotedNameIn keys den) call
    have grow := namesArenaStep keys keys' names structural
    have value : num.val = Model.bigUintVal (limbs.val.map UScalar.val) := by
      rw [num_bigint.biguint.BigUint.new_spec] at made
      have exactValue := congrArg num_bigint.biguint.BigUint.val (Result.ok_injective made).symm
      suffices radix : ∀ ds : List U32, num_bigint.biguint.BigUint.digitsValue ds =
          Model.bigUintVal (ds.map UScalar.val) by
        exact exactValue.trans (radix _)
      intro ds
      induction ds with
      | nil => rfl
      | cons digit rest ih =>
        simp only [num_bigint.biguint.BigUint.digitsValue_cons, Model.bigUintVal, List.map_cons,
          List.foldr_cons]
        exact congrArg (fun x => digit.val + 4294967296 * x) ih
    rw [← value]
    exact ⟨keys', num_name_compact compact call, grow, .num cell (den.mono grow), keepGet⟩

private def decodeNamesFrom (prior : Array Model.Name) (recs : List ModuleWire.NameRec) :
    Option (Array Model.Name) :=
  recs.foldlM (init := prior) fun names rec => do
    let nm ← decodeNameRecord names rec
    some (names.push nm)

private theorem decodeNamesFrom_empty (recs : List ModuleWire.NameRec) :
    decodeNamesFrom #[] recs = Model.decodeNameTable recs := by
  unfold Model.decodeNameTable decodeNamesFrom
  congr 1
  funext acc rec
  cases rec <;> simp [decodeNameRecord, Bind.bind, Option.bind_assoc]


private theorem numNameInternForTable {ev ev' : env.Environment} {pre n : U32}
    {part : num_bigint.biguint.BigUint} (hc : ev.compact_name_intern = none)
    (call : ev.num_name pre part = .ok (n, ev')) :
    ∃ buf buf', ev.intern_name_in (.Num pre part) buf true = .ok (n, ev', buf') := by
  unfold env.Environment.num_name env.Environment.num_name_in at call
  obtain ⟨buf, _, call⟩ := bind_eq_ok call
  have evEq : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
    cases ev
    cases hc
    rfl
  simp only [hc, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair, evEq] at call
  obtain ⟨⟨_, _, out⟩, intern, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨buf, out, intern⟩

private theorem nameRecord_packed {s s' : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rows : U32 → Option env.Decl}
    {key : U32} {rec : ModuleWire.NameRec}
    (prior : RepPacked s rows) (keys : NameKeysOK s'.env) (grow : ArenasExtend s s')
    (record : NameRecordAt arows imports s s' key rec) : s'.env.decls = s.env.decls ∧ RepPacked s' rows := by
  cases rec with
  | root =>
    obtain ⟨rfl, rfl⟩ := record
    exact ⟨rfl, prior⟩
  | str pre part =>
    obtain ⟨_, _, _, _, _, _, _, call, rfl⟩ := record
    obtain ⟨_, _, intern⟩ := str_name_intern prior.compactNone call
    exact tableNamePacked prior keys grow (by intro eq; cases eq) intern
  | num pre part =>
    obtain ⟨_, _, _, _, _, _, _, _, _, call, rfl⟩ := record
    obtain ⟨_, _, intern⟩ := numNameInternForTable prior.compactNone call
    exact tableNamePacked prior keys grow (by intro eq; cases eq) intern


private theorem NameRowReads.denotes {imports input reader rows keys output tail result}
    (trace : NameRowReads imports input reader rows keys output tail result)
    {acc final : Array Model.Name} {recs : List ModuleWire.NameRec}
    (wire : ModuleWire.readMany keys.length ModuleWire.readName (remainingBytes reader) =
      some (recs, remainingBytes tail))
    (decoded : decodeNamesFrom acc recs = some final)
    (hnames : List.Forall₂ (DenotesName input) rows.names.val acc.toList)
    {decls : U32 → Option env.Decl} (rep : RepPacked input decls) :
    output.env.decls = input.env.decls ∧ RepPacked output decls ∧
    ArenasExtend input output ∧ List.Forall₂ (DenotesName output) result.names.val final.toList ∧
    (∀ q n, nameGet input.env q = .ok (some n) → nameGet output.env q = .ok (some n)) := by
  induction trace generalizing acc final recs with
  | nil =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    cases Option.some.inj decoded
    exact ⟨rfl, rep, .refl _, hnames, fun _ _ h => h⟩
  | @cons input reader rows entries output tail result tag start appended id after nameRows
      tagAt fields pushed trace ih =>
    obtain ⟨record, hrecord, readRecord⟩ := fields.decoded tagAt
    obtain ⟨records, readTail, _⟩ := trace.decoded
    simp only [ModuleWire.reads] at readRecord readTail
    simp only [List.length_cons, ModuleWire.readMany, Bind.bind, StateT.bind,
      readRecord, readTail, Option.bind_some, Pure.pure, StateT.pure] at wire
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    simp only [decodeNamesFrom, List.foldlM_cons, Bind.bind, Option.bind_assoc] at decoded
    obtain ⟨nm, hdecode, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    simp only [Option.bind_some] at decoded
    obtain ⟨keys', _, grow, new, keep1⟩ :=
      nameRecord_consistent hnames rep.keys.keys rep.compactNone hrecord hdecode
    obtain ⟨declsKept, rep'⟩ := nameRecord_packed rep keys' grow hrecord
    have hnext : List.Forall₂ (DenotesName appended) nameRows.val (acc.push nm).toList := by
      rw [Leap.Refinement.Models.vec_push_val pushed, Array.toList_push]
      exact Layered.Check.forall₂_snoc_intro new (hnames.imp (fun _ _ h => h.mono grow))
    obtain ⟨laterKept, repOut, full, den, keep2⟩ := ih readTail decoded hnext rep'
    exact ⟨laterKept.trans declsKept, repOut, grow.trans full, den, fun q n h => keep2 q n (keep1 q n h)⟩


private theorem LevelRowReads.denotes {imports input reader rows entries output tail result}
    (trace : LevelRowReads imports input reader rows entries output tail result)
    {names : Array Model.Name} {acc final : Array Model.ULevel} {recs : List ModuleWire.LevelRec}
    (wire : ModuleWire.readMany entries.length ModuleWire.readLevel (remainingBytes reader) =
      some (recs, remainingBytes tail))
    (decoded : decodeLevelsFrom names acc recs = some final)
    (hnames : List.Forall₂ (DenotesName input) rows.names.val names.toList)
    (hlevels : List.Forall₂ (DenotesLevel input) rows.levels.val acc.toList)
    {decls : U32 → Option env.Decl} (rep : RepPacked input decls)
    (flags : LocalUniversesOK input.t.u.levels rows) :
    RepPacked output decls ∧ ArenasExtend input output ∧
    List.Forall₂ (DenotesLevel output) result.levels.val final.toList ∧
    LocalUniversesOK output.t.u.levels result := by
  induction trace generalizing acc final recs with
  | nil =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    cases Option.some.inj decoded
    exact ⟨rep, .refl _, hlevels, flags⟩
  | @cons input reader rows entries output tail result tag start node poly after key arena map
      levelRows flagRows tagRead fields intern levelPush flagPush trace ih =>
    obtain ⟨record, hrecord, readRecord⟩ := fields.decoded tagRead
    obtain ⟨records, readTail, _⟩ := trace.decoded
    simp only [ModuleWire.reads] at readRecord readTail
    simp only [List.length_cons, ModuleWire.readMany, Bind.bind, StateT.bind,
      readRecord, readTail, Option.bind_some, Pure.pure, StateT.pure] at wire
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj wire)
    simp only [decodeLevelsFrom, List.foldlM_cons, Bind.bind, Option.bind_assoc] at decoded
    obtain ⟨l, hdecode, decoded⟩ := Option.bind_eq_some_iff.mp decoded
    simp only [Option.bind_some] at decoded
    have wf := rep.terms.phys.levels
    obtain ⟨wf', grow, cell⟩ := intern_spec wf intern
    let s' : parse.Input := { input with t := { input.t with u := ⟨arena, map⟩ } }
    have ext : ArenasExtend input s' := levelArenaStep wf wf' grow
    have names' := hnames.imp (fun _ _ h => h.mono ext)
    have levels' := hlevels.imp (fun _ _ h => h.mono ext)
    have flags' : LocalUniversesOK s'.t.u.levels rows :=
      ⟨flags.1, fun _ _ _ a b => (flags.2 _ _ _ a b).mono grow wf wf'⟩
    obtain ⟨new, justified⟩ := levelRecord_consistent names' levels' flags' wf' hrecord hdecode cell
    have hnext : List.Forall₂ (DenotesLevel s') levelRows.val (acc.push l).toList := by
      rw [Leap.Refinement.Models.vec_push_val levelPush, Array.toList_push]
      exact Layered.Check.forall₂_snoc_intro new levels'
    have live : UnivNamesIn (arenaLen input.env.names) node := by
      cases node
      case Param p =>
        cases new with
        | zero h => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | succ h _ => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | max h _ _ => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | imax h _ _ => rw [cell] at h; exact level_ast.Univ.noConfusion (Option.some.inj h)
        | param h nd =>
          rw [cell] at h
          cases Option.some.inj h
          exact denotedNameIn rep.keys.keys nd
      all_goals trivial
    have rep' : RepPacked s' decls := tableLevelPacked (u := ⟨arena, map⟩) rep live intern
    obtain ⟨repOut, full, den, flagsFinal⟩ :=
      ih readTail decoded names' hnext rep'
        (flags'.append (Leap.Refinement.Models.vec_push_val levelPush)
          (Leap.Refinement.Models.vec_push_val flagPush) justified)
    exact ⟨repOut, ext.trans full, den, flagsFinal⟩


private theorem NameRowReads.tableFrame {imports input reader rows keys output tail result}
    (walk : NameRowReads imports input reader rows keys output tail result) :
    output.views = input.views ∧ output.root = input.root ∧ output.root_view = input.root_view ∧
    result.declarations = rows.declarations ∧ result.terms = rows.terms := by
  induction walk with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons _ fields _ _ ih => cases fields <;> exact ih

private theorem LevelRowReads.tableFrame {imports input reader rows keys output tail result}
    (walk : LevelRowReads imports input reader rows keys output tail result) :
    output.env = input.env ∧ output.views = input.views ∧ output.root = input.root ∧ output.root_view = input.root_view ∧
    result.names = rows.names ∧ result.declarations = rows.declarations ∧ result.terms = rows.terms := by
  induction walk with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih


private def ImportedNameBounds (s : parse.Input) (imports : Slice parse.artifact.InstalledRows) : Prop :=
  ∀ (slot : Nat) (entry : parse.artifact.InstalledRows) (index : Usize) (key : U32),
    imports.val[slot]? = some entry → entry.name index = .ok (some key) → key.val < arenaLen s.env.names

private def LocalNameBounds (s : parse.Input) (rows : parse.artifact.arena.Rows) : Prop :=
  ∀ key ∈ rows.names.val, key.val < arenaLen s.env.names

private theorem resolvedReplayNameBound {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : parse.artifact.wire.Row} {key : U32}
    (names : LocalNameBounds s arows) (imported : ImportedNameBounds s imports)
    (read : parse.artifact.arena.resolve ref arows imports .Names = .ok (.Ok key)) :
    key.val < arenaLen s.env.names := by
  rcases resolve_fields read with ⟨_, values, table, atKey⟩ | ⟨_, entry, selected, atKey⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    apply names key
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using List.mem_of_getElem? atKey
  · exact imported _ _ _ _ selected (by simpa only [parse.artifact.InstalledRows.get, bind_ok] using atKey)

private def replayArenaBases (t : term.Terms) :=
  (t.scope.packed.base, t.scope.extra.base, t.scope.level_args.base, t.scope.wide_masks.base,
    t.scope.nats.base, t.scope.strs.base, t.scope.free_bounds.base, t.u.levels.base)

/-! Exact backing equalities for replay under an open checkpoint. -/

private structure ReplayTermBacking (before after : term.Terms) : Prop where
  bases : replayArenaBases after = replayArenaBases before
  levelMap : after.u.map.base.flat = before.u.map.base.flat
  hints : after.scope.hints.packed = before.scope.hints.packed
  baseLen : after.scope.base_len = before.scope.base_len

private theorem ReplayTermBacking.refl (t : term.Terms) : ReplayTermBacking t t :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem ReplayTermBacking.trans {a b c : term.Terms}
    (first : ReplayTermBacking a b) (second : ReplayTermBacking b c) : ReplayTermBacking a c :=
  ⟨second.bases.trans first.bases, second.levelMap.trans first.levelMap,
    second.hints.trans first.hints, second.baseLen.trans first.baseLen⟩

private theorem ReplayTermBacking.of_eq {t t' : term.Terms} (eq : t' = t) :
    ReplayTermBacking t t' := eq ▸ .refl _

private theorem ReplayTermBacking.of_intern {t : term.Terms} {node : level_ast.Univ}
    {level : U32} {levels : verified_arena.Arena level_ast.Univ}
    {map : verified_interner.Interner level_ast.Univ U32}
    (mapOK : FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap
      t.u.map.base false (fun _ => True))
    (call : verified_level_store.intern t.u.levels t.u.map node = .ok (some level, levels, map)) :
    ReplayTermBacking t { t with u := ⟨levels, map⟩ } := by
  refine ⟨?_, (levelInternFlat mapOK call).1, rfl, rfl⟩
  simp only [replayArenaBases, (level_intern_backing call).2.1]

private structure ReplayEnvBacking (before after : env.Environment) : Prop where
  names : after.names.base = before.names.base
  keys : after.name_keys.base = before.name_keys.base
  display : after.name_map.flat = before.name_map.flat
  intern : after.name_intern.flat = before.name_intern.flat
  decls : after.decls.flat = before.decls.flat

private theorem ReplayEnvBacking.refl (e : env.Environment) : ReplayEnvBacking e e :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ReplayEnvBacking.trans {a b c : env.Environment}
    (first : ReplayEnvBacking a b) (second : ReplayEnvBacking b c) : ReplayEnvBacking a c :=
  ⟨second.names.trans first.names, second.keys.trans first.keys, second.display.trans first.display,
    second.intern.trans first.intern, second.decls.trans first.decls⟩

private theorem ReplayEnvBacking.of_intern {ev ev' : env.Environment} {key : env.NameKey}
    {n : U32} {buf buf' : String} (nonroot : key ≠ .Root)
    (call : ev.intern_name_in key buf true = .ok (n, ev', buf')) :
    ReplayEnvBacking ev ev' := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, names, _, keys, display, intern, _⟩ :=
    intern_name_in_frame nonroot call
  exact ⟨names, keys, display, intern, rfl⟩

private theorem ReplayEnvBacking.of_str {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (compact : ev.compact_name_intern = none)
    (call : ev.str_name pre part = .ok (n, ev')) : ReplayEnvBacking ev ev' := by
  obtain ⟨_, _, intern⟩ := str_name_intern compact call
  exact .of_intern (by intro eq; cases eq) intern

private theorem ReplayEnvBacking.of_num {ev ev' : env.Environment} {pre n : U32}
    {part : num_bigint.biguint.BigUint} (compact : ev.compact_name_intern = none)
    (call : ev.num_name pre part = .ok (n, ev')) : ReplayEnvBacking ev ev' := by
  obtain ⟨_, _, intern⟩ := numNameInternForTable compact call
  exact .of_intern (by intro eq; cases eq) intern

private theorem replay_base_image {s s' : parse.Input} {img : Option (alloc.sync.Arc flat.Image)}
    (terms : ReplayTermBacking s.t s'.t) (env : ReplayEnvBacking s.env s'.env)
    (prior : SingleBaseImage s img) : SingleBaseImage s' img := by
  have bases := terms.bases
  simp only [replayArenaBases, Prod.mk.injEq] at bases
  obtain ⟨p, e, l, w, n, st, f, u⟩ := bases
  simpa only [SingleBaseImage, p, e, l, w, n, st, f, u, terms.levelMap, terms.hints,
    env.names, env.keys, env.display, env.intern, env.decls] using prior

private theorem replayNameRecordPacked {s s' : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    {key : U32} {rec : ModuleWire.NameRec}
    (record : NameRecordAt arows imports s s' key rec) (hp : RepPacked s rows)
    (journal : EnvJournaled s.env snaps) (names : LocalNameBounds s arows)
    (imported : ImportedNameBounds s imports) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ EnvJournaled s'.env snaps ∧
      key.val < arenaLen s'.env.names ∧ s'.env.written = s.env.written ∧ ReplayEnvBacking s.env s'.env := by
  have arenas := hp.keys.keys.tables
  have ⟨keys, grows, journal', bound, written, backing⟩ :
      NameKeysOK s'.env ∧ ArenasExtend s s' ∧ EnvJournaled s'.env snaps ∧ key.val < arenaLen s'.env.names ∧
        s'.env.written = s.env.written ∧ ReplayEnvBacking s.env s'.env := by
    cases rec with
    | root =>
      obtain ⟨rfl, rfl⟩ := record
      exact ⟨hp.keys.keys, .refl _, journal, arenas.1.some_lt arenas.2.2.2.2.1, rfl, .refl _⟩
    | str parent part =>
      obtain ⟨_, _, _, _, _, selected, utf8, call, rfl⟩ := record
      obtain ⟨keys', names', structure', _, bound, _⟩ :=
        str_name_keys hp.keys.keys hp.compactNone (resolvedReplayNameBound names imported selected) ⟨_, utf8⟩ call
      obtain ⟨_, _, _, _, _, _, _, shape, _⟩ := str_name_frame hp.compactNone call
      exact ⟨keys', namesArenaStep hp.keys.keys keys' names' structure',
        str_name_journaled journal arenas.1 arenas.2.1 call, bound, congrArg (·.written) shape, .of_str hp.compactNone call⟩
    | num parent digits =>
      obtain ⟨_, _, _, _, _, _, selected, _, _, call, rfl⟩ := record
      obtain ⟨keys', names', structure', _, bound, _⟩ :=
        num_name_keys hp.keys.keys hp.compactNone (resolvedReplayNameBound names imported selected) call
      obtain ⟨_, _, _, _, _, _, _, shape, _⟩ := num_name_frame hp.compactNone call
      exact ⟨keys', namesArenaStep hp.keys.keys keys' names' structure',
        num_name_journaled journal arenas.1 arenas.2.1 call, bound, congrArg (·.written) shape, .of_num hp.compactNone call⟩
  exact ⟨grows, (nameRecord_packed hp keys grows record).2, journal', bound, written, backing⟩

private theorem NameRowReads.replayPacked {imports input reader arows keys output tail result}
    (trace : NameRowReads imports input reader arows keys output tail result)
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (hp : RepPacked input rows) (journal : EnvJournaled input.env snaps)
    (names : LocalNameBounds input arows) (imported : ImportedNameBounds input imports) :
    ArenasExtend input output ∧ RepPacked output rows ∧ EnvJournaled output.env snaps ∧
      LocalNameBounds output result ∧ ImportedNameBounds output imports ∧
      output.env.written = input.env.written ∧ ReplayEnvBacking input.env output.env := by
  induction trace with
  | nil => exact ⟨.refl _, hp, journal, names, imported, rfl, .refl _⟩
  | @cons s rd arows keys s' tail result tag start next key after nameRows read fields push rest ih =>
    obtain ⟨rec, observed, _⟩ := fields.decoded read
    obtain ⟨grows, packed, journal', bound, written, backing⟩ := replayNameRecordPacked observed hp journal names imported
    have length := arenaLen_le_of_extends hp.keys.keys.tables.1 packed.keys.keys.tables.1 grows.2.2.2.2.1
    have names' : LocalNameBounds next { arows with names := nameRows } := by
      intro id included
      change id ∈ nameRows.val at included
      rw [Leap.Refinement.Models.vec_push_val push, List.mem_append] at included
      rcases included with old | new
      · exact (names _ old).trans_le length
      · obtain rfl := List.mem_singleton.mp new
        exact bound
    obtain ⟨later, final, journalFinal, namesFinal, importsFinal, lastWritten, finalBacking⟩ :=
      ih packed journal' names' (fun slot entry index id found selected =>
        (imported slot entry index id found selected).trans_le length)
    exact ⟨grows.trans later, final, journalFinal, namesFinal, importsFinal, lastWritten.trans written, backing.trans finalBacking⟩

private theorem replayLevelNames {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {tag : U8} {start tail : parse.artifact.wire.Reader}
    {node : level_ast.Univ} {flag : Bool} (read : ReadLevelFields arows imports tag start node flag tail)
    (names : LocalNameBounds s arows) (imported : ImportedNameBounds s imports) :
    UnivNamesIn (arenaLen s.env.names) node := by
  cases read with
  | zero => trivial
  | param _ selected => exact resolvedReplayNameBound names imported selected
  | succ => trivial
  | binary => split <;> trivial

private theorem LevelRowReads.replayPacked {imports input reader arows entries output tail result}
    (trace : LevelRowReads imports input reader arows entries output tail result)
    {rows : U32 → Option env.Decl} (hp : RepPacked input rows)
    (names : LocalNameBounds input arows) (imported : ImportedNameBounds input imports) :
    ArenasExtend input output ∧ RepPacked output rows ∧ ReplayTermBacking input.t output.t := by
  induction trace with
  | nil => exact ⟨.refl _, hp, .refl _⟩
  | @cons s rd arows entries final tail result tag start node flag after key arena map
      levelRows flagRows _ fields intern _ _ _ ih =>
    have live := replayLevelNames fields names imported
    have wf := hp.terms.phys.levels
    obtain ⟨wf', grows, _⟩ := intern_spec wf intern
    have packed := tableLevelPacked (u := ⟨arena, map⟩) hp live intern
    have ⟨later, out, kept⟩ := ih packed names imported
    exact ⟨(levelArenaStep (s := s) (u := ⟨arena, map⟩) wf wf' grows).trans later, out,
      (ReplayTermBacking.of_intern hp.levelMapFlat intern).trans kept⟩

private theorem NameRowReads.replayShape {imports input reader arows keys output tail result}
    (trace : NameRowReads imports input reader arows keys output tail result) :
    output = { input with env := output.env } ∧ result.levels = arows.levels ∧
      result.level_parameters = arows.level_parameters ∧ result.declarations = arows.declarations ∧
      result.terms = arows.terms := by
  induction trace with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons _ fields _ _ ih => cases fields <;> exact ih

private theorem LevelRowReads.replayShape {imports input reader arows keys output tail result}
    (trace : LevelRowReads imports input reader arows keys output tail result) :
    output = { input with t := output.t } ∧ result.names = arows.names ∧
      result.declarations = arows.declarations ∧ result.terms = arows.terms := by
  induction trace with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

private theorem replayTablesPacked {s s' : parse.Input} {imported : Slice parse.artifact.InstalledRows}
    {rd rd' : parse.artifact.wire.Reader} {arows arows' : parse.artifact.arena.Rows}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (hp : RepPacked s rows) (journal : EnvJournaled s.env snaps)
    (names : LocalNameBounds s arows) (depNames : ImportedNameBounds s imported)
    (levels : LocalUniversesOK s.t.u.levels arows) (depLevels : ImportedUniversesOK s.t.u.levels imported)
    (read : parse.artifact.arena.read_tables s rd imported arows = .ok (status, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ EnvJournaled s'.env snaps ∧
      LocalNameBounds s' arows' ∧ ImportedNameBounds s' imported ∧
      LocalUniversesOK s'.t.u.levels arows' ∧ ImportedUniversesOK s'.t.u.levels imported ∧
      s' = { s with env := s'.env, t := s'.t } ∧
      arows'.declarations = arows.declarations ∧ arows'.terms = arows.terms ∧
      s'.env.written = s.env.written ∧
      ReplayTermBacking s.t s'.t ∧ ReplayEnvBacking s.env s'.env := by
  obtain ⟨_, _, namedInput, _, namedRows, _, _, _, nameReads, levelReads⟩ := read_tables_prefix read
  obtain ⟨nameGrow, namePacked, nameJournal, nameBounds, importedBounds, written, envBacking⟩ :=
    NameRowReads.replayPacked nameReads hp journal names depNames
  obtain ⟨nameShape, levelCol, flagCol, declCol, termCol⟩ := NameRowReads.replayShape nameReads
  obtain ⟨levelShape, nameCol, declCol', termCol'⟩ := LevelRowReads.replayShape levelReads
  have nameTerms : namedInput.t = s.t := congrArg (·.t) nameShape
  have envSame : s'.env = namedInput.env := congrArg (·.env) levelShape
  have levelAtNames : LocalUniversesOK namedInput.t.u.levels namedRows := by
    simpa only [LocalUniversesOK, levelCol, flagCol, nameTerms] using levels
  obtain ⟨_, _, localAfter, importedAfter, _⟩ := levelReads.universe_store namePacked.terms.phys.levels
    levelAtNames (by simpa only [nameTerms] using depLevels)
  obtain ⟨levelGrow, out, termBacking⟩ := LevelRowReads.replayPacked levelReads namePacked nameBounds importedBounds
  refine ⟨nameGrow.trans levelGrow, out, envSame ▸ nameJournal, ?_, ?_, localAfter,
    importedAfter, ?_, declCol'.trans declCol, termCol'.trans termCol, envSame ▸ written,
    (ReplayTermBacking.of_eq nameTerms).trans termBacking, envSame ▸ envBacking⟩
  · simpa only [LocalNameBounds, nameCol, envSame] using nameBounds
  · simpa only [ImportedNameBounds, envSame] using importedBounds
  · conv_lhs => rw [levelShape, nameShape]
    change { s with env := namedInput.env, t := s'.t } = _
    rw [envSame]


/-- Reader helper R3 (`tables_read`, `arena.read_tables`, `artifact/arena.rs:444-508`): on fresh
empty `arows` tables over a writer-shaped wire prefix (`decodeNameTable = some decNames` and
`decodeLevelTable = some decLevels`, which pin all table references to `SELF_SLOT`), consumes the
name and level tables from `rd` and interns them into `s`, preserving `ArenasExtend` and
`RepPacked` with in-bounds handles denoting `decNames` and `decLevels`. -/
theorem import_read_tables_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {nRecs : List ModuleWire.NameRec} {lRecs : List ModuleWire.LevelRec}
    {rest : List UInt8}
    {decNames : Array Model.Name} {decLevels : Array Model.ULevel}
    (hp : RepPacked s rows)
    (hempty : arows.names.val = [] ∧ arows.levels.val = [] ∧ arows.level_parameters.val = [])
    (hwire : (do
      let (ns, rest₁) ← ModuleWire.readVec 1 ModuleWire.readName (MultiProcess.bytesOfU8List rd.remaining.val)
      let (ls, rest₂) ← ModuleWire.readVec 1 ModuleWire.readLevel rest₁
      pure ((ns, ls), rest₂)) = some ((nRecs, lRecs), rest))
    (hdecN : Model.decodeNameTable nRecs = some decNames)
    (hdecL : Model.decodeLevelTable decNames lRecs = some decLevels)
    (hcall : parse.artifact.arena.read_tables s rd imported arows = .ok (.Ok (), s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    (∀ k : Model.KM, RepViews s k rows → RepViews s' k rows) ∧
    s'.views = s.views ∧
    arows'.declarations = arows.declarations ∧ arows'.terms = arows.terms ∧
    MultiProcess.bytesOfU8List rd'.remaining.val = rest ∧
    List.Forall₂ (DenotesName s') arows'.names.val decNames.toList ∧
    List.Forall₂ (DenotesLevel s') arows'.levels.val decLevels.toList ∧
    (∀ h ∈ arows'.names.val, h.val < arenaLen s'.env.names) ∧
    (∀ h ∈ arows'.levels.val, h.val < arenaLen s'.t.u.levels) ∧
    Layered.Check.ModuleCodec.LocalUniversesOK s'.t.u.levels arows' := by
  obtain ⟨nc, nameStart, ids, namedInput, middle, namedRows, lc, levelStart, entries, countN,
    lenN, nameRead, countL, lenL, levelRead⟩ := read_tables_rows hcall
  obtain ⟨ns, nameWire, _⟩ := nameRead.decoded
  obtain ⟨ls, levelWire, _⟩ := levelRead.decoded
  have nCount := reader_count_fields (by decide : 0 < (1#usize).val) countN
  have lCount := reader_count_fields (by decide : 0 < (1#usize).val) countL
  change ModuleWire.readCount 1 (MultiProcess.bytesOfU8List rd.remaining.val) =
    some (nc.val, remainingBytes nameStart) at nCount
  change ModuleWire.readCount 1 (remainingBytes middle) =
    some (lc.val, remainingBytes levelStart) at lCount
  simp only [ModuleWire.reads, lenN] at nameWire
  simp only [ModuleWire.reads, lenL] at levelWire
  simp only [ModuleWire.readVec, Bind.bind, StateT.bind, Option.bind_some, Pure.pure, nCount,
    nameWire, lCount, levelWire] at hwire
  obtain ⟨hTables, tail⟩ := Prod.mk.inj (Option.some.inj hwire)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hTables
  have preNames : List.Forall₂ (DenotesName s) arows.names.val (#[] : Array Model.Name).toList := by
    rw [hempty.1]
    exact .nil
  obtain ⟨kept, hpNamed, growNames, denNames, nameKeep⟩ := NameRowReads.denotes nameRead
    (by simpa only [lenN] using nameWire) (by rwa [decodeNamesFrom_empty]) preNames hp
  obtain ⟨_, levelsSame, flagsSame⟩ := nameRead.level_frame
  have emptyLevels : namedRows.levels.val = [] := by simpa only [levelsSame] using hempty.2.1
  have emptyFlags : namedRows.level_parameters.val = [] := by simpa only [flagsSame] using hempty.2.2
  have nilFlags : LocalUniversesOK namedInput.t.u.levels namedRows := by
    refine ⟨by simp only [emptyLevels, emptyFlags, List.length_nil], ?_⟩
    intro i key flag found
    simp [emptyLevels] at found
  have hdecL' : decodeLevelsFrom decNames #[] ls = some decLevels := by
    rw [decodeLevelsFrom_step]
    exact hdecL
  obtain ⟨hp', growLevels, denLevels, flags⟩ := LevelRowReads.denotes levelRead
    (by simpa only [lenL] using levelWire) hdecL' denNames
    (by simp [emptyLevels]) hpNamed nilFlags
  obtain ⟨nameView, nameRoot, nameRootView, nameDecls, nameTerms⟩ := NameRowReads.tableFrame nameRead
  obtain ⟨levelEnv, levelView, levelRoot, levelRootView, levelNames, levelDecls, levelTerms⟩ := LevelRowReads.tableFrame levelRead
  have grow := growNames.trans growLevels
  have sameViews := levelView.trans nameView
  have outNames : List.Forall₂ (DenotesName s') arows'.names.val decNames.toList := by
    rw [levelNames]
    exact denNames.imp (fun _ _ h => h.mono growLevels)
  refine ⟨grow, hp', ?_, sameViews, levelDecls.trans nameDecls, levelTerms.trans nameTerms,
    tail, outNames, denLevels, forall₂_left (fun _ _ h => denotedNameIn hp'.keys.keys h) outNames,
    forall₂_left ?_ denLevels, flags⟩
  · intro k hv
    exact hv.tables_grow grow sameViews (levelRoot.trans nameRoot) (levelRootView.trans nameRootView)
      (by rw [levelEnv, kept]) (fun q n hg => by rw [levelEnv]; exact nameKeep q n hg)
      hp.envRows.names
      (arenaLen_le_of_extends hp.keys.keys.tables.1 hp'.keys.keys.tables.1 grow.2.2.2.2.1)
      (arenaLen_le_of_extends hp.terms.phys.levels.mem hp'.terms.phys.levels.mem grow.2.2.2.1)
  · intro h lv den
    cases den <;> exact hp'.terms.phys.levels.mem.some_lt ‹_›

end

/-- The tag consumed by Group.read for each wire directory group. -/
def directoryGroup : ModuleWire.BlockGroup → parse.artifact.decls.Group
  | .single => .Single
  | .inductive => .Inductive
  | .unsafe => .Unsafe
  | .partial => .Partial
  | .bootstrapInductive => .BootstrapInductive

/-- Block addresses pair the wire digest with a zero-based index local to that block. -/
def BlockAddressesAt (addresses : List (Array Std.U8 32#usize × U32)) (off : Nat)
    (blk : ModuleWire.DirBlock) : Prop :=
  ∀ j < blk.members.length, ∃ hash i, addresses[off + j]? = some (hash, i) ∧
    MultiProcess.digestOfArray hash = blk.digest ∧ i.val = j

/-- The entries appended by one successful directory read. Display rows use the same local
name table and imported tables as the physical reader. -/
def DirectoryBlockAt (dir : parse.artifact.decls.Directory) (groupIdx off blockNo : Nat)
    (arows : parse.artifact.arena.Rows) (imported : Slice parse.artifact.InstalledRows)
    (blk : ModuleWire.DirBlock) : Prop :=
  dir.groups.val[groupIdx]? = some (directoryGroup blk.group) ∧
  BlockAddressesAt dir.addresses.val off blk ∧
  ∀ j dm, blk.members[j]? = some dm →
    ∃ (wr : parse.artifact.wire.Row) (h b : U32) (a : Usize),
      wr.slot.val = dm.display.slot.toNat ∧ wr.index.val = dm.display.index.toNat ∧
      parse.artifact.arena.resolve wr arows imported .Names = .ok (.Ok h) ∧
      dir.display.val[off + j]? = some h ∧ dir.generated.val[off + j]? = some dm.parent.isSome ∧
      dir.blocks.val[off + j]? = some b ∧ b.val = blockNo ∧
      dir.arities.val[off + j]? = some a ∧ a.val = dm.arity

section
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private theorem RepPacked.store_congr {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (prior : RepPacked s rows) (env : s'.env = s.env) (terms : s'.t = s.t)
    (owners : s'.views.owners = s.views.owners) (deps : s'.dependencies = s.dependencies) :
    RepPacked s' rows := by
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  have grow : ArenasExtend s s' := by
    simpa only [ArenasExtend, env, terms] using ArenasExtend.refl s
  refine {
    envRows := by simpa only [env] using prior.envRows
    keys := by simpa only [env] using prior.keys
    bounded := ?_
    terms := by simpa only [terms] using prior.terms
    termNames := by simpa only [terms, env] using prior.termNames
    envNames := by simpa only [env] using prior.envNames
    envHandles := by simpa only [terms] using prior.envHandles
    quotValid := prior.quotValid
    unleased := by simpa only [Unleased, env, terms] using prior.unleased
    compactNone := by simpa only [env] using prior.compactNone
    packedNodesBase := by simpa only [terms] using prior.packedNodesBase
    extraBase := by simpa only [terms] using prior.extraBase
    levelArgsBase := by simpa only [terms] using prior.levelArgsBase
    wideMasksBase := by simpa only [terms] using prior.wideMasksBase
    natsBase := by simpa only [terms] using prior.natsBase
    strsBase := by simpa only [terms] using prior.strsBase
    freeBoundsBase := by simpa only [terms] using prior.freeBoundsBase
    levelsBase := by simpa only [terms] using prior.levelsBase
    namesBase := by simpa only [env] using prior.namesBase
    nameKeysBase := by simpa only [env] using prior.nameKeysBase
    levelMapFlat := by simpa only [terms] using prior.levelMapFlat
    nameMapFlat := by simpa only [env] using prior.nameMapFlat
    nameInternFlat := by simpa only [env] using prior.nameInternFlat
    declsFlat := by simpa only [env] using prior.declsFlat
    baseCoherence := ⟨img, tableBaseCoherence paired base (by rw [terms]) (by rw [env])
      (by rw [env]) (by rw [env]) (by rw [terms]) (by rw [env]) (by rw [env]) (by rw [terms])
      grow (by rw [env]) (by rw [terms])⟩
    ownerMapOK := by simpa only [owners] using prior.ownerMapOK
    hintsOK := by simpa only [terms, env] using prior.hintsOK
    hintChains := by simpa only [terms] using prior.hintChains
    hintBasesUnpacked := by simpa only [terms] using prior.hintBasesUnpacked
    depsTail := deps.symm ▸ prior.depsTail
  }
  exact ⟨by rw [terms]; exact prior.bounded.packed, by rw [terms]; exact prior.bounded.extra,
    by rw [terms]; exact prior.bounded.levelArgs, by rw [terms]; exact prior.bounded.wideMasks,
    by rw [terms]; exact prior.bounded.nats, by rw [terms]; exact prior.bounded.strs,
    by rw [terms]; exact prior.bounded.freeBounds, by rw [terms]; exact prior.bounded.levels,
    by rw [env]; exact prior.bounded.names, by rw [env]; exact prior.bounded.nameKeys⟩

private def LocalNameRoute (s : parse.Input) : Prop :=
  ∀ n h, lookupModU32 s.views.«local» n = .ok (some h) →
    n.val < arenaLen s.env.names ∧ h.val < arenaLen s.env.names ∧
    ∀ dn, DenotesName s n dn → ∃ hn, DenotesName s h hn ∧ ViewNamePlacement dn hn

private theorem tableStrNameDenotes {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {pre key : U32} {base : Model.Name} {part : Str} {suffix : String}
    (prior : RepPacked s rows) (parent : DenotesName s pre base) (utf : strToUTF8? part = some suffix)
    (call : s.env.str_name pre part = .ok (key, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepPacked { s with env := ev } rows ∧
      DenotesName { s with env := ev } key (.str base suffix) := by
  obtain ⟨keys, names, structural, cell, _, _⟩ :=
    str_name_keys prior.keys.keys prior.compactNone (denotedNameIn prior.keys.keys parent) ⟨_, utf⟩ call
  obtain ⟨_, _, intern⟩ := str_name_intern prior.compactNone call
  have grow := namesArenaStep prior.keys.keys keys names structural
  exact ⟨grow, (tableNamePacked prior keys grow (by intro eq; cases eq) intern).2, .str cell utf (parent.mono grow)⟩

private theorem tableNumNameDenotes {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} {pre key : U32} {base : Model.Name} {part : num_bigint.biguint.BigUint}
    (prior : RepPacked s rows) (parent : DenotesName s pre base)
    (call : s.env.num_name pre part = .ok (key, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepPacked { s with env := ev } rows ∧
      DenotesName { s with env := ev } key (.num base part.val) := by
  obtain ⟨keys, names, structural, cell, _, _⟩ :=
    num_name_keys prior.keys.keys prior.compactNone (denotedNameIn prior.keys.keys parent) call
  obtain ⟨_, _, intern⟩ := numNameInternForTable prior.compactNone call
  have grow := namesArenaStep prior.keys.keys keys names structural
  exact ⟨grow, (tableNamePacked prior keys grow (by intro eq; cases eq) intern).2, .num cell (parent.mono grow)⟩

private def PrefixPlacement (s : parse.Input) (rows : U32 → Option env.Decl)
    (source : Model.Name) (out : Option U32 × parse.Input) : Prop :=
  out.2 = { s with env := out.2.env } ∧ ArenasExtend s out.2 ∧ RepPacked out.2 rows ∧
  ∀ h, out.1 = some h → ∃ actual, DenotesName out.2 h actual ∧ ViewNamePlacement source actual

private theorem relocatePrefixPlacement {s : parse.Input} {rows : U32 → Option env.Decl}
    (prior : RepPacked s rows) (routes : LocalNameRoute s) :
    ∀ n (out : Option U32 × parse.Input) (source : Model.Name), DenotesName s n source →
      parse.views.Input.relocate_minted_prefix s n = .ok out →
        PrefixPlacement s rows source out := by
  partial_induct parse.views.Input.relocate_minted_prefix
  intro loop ih n out source den call
  dsimp only at call
  obtain ⟨raw, atName, call⟩ := bind_eq_ok call
  rw [nameKey_clone raw, bind_ok] at call
  have cell : arenaCell s.env.name_keys n.val = some raw := by
    rw [← cast_usize_val n]
    apply index_cell_iff.mp
    change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys (UScalar.cast .Usize n) = .ok raw
    simpa only [env.Environment.name_key, lift, bind_ok] using atName
  cases raw with
  | Root =>
    cases Result.ok_injective call
    exact ⟨rfl, .refl _, prior, fun _ h => by cases h⟩
  | Str pre text =>
    obtain ⟨base, suffix, utf, pDen, rfl⟩ :
        ∃ base suffix, strToUTF8? text = some suffix ∧ DenotesName s pre base ∧ source = .str base suffix := by
      cases den with
      | root h => rw [cell] at h; cases Option.some.inj h
      | str h utf pDen => rw [cell] at h; cases Option.some.inj h; exact ⟨_, _, utf, pDen, rfl⟩
      | num h _ => rw [cell] at h; cases Option.some.inj h
    obtain ⟨hit, lookup, call⟩ := bind_eq_ok call
    obtain ⟨selected, test, call⟩ := bind_eq_ok call
    cases selected with
    | inr out' =>
      cases Result.ok_injective call
      cases hit with
      | none => cases Result.ok_injective test
      | some found =>
        obtain ⟨current, _, test⟩ := bind_eq_ok test
        cases current with
        | false => cases Result.ok_injective test
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at test
          obtain ⟨⟨_, _⟩, builder, test⟩ := bind_eq_ok test
          cases Sum.inr.inj (Result.ok_injective test)
          obtain ⟨actual, denActual, place⟩ := (routes pre found lookup).2.2 base pDen
          obtain ⟨grow, rep, named⟩ := tableStrNameDenotes prior denActual utf builder
          exact ⟨rfl, grow, rep, fun _ eq => by cases Option.some.inj eq; exact ⟨_, named, .str place suffix⟩⟩
    | inl idle =>
      obtain ⟨⟨candidate, moved⟩, step, call⟩ := bind_eq_ok call
      obtain ⟨shape, grow, movedRep, placed⟩ := ih pre (candidate, moved) base pDen step
      cases candidate with
      | none =>
        cases Result.ok_injective call
        exact ⟨shape, grow, movedRep, fun _ h => by cases h⟩
      | some found =>
        simp only [lift, bind_ok] at call
        obtain ⟨⟨_, _⟩, builder, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        obtain ⟨actual, denActual, place⟩ := placed _ rfl
        obtain ⟨grow', rep, named⟩ := tableStrNameDenotes movedRep denActual utf builder
        exact ⟨by
          change { moved with env := _ } = { s with env := _ }
          rw [show moved = { s with env := moved.env } from shape], grow.trans grow', rep, fun _ eq => by
          cases Option.some.inj eq
          exact ⟨_, named, .str place suffix⟩⟩
  | Num pre number =>
    obtain ⟨base, pDen, rfl⟩ : ∃ base, DenotesName s pre base ∧ source = .num base number.val := by
      cases den with
      | root h => rw [cell] at h; cases Option.some.inj h
      | str h _ _ => rw [cell] at h; cases Option.some.inj h
      | num h pDen => rw [cell] at h; cases Option.some.inj h; exact ⟨_, pDen, rfl⟩
    obtain ⟨hit, lookup, call⟩ := bind_eq_ok call
    obtain ⟨selected, test, call⟩ := bind_eq_ok call
    cases selected with
    | inr out' =>
      cases Result.ok_injective call
      cases hit with
      | none => cases Result.ok_injective test
      | some found =>
        obtain ⟨current, _, test⟩ := bind_eq_ok test
        cases current with
        | false => cases Result.ok_injective test
        | true =>
          simp only [↓reduceIte] at test
          obtain ⟨⟨_, _⟩, builder, test⟩ := bind_eq_ok test
          cases Sum.inr.inj (Result.ok_injective test)
          obtain ⟨actual, denActual, place⟩ := (routes pre found lookup).2.2 base pDen
          obtain ⟨grow, rep, named⟩ := tableNumNameDenotes prior denActual builder
          exact ⟨rfl, grow, rep, fun _ eq => by cases Option.some.inj eq; exact ⟨_, named, .num place number.val⟩⟩
    | inl idle =>
      obtain ⟨⟨candidate, moved⟩, step, call⟩ := bind_eq_ok call
      obtain ⟨shape, grow, movedRep, placed⟩ := ih pre (candidate, moved) base pDen step
      cases candidate with
      | none =>
        cases Result.ok_injective call
        exact ⟨shape, grow, movedRep, fun _ h => by cases h⟩
      | some found =>
        obtain ⟨⟨_, _⟩, builder, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        obtain ⟨actual, denActual, place⟩ := placed _ rfl
        obtain ⟨grow', rep, named⟩ := tableNumNameDenotes movedRep denActual builder
        exact ⟨by
          change { moved with env := _ } = { s with env := _ }
          rw [show moved = { s with env := moved.env } from shape], grow.trans grow', rep, fun _ eq => by
          cases Option.some.inj eq
          exact ⟨_, named, .num place number.val⟩⟩


private def MintedNameRoute (s : parse.Input) : Prop :=
  ∀ c disp, lookupModU32 s.views.minted c = .ok (some disp) →
    c.val < arenaLen s.env.names ∧ disp.val < arenaLen s.env.names ∧
    ∃ cn dn, DenotesName s c cn ∧ DenotesName s disp dn ∧ ViewNamePlacement dn cn

private theorem LocalNameRoute.transport {s s' : parse.Input}
    (keys : NameKeysOK s.env) (prior : LocalNameRoute s) (grow : ArenasExtend s s')
    (length : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (localEq : s'.views.«local» = s.views.«local») : LocalNameRoute s' := by
  intro n h get
  rw [localEq] at get
  obtain ⟨nb, hb, place⟩ := prior n h get
  refine ⟨nb.trans_le length, hb.trans_le length, fun dn hd => ?_⟩
  have old : DenotesName s n dn := by
    obtain ⟨oldName, old⟩ := denotesName_total_of_wf (s := s) keys (n := n)
      (by rw [← keys.tables.2.2.1]; exact nb)
    rw [← DenotesName.functional (old.mono grow) hd]
    exact old
  obtain ⟨hn, den, placement⟩ := place dn old
  exact ⟨hn, den.mono grow, placement⟩

private theorem MintedNameRoute.transport {s s' : parse.Input}
    (prior : MintedNameRoute s) (grow : ArenasExtend s s')
    (length : arenaLen s.env.names ≤ arenaLen s'.env.names)
    (mintedEq : s'.views.minted = s.views.minted) : MintedNameRoute s' := by
  intro c d get
  rw [mintedEq] at get
  obtain ⟨cb, db, cn, dn, denC, denD, p⟩ := prior c d get
  exact ⟨cb.trans_le length, db.trans_le length, cn, dn, denC.mono grow, denD.mono grow, p⟩

private theorem nameArena_le {s s' : parse.Input} {rows : U32 → Option env.Decl}
    (hp : RepPacked s rows) (hp' : RepPacked s' rows) (grow : ArenasExtend s s') :
    arenaLen s.env.names ≤ arenaLen s'.env.names :=
  arenaLen_le_of_extends hp.keys.keys.tables.1 hp'.keys.keys.tables.1 grow.2.2.2.2.1

private theorem mintedPrefixPlacement {s : parse.Input} {rows : U32 → Option env.Decl}
    {key : U32} {source : Model.Name} {out : Option U32 × parse.Input}
    (hp : RepPacked s rows) (route : LocalNameRoute s) (den : DenotesName s key source)
    (call : parse.views.Input.minted_prefix s key = .ok out) :
    PrefixPlacement s rows source out := by
  unfold parse.views.Input.minted_prefix at call
  obtain ⟨len, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call
    exact ⟨rfl, .refl _, hp, fun _ h => by cases h⟩
  · exact relocatePrefixPlacement hp route key out source den call

private theorem viewCopyNumPlacement {rows : U32 → Option env.Decl} {marker : U32} {base : Model.Name} :
    ∀ (s : parse.Input) (k : U32) (out : parse.Input × U32),
      RepPacked s rows → DenotesName s marker (.str base "_leap_copy") →
      parse.views.Input.view_declaration_name_loop s marker k = .ok out →
        out.1 = { s with env := out.1.env } ∧ ArenasExtend s out.1 ∧ RepPacked out.1 rows ∧
        ∃ n, DenotesName out.1 out.2 (.num (.str base "_leap_copy") n) := by
  partial_induct parse.views.Input.view_declaration_name_loop
  intro loop ih s k out prior den call
  dsimp only at call
  obtain ⟨number, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨copy, ev⟩, builder, call⟩ := bind_eq_ok call
  obtain ⟨grow, packed, mem⟩ := tableNumNameDenotes prior den builder
  obtain ⟨taken, _, call⟩ := bind_eq_ok call
  obtain ⟨choice, selected, call⟩ := bind_eq_ok call
  cases choice with
  | inl views =>
    have same : views = s.views := by
      cases taken with
      | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
      | false =>
        obtain ⟨minted, _, selected⟩ := bind_eq_ok selected
        cases minted with
        | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
        | false => cases Result.ok_injective selected
    subst views
    simp only [lift, bind_ok] at call
    obtain ⟨shape, grew, result, named⟩ :=
      ih { s with env := ev } _ out packed (den.mono grow) call
    exact ⟨shape, grow.trans grew, result, named⟩
  | inr pair =>
    cases Result.ok_injective call
    cases taken with
    | true => cases Result.ok_injective selected
    | false =>
      obtain ⟨minted, _, selected⟩ := bind_eq_ok selected
      cases minted with
      | true => cases Result.ok_injective selected
      | false =>
        cases Sum.inr.inj (Result.ok_injective selected)
        exact ⟨rfl, grow, packed, _, mem⟩


private theorem copyMarkerSpelling : strToUTF8? parse.views.COPY = some "_leap_copy" := by
  apply strToUTF8_of_bytes
  have checked : "_leap_copy".toList.all (fun c => decide (c.toNat < 128)) = true := by decide
  have ascii c (member : c ∈ "_leap_copy".toList) : c.toNat < 128 :=
    of_decide_eq_true (List.all_eq_true.mp checked c member)
  rw [parse.views.COPY, bv, toStr_ascii (lit_fits _ (by decide)) ascii, sbv_ascii ascii]

private theorem ContextWellFormed.of_context {before after : parse.Input}
    (prior : ContextWellFormed before) (context : after.context = before.context)
    (generation : before.generations.val ≤ after.generations.val) : ContextWellFormed after := by
  refine ⟨?_, context.symm ▸ prior.2.1, ?_⟩
  · rw [context]
    exact prior.1
  · rw [context]
    exact prior.2.2.trans generation

private theorem ContextWellFormed.refresh {before after : parse.Input}
    (prior : ContextWellFormed before) (run : parse.views.Input.refresh_context before false = .ok after) :
    ContextWellFormed after :=
  .of_cached (refresh_context_cached_of_wf prior.1 prior.2.1 prior.2.2 run)

private def ReplayContextProgress (out before : parse.Input) : Prop :=
  ContextProgress out before ∧ (ContextWellFormed before → ContextWellFormed out)

private theorem ReplayContextProgress.of_eq {out before : parse.Input}
    (context : out.context = before.context) (generations : out.generations = before.generations) :
    ReplayContextProgress out before :=
  ⟨.of_eq context generations, fun prior => prior.of_context context (by rw [generations])⟩

private theorem ReplayContextProgress.refl (s : parse.Input) : ReplayContextProgress s s :=
  ⟨.refl _, id⟩

private theorem ReplayContextProgress.trans {out mid before : parse.Input}
    (last : ReplayContextProgress out mid) (first : ReplayContextProgress mid before) :
    ReplayContextProgress out before :=
  ⟨last.1.trans first.1, fun h => last.2 (first.2 h)⟩

private theorem replay_insert_decl_context {s out : parse.Input} {d : env.Decl} {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (run : s.insert_decl d = .ok (status, out)) :
    out = { s with env := out.env, context := out.context, generations := out.generations } ∧
      ReplayContextProgress out s := by
  obtain ⟨shape, progress, kept | refresh⟩ := insert_decl_context_frame run
  · exact ⟨shape, .of_eq kept.1 kept.2⟩
  · exact ⟨shape, progress, fun h => ContextWellFormed.refresh
      (h.of_context (after := { s with env := out.env }) rfl (le_refl _)) refresh⟩

/-- Name relocation changes the name environment and spelling context, plus the
temporary local and minted routes of the current view. -/
private structure ReplayNameState (s out : parse.Input) : Prop where
  shape : out = { s with
    env := out.env
    context := out.context
    generations := out.generations
    views := { s.views with
      «local» := out.views.«local»
      minted := out.views.minted
      generation := out.views.generation } }
  context : ReplayContextProgress out s

private theorem ReplayNameState.of_core {s out : parse.Input}
    (shape : out = { s with env := out.env, context := out.context, generations := out.generations })
    (context : ReplayContextProgress out s) : ReplayNameState s out :=
  ⟨shape.trans (by rw [shape]), context⟩

private theorem ReplayNameState.of_env {s out : parse.Input}
    (shape : out = { s with env := out.env }) : ReplayNameState s out :=
  .of_core (shape.trans (by rw [shape]))
    (.of_eq (congrArg (·.context) shape) (congrArg (·.generations) shape))

private theorem ReplayNameState.refl (s : parse.Input) : ReplayNameState s s := ⟨rfl, .refl _⟩

private theorem ReplayNameState.trans {r s t : parse.Input}
    (first : ReplayNameState r s) (last : ReplayNameState s t) : ReplayNameState r t :=
  ⟨last.shape.trans (by rw [first.shape]), last.context.trans first.context⟩

private def ReplayNamePlacement (s s' : parse.Input) (rows : U32 → Option env.Decl)
    (source : Model.Name) (key : U32) : Prop :=
  ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧ MintedNameRoute s' ∧
  ReplayNameState s s' ∧ ∃ actual, DenotesName s' key actual ∧ ViewNamePlacement source actual

private theorem updateNameRoutes {s s' : parse.Input} {source target : U32}
    {d a : Model.Name} (priorLocal : LocalNameRoute s) (priorMinted : MintedNameRoute s)
    (boundSource : source.val < arenaLen s.env.names) (boundTarget : target.val < arenaLen s.env.names)
    (denSource : DenotesName s' source d) (denTarget : DenotesName s' target a)
    (place : ViewNamePlacement d a) (length : arenaLen s'.env.names = arenaLen s.env.names)
    (keys : s'.env.name_keys = s.env.name_keys)
    (localGet : ∀ q, lookupModU32 s'.views.«local» q =
      if q = source then .ok (some target) else lookupModU32 s.views.«local» q)
    (mintedGet : ∀ q, lookupModU32 s'.views.minted q =
      if q = target then .ok (some source) else lookupModU32 s.views.minted q) :
    LocalNameRoute s' ∧ MintedNameRoute s' := by
  constructor
  · intro n h get
    rw [localGet] at get
    by_cases same : n = source
    · subst n
      simp only [↓reduceIte] at get
      cases Option.some.inj (Result.ok_injective get)
      refine ⟨by rwa [length], by rwa [length], fun nm den => ?_⟩
      cases DenotesName.functional den denSource
      exact ⟨a, denTarget, place⟩
    · simp only [same, ↓reduceIte] at get
      obtain ⟨nb, hb, old⟩ := priorLocal n h get
      refine ⟨by rwa [length], by rwa [length], fun nm den => ?_⟩
      have denOld : DenotesName s n nm := by
        change NameKeyDenotes (arenaCell s.env.name_keys) n nm
        rw [← keys]
        exact den
      obtain ⟨nm', dn, p⟩ := old nm denOld
      refine ⟨nm', ?_, p⟩
      change NameKeyDenotes (arenaCell s'.env.name_keys) h nm'
      rw [keys]
      exact dn
  · intro c disp get
    rw [mintedGet] at get
    by_cases same : c = target
    · subst c
      simp only [↓reduceIte] at get
      cases Option.some.inj (Result.ok_injective get)
      exact ⟨by rwa [length], by rwa [length], a, d, denTarget, denSource, place⟩
    · simp only [same, ↓reduceIte] at get
      obtain ⟨cb, db, cn, dn, denC, denD, p⟩ := priorMinted c disp get
      refine ⟨by rwa [length], by rwa [length], cn, dn, ?_, ?_, p⟩
      · change NameKeyDenotes (arenaCell s'.env.name_keys) c cn
        rw [keys]
        exact denC
      · change NameKeyDenotes (arenaCell s'.env.name_keys) disp dn
        rw [keys]
        exact denD

private theorem recordNamePlacement {s out : parse.Input} {rows : U32 → Option env.Decl}
    {display copy : U32} {d a : Model.Name} {localMap mintedMap : storage.Map U32 U32}
    {generation : U64} (prior : RepPacked s rows) (localRoute : LocalNameRoute s)
    (mintedRoute : MintedNameRoute s) (displayDen : DenotesName s display d)
    (copyDen : DenotesName s copy a) (placement : ViewNamePlacement d a)
    (mintedAt : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.views.minted copy display = .ok mintedMap)
    (localAt : storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord s.views.«local» display copy = .ok localMap)
    (refresh : parse.views.Input.refresh_context
      { s with views := { s.views with «local» := localMap, minted := mintedMap, generation } } false =
      .ok out) :
    ReplayNamePlacement s out rows d copy := by
  obtain ⟨shape, _, gens, progress⟩ := refresh_context_progress refresh
  have envEq : out.env = s.env := congrArg (·.env) shape
  have termsEq : out.t = s.t := congrArg (·.t) shape
  have ownersEq : out.views.owners = s.views.owners := congrArg (·.views.owners) shape
  have packed := prior.store_congr envEq termsEq ownersEq (congrArg (·.dependencies) shape)
  have grow : ArenasExtend s out := by
    simpa only [ArenasExtend, envEq, termsEq] using (ArenasExtend.refl s)
  have localMapEq : out.views.«local» = localMap := congrArg (·.views.«local») shape
  have mintedMapEq : out.views.minted = mintedMap := congrArg (·.views.minted) shape
  obtain ⟨local', minted'⟩ := updateNameRoutes localRoute mintedRoute
    (denotedNameIn prior.keys.keys displayDen) (denotedNameIn prior.keys.keys copyDen)
    (displayDen.mono grow) (copyDen.mono grow) placement
    (congrArg (fun e => arenaLen e.names) envEq) (congrArg (·.name_keys) envEq)
    (by
      intro q
      rw [localMapEq]
      simpa only [id_eq, lookupModU32] using
        (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
          (f := id) (fun _ => rfl) lawfulEq_u32 localAt q))
    (by
      intro q
      rw [mintedMapEq]
      simpa only [id_eq, lookupModU32] using
        (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
          (f := id) (fun _ => rfl) lawfulEq_u32 mintedAt q))
  have generationEq : out.views.generation = generation := congrArg (·.views.generation) shape
  have state : ReplayNameState s out :=
    ⟨shape.trans (by rw [envEq, localMapEq, mintedMapEq, generationEq]), ⟨⟨gens, progress⟩,
      fun prior => ContextWellFormed.refresh (before :=
        { s with views := { s.views with «local» := localMap, minted := mintedMap, generation } })
        (prior.of_context rfl (le_refl _)) refresh⟩⟩
  exact ⟨grow, packed, local', minted', state, _, copyDen.mono grow, placement⟩

private theorem ReplayNamePlacement.prepend {s middle out : parse.Input} {rows : U32 → Option env.Decl}
    {d : Model.Name} {copy : U32} (grow : ArenasExtend s middle) (shape : ReplayNameState s middle)
    (result : ReplayNamePlacement middle out rows d copy) :
    ReplayNamePlacement s out rows d copy := by
  obtain ⟨growth, packed, localRoute, mintedRoute, later, actual⟩ := result
  exact ⟨grow.trans growth, packed, localRoute, mintedRoute, shape.trans later, actual⟩

private theorem replayNamePlacement {s out : parse.Input} {rows : U32 → Option env.Decl}
    {display key : U32} {d : Model.Name} (hp : RepPacked s rows)
    (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (den : DenotesName s display d)
    (call : parse.views.Input.replay_declaration_name s display = .ok (key, out)) :
    ReplayNamePlacement s out rows d key := by
  unfold parse.views.Input.replay_declaration_name parse.views.Input.view_declaration_name at call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact ⟨.refl _, hp, localRoute, mintedRoute, .refl _, d, den, .same _⟩
  · obtain ⟨registered, get, call⟩ := bind_eq_ok call
    cases registered with
    | some found =>
      cases Result.ok_injective call
      exact ⟨.refl _, hp, localRoute, mintedRoute, .refl _, (localRoute _ _ get).2.2 _ den⟩
    | none =>
      obtain ⟨taken, _, call⟩ := bind_eq_ok call
      obtain ⟨choice, selected, call⟩ := bind_eq_ok call
      cases choice with
      | inr found =>
        have same : found = (display, s) := by
          cases taken with
          | false => cases Result.ok_injective selected
          | true =>
            obtain ⟨visible, _, selected⟩ := bind_eq_ok selected
            cases visible with
            | false => cases Result.ok_injective selected
            | true => exact (Sum.inr.inj (Result.ok_injective selected)).symm
        rw [same] at call
        cases Result.ok_injective call
        exact ⟨.refl _, hp, localRoute, mintedRoute, .refl _, d, den, .same _⟩
      | inl idle =>
        obtain ⟨hasCopy, _, call⟩ := bind_eq_ok call
        obtain ⟨⟨named, relocated⟩, relocatedAt, call⟩ := bind_eq_ok call
        obtain ⟨shape, grew, namedRep, replaced⟩ : PrefixPlacement s rows d (relocated, named) := by
          cases hasCopy with
          | true =>
            cases Result.ok_injective relocatedAt
            exact ⟨rfl, .refl _, hp, fun _ h => by cases h⟩
          | false =>
            obtain ⟨⟨_, next⟩, moved, returned⟩ := bind_eq_ok relocatedAt
            cases Result.ok_injective returned
            exact mintedPrefixPlacement hp localRoute den moved
        have keepViews : named.views = s.views := by
          have same := congrArg (fun x : parse.Input => x.views) shape
          exact same
        have length := nameArena_le hp namedRep grew
        have den' := den.mono grew
        have local' := localRoute.transport hp.keys.keys grew length
          (congrArg (·.«local») keepViews)
        have minted' := mintedRoute.transport grew length (congrArg (·.minted) keepViews)
        obtain ⟨⟨receiver, useExact⟩, receiverAt, call⟩ := bind_eq_ok call
        have receiverEq : receiver = named := by
          split at receiverAt
          · obtain ⟨_, _, receiverAt⟩ := bind_eq_ok receiverAt
            split at receiverAt
            · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
            · obtain ⟨_, _, receiverAt⟩ := bind_eq_ok receiverAt
              exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
        subst receiver
        cases useExact with
        | true =>
          cases Result.ok_injective call
          exact ⟨grew, namedRep, local', minted', ReplayNameState.of_env shape, d, den', .same _⟩
        | false =>
          obtain ⟨branch, selected, call⟩ := bind_eq_ok call
          have selectedPlacement : match branch with
              | .inl (next, option) =>
                  next = named ∧ option = relocated
              | .inr (key', next) =>
                  ReplayNamePlacement named next rows d key' := by
            cases relocated with
            | none => cases Result.ok_injective selected; exact ⟨rfl, rfl⟩
            | some candidate =>
              obtain ⟨taken, _, selected⟩ := bind_eq_ok selected
              obtain ⟨found, foundAt, selected⟩ := bind_eq_ok selected
              cases found with
              | inl views =>
                have same : views = named.views := by
                  cases taken with
                  | true => exact (Sum.inl.inj (Result.ok_injective foundAt)).symm
                  | false =>
                    obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                    split at foundAt
                    · exact (Sum.inl.inj (Result.ok_injective foundAt)).symm
                    · iterate 5 obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                      exact nomatch Result.ok_injective foundAt
                cases Result.ok_injective selected
                subst views
                exact ⟨rfl, rfl⟩
              | inr value =>
                cases Result.ok_injective selected
                cases taken with
                | true => exact nomatch Result.ok_injective foundAt
                | false =>
                  obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                  split at foundAt
                  · exact nomatch Result.ok_injective foundAt
                  · obtain ⟨_, addedMinted, foundAt⟩ := bind_eq_ok foundAt
                    obtain ⟨_, addedLocal, foundAt⟩ := bind_eq_ok foundAt
                    simp only [lift, bind_ok] at foundAt
                    obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
                    obtain ⟨_, refreshed, foundAt⟩ := bind_eq_ok foundAt
                    cases Sum.inr.inj (Result.ok_injective foundAt)
                    obtain ⟨actual, denActual, place⟩ := replaced candidate rfl
                    exact recordNamePlacement namedRep local' minted' den' denActual place
                      addedMinted addedLocal refreshed
          cases branch with
          | inr found =>
            obtain ⟨_, _⟩ := found
            cases Result.ok_injective call
            exact selectedPlacement.prepend grew (ReplayNameState.of_env shape)
          | inl found =>
            obtain ⟨next, opt⟩ := found
            obtain ⟨sameNext, sameOpt⟩ := selectedPlacement
            rw [sameNext, sameOpt] at call
            simp only [lift, bind_ok, core.option.Option.unwrap_or] at call
            obtain ⟨⟨marker, interned⟩, markerAt, call⟩ := bind_eq_ok call
            have basePlaced : ∃ base, DenotesName named (relocated.getD display) base ∧
                ViewNamePlacement d base := by
              cases relocated with
              | none => exact ⟨d, den', .same _⟩
              | some candidate => exact replaced candidate rfl
            have markerAt' : named.env.str_name (relocated.getD display) parse.views.COPY =
                .ok (marker, interned) := by
              cases relocated <;> exact markerAt
            obtain ⟨base, baseDen, originalPlacement⟩ := basePlaced
            obtain ⟨growMarker, markerRep, markerDen⟩ :=
              tableStrNameDenotes namedRep baseDen copyMarkerSpelling markerAt'
            obtain ⟨⟨minted, copy⟩, mintAt, call⟩ := bind_eq_ok call
            obtain ⟨mintShape, mintGrow, mintRep, number, actual⟩ :=
              viewCopyNumPlacement _ _ _ markerRep markerDen mintAt
            obtain ⟨_, addedMinted, call⟩ := bind_eq_ok call
            obtain ⟨_, addedLocal, call⟩ := bind_eq_ok call
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨_, refreshed, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            have moved := growMarker.trans mintGrow
            have mintLen := nameArena_le namedRep mintRep moved
            have mintViews : minted.views = named.views := by
              have same := congrArg (fun x : parse.Input => x.views) mintShape
              exact same
            have localMint := local'.transport namedRep.keys.keys moved mintLen
              (congrArg (·.«local») mintViews)
            have mintedMint := minted'.transport moved mintLen (congrArg (·.minted) mintViews)
            exact (recordNamePlacement mintRep localMint mintedMint (den'.mono moved) actual
              (.copy originalPlacement number) addedMinted addedLocal refreshed).prepend (grew.trans moved)
                ((ReplayNameState.of_env shape).trans (ReplayNameState.of_env mintShape))


private def NoCopyComponent : Model.Name → Prop
  | .anonymous => True
  | .str pre suffix => NoCopyComponent pre ∧ suffix ≠ "_leap_copy"
  | .num pre _ => NoCopyComponent pre

private theorem nameKey_of_cell {s : parse.Input} {key : U32} {node : env.NameKey}
    (cell : arenaCell s.env.name_keys key.val = some node) :
    s.env.name_key key = .ok node := by
  unfold env.Environment.name_key
  simp only [lift, bind_ok]
  apply index_cell_iff.mpr
  rw [cast_usize_val]
  exact cell

private theorem noCopyComponent_of_read {s : parse.Input} {key : U32} {nm : Model.Name}
    (den : DenotesName s key nm)
    (call : parse.views.Input.artifact_has_copy_component s key = .ok false) :
    NoCopyComponent nm := by
  unfold parse.views.Input.artifact_has_copy_component parse.views.has_copy_component at call
  induction den with
  | root => trivial
  | @str key parent part suffix baseName cell text den ih =>
    rw [parse.views.has_copy_component_loop] at call
    rw [nameKey_of_cell cell] at call
    simp only [bind_ok, lift, alloc.sync.Arc.as_ref] at call
    have eqTest := lawfulEq_str part parse.views.COPY
    change Str.Insts.CoreCmpPartialEqStr.eq part parse.views.COPY = _ at eqTest
    rw [eqTest, bind_ok] at call
    by_cases same : part = parse.views.COPY
    · simp [same] at call
    · simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok] at call
      refine ⟨ih call, ?_⟩
      intro copy
      subst suffix
      exact same (strToUTF8_inj text copyMarkerSpelling)
  | num cell _ ih =>
    rw [parse.views.has_copy_component_loop, nameKey_of_cell cell] at call
    simp only [bind_ok] at call
    exact ih call

private theorem fixedNames_noCopy : ∀ n ∈ Model.fixedNames, NoCopyComponent n := by
  intro n mem
  simp only [Model.fixedNames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl
  all_goals simp [NoCopyComponent]

private theorem ViewNamePlacement.eq_of_noCopy {d a : Model.Name} (placement : ViewNamePlacement d a)
    (clean : NoCopyComponent a) : d = a := by
  induction placement with
  | same => rfl
  | copy _ _ _ => exact (clean.2 rfl).elim
  | str _ _ ih => rw [ih clean.1]
  | num _ _ ih => rw [ih clean]

private theorem ViewNamePlacement.display_of_copy {d a fn : Model.Name}
    (placement : ViewNamePlacement d a) (clean : NoCopyComponent d)
    (base : NoCopyComponent fn) (copy : Model.IsCopyOf fn a) :
    d = fn := by
  obtain ⟨n, rfl⟩ := copy
  cases placement with
  | same => exact (clean.2 rfl).elim
  | copy pos _ => exact pos.eq_of_noCopy base
  | num predecessor _ =>
    cases predecessor with
    | same => exact (clean.2 rfl).elim
    | str _ _ => exact (clean.2 rfl).elim

private theorem nameKeyCell_of_read {s : parse.Input} {h : U32} {key : env.NameKey}
    (read : s.env.name_key h = .ok key) : arenaCell s.env.name_keys h.val = some key := by
  rw [← cast_usize_val h]
  apply index_cell_iff.mp
  change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys (UScalar.cast .Usize h) = .ok key
  simpa only [env.Environment.name_key, lift, bind_ok] using read

private theorem DirectoryDisplayDenotes {s : parse.Input} {rows : U32 → Option env.Decl} {h : U32}
    (rep : RepPacked s rows) (parsed : parse.views.Input.artifact_has_copy_component s h = .ok false) :
    ∃ display, DenotesName s h display ∧ NoCopyComponent display := by
  have keyRead := parsed
  unfold parse.views.Input.artifact_has_copy_component parse.views.has_copy_component at keyRead
  rw [parse.views.has_copy_component_loop] at keyRead
  obtain ⟨_, read, _⟩ := bind_eq_ok keyRead
  have cell := nameKeyCell_of_read read
  obtain ⟨nm, den⟩ := denotesName_total_of_wf rep.keys.keys (rep.keys.keys.tables.2.1.some_lt cell)
  exact ⟨nm, den, noCopyComponent_of_read den parsed⟩

private def EarlierNamePlacement (s : parse.Input) (displays keys : List U32) (off pos : Nat) : Prop :=
  ∀ p < pos, ∃ dh ah d a, displays[off + p]? = some dh ∧ keys[off + p]? = some ah ∧
    DenotesName s dh d ∧ DenotesName s ah a ∧ ViewNamePlacement d a

private theorem keepGetAfterAppend {α : Type} {xs ys : List α} {i : Nat} {x : α}
    (read : xs[i]? = some x) : (xs ++ ys)[i]? = some x := by
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]

private theorem EarlierNamePlacement.push {s s' : parse.Input} {displays keys : List U32} {off pos : Nat}
    {dh ah : U32} {d a : Model.Name}
    (previous : EarlierNamePlacement s displays keys off pos)
    (lenD : displays.length = off + pos) (lenK : keys.length = off + pos)
    (grow : ArenasExtend s s') (denD : DenotesName s' dh d) (denA : DenotesName s' ah a)
    (place : ViewNamePlacement d a) :
    EarlierNamePlacement s' (displays ++ [dh]) (keys ++ [ah]) off (pos + 1) := by
  intro p valid
  by_cases earlier : p < pos
  · obtain ⟨pd, pa, dp, ap, rd, ra, dd, da, pp⟩ := previous p earlier
    exact ⟨pd, pa, dp, ap, keepGetAfterAppend rd, keepGetAfterAppend ra,
      dd.mono grow, da.mono grow, pp⟩
  · have eq : p = pos := by omega
    subst p
    refine ⟨dh, ah, d, a, ?_, ?_, denD, denA, place⟩
    · rw [← lenD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    · rw [← lenK, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl

private theorem wrapDirectoryIndex {start : Usize} {pos : Nat} {row : U32}
    (earlier : row.val < pos) (fits : start.val + pos ≤ Usize.max) :
    (start.wrapping_add (UScalar.cast .Usize row)).val = start.val + row.val := by
  have cast : (UScalar.cast .Usize row).val = row.val := cast_usize_val _
  have inRange : start.val + row.val ≤ Usize.max := by omega
  rw [Leap.Refinement.Models.usize_wrapping_add_val _ _ (by rwa [cast]), cast]

private def DirectoryNamePlacement (s : parse.Input) (displays keys : List U32)
    (off pos : Nat) (member : DirectoryMemberRead) : Prop :=
  ∃ d a, DenotesName s member.display d ∧ DenotesName s member.key a ∧ ViewNamePlacement d a ∧
    (∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn a) ∧
    ((d ∈ Model.fixedNames → a = d) ∧ (d ∉ Model.fixedNames → a ∉ Model.fixedNames)) ∧
    a ≠ .anonymous ∧ d ≠ .anonymous ∧
    ∀ p, member.wire.parent = some p → p < pos ∧
      ∃ dh ah pd pa suffix, displays[off + p]? = some dh ∧ keys[off + p]? = some ah ∧
        DenotesName s dh pd ∧ DenotesName s ah pa ∧ d = .str pd suffix ∧ a = .str pa suffix

private theorem DirectoryNamePlacement.extend {s s' : parse.Input} {displays keys ds ks : List U32}
    {off pos : Nat} {member : DirectoryMemberRead} (p : DirectoryNamePlacement s displays keys off pos member)
    (grow : ArenasExtend s s') :
    DirectoryNamePlacement s' (displays ++ ds) (keys ++ ks) off pos member := by
  obtain ⟨d, a, dd, da, place, noCopy, fixed, nonanon, displayNonanon, parents⟩ := p
  refine ⟨d, a, dd.mono grow, da.mono grow, place, noCopy, fixed, nonanon, displayNonanon, fun i h => ?_⟩
  obtain ⟨earlier, dh, ah, pd, pa, suffix, dAt, aAt, pdDen, paDen, dEq, aEq⟩ := parents i h
  exact ⟨earlier, dh, ah, pd, pa, suffix, keepGetAfterAppend dAt, keepGetAfterAppend aAt,
    pdDen.mono grow, paDen.mono grow, dEq, aEq⟩

private theorem DenotesName.of_str_key {s : parse.Input} {h p : U32} {display : Model.Name}
    {part : alloc.sync.Arc Str} (den : DenotesName s h display)
    (read : s.env.name_key h = .ok (.Str p part)) :
    ∃ previous suffix, strToUTF8? part = some suffix ∧ DenotesName s p previous ∧
      display = .str previous suffix := by
  have cell := nameKeyCell_of_read read
  cases den with
  | root atRoot => rw [cell] at atRoot; cases Option.some.inj atRoot
  | str atStr utf parent => rw [cell] at atStr; cases Option.some.inj atStr; exact ⟨_, _, utf, parent, rfl⟩
  | num atNum _ => rw [cell] at atNum; cases Option.some.inj atNum

private theorem directoryPlacementNext {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {displays keys : List U32} {start : Usize} {pos : Nat} {member : DirectoryMemberRead}
    (nameAt : DirectoryNameRead s displays keys start pos member.display member.key member.wire.parent s')
    (relocated : parse.artifact.decls.check_relocation s' member.display member.key = .ok (.Ok ()))
    (nonzero : member.display ≠ 0#u32)
    (checked : parse.views.Input.artifact_has_copy_component s member.display = .ok false)
    (hp : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (prior : EarlierNamePlacement s displays keys start.val pos)
    (fits : start.val + pos ≤ Usize.max) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧ MintedNameRoute s' ∧
    DirectoryNamePlacement s' displays keys start.val pos member := by
  obtain ⟨d, denD, clean⟩ := DirectoryDisplayDenotes hp checked
  have assembled : ∃ a, ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧
      MintedNameRoute s' ∧ DenotesName s' member.key a ∧ ViewNamePlacement d a ∧
      (∀ p, member.wire.parent = some p → p < pos ∧
        ∃ dh ah pd pa suffix, displays[start.val + p]? = some dh ∧ keys[start.val + p]? = some ah ∧
          DenotesName s' dh pd ∧ DenotesName s' ah pa ∧ d = .str pd suffix ∧ a = .str pa suffix) := by
    generalize hg : member.wire.parent = parent at nameAt
    cases nameAt with
    | replay call =>
      obtain ⟨grow, phys, local', minted', _, a, nm, place⟩ :=
        replayNamePlacement hp localRoute mintedRoute denD call
      exact ⟨a, grow, phys, local', minted', nm, place, fun _ someEq => by cases someEq⟩
    | generated earlier rd ra read builder =>
      rw [wrapDirectoryIndex earlier fits] at rd ra
      obtain ⟨dh, ah, pd, pa, readD, readA, parentD, parentA, pp⟩ := prior _ earlier
      rw [rd] at readD
      rw [ra] at readA
      cases Option.some.inj readD
      cases Option.some.inj readA
      obtain ⟨pd', suffix, utf, parentD', shape⟩ := DenotesName.of_str_key denD read
      have parentEq := DenotesName.functional parentD' parentD
      subst pd'
      obtain ⟨grow, packed, actualName⟩ := tableStrNameDenotes hp parentA utf builder
      have length := nameArena_le hp packed grow
      refine ⟨.str pa suffix, grow, packed,
        localRoute.transport hp.keys.keys grow length rfl, mintedRoute.transport grow length rfl,
        actualName, by rw [shape]; exact .str pp suffix, ?_⟩
      intro p hit
      cases Option.some.inj hit
      exact ⟨earlier, _, _, pd, pa, suffix, rd, ra, parentD.mono grow, parentA.mono grow, shape, rfl⟩
  obtain ⟨a, grow, phys, local', minted', denA, placed, parents⟩ := assembled
  have denD' := denD.mono grow
  have fix : d ∈ Model.fixedNames → a = d := fun mem => by
    have same := import_check_relocation_sim phys denD' relocated mem
    exact DenotesName.functional (same ▸ denA) denD'
  have noFixedCopy : ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn a := by
    intro fn mem copy
    have same := placed.display_of_copy clean (fixedNames_noCopy _ mem) copy
    have fixed := fix (same.symm ▸ mem)
    subst a
    obtain ⟨n, rfl⟩ := copy
    exact clean.2 rfl
  have fixedBack : d ∉ Model.fixedNames → a ∉ Model.fixedNames := by
    intro nonfixed mem
    exact nonfixed ((placed.eq_of_noCopy (fixedNames_noCopy _ mem)).symm ▸ mem)
  have denDNonanon : d ≠ .anonymous := by
    intro eq
    subst d
    exact nonzero (UScalar.eq_of_val_eq (Layered.Session.denotes_anonymous hp.keys.keys.tables denD))
  have nonanon : a ≠ .anonymous := by
    intro eq
    subst a
    cases placed
    exact denDNonanon rfl
  exact ⟨grow, phys, local', minted', d, a, denD', denA, placed, noFixedCopy, ⟨fix, fixedBack⟩,
    nonanon, denDNonanon, parents⟩

private theorem directoryPlacementStepsSound {start : Usize} {s s' : parse.Input}
    {displays keys : List U32} {pos : Nat} {placed : List DirectoryMemberRead}
    {rows : U32 → Option env.Decl}
    (run : DirectoryPlacementSteps start s displays keys pos placed s')
    (hp : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (lenD : displays.length = start.val + pos) (lenK : keys.length = start.val + pos)
    (keyBound : start.val + pos + placed.length ≤ Usize.max)
    (prior : EarlierNamePlacement s displays keys start.val pos) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧ MintedNameRoute s' ∧
    ∀ j m, placed[j]? = some m →
      DirectoryNamePlacement s' (displays ++ placed.map (·.display)) (keys ++ placed.map (·.key))
        start.val (pos + j) m := by
  induction run with
  | nil =>
    exact ⟨.refl _, hp, localRoute, mintedRoute, fun j m hit => by simp at hit⟩
  | @cons s out final displays keys pos member tail nonzero checked nameAt relocated rest ih =>
    obtain ⟨grow, hPhys, hLoc, hMint, head⟩ :=
      directoryPlacementNext nameAt relocated nonzero checked hp localRoute mintedRoute prior (by omega)
    have headAt := head
    obtain ⟨d, a, denD, denA, placed, _⟩ := headAt
    have next := prior.push lenD lenK grow denD denA placed
    obtain ⟨grow', phys', loc', mint', following⟩ :=
      ih hPhys hLoc hMint (by simp [lenD, Nat.add_assoc]) (by simp [lenK, Nat.add_assoc])
        (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using keyBound) next
    refine ⟨grow.trans grow', phys', loc', mint', ?_⟩
    intro j m read
    cases j with
    | zero =>
      cases Option.some.inj read
      simpa only [Nat.add_zero] using head.extend grow'
    | succ j =>
      have hit : tail[j]? = some m := read
      simpa only [List.map_cons, List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1]
        using following j m hit

end

section
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private def declarationKeys (blocks : List DirectoryBlockRead) : List U32 :=
  blocks.flatMap (fun b => b.placed.map (·.key))

private def displayKeys (blocks : List DirectoryBlockRead) : List U32 :=
  blocks.flatMap (fun b => b.placed.map (·.display))

private theorem declarationKeys_length (blocks : List DirectoryBlockRead) :
    (declarationKeys blocks).length = (blocks.map fun b => b.placed.length).sum := by
  induction blocks with
  | nil => rfl
  | cons head tail ih =>
    simp only [declarationKeys, List.flatMap_cons, List.length_append, List.length_map,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem displayKeys_length (blocks : List DirectoryBlockRead) :
    (displayKeys blocks).length = (declarationKeys blocks).length := by
  simp [displayKeys, declarationKeys, List.length_flatMap]

private def blockOffset (blocks : List DirectoryBlockRead) (index : Nat) : Nat :=
  (declarationKeys (blocks.take index)).length

private theorem DirectoryBlockSteps.sound {s out : parse.Input} {displays keys : List U32}
    {blocks : List DirectoryBlockRead} {rows : U32 → Option env.Decl}
    (steps : DirectoryBlockSteps s displays keys blocks out) (rep : RepPacked s rows)
    (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (align : displays.length = keys.length) (bounded : (keys ++ declarationKeys blocks).length ≤ Usize.max) :
    ArenasExtend s out ∧ RepPacked out rows ∧ LocalNameRoute out ∧ MintedNameRoute out ∧
    ∀ b block j item, blocks[b]? = some block → block.placed[j]? = some item →
      DirectoryNamePlacement out (displays ++ displayKeys blocks) (keys ++ declarationKeys blocks)
        (keys.length + blockOffset blocks b) j item := by
  induction steps with
  | nil =>
    exact ⟨.refl _, rep, localRoute, mintedRoute, fun b _ _ _ hit _ => by simp at hit⟩
  | @cons s middle out displays keys block tail start startAt placement rest ih =>
    have fits : start.val + 0 + block.placed.length ≤ Usize.max := by
      simp only [declarationKeys, List.flatMap_cons, List.length_append, List.length_map] at bounded
      omega
    obtain ⟨grow, phys, local', minted', here⟩ := directoryPlacementStepsSound placement rep localRoute mintedRoute
      (by simp [align, startAt]) (by simp [startAt]) fits (fun p prior => by omega)
    obtain ⟨grow', phys', local'', minted'', later⟩ :=
      ih phys local' minted' (by simp [align]) (by simpa [declarationKeys, List.append_assoc] using bounded)
    refine ⟨grow.trans grow', phys', local'', minted'', ?_⟩
    intro b selected j item hit memberAt
    cases b with
    | zero =>
      cases Option.some.inj hit
      have head := here j item memberAt
      have head' := head.extend (ds := displayKeys tail) (ks := declarationKeys tail) grow'
      simpa only [declarationKeys, displayKeys, List.flatMap_cons, List.append_assoc,
        blockOffset, List.take_zero, List.flatMap_nil, List.length_nil, Nat.add_zero, Nat.zero_add, startAt] using head'
    | succ b =>
      have laterAt : tail[b]? = some selected := hit
      have result := later b selected j item laterAt memberAt
      simpa only [declarationKeys, displayKeys, List.flatMap_cons, List.append_assoc,
        List.length_append, List.length_map, blockOffset, List.take_succ_cons, Nat.add_assoc] using result

private theorem RepViews.localNameRoute {s : parse.Input} {k : Model.KM} {rows : U32 → Option env.Decl}
    (views : RepViews s k rows) : LocalNameRoute s := by
  intro n h get
  obtain ⟨bounded, route, _⟩ := views.displayRouting.2.1 n h get
  rcases route with rfl | copy | minted
  · exact ⟨bounded, bounded, fun d den => ⟨d, den, .same d⟩⟩
  · obtain ⟨hBound, nBound, a, d, denA, denD, p⟩ := views.displayRouting.1 h n copy
    exact ⟨nBound, hBound, fun nm den => ⟨a, denA, DenotesName.functional denD den ▸ p⟩⟩
  · obtain ⟨hBound, nBound, a, d, denA, denD, p⟩ := views.displayRouting.2.2.1 h n minted
    exact ⟨nBound, hBound, fun nm den => ⟨a, denA, DenotesName.functional denD den ▸ p⟩⟩

private theorem DirectoryMembersAligned.offset_record {blocks : List DirectoryBlockRead}
    (aligned : DirectoryMembersAligned blocks) (i : Nat) :
    blockOffset blocks i = (((blocks.map DirectoryBlockRead.record).take i).map (·.members.length)).sum := by
  unfold blockOffset
  rw [declarationKeys_length, ← List.map_take, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b mem
  simpa only [List.length_map, DirectoryBlockRead.record, Function.comp_apply] using
    congrArg List.length (aligned b (List.mem_of_mem_take mem)).2.2.2

/-- Directory reads keep fixed names at their actual display handles. -/
def DirectoryDisplays (s : parse.Input) (dir : parse.artifact.decls.Directory)
    (rows : parse.artifact.arena.Rows) : Prop :=
  ∀ (i : Nat) (key display : U32), rows.declarations.val[i]? = some key →
    dir.display.val[i]? = some display →
    ∃ actualNm displayNm, DenotesName s key actualNm ∧ DenotesName s display displayNm ∧
      ViewNamePlacement displayNm actualNm ∧ displayNm ≠ .anonymous ∧
      (actualNm ∈ Model.fixedNames ∨ displayNm ∈ Model.fixedNames → key = display)

private theorem directoryColumnAt {α : Type} {blocks : List DirectoryBlockRead} (collect : DirectoryBlockRead → DirectoryMemberRead → α)
    {b j : Nat} {blk : DirectoryBlockRead} {item : DirectoryMemberRead}
    (atBlock : blocks[b]? = some blk) (atRow : blk.placed[j]? = some item) :
    (blocks.flatMap (fun x => x.placed.map (collect x)))[blockOffset blocks b + j]? = some (collect blk item) := by
  induction b generalizing blocks with
  | zero =>
    cases blocks with
    | nil => cases atBlock
    | cons head tail =>
      cases Option.some.inj atBlock
      simp only [blockOffset, List.take_zero, declarationKeys, List.flatMap_nil, List.length_nil,
        Nat.zero_add, List.flatMap_cons]
      exact keepGetAfterAppend (by simp only [List.getElem?_map, atRow, Option.map_some])
  | succ b ih =>
    cases blocks with
    | nil => cases atBlock
    | cons head tail =>
      have tailAt : tail[b]? = some blk := atBlock
      simp only [blockOffset, List.take_succ_cons, declarationKeys, List.flatMap_cons,
        List.length_append, List.length_map, Nat.add_assoc]
      rw [List.getElem?_append_right (by simp)]
      simpa [blockOffset, declarationKeys] using ih (blocks := tail) tailAt

private theorem directoryMemberAt {blocks : List DirectoryBlockRead}
    (aligned : DirectoryMembersAligned blocks) {blk : DirectoryBlockRead} (inBlocks : blk ∈ blocks) {j : Nat} {dm : ModuleWire.DirMember}
    (hit : blk.members[j]? = some dm) : ∃ item, blk.placed[j]? = some item ∧ item.wire = dm := by
  have wire := (aligned blk inBlocks).2.2.2
  rw [← wire, List.getElem?_map] at hit
  cases found : blk.placed[j]? with
  | none => simp [found] at hit
  | some item => exact ⟨item, rfl, Option.some.inj (by simpa only [found, Option.map_some] using hit)⟩

private theorem directoryBlockAt_of_columns {blocks : List DirectoryBlockRead}
    {dir : parse.artifact.decls.Directory} {rows result : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {b : Nat} {blk : DirectoryBlockRead}
    (ordered : blocks.map (fun block => block.ordinal.val) = List.range' 1 blocks.length)
    (aligned : DirectoryMembersAligned blocks)
    (columns : DirectoryColumns emptyDirectory dir rows result blocks)
    (fields : ∀ block ∈ blocks, ∀ member ∈ block.placed, DirectoryMemberFields rows imported member)
    (bAt : blocks[b]? = some blk) :
    DirectoryBlockAt dir b (blockOffset blocks b) (b + 1) rows imported blk.record := by
  obtain ⟨groups, sizes, decls, displays, flags, arities, ordinals, digests⟩ := columns
  have inBlocks := List.mem_of_getElem? bAt
  have orderedAt : blk.ordinal.val = b + 1 := by
    have atIdx := congrArg (fun l : List Nat => l[b]?) ordered
    rw [List.getElem?_map, bAt, Option.map_some, List.getElem?_range'] at atIdx
    · simpa [Nat.add_comm] using atIdx
    · exact (List.getElem?_eq_some_iff.mp bAt).1
  rw [← orderedAt]
  refine ⟨?_, ?_, ?_⟩
  · have formatted : blk.group = directoryGroup blk.record.group := by
      change blk.group = directoryGroup (groupView blk.group)
      cases blk.group <;> rfl
    rw [groups]
    change (blocks.map (·.group))[b]? = _
    simp only [List.getElem?_map, bAt, Option.map_some, formatted]
  · intro j bound
    have inBlock : j < blk.placed.length := by
      have len := congrArg List.length (aligned blk inBlocks).2.2.2
      simp only [DirectoryBlockRead.record, List.length_map] at len bound
      omega
    let item := blk.placed[j]
    have mAt : blk.placed[j]? = some item := List.getElem?_eq_some_iff.mpr ⟨inBlock, rfl⟩
    have idx := congrArg (fun l : List Nat => l[j]?) (aligned blk inBlocks).2.1
    have length : j < blk.size.val := by
      have lengths := congrArg List.length (aligned blk inBlocks).2.1
      simp only [List.length_map, List.length_range'] at lengths
      omega
    refine ⟨item.digest, item.member, ?_, ?_, ?_⟩
    · rw [digests]
      exact directoryColumnAt (fun _ x => (x.digest, x.member)) bAt mAt
    · apply Vector.toArray_inj.mp
      simpa only [MultiProcess.digestOfArray, DirectoryBlockRead.record, Array.toArray_toList] using
        congrArg List.toArray ((aligned blk inBlocks).2.2.1 item (List.mem_of_getElem? mAt))
    · rw [List.getElem?_map, mAt, Option.map_some, List.getElem?_range'] at idx
      · simpa using idx
      · exact length
  · intro j dm jAt
    obtain ⟨item, mAt, eq⟩ := directoryMemberAt aligned inBlocks jAt
    obtain ⟨generated, arity, ref, same, resolved⟩ := fields blk inBlocks item (List.mem_of_getElem? mAt)
    rw [eq] at generated arity same
    refine ⟨ref, item.display, blk.ordinal, item.arity, ?_, ?_, resolved, ?_, ?_, ?_, rfl, ?_, arity.symm⟩
    · rw [same]
      exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
    · rw [same]
      exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
    · rw [displays]
      exact directoryColumnAt (fun _ x => x.display) bAt mAt
    · rw [generated, flags]
      exact directoryColumnAt (fun _ x => x.generated) bAt mAt
    · rw [ordinals]
      exact directoryColumnAt (fun b _ => b.ordinal) bAt mAt
    · rw [arities]
      exact directoryColumnAt (fun _ x => x.arity) bAt mAt

private theorem readDirectoryWithNames {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {k : Model.KM}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows} {prov : parse.artifact.manifest.Provenance}
    {dir : parse.artifact.decls.Directory} {decNames : Array Model.Name}
    (hp : RepPacked s rows) (hviews : RepViews s k rows)
    (hempty : arows.declarations.val = [])
    (hnames : List.Forall₂ (DenotesName s) arows.names.val decNames.toList)
    (hcall : parse.artifact.decls.read_directory s rd imported arows prov =
      .ok (.Ok dir, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.terms = arows.terms ∧
    ∃ dirBlocks : List ModuleWire.DirBlock,
      ModuleWire.readVec 37 (ModuleWire.readDirBlock (wireProvenanceOfRaw prov))
        (MultiProcess.bytesOfU8List rd.remaining.val) =
        some (dirBlocks, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
      (∀ b blk, dirBlocks[b]? = some blk →
        DirectoryBlockAt dir b ((dirBlocks.take b).map (·.members.length)).sum (b + 1)
          arows imported blk) ∧
      dir.display.val.length = arows'.declarations.val.length ∧
      dir.generated.val.length = arows'.declarations.val.length ∧
      dir.blocks.val.length = arows'.declarations.val.length ∧
      dir.arities.val.length = arows'.declarations.val.length ∧
      dir.groups.val.length = dirBlocks.length ∧
      dir.sizes.val.length = dirBlocks.length ∧
      List.Forall₂ (fun sz blk => sz.val = blk.members.length) dir.sizes.val dirBlocks ∧
      dir.addresses.val.length = arows'.declarations.val.length ∧
      arows'.declarations.val.length = (dirBlocks.map (·.members.length)).sum ∧
      arows'.declarations.val.Nodup ∧
      (∀ h ∈ arows'.declarations.val, h.val < arenaLen s'.env.names ∧ rows h = none) ∧
      ∃ ν : Nat → Model.Name,
        (∀ i h, arows'.declarations.val[i]? = some h → DenotesName s' h (ν i)) ∧
        (∀ i j, i < arows'.declarations.val.length → j < arows'.declarations.val.length →
          ν i = ν j → i = j) ∧
        (∀ i, i < arows'.declarations.val.length →
          ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn (ν i)) ∧
        (∀ i, i < arows'.declarations.val.length → ν i ≠ .anonymous) ∧
        ((∀ blk ∈ dirBlocks, ∀ dm ∈ blk.members, (Model.lookupSelf decNames dm.display).isSome) →
          ∀ (bIdx : Nat) (blk : ModuleWire.DirBlock), dirBlocks[bIdx]? = some blk →
            let off := ((dirBlocks.take bIdx).map (·.members.length)).sum
            ∀ (j : Nat) (dm : ModuleWire.DirMember) (disp : Model.Name),
              blk.members[j]? = some dm →
              Model.lookupSelf decNames dm.display = some disp →
              ((disp ∈ Model.fixedNames → ν (off + j) = disp) ∧
               (disp ∉ Model.fixedNames → ν (off + j) ∉ Model.fixedNames)) ∧
              ∀ p, dm.parent = some p →
                p < j ∧
                ∃ (pm : ModuleWire.DirMember) (pdisp : Model.Name) (suffix : String),
                  blk.members[p]? = some pm ∧
                  Model.lookupSelf decNames pm.display = some pdisp ∧
                  disp = .str pdisp suffix ∧
                  ν (off + j) = .str (ν (off + p)) suffix) ∧
        DirectoryDisplays s' dir arows' := by
  obtain ⟨blocks, parsed, ordering, aligned, columns, nodup, fields, frame, trace⟩ :=
    directory_placement_steps hcall
  have alignedColumns := columns
  obtain ⟨groups, sizes, decls, displays, flags, arities, ordinals, digests⟩ := alignedColumns
  have decls' : arows'.declarations.val = declarationKeys blocks := by
    simpa only [declarationKeys, hempty, List.nil_append] using decls
  have displays' : dir.display.val = displayKeys blocks := displays
  have lengths : (declarationKeys blocks).length = ((blocks.map DirectoryBlockRead.record).map (·.members.length)).sum := by
    rw [declarationKeys_length, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b mem
    simpa only [List.length_map, DirectoryBlockRead.record, Function.comp_apply] using congrArg List.length (aligned b mem).2.2.2
  have bounded : (arows.declarations.val ++ declarationKeys blocks).length ≤ Usize.max := by
    rw [hempty, List.nil_append, ← decls']
    exact arows'.declarations.property
  have alignedStart : emptyDirectory.display.val.length = arows.declarations.val.length := by
    rw [hempty]
    rfl
  obtain ⟨grow, phys, _, _, place⟩ := DirectoryBlockSteps.sound trace hp hviews.localNameRoute
    hviews.displayRouting.2.2.1 alignedStart bounded
  simp only [hempty, List.nil_append, List.length_nil, Nat.zero_add, ← decls', ← displays'] at place
  let records := blocks.map DirectoryBlockRead.record
  have read : ModuleWire.readVec 37 (ModuleWire.readDirBlock (wireProvenanceOfRaw prov))
      (MultiProcess.bytesOfU8List rd.remaining.val) = some (records, MultiProcess.bytesOfU8List rd'.remaining.val) := by
    have same : provenanceView prov = wireProvenanceOfRaw prov := by cases prov <;> rfl
    simpa only [ModuleWire.reads, same, remainingBytes, MultiProcess.bytesOfU8List, records] using parsed
  have blockAt {b : Nat} {bl : ModuleWire.DirBlock} (hit : records[b]? = some bl) :
      ∃ raw, blocks[b]? = some raw ∧ raw.record = bl := by
    simp only [records, List.getElem?_map] at hit
    cases found : blocks[b]? with
    | none => simp [found] at hit
    | some raw => exact ⟨raw, rfl, Option.some.inj (by simpa only [found, Option.map_some] using hit)⟩
  have keyAt {b j : Nat} {blk : DirectoryBlockRead} {item : DirectoryMemberRead}
      (bAt : blocks[b]? = some blk) (mAt : blk.placed[j]? = some item) :
      arows'.declarations.val[blockOffset blocks b + j]? = some item.key := by
    rw [decls']
    exact directoryColumnAt (fun _ x => x.key) bAt mAt
  have dispAt {b j : Nat} {blk : DirectoryBlockRead} {item : DirectoryMemberRead}
      (bAt : blocks[b]? = some blk) (mAt : blk.placed[j]? = some item) :
      dir.display.val[blockOffset blocks b + j]? = some item.display := by
    rw [displays']
    exact directoryColumnAt (fun _ x => x.display) bAt mAt
  have denFor {blk : DirectoryBlockRead} (inBlocks : blk ∈ blocks) {item : DirectoryMemberRead}
      (inBlock : item ∈ blk.placed) {nm : Model.Name}
      (get : Model.lookupSelf decNames item.wire.display = some nm) : DenotesName s' item.display nm := by
    obtain ⟨_, _, ref, wire, resolved⟩ := fields blk inBlocks item inBlock
    rw [wire] at get
    exact localNameDenotes (hnames.imp (fun _ _ h => h.mono grow)) resolved get
  have eachKey {key : U32} (mem : key ∈ arows'.declarations.val) :
      ∃ (b j : Nat) (blk : DirectoryBlockRead) (item : DirectoryMemberRead), blocks[b]? = some blk ∧ blk.placed[j]? = some item ∧ item.key = key := by
    rw [decls', declarationKeys] at mem
    obtain ⟨blk, inBlocks, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨item, inBlock, eq⟩ := List.mem_map.mp mem
    obtain ⟨b, bAt⟩ := List.mem_iff_getElem?.mp inBlocks
    obtain ⟨j, jAt⟩ := List.mem_iff_getElem?.mp inBlock
    exact ⟨b, j, blk, item, bAt, jAt, eq⟩
  have getNames (i : Nat) : ∃ n, ∀ h, arows'.declarations.val[i]? = some h →
      DenotesName s' h n ∧ (∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn n) ∧ n ≠ .anonymous := by
    cases hit : arows'.declarations.val[i]? with
    | none => exact ⟨.anonymous, fun _ invalid => by cases invalid⟩
    | some key =>
      obtain ⟨b, j, blk, item, bAt, mAt, rfl⟩ := eachKey (List.mem_of_getElem? hit)
      obtain ⟨d, a, dd, da, placed, noCopy, fixed, nonanon, _, parents⟩ := place b blk j item bAt mAt
      exact ⟨a, fun _ atKey => by cases Option.some.inj atKey; exact ⟨da, noCopy, nonanon⟩⟩
  choose ν νAt using getNames
  have unique : arows'.declarations.val.Nodup := by rw [decls']; exact nodup
  have offset (j : Nat) := DirectoryMembersAligned.offset_record aligned j
  refine ⟨grow, phys, frame.2.2.2.2.1, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2.2,
    records, read, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, unique, ?_, ν, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b bl lookup
    obtain ⟨blk, bAt, rfl⟩ := blockAt lookup
    rw [← offset]
    exact directoryBlockAt_of_columns ordering aligned columns fields bAt
  · rw [displays', decls', displayKeys_length]
  · simp [flags, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · simp [ordinals, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · simp [arities, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · simp [groups, records, emptyDirectory]
  · simp [sizes, records, emptyDirectory]
  · rw [sizes]
    have sizesOf : ∀ blocks : List DirectoryBlockRead, DirectoryMembersAligned blocks →
        List.Forall₂ (fun sz (blk : ModuleWire.DirBlock) => sz.val = blk.members.length)
          (blocks.map (·.size)) (blocks.map DirectoryBlockRead.record)
      := by
        intro blocks h
        induction blocks with
        | nil => exact .nil
        | cons b rest ih =>
          exact .cons (h b List.mem_cons_self).1.symm
            (ih (fun raw mem => h raw (List.mem_cons_of_mem _ mem)))
    exact sizesOf blocks aligned
  · simp [digests, decls', declarationKeys, emptyDirectory, List.length_flatMap]
  · rw [decls', lengths]
  · intro h mem
    obtain ⟨b, j, blk, item, bAt, jAt, rfl⟩ := eachKey mem
    obtain ⟨d, a, dd, da, placed, fixed⟩ := place b blk j item bAt jAt
    rw [decls', declarationKeys] at mem
    have vacant := frame.1.2 item.key mem
    rw [hp.envRows.map] at vacant
    exact ⟨denotedNameIn phys.keys.keys da, Result.ok_injective vacant⟩
  · intro i h hit
    exact (νAt i h hit).1
  · intro i j ib jb same
    have hI : arows'.declarations.val[i]? = some arows'.declarations.val[i] := List.getElem?_eq_some_iff.mpr ⟨ib, rfl⟩
    have hJ : arows'.declarations.val[j]? = some arows'.declarations.val[j] := List.getElem?_eq_some_iff.mpr ⟨jb, rfl⟩
    have keyEq := DenotesName.inj phys.keys.keys ((νAt i _ hI).1) (same.symm ▸ (νAt j _ hJ).1)
    exact List.nodup_iff_eq_of_getElem_eq.mp unique _ _ ib jb keyEq
  · intro i ib
    have hI : arows'.declarations.val[i]? = some arows'.declarations.val[i] := List.getElem?_eq_some_iff.mpr ⟨ib, rfl⟩
    exact (νAt i _ hI).2.1
  · intro i ib
    have hI : arows'.declarations.val[i]? = some arows'.declarations.val[i] := List.getElem?_eq_some_iff.mpr ⟨ib, rfl⟩
    exact (νAt i _ hI).2.2
  · intro allSelf b bl lookup
    dsimp only
    intro j dm d jAt named
    obtain ⟨blk, bAt, rfl⟩ := blockAt lookup
    have inBlocks := List.mem_of_getElem? bAt
    obtain ⟨item, mAt, rfl⟩ := directoryMemberAt aligned inBlocks jAt
    rw [← offset]
    obtain ⟨rawName, actual, rawDen, actDen, placed, _, fixed, _, _, parents⟩ := place b blk j item bAt mAt
    have dEq := DenotesName.functional rawDen (denFor inBlocks (List.mem_of_getElem? mAt) named)
    have aEq := DenotesName.functional actDen (νAt _ _ (keyAt bAt mAt)).1
    subst rawName
    subst actual
    refine ⟨fixed, ?_⟩
    intro p parentAt
    obtain ⟨earlier, dh, ah, pd, pa, suffix, dAt, aAt, pdd, pda, dShape, aShape⟩ := parents p parentAt
    have pi : p < blk.placed.length := earlier.trans (List.getElem?_eq_some_iff.mp mAt).1
    let pm := blk.placed[p]
    have pmAt : blk.placed[p]? = some pm := List.getElem?_eq_some_iff.mpr ⟨pi, rfl⟩
    have pmWire : blk.members[p]? = some pm.wire := by
      rw [← (aligned blk inBlocks).2.2.2, List.getElem?_map, pmAt]
      rfl
    have rawWire : blk.record ∈ records := List.mem_map_of_mem inBlocks
    obtain ⟨disp, decoded⟩ := Option.isSome_iff_exists.mp (allSelf blk.record rawWire pm.wire (List.mem_of_getElem? pmWire))
    have sameD : pm.display = dh := Option.some.inj ((dispAt bAt pmAt).symm.trans dAt)
    have sameA : pm.key = ah := Option.some.inj ((keyAt bAt pmAt).symm.trans aAt)
    subst dh
    subst ah
    have pEq := DenotesName.functional pdd (denFor inBlocks (List.mem_of_getElem? pmAt) decoded)
    have paEq := DenotesName.functional pda (νAt _ _ (keyAt bAt pmAt)).1
    exact ⟨earlier, pm.wire, disp, suffix, pmWire, decoded, pEq ▸ dShape, paEq ▸ aShape⟩
  · intro i key display newKey newDisplay
    obtain ⟨b, j, blk, item, atBlock, atMember, rfl⟩ := eachKey (List.mem_of_getElem? newKey)
    obtain ⟨inside, atKey⟩ := List.getElem?_eq_some_iff.mp newKey
    obtain ⟨atOffset, sameKey⟩ := List.getElem?_eq_some_iff.mp (keyAt atBlock atMember)
    have index := List.nodup_iff_eq_of_getElem_eq.mp unique _ _ inside atOffset
      (atKey.trans sameKey.symm)
    rw [index] at newDisplay
    have sameDisplay := Option.some.inj (newDisplay.symm.trans (dispAt atBlock atMember))
    subst display
    obtain ⟨displayNm, actualNm, namedDisplay, namedActual, placement, _, fixed, _, displayNonanon, _⟩ :=
      place b blk j item atBlock atMember
    refine ⟨actualNm, displayNm, namedActual, namedDisplay, placement, displayNonanon, ?_⟩
    intro fixedName
    have displayFixed : displayNm ∈ Model.fixedNames := by
      rcases fixedName with actualFixed | displayFixed
      · by_contra absent
        exact fixed.2 absent actualFixed
      · exact displayFixed
    exact DenotesName.inj phys.keys.keys (fixed.1 displayFixed ▸ namedActual) namedDisplay
end

section
open Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private theorem wireRow_slots (r : parse.artifact.wire.Row) :
    (wireRow r).slot.toNat = r.slot.val ∧ (wireRow r).index.toNat = r.index.val :=
  ⟨Nat.mod_eq_of_lt (by scalar_tac), Nat.mod_eq_of_lt (by scalar_tac)⟩

private theorem wireRow_self (r : parse.artifact.wire.Row) :
    (wireRow r).slot = Model.selfSlot ↔ r.slot = parse.artifact.wire.SELF_SLOT := by
  constructor
  · intro eq
    apply UScalar.eq_of_val_eq
    have same := congrArg UInt32.toNat eq
    rw [(wireRow_slots r).1] at same
    simpa [Model.selfSlot, parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, U32.rMax] using same
  · intro eq
    apply UInt32.toNat_inj.mp
    rw [(wireRow_slots r).1, eq]
    simp [Model.selfSlot, parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, U32.rMax]

private theorem termDeclarationOperand {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {h : U32}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (hdecls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName s h (deps slot i.val))
    (operand : TermRowOperand arows imported .Declarations ref h) :
    DenotesName s h (Model.DRef.inst ν deps (Model.decodeDRef ref)) := by
  obtain ⟨physical, rfl, read⟩ := operand
  obtain ⟨slot, idx⟩ := wireRow_slots physical
  rcases resolve_fields read with ⟨self, localRows, table, atKey⟩ | ⟨other, ir, installed, atKey⟩
  · have isSelf := (wireRow_self physical).mpr self
    unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    simp only [Model.decodeDRef, isSelf, beq_self_eq_true, ↓reduceIte, Model.DRef.inst, idx]
    exact hdecls _ _ (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey)
  · have nonSelf := (wireRow_self physical).not.mpr other
    simp only [Model.decodeDRef, beq_eq_false_iff_ne.mpr nonSelf, Bool.false_eq_true, ↓reduceIte,
      Model.DRef.inst, slot, idx]
    have named := hdeps _ _ (UScalar.cast .Usize physical.index) _ installed (by simpa only [parse.artifact.InstalledRows.get] using atKey)
    rwa [cast_usize_val] at named

private theorem termChildOperand {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {h : U32}
    {terms : Array Model.STerm} {tm : Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (prior : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) arows.terms.val terms.toList)
    (operand : TermRowOperand arows imported .Terms ref h)
    (decode : Model.lookupSelf terms ref = some tm) : DenotesTerm s h (tm.inst ν deps) := by
  obtain ⟨ref, rfl, read⟩ := operand
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decode
  rcases resolve_fields read with ⟨_, localRows, table, atKey⟩ | ⟨other, _⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    exact tableDenotes prior (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey) atModel
  · exact (other self).elim


private theorem recordFree_hints {s s' : scope_backend.Storage} {index free : U32}
    (call : s.record_free_bound index free = .ok s') : s'.hints = s.hints :=
  (Layered.Terms.record_free_bound_hints call).1

private theorem binaryInline_hints {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {r : Option (Option U32) × scope_backend.Storage}
    (call : s.push_binary_inline kind binder a b = .ok r) : r.2.hints = s.hints :=
  (Layered.Terms.push_binary_inline_hints call).1

private theorem tryPushInline_hints {s : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool}
    {r : Option (Option U32) × scope_backend.Storage}
    (call : s.try_push_inline node leaf = .ok r) : r.2.hints = s.hints :=
  (Layered.Terms.try_push_inline_hints call).1

private theorem packPush_hints {s : scope_backend.Storage} {node : expr_ast.Node}
    {mt : scope_backend.Meta} {r : Option U32 × scope_backend.Storage}
    (call : s.pack_and_push node mt = .ok r) : r.2.hints = s.hints :=
  (Layered.Terms.pack_and_push_hints call).1

private theorem freeVariable_hints {s : scope_backend.Storage} {var : U32}
    {r : Option U32 × scope_backend.Storage}
    (call : s.free_variable var = .ok r) : r.2.hints = s.hints :=
  (Layered.Terms.free_variable_hints call).1

private theorem pushSlow_fresh_hints {s st : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {id : U32} (wf : TermStoreWF s)
    (call : s.push_node_slow node poly = .ok (some id, st)) :
    id.val = termLen s ∧ st.hints = s.hints := by
  unfold scope_backend.Storage.push_node_slow at call
  obtain ⟨metadata, _, call⟩ := bind_eq_ok call
  cases metadata with
  | none => cases Result.ok_injective call
  | some => exact ⟨(pack_and_push_spec wf call).2.2.2.2.1, packPush_hints call⟩

private theorem newHint {st output : scope_backend.Storage} {hash : U64} {key id : U32}
    (call : (do
      let tag ← lift (UScalar.cast .U32 hash)
      let hints ← st.hints.insert tag id
      .ok (some id, { st with hints := hints })) = Result.ok (some key, output)) :
    key = id ∧ ∃ tag, st.hints.insert tag key = .ok output.hints := by
  simp only [lift, bind_ok] at call
  obtain ⟨hints, written, call⟩ := bind_eq_ok call
  obtain ⟨same, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  cases Option.some.inj same
  exact ⟨rfl, _, written⟩

private theorem constructArtifact_hints {s s' : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32} (wf : TermStoreWF s)
    (call : s.construct_artifact node poly = .ok (some key, s')) :
    s'.hints = s.hints ∨ (key.val = termLen s ∧ ∃ tag, s.hints.insert tag key = .ok s'.hints) := by
  unfold scope_backend.Storage.construct_artifact scope_backend.Storage.node at call
  split at call
  · exact .inl (freeVariable_hints call)
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨valid, _, call⟩ := bind_eq_ok call
    by_cases okChildren : valid = true
    · simp only [okChildren, ↓reduceIte] at call
      obtain ⟨hash, _, call⟩ := bind_eq_ok call
      obtain ⟨found, foundAt, call⟩ := bind_eq_ok call
      cases found with
      | inr pair =>
        obtain ⟨_, _, foundAt⟩ := bind_eq_ok foundAt
        obtain ⟨hit, _, foundAt⟩ := bind_eq_ok foundAt
        cases hit with
        | none => cases Result.ok_injective foundAt
        | some =>
          cases Sum.inr.inj (Result.ok_injective foundAt)
          cases Result.ok_injective call
          exact .inl rfl
      | inl _ =>
        obtain ⟨⟨inlineResult, inline⟩, inlineAt, call⟩ := bind_eq_ok call
        obtain ⟨selected, selectedAt, call⟩ := bind_eq_ok call
        cases inlineResult with
        | none =>
          cases (try_push_inline_spec wf inlineAt : inline = s)
          obtain ⟨⟨slowResult, slow⟩, slowAt, selectedAt⟩ := bind_eq_ok selectedAt
          cases slowResult with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            obtain ⟨position, start⟩ := pushSlow_fresh_hints wf slowAt
            obtain ⟨rfl, tag, written⟩ := newHint call
            exact .inr ⟨position, tag, by rwa [start] at written⟩
        | some inlineKey =>
          cases inlineKey with
          | none =>
            cases Result.ok_injective selectedAt
            cases Result.ok_injective call
          | some id =>
            cases Result.ok_injective selectedAt
            obtain ⟨rfl, tag, written⟩ := newHint call
            have position := (try_push_inline_spec wf inlineAt).2.2.2.2.1
            have start := tryPushInline_hints inlineAt
            exact .inr ⟨position, tag, by rwa [start] at written⟩
    · simp only [Bool.eq_false_iff.mpr okChildren, Bool.false_eq_true, ↓reduceIte] at call
      cases Result.ok_injective call


private abbrev HintTable := verified_interner.Interner U32 U32

private noncomputable def hintBaseGet (m : storage.Map U32 U32) (key : U32) : Result (Option U32) :=
  storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
    (core.borrow.Borrow.Blanket U32) PairU32U32.Insts.Leap_kernelStoragePageRecord m key

private theorem hintGet_tail (m : HintTable) (key : U32) :
    Layered.Check.hintGet m key = match fmLook m.tail.contents key with
      | none => hintBaseGet m.base key
      | some found => .ok (some found) := by
  unfold Layered.Check.hintGet verified_interner.Interner.get
  rw [hashmap_get _ _ _ (f := id) (fun _ => rfl) _ lawfulEq_u32, bind_ok]
  simp only [fmLook, id_eq, lift, bind_ok, alloc.sync.Arc.deref, hintBaseGet]
  cases (m.tail.contents.entries.find? (fun p => decide (p.1 = key))) <;> rfl

private theorem hintPutGet {before after : HintTable} {key value : U32}
    (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord before key value = .ok after)
    (q : U32) :
    Layered.Check.hintGet after q = if q = key then .ok (some value) else Layered.Check.hintGet before q := by
  have tailCase (after : HintTable) (baseEq : after.base = before.base)
      (contents : after.tail.contents = before.tail.contents.put key value) :
      Layered.Check.hintGet after q = if q = key then .ok (some value) else Layered.Check.hintGet before q := by
    rw [hintGet_tail after, hintGet_tail before, baseEq, contents, fmLook_put]
    by_cases same : q = key
    · simp [same]
    · simp [same, Function.update_of_ne]
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)
  · obtain ⟨empty, measured, call⟩ := bind_eq_ok call
    split at call
    · rename_i isEmpty
      split at call
      · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)
      · obtain ⟨⟨base, back⟩, opened, call⟩ := bind_eq_ok call
        obtain ⟨rfl, related⟩ := arc_exclusive_mut_eq opened
        obtain ⟨newBase, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        have noTail : before.tail.contents.entries = [] := by
          apply List.isEmpty_iff.mp
          exact (Result.ok_injective measured).trans isEmpty
        rw [hintGet_tail, hintGet_tail before]
        simp only [fmLook, noTail, List.find?_nil, Option.map_none, related]
        simpa only [hintBaseGet, id_eq] using
          (map_get_insert _ _ _ _ _ _ _ core.clone.CloneU32 lawfulEq_u32
            (f := id) (fun _ => rfl) lawfulEq_u32 put q)
    · obtain ⟨⟨old, tail⟩, put, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact tailCase _ rfl (hashmap_insert _ _ _ lawfulEq_u32 put)

private theorem hintInsertLookup {before after : scope_backend.TermHints} {tag key : U32}
    (call : before.insert tag key = .ok after) :
    ∃ oldHead,
      Layered.Check.hintGet before.heads tag = .ok oldHead ∧
      (∀ q, Layered.Check.hintGet after.heads q =
        if q = tag then .ok (some key) else Layered.Check.hintGet before.heads q) ∧
      (∀ q, Layered.Check.hintGet after.previous q =
        if q = key ∧ oldHead.isSome then .ok oldHead else Layered.Check.hintGet before.previous q) ∧
      after.packed = before.packed ∧
      after.heads.leases = before.heads.leases ∧ after.previous.leases = before.previous.leases := by
  have leases {before after : HintTable} {k v : U32}
      (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
        PairU32U32.Insts.Leap_kernelStoragePageRecord before k v = .ok after) :
      after.leases = before.leases := by
    unfold verified_interner.Interner.insert at call
    split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          rfl
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          rfl
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
  unfold scope_backend.TermHints.insert at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨head, read, call⟩ := bind_eq_ok call
  cases head with
  | none =>
    obtain ⟨heads, put, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨none, read, hintPutGet put, fun _ => by simp, rfl, leases put, rfl⟩
  | some old =>
    obtain ⟨previous, putPrev, call⟩ := bind_eq_ok call
    obtain ⟨heads, putHeads, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    refine ⟨some old, read, hintPutGet putHeads, ?_, rfl, leases putHeads, leases putPrev⟩
    intro q
    simpa only [Option.isSome_some, and_true] using hintPutGet putPrev q


private theorem hintChains_after_insert {before after : scope_backend.Storage} {tag key : U32}
    {oldHead : Option U32} (prior : Layered.Check.HintChainsOK before)
    (fresh : termLen before = key.val) (inserted : key.val < termLen after)
    (grow : termLen before ≤ termLen after)
    (headAt : Layered.Check.hintGet before.hints.heads tag = .ok oldHead)
    (heads : ∀ q, Layered.Check.hintGet after.hints.heads q =
      if q = tag then .ok (some key) else Layered.Check.hintGet before.hints.heads q)
    (previous : ∀ q, Layered.Check.hintGet after.hints.previous q =
      if q = key ∧ oldHead.isSome then .ok oldHead else Layered.Check.hintGet before.hints.previous q) :
    Layered.Check.HintChainsOK after := by
  have headCases : ∀ q n, Layered.Check.hintGet after.hints.heads q = .ok (some n) →
      (q = tag ∧ n = key) ∨ (q ≠ tag ∧ Layered.Check.hintGet before.hints.heads q = .ok (some n)) := by
    intro q n read
    rw [heads] at read
    by_cases same : q = tag
    · simp only [same, ↓reduceIte] at read
      exact .inl ⟨same, (Option.some.inj (Result.ok_injective read)).symm⟩
    · exact .inr ⟨same, by simpa only [same, ↓reduceIte] using read⟩
  have previousCases : ∀ q n, Layered.Check.hintGet after.hints.previous q = .ok (some n) →
      (q = key ∧ oldHead = some n) ∨ Layered.Check.hintGet before.hints.previous q = .ok (some n) := by
    intro q n read
    rw [previous] at read
    split at read
    · rename_i wrote
      exact .inl ⟨wrote.1, Result.ok_injective read⟩
    · exact .inr read
  have oldHeadSmall {n : U32} (found : oldHead = some n) : n.val < key.val := by
    rw [← fresh]
    exact prior.headsIn tag n (headAt.trans (congrArg Result.ok found))
  have oldPreviousSmall {q n : U32} (found : Layered.Check.hintGet before.hints.previous q = .ok (some n)) :
      n.val < key.val :=
    (prior.prevDown q n found).trans (fresh ▸ prior.prevKeysIn q n found)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q n read
    rcases headCases q n read with ⟨_, rfl⟩ | ⟨_, old⟩
    · exact inserted
    · exact (prior.headsIn q n old).trans_le grow
  · intro q n read
    rcases previousCases q n read with ⟨rfl, written⟩ | old
    · exact oldHeadSmall written
    · exact prior.prevDown q n old
  · intro q n read
    rcases previousCases q n read with ⟨rfl, _⟩ | old
    · exact inserted
    · exact (prior.prevKeysIn q n old).trans_le grow
  · intro q q' n read read'
    rcases previousCases q n read with ⟨rfl, wrote⟩ | old <;>
      rcases previousCases q' n read' with ⟨rfl, wrote'⟩ | old'
    · rfl
    · exact (prior.headNotPrev tag n q' (headAt.trans (congrArg Result.ok wrote)) old').elim
    · exact (prior.headNotPrev tag n q (headAt.trans (congrArg Result.ok wrote')) old).elim
    · exact prior.prevInj q q' n old old'
  · intro q h n newHead newPrev
    rcases headCases q h newHead with ⟨rfl, rfl⟩ | ⟨other, oldHeadAt⟩ <;>
      rcases previousCases n h newPrev with ⟨rfl, wrote⟩ | oldPrev
    · exact (Nat.lt_irrefl _ (oldHeadSmall wrote))
    · exact (Nat.lt_irrefl _ (oldPreviousSmall oldPrev))
    · exact other (prior.headsInj q tag h oldHeadAt (headAt.trans (congrArg Result.ok wrote)))
    · exact prior.headNotPrev q h n oldHeadAt oldPrev
  · intro q q' n read read'
    rcases headCases q n read with ⟨rfl, rfl⟩ | ⟨_, old⟩ <;>
      rcases headCases q' n read' with ⟨rfl, same⟩ | ⟨_, old'⟩
    · rfl
    · have bound := prior.headsIn q' _ old'
      omega
    · subst n
      exact (Nat.lt_irrefl _ (fresh ▸ prior.headsIn q key old)).elim
    · exact prior.headsInj q q' n old old'


private theorem hintInterner_flat {before after : HintTable} {k v : U32}
    (call : verified_interner.Interner.insert U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32
      PairU32U32.Insts.Leap_kernelStoragePageRecord before k v = .ok after) :
    after.base.flat = before.base.flat := by
  unfold verified_interner.Interner.insert at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        rfl
      · obtain ⟨⟨base, back⟩, opened, call⟩ := bind_eq_ok call
        obtain ⟨rfl, related⟩ := arc_exclusive_mut_eq opened
        obtain ⟨_, put, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        simp only [related]
        exact map_insert_flat put
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl

private theorem hintInsert_flats {before after : scope_backend.TermHints} {tag key : U32}
    (call : before.insert tag key = .ok after) :
    after.heads.base.flat = before.heads.base.flat ∧ after.previous.base.flat = before.previous.base.flat := by
  unfold scope_backend.TermHints.insert at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨head, _, call⟩ := bind_eq_ok call
  cases head with
  | none =>
    obtain ⟨_, inserted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨hintInterner_flat inserted, rfl⟩
  | some old =>
    obtain ⟨_, insertedPrev, call⟩ := bind_eq_ok call
    obtain ⟨_, insertedHead, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨hintInterner_flat insertedHead, hintInterner_flat insertedPrev⟩

private theorem constructArtifact_hintChains {s sc : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {key : U32}
    (wf : TermStoreWF s) (prior : Layered.Check.HintChainsOK s)
    (headsFlat : s.hints.heads.base.flat = none) (prevFlat : s.hints.previous.base.flat = none)
    (call : s.construct_artifact node poly = .ok (some key, sc)) :
    Layered.Check.HintChainsOK sc ∧ sc.hints.heads.base.flat = none ∧ sc.hints.previous.base.flat = none := by
  have nodeSpec := storage_node_spec wf (show s.node node poly true = _ from call)
  have wf' := nodeSpec.1
  have grow := arenaLen_le_of_extends wf.packed wf'.packed nodeSpec.2.1.packed
  rcases constructArtifact_hints wf call with same | ⟨fresh, tag, inserted⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, same.symm ▸ headsFlat, same.symm ▸ prevFlat⟩
    · intro k n read
      exact Nat.lt_of_lt_of_le (prior.headsIn k n (by rwa [same] at read)) grow
    · simpa only [same] using prior.prevDown
    · intro n p read
      exact Nat.lt_of_lt_of_le (prior.prevKeysIn n p (by rwa [same] at read)) grow
    · simpa only [same] using prior.prevInj
    · simpa only [same] using prior.headNotPrev
    · simpa only [same] using prior.headsInj
  · obtain ⟨head, atHead, heads, prev, _⟩ := hintInsertLookup inserted
    obtain ⟨headsBase, prevBase⟩ := hintInsert_flats inserted
    have headsNone := headsBase.trans headsFlat
    have prevNone := prevBase.trans prevFlat
    obtain ⟨stored, atKey, _⟩ := nodeSpec.2.2.1
    have bound := termCell_some_lt wf'.packed atKey
    exact ⟨hintChains_after_insert prior fresh.symm bound grow atHead heads prev,
      headsNone, prevNone⟩


private theorem arenaCell_before_extension {α : Type} [ArenaRecord α]
    {a b : verified_arena.Arena α} (hw : ArenaWF a) (grow : ArenaExtends a b)
    {i : Nat} {x : α} (inside : i < arenaLen a) (read : arenaCell b i = some x) :
    arenaCell a i = some x := by
  obtain ⟨y, original⟩ := hw.cells i inside
  have same := Option.some.inj ((grow i y original).symm.trans read)
  exact same ▸ original

private theorem artifactBaseCoherence {s : parse.Input} {sc : scope_backend.Storage}
    {img : Option (alloc.sync.Arc flat.Image)}
    (prior : SingleBaseImage s img) (witness : ∀ i, img = some i → ExtendingBaseOK s i)
    (hw : TermStoreWF s.t.scope) (hw' : TermStoreWF sc) (grow : TermArenasExtend s.t.scope sc)
    (packed : sc.packed.base = s.t.scope.packed.base) (extra : sc.extra.base = s.t.scope.extra.base)
    (levelArgs : sc.level_args.base = s.t.scope.level_args.base)
    (wideMasks : sc.wide_masks.base = s.t.scope.wide_masks.base)
    (nats : sc.nats.base = s.t.scope.nats.base) (strs : sc.strs.base = s.t.scope.strs.base)
    (freeBounds : sc.free_bounds.base = s.t.scope.free_bounds.base)
    (hints : sc.hints.packed = s.t.scope.hints.packed) :
    let s' := { s with t := { s.t with scope := sc } }
    SingleBaseImage s' img ∧ ∀ i, img = some i → ExtendingBaseOK s' i := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [SingleBaseImage, packed, extra, levelArgs, wideMasks, nats, strs, freeBounds, hints] using prior
  · intro img' eq
    obtain ⟨old⟩ := witness img' eq
    refine ⟨{
      all := old.all
      baseFmt := old.baseFmt
      baseDir := old.baseDir
      baseV := old.baseV
      loaded := old.loaded
      decoded := old.decoded
      derived := old.derived
      tables := old.tables
      packedLe := old.packedLe.trans (arenaLen_le_of_extends hw.packed hw'.packed grow.packed)
      extraLe := old.extraLe.trans (arenaLen_le_of_extends hw.extra hw'.extra grow.extra)
      levelArgsLe := old.levelArgsLe.trans (arenaLen_le_of_extends hw.level_args hw'.level_args grow.level_args)
      wideMasksLe := old.wideMasksLe.trans (arenaLen_le_of_extends hw.wide_masks hw'.wide_masks grow.wide_masks)
      natsLe := old.natsLe.trans (arenaLen_le_of_extends hw.nats hw'.nats grow.nats)
      strsLe := old.strsLe.trans (arenaLen_le_of_extends hw.strs hw'.strs grow.strs)
      levelsLe := old.levelsLe
      namesLe := old.namesLe
      prefixKeys := old.prefixKeys
      prefixDisplay := old.prefixDisplay
      prefixLevels := old.prefixLevels
      prefixNodes := ?_
      prefixPacked := ?_
      prefixExtra := ?_
      prefixLevelArgs := ?_
      prefixWideMasks := ?_
      prefixNats := ?_
      prefixStrs := ?_
      declsFlat := old.declsFlat }⟩
    · intro i inImage
      obtain ⟨nd, read, equal⟩ := Option.bind_eq_some_iff.mp (old.prefixNodes i inImage)
      change (termCell sc i).bind Leap.Image.nodeView = _
      rw [grow.cells i nd read]
      exact equal
    · intro i bound p raw read bits
      exact old.prefixPacked i bound p raw
        (arenaCell_before_extension hw.packed grow.packed (bound.trans_le old.packedLe) read) bits
    · intro i bound p read
      exact old.prefixExtra i bound p
        (arenaCell_before_extension hw.extra grow.extra (bound.trans_le old.extraLe) read)
    · intro i bound p read
      exact old.prefixLevelArgs i bound p
        (arenaCell_before_extension hw.level_args grow.level_args (bound.trans_le old.levelArgsLe) read)
    · intro i bound p read
      exact old.prefixWideMasks i bound p
        (arenaCell_before_extension hw.wide_masks grow.wide_masks (bound.trans_le old.wideMasksLe) read)
    · intro i bound p read
      exact old.prefixNats i bound p
        (arenaCell_before_extension hw.nats grow.nats (bound.trans_le old.natsLe) read)
    · intro i bound p read
      exact old.prefixStrs i bound p
        (arenaCell_before_extension hw.strs grow.strs (bound.trans_le old.strsLe) read)

private theorem artifactPackedFrame {s : parse.Input} {sc : scope_backend.Storage} {rows : U32 → Option env.Decl}
    {nd : expr_ast.Node} {poly : Bool} {key : U32} (prior : RepPacked s rows)
    (names : NodeNamesIn (arenaLen s.env.names) nd)
    (live : NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) nd)
    (closed : poly = false → NodeLevelsOK (LevelClosedA (arenaCell s.t.u.levels)) nd)
    (call : scope_backend.Storage.construct_artifact s.t.scope nd poly = .ok (some key, sc))
    (backing : TermsBackingKept s.t { s.t with scope := sc })
    (packed : sc.packed.base = s.t.scope.packed.base) (extra : sc.extra.base = s.t.scope.extra.base)
    (levelArgs : sc.level_args.base = s.t.scope.level_args.base)
    (wideMasks : sc.wide_masks.base = s.t.scope.wide_masks.base)
    (nats : sc.nats.base = s.t.scope.nats.base) (strs : sc.strs.base = s.t.scope.strs.base)
    (freeBounds : sc.free_bounds.base = s.t.scope.free_bounds.base)
    (strsUtf8 : ∀ i (str : alloc.sync.Arc String), arenaCell sc.strs i = some str →
      ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
        alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
        alloc.string.String.from_utf8 v = .ok (.Ok str))
    (hintChains : Layered.Check.HintChainsOK sc)
    (hintBases : sc.hints.heads.base.flat = none ∧ sc.hints.previous.base.flat = none) :
    let s' := { s with t := { s.t with scope := sc } }
    ArenasExtend s s' ∧ RepPacked s' rows := by
  dsimp only
  have hw := prior.terms.phys.store.terms.store
  have hLevels := prior.terms.phys.levels
  obtain ⟨afterStore, termGrow⟩ := storage_node_store_ok prior.terms.phys.store closed live call
  have nodeSpec := storage_node_spec hw (show s.t.scope.node nd poly true = _ from call)
  have nextWF := afterStore.terms.store
  have pfx : TermsPrefix s.t { s.t with scope := sc } := by
    refine ⟨arenaVals_prefix_of_extends hw.packed nextWF.packed termGrow.packed,
      arenaVals_prefix_of_extends hw.extra nextWF.extra termGrow.extra,
      arenaVals_prefix_of_extends hw.level_args nextWF.level_args termGrow.level_args,
      arenaVals_prefix_of_extends hw.wide_masks nextWF.wide_masks termGrow.wide_masks,
      arenaVals_prefix_of_extends hw.nats nextWF.nats termGrow.nats,
      arenaVals_prefix_of_extends hw.strs nextWF.strs termGrow.strs, List.prefix_refl _⟩
  have shape : ScopeOnly s.t { s.t with scope := sc } := by
    repeat' constructor
  have inst := prior.terms.phys.inst.scope_grow shape termGrow
  have phys : TermsPhysOK { s.t with scope := sc } := ⟨afterStore, hLevels, inst⟩
  have termNames : TermNamesIn { s.t with scope := sc } s.env.names :=
    ⟨prior.termNames.levels, node_push_names_ph prior.terms.phys.store nodeSpec prior.termNames.nodes names⟩
  have arenas : ArenasExtend s { s with t := { s.t with scope := sc } } :=
    ⟨pfx, (ArenasExtend.refl s).2.1, termGrow, .refl _, .refl _, .refl _⟩
  have hintsAt := backing
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hints, _⟩ := hintsAt
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  refine ⟨arenas, { prior with
    terms := { prior.terms with phys := phys, strsUtf8 := strsUtf8 }
    bounded := { prior.bounded with
      packed := nextWF.packed.bounded
      extra := nextWF.extra.bounded
      levelArgs := nextWF.level_args.bounded
      wideMasks := nextWF.wide_masks.bounded
      nats := nextWF.nats.bounded
      strs := nextWF.strs.bounded
      freeBounds := nextWF.free_bounds.bounded }
    termNames := termNames
    envHandles := envHandlesIn_mono_terms hw nextWF hLevels.mem hLevels.mem prior.envHandles pfx
    unleased := prior.unleased.of_backing (by unfold EnvBackingKept; repeat' constructor) backing
    packedNodesBase := packed.symm ▸ prior.packedNodesBase
    extraBase := extra.symm ▸ prior.extraBase
    levelArgsBase := levelArgs.symm ▸ prior.levelArgsBase
    wideMasksBase := wideMasks.symm ▸ prior.wideMasksBase
    natsBase := nats.symm ▸ prior.natsBase
    strsBase := strs.symm ▸ prior.strsBase
    freeBoundsBase := freeBounds.symm ▸ prior.freeBoundsBase
    baseCoherence := ⟨img, artifactBaseCoherence paired base hw nextWF termGrow
      packed extra levelArgs wideMasks nats strs freeBounds hints⟩
    hintsOK := ?_
    hintChains := hintChains
    hintBasesUnpacked := hintBases }⟩
  intro hi linked
  obtain ⟨bound, names, count⟩ := prior.hintsOK hi (hints.symm.trans linked)
  exact ⟨Nat.le_trans bound (arenaLen_le_of_extends hw.packed nextWF.packed termGrow.packed), names, count⟩

private theorem artifactImportFrame {s : parse.Input} {sc : scope_backend.Storage}
    {a : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {rows : U32 → Option env.Decl} {rec : ModuleWire.TermRec} {node : expr_ast.Node}
    {poly : Bool} {key : U32}
    (prior : RepPacked s rows) (operand : TermNodeAt a imports rec node)
    (names : NodeNamesIn (arenaLen s.env.names) node)
    (live : NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) node)
    (closed : poly = false → NodeLevelsOK (LevelClosedA (arenaCell s.t.u.levels)) node)
    (call : s.t.scope.construct_artifact node poly = .ok (some key, sc)) :
    ArenasExtend s { s with t := { s.t with scope := sc } } ∧
      RepPacked { s with t := { s.t with scope := sc } } rows := by
  have wf := prior.terms.phys.store.terms.store
  obtain ⟨chains, heads, prev⟩ :=
    constructArtifact_hintChains wf prior.hintChains prior.hintBasesUnpacked.1 prior.hintBasesUnpacked.2 call
  obtain ⟨backing, packed, extra, levelArgs, wideMasks, nats, strs, freeBounds⟩ :=
    construct_artifact_backing call
  obtain ⟨grows, after⟩ := artifactPackedFrame prior names live closed call backing
    packed extra levelArgs wideMasks nats strs freeBounds
    (operand.construct_strs_utf8 wf prior.terms.strsUtf8 call) chains ⟨heads, prev⟩
  exact ⟨grows, after⟩

private def ImportedDeclBounds (s : parse.Input) (imports : Slice parse.artifact.InstalledRows) : Prop :=
  ∀ (slot : Nat) (entry : parse.artifact.InstalledRows) (index : Usize) (key : U32),
    imports.val[slot]? = some entry → entry.declaration index = .ok (some key) → key.val < arenaLen s.env.names

private def LocalDeclBounds (s : parse.Input) (rows : parse.artifact.arena.Rows) : Prop :=
  ∀ key ∈ rows.declarations.val, key.val < arenaLen s.env.names

private theorem replayDeclOperandBound {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {key : U32}
    (names : LocalDeclBounds s arows) (imported : ImportedDeclBounds s imports)
    (read : TermRowOperand arows imports .Declarations ref key) :
    key.val < arenaLen s.env.names := by
  obtain ⟨ref, rfl, selected⟩ := read
  rcases resolve_fields selected with ⟨_, values, table, atKey⟩ | ⟨_, entry, found, atKey⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    apply names key
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using List.mem_of_getElem? atKey
  · exact imported _ _ _ _ found (by simpa only [parse.artifact.InstalledRows.get, bind_ok] using atKey)

private theorem replayTermNames {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : ModuleWire.TermRec} {node : expr_ast.Node}
    (decls : LocalDeclBounds s arows) (imported : ImportedDeclBounds s imports)
    (operand : TermNodeAt arows imports rec node) : NodeNamesIn (arenaLen s.env.names) node := by
  cases rec <;> cases node
  all_goals try (first | exact operand.elim | exact True.intro)
  all_goals exact replayDeclOperandBound decls imported operand.1

private theorem ReplayTermBacking.of_parts {t t' : term.Terms}
    (kept : TermsBackingKept t t') (bases : replayArenaBases t' = replayArenaBases t)
    (map : t'.u.map.base.flat = t.u.map.base.flat) :
    ReplayTermBacking t t' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hints, baseLen, _, _, _, _, _⟩ := kept
  exact ⟨bases, map, hints, baseLen⟩

private theorem TermRowsRead.backing
    {imports s rd arows needs literals records s' rd' arows' needs' literals'}
    (trace : TermRowsRead imports s rd arows needs literals records s' rd' arows' needs' literals') :
    ReplayTermBacking s.t s'.t := by
  induction trace with
  | nil => exact .refl _
  | cons _ _ _ intern _ _ _ ih =>
    obtain ⟨kept, p, e, l, w, n, st, f⟩ := construct_artifact_backing intern
    have step := ReplayTermBacking.of_parts kept (by simp only [replayArenaBases, p, e, l, w, n, st, f]) rfl
    exact step.trans ih

private theorem TermRowsRead.replayPacked {imports s rd arows needs literals records s' rd' arows' needs' literals'}
    (trace : TermRowsRead imports s rd arows needs literals records s' rd' arows' needs' literals')
    {rows : U32 → Option env.Decl} (hp : RepPacked s rows)
    (levels : UniverseOperandsOK s.t.u.levels arows imports)
    (decls : LocalDeclBounds s arows) (imported : ImportedDeclBounds s imports)
    (bounds : ∀ id ∈ arows.terms.val, id.val < termLen s.t.scope) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ s' = { s with t := s'.t } ∧
      arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
      arows'.level_parameters = arows.level_parameters ∧ arows'.declarations = arows.declarations ∧
      (∀ id ∈ arows'.terms.val, id.val < termLen s'.t.scope) := by
  induction trace with
  | nil => exact ⟨.refl _, hp, rfl, rfl, rfl, rfl, rfl, bounds⟩
  | @cons s rd arows needs literals nextLits after need poly node rec scope key
      termRows nextNeeds rest s' rd' arows' needs' literals' wire operands leaf call assign needPush restTrace ih =>
    obtain ⟨live, closed⟩ := termLeafWireChecked leaf levels
    have nameBounds := replayTermNames decls imported operands
    obtain ⟨grow, packed⟩ := artifactImportFrame hp operands nameBounds live closed call
    let mid : parse.Input := { s with t := { s.t with scope := scope } }
    have wf := hp.terms.phys.store.terms.store
    have wf' := packed.terms.phys.store.terms.store
    have fact := storage_node_spec wf (show s.t.scope.node node poly true = _ from call)
    obtain ⟨stored, atKey, _⟩ := fact.2.2.1
    have termRowsBounds : ∀ id ∈ termRows.val, id.val < termLen mid.t.scope := by
      intro id included
      rw [Leap.Refinement.Models.vec_push_val assign, List.mem_append] at included
      rcases included with old | new
      · exact (bounds id old).trans_le (arenaLen_le_of_extends wf.packed wf'.packed grow.2.2.1.packed)
      · obtain rfl := List.mem_singleton.mp new
        exact termCell_some_lt wf'.packed atKey
    have nextLevels : UniverseOperandsOK mid.t.u.levels { arows with terms := termRows } imports := by
      intro ref level params found
      exact levels ref level params (by simpa only [LevelRowAt, parse.artifact.arena.Rows.level] using found)
    obtain ⟨later, physical, shape, names, levelCol, flagCol, declCol, termBound⟩ :=
      ih packed nextLevels decls imported termRowsBounds
    exact ⟨grow.trans later, physical, shape, names, levelCol, flagCol, declCol, termBound⟩

private theorem replayTermsPrefixPacked {s s' : parse.Input} {imported : Slice parse.artifact.InstalledRows}
    {rd rd' : parse.artifact.wire.Reader} {arows arows' : parse.artifact.arena.Rows}
    {blocks : Slice U32} {arities : Slice Usize}
    {status : core.result.Result (alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs)
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl} (hp : RepPacked s rows)
    (levels : UniverseOperandsOK s.t.u.levels arows imported)
    (decls : LocalDeclBounds s arows) (deps : ImportedDeclBounds s imported)
    (bounds : ∀ id ∈ arows.terms.val, id.val < termLen s.t.scope)
    (call : parse.artifact.arena.read_terms s rd imported arows blocks arities =
      .ok (status, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ s' = { s with t := s'.t } ∧
      arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
      arows'.level_parameters = arows.level_parameters ∧ arows'.declarations = arows.declarations ∧
      (∀ id ∈ arows'.terms.val, id.val < termLen s'.t.scope) ∧
      ReplayTermBacking s.t s'.t := by
  obtain ⟨_, _, _, processed, _, _, _, trace, stop⟩ := read_terms_prefix call
  obtain ⟨grow, packed, shape, nameCol, levelCol, flagCol, declCol, termBound⟩ :=
    TermRowsRead.replayPacked trace hp levels decls deps bounds
  have same := stop.eq_of_wf packed.terms.phys.store.terms.store
  subst s'
  exact ⟨grow, packed, shape, nameCol, levelCol, flagCol, declCol, termBound, TermRowsRead.backing trace⟩


private def decodeTermRecord (levels : Array Model.ULevel) (terms : Array Model.STerm) :
    ModuleWire.TermRec → Option Model.STerm
  | .bound i => some (.bound i)
  | .sort l => return .sort (← Model.lookupSelf levels l)
  | .const d ls => return .const (Model.decodeDRef d) (← ls.mapM (Model.lookupSelf levels))
  | .app f a => return .app (← Model.lookupSelf terms f) (← Model.lookupSelf terms a)
  | .lam t b => return .lam (← Model.lookupSelf terms t) (← Model.lookupSelf terms b)
  | .pi t b => return .pi (← Model.lookupSelf terms t) (← Model.lookupSelf terms b)
  | .letE t v b => return .letE (← Model.lookupSelf terms t) (← Model.lookupSelf terms v) (← Model.lookupSelf terms b)
  | .proj o f a => return .proj (Model.decodeDRef o) f (← Model.lookupSelf terms a)
  | .natLit words => some (.natLit (Model.bigUintVal words))
  | .strLit text => some (.strLit text)

private def decodeTermsFrom (levels : Array Model.ULevel) (terms : Array Model.STerm)
    (recs : List ModuleWire.TermRec) : Option (Array Model.STerm) :=
  recs.foldlM (init := terms) fun acc rec => do
    let tm ← decodeTermRecord levels acc rec
    some (acc.push tm)

private theorem decodeTermsFrom_empty (levels : Array Model.ULevel) (recs : List ModuleWire.TermRec) :
    decodeTermsFrom levels #[] recs = Model.decodeTermTable levels recs := by
  unfold decodeTermsFrom Model.decodeTermTable
  congr 1
  funext acc rec
  cases rec <;> simp [decodeTermRecord, Bind.bind, Option.bind_assoc]

private theorem termLevelOperands {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {levels : Array Model.ULevel}
    (prior : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (operands : List LevelOperand) (us : List Model.ULevel)
    (reads : ∀ op ∈ operands, LevelRowAt arows imported op.1 op.2.1 op.2.2)
    (decode : (operands.map (wireRow ∘ Prod.fst)).mapM (Model.lookupSelf levels) = some us) :
    List.Forall₂ (DenotesLevel s) (operands.map (·.2.1)) us ∧
    ∀ op ∈ operands, UniverseRowOK s.t.u.levels op.2.1 op.2.2 := by
  induction operands generalizing us with
  | nil =>
    cases Option.some.inj decode
    exact ⟨.nil, by simp⟩
  | cons op rest ih =>
    simp only [List.map_cons, List.mapM_cons, Function.comp_apply] at decode
    obtain ⟨u, model, after⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨tail, tailAt, equal⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj equal
    obtain ⟨den, flag⟩ := localLevelDenotes prior flags (reads op List.mem_cons_self) model
    obtain ⟨tailDen, allFlags⟩ := ih tail (fun p mem => reads p (List.mem_cons_of_mem _ mem)) tailAt
    refine ⟨.cons den tailDen, ?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact flag
    · exact allFlags p mem

private theorem termRecordLevels {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {levels : Array Model.ULevel} {terms : Array Model.STerm}
    {poly : Bool} {rec : ModuleWire.TermRec} {node : expr_ast.Node} {tm : Model.STerm}
    (prior : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (leaf : TermLeafOnWire arows imported poly rec node) (operands : TermNodeAt arows imported rec node)
    (decode : decodeTermRecord levels terms rec = some tm) :
    NodeLevelsOK (fun l => l.val < arenaLen s.t.u.levels) node ∧
      (poly = false → NodeLevelsOK (LevelClosedA (arenaCell s.t.u.levels)) node) := by
  cases rec <;> cases node
  all_goals try (first | exact operands.elim | exact ⟨True.intro, fun _ => True.intro⟩)
  case sort.Sort =>
    obtain ⟨ref, rfl, read⟩ := leaf
    obtain ⟨u, found, _⟩ := Option.bind_eq_some_iff.mp decode
    exact (localLevelDenotes prior flags read found).2
  case const.Const =>
    obtain ⟨levels, ops, rfl, handles, reads, packed, flag⟩ := leaf
    obtain ⟨us, found, _⟩ := Option.bind_eq_some_iff.mp decode
    have checks := (termLevelOperands prior flags ops us reads found).2
    have contents := universe_args_toList packed
    rw [Layered.Check.vec_deref_val, handles] at contents
    refine ⟨?_, ?_⟩
    · intro l mem
      rw [contents] at mem
      obtain ⟨op, selected, rfl⟩ := List.mem_map.mp mem
      exact (checks op selected).1
    · intro noParams l mem
      rw [contents] at mem
      obtain ⟨op, selected, rfl⟩ := List.mem_map.mp mem
      exact (checks op selected).2
        (Bool.eq_false_iff.mpr (List.any_eq_false.mp (flag.symm.trans noParams) op selected))

private theorem termRecordNames {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {rec : ModuleWire.TermRec} {node : expr_ast.Node}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (names : NameKeysOK s.env)
    (decls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (imports : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val))
    (operand : TermNodeAt arows imported rec node) :
    NodeNamesIn (arenaLen s.env.names) node := by
  cases rec <;> cases node
  all_goals try (first | exact operand.elim | exact True.intro)
  all_goals exact denotedNameIn names (termDeclarationOperand decls imports operand.1)

private theorem bigUintVal_words (words : List U32) :
    Model.bigUintVal (words.map UScalar.val) = num_bigint.biguint.BigUint.digitsValue words := by
  induction words with
  | nil => rfl
  | cons word tail ih =>
    simp only [Model.bigUintVal, List.map_cons, List.foldr_cons,
      num_bigint.biguint.BigUint.digitsValue_cons] at ih ⊢
    rw [ih]
    rfl

private theorem termRecordDenotes {s : parse.Input} {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {levels : Array Model.ULevel} {terms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {rec : ModuleWire.TermRec} {node stored : expr_ast.Node} {key : U32} {tm : Model.STerm}
    (levelPrefix : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (termPrefix : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) arows.terms.val terms.toList)
    (decls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (imports : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val))
    (operand : TermNodeAt arows imported rec node)
    (decode : decodeTermRecord levels terms rec = some tm)
    (cell : termCell s.t.scope key.val = some stored) (same : NodeSame stored node) :
    DenotesTerm s key (tm.inst ν deps) := by
  cases rec <;> cases node <;> try exact operand.elim
  all_goals cases stored <;> try exact same.elim
  case bound.Bound.Bound =>
    cases Option.some.inj decode
    simp only [NodeSame] at same
    simp only [TermNodeAt] at operand
    rw [Model.STerm.inst, operand, ← same]
    exact .bound cell
  case sort.Sort.Sort =>
    obtain ⟨ref, poly, rfl, read⟩ := operand
    obtain ⟨u, found, sameTm⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj sameTm
    simp only [NodeSame] at same
    cases same
    exact .sort cell (localLevelDenotes levelPrefix flags read found).1
  case const.Const.Const =>
    obtain ⟨head, limbs, ops, rfl, handles, reads, packed⟩ := operand
    obtain ⟨us, selected, sameTm⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj sameTm
    obtain ⟨nameEq, argsEq⟩ := same
    cases nameEq
    exact .const cell (termDeclarationOperand decls imports head)
      (by rw [argsEq, universe_args_toList packed, Layered.Check.vec_deref_val, handles]
          exact (termLevelOperands levelPrefix flags ops us reads selected).1)
  case app.App.App | lam.Lam.Lam | pi.Pi.Pi =>
    obtain ⟨a, readA, rest⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨b, readB, equal⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj equal
    obtain ⟨eqA, eqB⟩ := same
    cases eqA
    cases eqB
    first
    | exact .app cell (termChildOperand termPrefix operand.1 readA) (termChildOperand termPrefix operand.2 readB)
    | exact .lam cell (termChildOperand termPrefix operand.1 readA) (termChildOperand termPrefix operand.2 readB)
    | exact .pi cell (termChildOperand termPrefix operand.1 readA) (termChildOperand termPrefix operand.2 readB)
  case letE.Let.Let =>
    obtain ⟨a, readA, rest⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨b, readB, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨c, readC, equal⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj equal
    obtain ⟨eqA, eqB, eqC⟩ := same
    cases eqA
    cases eqB
    cases eqC
    exact .letE cell (termChildOperand termPrefix operand.1 readA)
      (termChildOperand termPrefix operand.2.1 readB) (termChildOperand termPrefix operand.2.2 readC)
  case proj.Proj.Proj =>
    obtain ⟨a, found, equal⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj equal
    obtain ⟨eqName, eqField, eqSubject⟩ := same
    cases eqName
    cases eqField
    cases eqSubject
    obtain ⟨head, field, child⟩ := operand
    simpa only [Model.STerm.inst, field] using
      DenotesTerm.proj cell (termDeclarationOperand decls imports head) (termChildOperand termPrefix child found)
  case natLit.Nat.Nat =>
    cases Option.some.inj decode
    obtain ⟨limbs, rfl, made⟩ := operand
    rw [num_bigint.biguint.BigUint.new_spec] at made
    simp only [NodeSame] at same
    have value := congrArg num_bigint.biguint.BigUint.val (Result.ok_injective made)
    change num_bigint.biguint.BigUint.digitsValue limbs.val = _ at value
    simp only [alloc.sync.Arc.deref] at value
    rw [Model.STerm.inst, bigUintVal_words, value, ← same]
    exact .natLit cell
  case strLit.Str.Str =>
    cases Option.some.inj decode
    obtain ⟨field, read, made⟩ := operand
    have utf8 := strToUTF8_of_bytes (bv_stringOfStr made)
    have value := Option.some.inj (utf8.symm.trans read)
    simp only [NodeSame] at same
    rw [Model.STerm.inst, ← value, ← same]
    exact .strLit cell

private theorem termRowsImport {imports : Slice parse.artifact.InstalledRows}
    {s rd arows needs literals records s' rd' arows' needs' literals'}
    {rows : U32 → Option env.Decl} {levels : Array Model.ULevel}
    {terms terms' : Array Model.STerm} {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (trace : TermRowsRead imports s rd arows needs literals records s' rd' arows' needs' literals')
    (hp : RepPacked s rows)
    (levelsAt : List.Forall₂ (DenotesLevel s) arows.levels.val levels.toList)
    (flags : LocalUniversesOK s.t.u.levels arows)
    (termsAt : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) arows.terms.val terms.toList)
    (bounds : ∀ id ∈ arows.terms.val, id.val < termLen s.t.scope)
    (declAt : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (depAt : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imports.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val))
    (decode : decodeTermsFrom levels terms (records.map Prod.fst) = some terms') :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.declarations = arows.declarations ∧
    List.Forall₂ (fun id st => DenotesTerm s' id (st.inst ν deps)) arows'.terms.val terms'.toList ∧
    ∀ id ∈ arows'.terms.val, id.val < termLen s'.t.scope := by
  induction trace generalizing terms with
  | nil =>
    cases Option.some.inj decode
    exact ⟨ArenasExtend.refl _, hp, rfl, rfl, rfl, rfl, termsAt, bounds⟩
  | @cons s rd arows needs literals nextLits after need poly node rec scope key
      termRows nextNeeds rest s' rd' arows' needs' literals' wire operands leaf call assign needPush restTrace ih =>
    simp only [decodeTermsFrom, List.map_cons, List.foldlM_cons, Bind.bind, Option.bind_assoc] at decode
    obtain ⟨tm, decodedTerm, decodedTail⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨live, closed⟩ := termRecordLevels levelsAt flags leaf operands decodedTerm
    have names := termRecordNames hp.keys.keys declAt depAt operands
    obtain ⟨grow, packed⟩ := artifactImportFrame hp operands names live closed call
    let mid : parse.Input := { s with t := { s.t with scope := scope } }
    have wf := hp.terms.phys.store.terms.store
    have wf' := packed.terms.phys.store.terms.store
    have fact := storage_node_spec wf (show s.t.scope.node node poly true = _ from call)
    obtain ⟨stored, atKey, same⟩ := fact.2.2.1
    have midLevels : List.Forall₂ (DenotesLevel mid) arows.levels.val levels.toList :=
      levelsAt.imp fun _ _ den => DenotesLevel.mono grow den
    have midTerms : List.Forall₂ (fun i st => DenotesTerm mid i (st.inst ν deps)) arows.terms.val terms.toList :=
      termsAt.imp fun _ _ den => DenotesTerm.mono grow den
    have dn : ∀ i h, arows.declarations.val[i]? = some h → DenotesName mid h (ν i) :=
      fun i h found => DenotesName.mono grow (declAt i h found)
    have de : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
        imports.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName mid h (deps slot i.val) :=
      fun slot ir i h installed found => DenotesName.mono grow (depAt slot ir i h installed found)
    have sound := termRecordDenotes midLevels flags midTerms dn de operands decodedTerm atKey same
    have termRowsVal := Leap.Refinement.Models.vec_push_val assign
    have termRowsDen : List.Forall₂ (fun i st => DenotesTerm mid i (st.inst ν deps)) termRows.val
        (terms.push tm).toList := by
      rw [termRowsVal, Array.toList_push]
      exact Layered.Check.forall₂_snoc_intro (R := fun i st => DenotesTerm mid i (Model.STerm.inst ν deps st)) sound midTerms
    have termRowsBounds : ∀ i ∈ termRows.val, i.val < termLen mid.t.scope := by
      intro i mem
      rw [termRowsVal, List.mem_append] at mem
      rcases mem with mem | added
      · exact Nat.lt_of_lt_of_le (bounds i mem) (arenaLen_le_of_extends wf.packed wf'.packed grow.2.2.1.packed)
      · obtain rfl := List.mem_singleton.mp added
        exact termCell_some_lt wf'.packed atKey
    obtain ⟨further, output, names, levelsKept, flagsKept, declKept, termsDen, termsBound⟩ :=
      ih packed midLevels flags termRowsDen termRowsBounds dn de decodedTail
    exact ⟨grow.trans further, output, names, levelsKept, flagsKept, declKept, termsDen, termsBound⟩

/-- Reader helper R5 (`terms_read`, `arena.read_terms`, `artifact/arena.rs:552-645`): on empty
`arows.terms` over a writer-shaped wire table (`decodeTermTable decLevels tRecs = some decTerms`,
pinning level and child references to `SELF_SLOT`), consumes `ModuleWire.readVec 1 readTerm` from
`rd` and builds `arows'.terms` with in-bounds handles denoting `decTerms` instantiated at
`(ν, deps)`, preserving `ArenasExtend` and `RepPacked`. -/
theorem import_read_terms_sim {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows arows' : parse.artifact.arena.Rows}
    {declBlocks : Slice U32} {declArities : Slice Usize}
    {needs : alloc.vec.Vec parse.artifact.arena.Needs × parse.artifact.arena.Needs}
    {tRecs : List ModuleWire.TermRec} {rest : List UInt8}
    {decLevels : Array Model.ULevel} {decTerms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (hp : RepPacked s rows)
    (hempty : arows.terms.val = [])
    (hlevels : List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList)
    (hlocU : Layered.Check.ModuleCodec.LocalUniversesOK s.t.u.levels arows)
    (hdecls : ∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i))
    (hdeps : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName s h (deps slot i.val))
    (hwire : ModuleWire.readVec 1 ModuleWire.readTerm (MultiProcess.bytesOfU8List rd.remaining.val) =
      some (tRecs, rest))
    (hdecT : Model.decodeTermTable decLevels tRecs = some decTerms)
    (hcall : parse.artifact.arena.read_terms s rd imported arows declBlocks declArities =
      .ok (.Ok needs, s', rd', arows')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧
    arows'.names = arows.names ∧ arows'.levels = arows.levels ∧
    arows'.level_parameters = arows.level_parameters ∧ arows'.declarations = arows.declarations ∧
    MultiProcess.bytesOfU8List rd'.remaining.val = rest ∧
    List.Forall₂ (fun h st => DenotesTerm s' h (st.inst ν deps))
      arows'.terms.val decTerms.toList ∧
    ∀ h ∈ arows'.terms.val, h.val < termLen s'.t.scope := by
  obtain ⟨records, _, _, readWire, _, trace⟩ := read_terms_decoded hcall
  change ModuleWire.readVec 1 ModuleWire.readTerm (MultiProcess.bytesOfU8List rd.remaining.val) =
    some (records.map Prod.fst, MultiProcess.bytesOfU8List rd'.remaining.val) at readWire
  obtain ⟨wire, remaining⟩ := Prod.mk.inj (Option.some.inj (readWire.symm.trans hwire))
  have decode : decodeTermsFrom decLevels #[] (records.map Prod.fst) = some decTerms := by
    rwa [decodeTermsFrom_empty, wire]
  have noTerms : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps))
      arows.terms.val (#[] : _root_.Array Model.STerm).toList := by
    rw [hempty]
    exact .nil
  have inRange : ∀ i ∈ arows.terms.val, i.val < termLen s.t.scope := by simp [hempty]
  obtain ⟨grow, phys, names, levels, flags, decls, denotes, bounds⟩ :=
    termRowsImport trace hp hlevels hlocU noTerms inRange hdecls hdeps decode
  exact ⟨grow, phys, names, levels, flags, decls, remaining, denotes, bounds⟩

end

section
open Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Layered.Terms Layered.Check.ModuleCodec

private theorem payloadMapM {α β γ : Type} {R : α → β → Prop} {P : β → γ → Prop}
    {f : α → Option γ} {refs : List α} {handles : List β} {values : List γ}
    (pairs : List.Forall₂ R refs handles)
    (step : ∀ a b c, R a b → f a = some c → P b c)
    (decode : refs.mapM f = some values) : List.Forall₂ P handles values := by
  induction pairs generalizing values with
  | nil => cases Option.some.inj decode; exact .nil
  | cons routed rest ih =>
    simp only [List.mapM_cons] at decode
    obtain ⟨there, selected, following⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨tail, decoded, equal⟩ := Option.bind_eq_some_iff.mp following
    cases Option.some.inj equal
    exact .cons (step _ _ _ routed selected) (ih decoded)

private theorem payloadReferenceAsOperand {arows : parse.artifact.arena.Rows}
    {imported : Slice parse.artifact.InstalledRows} {table : parse.artifact.arena.Table}
    {wire : ModuleWire.WireRow} {key : U32}
    (h : WireRefResolves arows imported table wire key) : TermRowOperand arows imported table wire key := by
  obtain ⟨ref, eq, selected⟩ := h
  exact ⟨ref, eq.symm, selected⟩

/-- The concrete identity captured at one artifact row, with its operands resolved in the recipient. -/
def DenotesArtifactIdentity (s : parse.Input) (own : Nat → Model.Name)
    (deps : Nat → Nat → Model.Name) : Model.SIdentity → Option (alloc.sync.Arc env.Identity) → Prop
  | .absent, none => True
  | .opaqueBody value, some id =>
      ∃ body, alloc.sync.Arc.deref id = .Body body false ∧ DenotesTerm s body (value.inst own deps)
  | .theoremFingerprint value, some id =>
      ∃ fp, alloc.sync.Arc.deref id = .Theorem fp ∧ value = fp.val
  | .former np ni ctors all nested rec refl unsafeFlag, some id =>
      ∃ params indices cs family n r f u,
        alloc.sync.Arc.deref id = .Inductive params indices cs family n r f u ∧
        np = params.val ∧ ni = indices.val ∧ nested = n.val ∧ rec = r ∧ refl = f ∧ unsafeFlag = u ∧
        List.Forall₂ (DenotesName s) cs.val (ctors.map (·.inst own deps)) ∧
        List.Forall₂ (DenotesName s) family.val (all.map (·.inst own deps))
  | .ctor parent np nf unsafeFlag, some id =>
      ∃ induct params fields u,
        alloc.sync.Arc.deref id = .Constructor induct params fields u ∧
        np = params.val ∧ nf = fields.val ∧ unsafeFlag = u ∧ DenotesName s induct (parent.inst own deps)
  | _, _ => False

private theorem artifactIdentityNameList_inj {s : parse.Input} (keys : NameKeysOK s.env)
    {xs ys : List U32} {names : List Model.Name}
    (xsDen : List.Forall₂ (DenotesName s) xs names) (ysDen : List.Forall₂ (DenotesName s) ys names) :
    xs = ys := by
  induction xsDen generalizing ys with
  | nil => cases ysDen; rfl
  | cons hx _ ih =>
    cases ysDen with
    | cons hy hys => rw [DenotesName.inj keys hx hy, ih hys]

private theorem artifactIdentityVec_inj {s : parse.Input} (keys : NameKeysOK s.env)
    {xs ys : alloc.vec.Vec U32} {names : List Model.Name}
    (xsDen : List.Forall₂ (DenotesName s) xs.val names)
    (ysDen : List.Forall₂ (DenotesName s) ys.val names) : xs = ys := by
  have h := artifactIdentityNameList_inj keys xsDen ysDen
  rw [← alloc.vec.Vec.val_from xs xs.property, ← alloc.vec.Vec.val_from ys ys.property]
  congr 1

/-- After writer certification, an imported declaration satisfies the identity invariant. -/
theorem DenotesArtifactIdentity.declIdentityAt {s : parse.Input} {raw : env.Decl} {wire : Model.SRow}
    {own : Nat → Model.Name} {deps : Nat → Nat → Model.Name} {i : Nat}
    {es : List Model.Entry} {e : Model.Entry}
    (keys : NameKeysOK s.env) (entry : e ∈ es)
    (row : DenotesRow s raw (wire.inst own deps i))
    (certificate : wire.IdentityAgrees own deps i e.decl)
    (identity : DenotesArtifactIdentity s own deps wire.identity raw.identity) :
    DeclIdentityOK s es (fun h => if h = raw.name then some raw else none) := by
  intro key row' get
  have same : raw = row' := by
    change (if key = raw.name then some raw else none) = some row' at get
    by_cases sameKey : key = raw.name
    · simpa only [ite_eq_left sameKey, Option.some.injEq] using get
    · simp [sameKey] at get
  subst row'
  let installed := wire.inst own deps i
  let sig : Model.Signature := ⟨installed.name, installed.params, installed.type⟩
  have sigDen : DenotesSig s raw sig := ⟨row.name, row.params, row.type⟩
  unfold Model.SRow.IdentityAgrees at certificate
  cases wireId : wire.identity <;> cases rawId : raw.identity <;>
    simp only [wireId, rawId, DenotesArtifactIdentity] at identity certificate ⊢
  case opaqueBody.some value id =>
    obtain ⟨body, shape, denotes⟩ := identity
    rw [show id = .Body body false from shape]
    exact ⟨e, entry, sig, value.inst own deps, installed.unsafeFlag, certificate, sigDen, denotes, row.unsafeEq⟩
  case theoremFingerprint.some tag id =>
    obtain ⟨fp, shape, _⟩ := identity
    rw [show id = .Theorem fp from shape]
    obtain ⟨body, decl⟩ := certificate
    exact ⟨e, entry, sig, body, decl, sigDen⟩
  case former.some np ni ctors family nested rec refl uf id =>
    obtain ⟨p, n, cs, all, nest, recId, reflId, u, shape, hnp, hni, _, _, _, hu, hctors, hall⟩ := identity
    rw [show id = .Inductive p n cs all nest recId reflId u from shape]
    obtain ⟨flag, recur, reflex, nested, res, idx, kind⟩ := certificate
    have dKind := row.kind
    rw [kind] at dKind
    cases actual : raw.kind <;> rw [actual] at dKind <;> try exact dKind.elim
    case Inductive params indices ctors rec' refl' nest' family res' idx' =>
      obtain ⟨hp, hi, hcs, _, _, _, hfam, _, _⟩ := dKind
      have ep : params = p := UScalar.eq_of_val_eq (hp.trans hnp)
      have ei : indices = n := UScalar.eq_of_val_eq (hi.trans hni)
      have ec := artifactIdentityVec_inj keys hcs hctors
      have ea := artifactIdentityVec_inj keys hfam hall
      exact ⟨rec', refl', nest', res', idx', by rw [ep, ei, ec, ea],
        row.unsafeEq.trans (flag.trans hu)⟩
  case ctor.some par np nf uf id =>
    obtain ⟨parent, p, f, u, shape, hp, hf, hu, parentDen⟩ := identity
    rw [show id = .Constructor parent p f u from shape]
    obtain ⟨flag, kind⟩ := certificate
    have dKind := row.kind
    rw [kind] at dKind
    cases actual : raw.kind <;> rw [actual] at dKind <;> try exact dKind.elim
    case Constructor ind params fields =>
      obtain ⟨indDen, pVal, fVal⟩ := dKind
      have ep : params = p := UScalar.eq_of_val_eq (pVal.trans hp)
      have ef : fields = f := UScalar.eq_of_val_eq (fVal.trans hf)
      exact ⟨by rw [DenotesName.inj keys indDen parentDen, ep, ef],
        row.unsafeEq.trans (flag.trans hu)⟩

/-- Decoded declaration rows retain the on-wire identity after relocation and installation. -/
def ReplayIdentityMatches (s : parse.Input) (rows : U32 → Option env.Decl)
    (decls : List U32) (σ : Model.ASection) (ν : Nat → Model.Name)
    (deps : Nat → Nat → Model.Name) : Prop :=
  ∀ i (inside : i < σ.rowCount), ∃ h d, decls[i]? = some h ∧ rows h = some d ∧
    DenotesRow s d ((σ.flatRows[i]'inside).inst ν deps i) ∧
    DenotesArtifactIdentity s ν deps (σ.flatRows[i]'inside).identity d.identity

private theorem DeclIdentityOK.appendEntries {s : parse.Input} {es more : List Model.Entry}
    {rows : U32 → Option env.Decl} (prior : DeclIdentityOK s es rows) :
    DeclIdentityOK s (es ++ more) rows := by
  intro h d hit
  have known := prior h d hit
  revert known
  split <;> intro known
  all_goals first
    | exact known
    | exact ⟨_, List.mem_append_left _ known.choose_spec.1, known.choose_spec.2⟩

/-- The replayed identity is justified by the corresponding certified writer entry. -/
theorem ReplayIdentityMatches.declIdentityOK {before after : parse.Input}
    {previous rows : U32 → Option env.Decl} {decls : List U32} {oldEntries : List Model.Entry}
    {newEntries : List Model.MEntry} {σ : Model.ASection} {ν : Nat → Model.Name}
    {deps : Nat → Nat → Model.Name} (read : ReplayIdentityMatches after rows decls σ ν deps)
    (keys : NameKeysOK after.env) (growth : ArenasExtend before after)
    (prior : DeclIdentityOK before oldEntries previous)
    (origin : ∀ h d, rows h = some d → previous h = some d ∨ h ∈ decls)
    (count : decls.length = σ.rowCount)
    (layout : σ.blocks.map List.length = newEntries.map (·.rows.length))
    (certificate : σ.IdentitiesAgree ν deps newEntries) :
    DeclIdentityOK after (oldEntries ++ newEntries.map (·.toEntry)) rows := by
  intro h d hit
  rcases origin h d hit with old | new
  · exact (DeclIdentityOK.appendEntries (DeclIdentityOK.of_arenasExtend growth prior)) h d old
  obtain ⟨i, atKey⟩ := List.mem_iff_getElem?.mp new
  have inside := count ▸ (List.getElem?_eq_some_iff.mp atKey).1
  obtain ⟨key, raw, found, installed, row, identity⟩ := read i inside
  cases Option.some.inj (atKey.symm.trans found)
  cases Option.some.inj (hit.symm.trans installed)
  obtain ⟨b, block, j, atBlock, atRow, offset⟩ := Model.flatten_getElem_split σ.blocks i inside
  have blocksLength : σ.blocks.length = newEntries.length := by
    simpa only [List.length_map] using congrArg List.length layout
  have blockInside : b < newEntries.length := blocksLength ▸ (List.getElem?_eq_some_iff.mp atBlock).1
  let e := newEntries[b]'blockInside
  have atEntry : newEntries[b]? = some e := List.getElem?_eq_getElem blockInside
  have agreement := certificate b block e atBlock atEntry j _ atRow
  change σ.blockOffset b + j = i at offset
  rw [offset] at agreement
  have member : e.toEntry ∈ oldEntries ++ newEntries.map (·.toEntry) :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? atEntry))
  exact (identity.declIdentityAt keys member row agreement) d.name d
    (by change (if d.name = d.name then some d else none) = some d; rw [ite_eq_left rfl])

private structure PayloadDenotation (s : parse.Input) (rows : parse.artifact.arena.Rows)
    (imports : Slice parse.artifact.InstalledRows) (names : Array Model.Name)
    (levels : Array Model.ULevel) (terms : Array Model.STerm)
    (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name) : Prop where
  nameAt : List.Forall₂ (DenotesName s) rows.names.val names.toList
  levelAt : List.Forall₂ (DenotesLevel s) rows.levels.val levels.toList
  termAt : List.Forall₂ (fun id st => DenotesTerm s id (st.inst ν deps)) rows.terms.val terms.toList
  declAt : ∀ i h, rows.declarations.val[i]? = some h → DenotesName s h (ν i)
  importAt : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
    imports.val[slot]? = some ir → ir.declaration i = .ok (some h) → DenotesName s h (deps slot i.val)

section
variable {s : parse.Input} {arows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
variable {names : Array Model.Name} {levels : Array Model.ULevel} {terms : Array Model.STerm}
variable {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}

private theorem PayloadDenotation.nameOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32} {value : Model.Name}
    (read : WireRefResolves arows imports .Names wire key)
    (decode : Model.lookupSelf names wire = some value) : DenotesName s key value := by
  obtain ⟨ref, rfl, selected⟩ := read
  exact localNameDenotes ctx.nameAt selected decode

private theorem PayloadDenotation.levelOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32} {value : Model.ULevel}
    (operand : WireRefResolves arows imports .Levels wire key)
    (decode : Model.lookupSelf levels wire = some value) : DenotesLevel s key value := by
  obtain ⟨ref, rfl, read⟩ := operand
  obtain ⟨self, atModel⟩ := selfSlot_of_lookupSelf decode
  rcases resolve_fields read with ⟨_, localRows, table, atKey⟩ | ⟨other, _⟩
  · unfold parse.artifact.arena.Rows.table at table
    cases Result.ok_injective table
    exact tableDenotes ctx.levelAt (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atKey) atModel
  · exact (other self).elim

private theorem PayloadDenotation.termOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32} {value : Model.STerm}
    (read : WireRefResolves arows imports .Terms wire key)
    (decode : Model.lookupSelf terms wire = some value) : DenotesTerm s key (value.inst ν deps) :=
  termChildOperand ctx.termAt (payloadReferenceAsOperand read) decode

private theorem PayloadDenotation.declOperand (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.WireRow} {key : U32}
    (read : WireRefResolves arows imports .Declarations wire key) :
    DenotesName s key ((Model.decodeDRef wire).inst ν deps) :=
  termDeclarationOperand ctx.declAt ctx.importAt (payloadReferenceAsOperand read)

private def decodeRuleRow (terms : Array Model.STerm) (rule : ModuleWire.RuleRec) : Option Model.SRule := do
  let rhs ← Model.lookupSelf terms rule.rhs
  some ⟨Model.decodeDRef rule.ctor, rule.fields, rhs⟩

private theorem PayloadDenotation.rule (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.RuleRec} {raw : env.Rule} {sr : Model.SRule}
    (read : PayloadRuleRead arows imports wire raw) (decode : decodeRuleRow terms wire = some sr) :
    DenotesRule s raw (sr.inst ν deps) := by
  obtain ⟨rhs, found, result⟩ := Option.bind_eq_some_iff.mp decode
  cases Option.some.inj result
  exact ⟨ctx.declOperand read.1, read.2.1.symm, ctx.termOperand read.2.2 found⟩

private theorem PayloadDenotation.kind (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.KindRec} {raw : env.Kind} {sr : Model.SKind}
    (read : PayloadKindRead arows imports wire raw) (decode : Model.decodeKind levels terms wire = some sr) :
    DenotesKind s raw (sr.inst ν deps) := by
  cases wire <;> cases raw <;> try exact read.elim
  case axiom.Axiom | opaque.Opaque =>
    cases Option.some.inj decode
    exact trivial
  case definition.Definition _ hint _ native =>
    obtain ⟨body, found, made⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj made
    refine ⟨ctx.termOperand read.1 found, ?_⟩
    have hc := read.2
    cases hint <;> cases native
    all_goals first | exact hc.elim | rfl | exact congrArg Model.Hints.regular hc.symm
  case inductive.Inductive =>
    obtain ⟨result, resultAt, following⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨index, indexAt, made⟩ := Option.bind_eq_some_iff.mp following
    cases Option.some.inj made
    obtain ⟨params, indices, rec, reflexive, nest, ctors, all, resAt, idxAt⟩ := read
    refine ⟨params.symm, indices.symm, ?_, rec.symm, reflexive.symm, nest.symm, ?_,
      ctx.levelOperand resAt resultAt, ctx.levelOperand idxAt indexAt⟩
    · rw [List.map_map, List.forall₂_map_right_iff]
      exact ctors.flip.imp (fun _ _ h => ctx.declOperand h)
    · rw [List.map_map, List.forall₂_map_right_iff]
      exact all.flip.imp (fun _ _ h => ctx.declOperand h)
  case ctor.Constructor =>
    cases Option.some.inj decode
    exact ⟨ctx.declOperand read.1, read.2.1.symm, read.2.2.symm⟩
  case recursor.Recursor =>
    obtain ⟨rules, rulesAt, made⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj made
    obtain ⟨params, indices, motives, minors, k, owner, rawRules⟩ := read
    refine ⟨params.symm, indices.symm, motives.symm, minors.symm, ?_, k.symm, ctx.declOperand owner⟩
    have den := payloadMapM (P := fun actual (model : Model.SRule) => DenotesRule s actual (model.inst ν deps))
      rawRules (fun _ _ _ read decoded => ctx.rule read decoded) rulesAt
    exact List.forall₂_map_right_iff.mpr den
  case quotient.Quot q s =>
    cases Option.some.inj decode
    cases q <;> cases read <;> rfl

private theorem PayloadDenotation.identity (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.IdentityRec} {raw : Option (alloc.sync.Arc env.Identity)} {identity : Model.SIdentity}
    (read : PayloadIdentityRead arows imports wire raw)
    (decode : Model.decodeIdentity terms wire = some identity) :
    DenotesArtifactIdentity s ν deps identity raw := by
  cases wire <;> cases raw <;> try exact read.elim
  case absent.none =>
    cases Option.some.inj decode
    exact trivial
  case opaqueBody.some =>
    obtain ⟨body, bodyAt, eq⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj eq
    obtain ⟨key, tag, routed⟩ := read
    exact ⟨key, tag, ctx.termOperand routed bodyAt⟩
  case theoremFingerprint.some =>
    cases Option.some.inj decode
    exact read
  case former.some =>
    cases Option.some.inj decode
    obtain ⟨p, i, cs, a, n, rec, refl, u, tag, pp, pi, pn, pr, pf, pu, ctors, all⟩ := read
    refine ⟨p, i, cs, a, n, rec, refl, u, tag, pp, pi, pn, pr, pf, pu, ?_, ?_⟩
    · rw [List.map_map, List.forall₂_map_right_iff]
      exact ctors.flip.imp (fun _ _ h => ctx.declOperand h)
    · rw [List.map_map, List.forall₂_map_right_iff]
      exact all.flip.imp (fun _ _ h => ctx.declOperand h)
  case ctor.some =>
    cases Option.some.inj decode
    obtain ⟨parent, p, f, u, tag, resolved, par, fields, safety⟩ := read
    exact ⟨parent, p, f, u, tag, par, fields, safety, ctx.declOperand resolved⟩

private theorem PayloadDenotation.rowIdentity (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.PayloadRec} {member : ModuleWire.DirMember} {raw : env.Decl} {sr : Model.SRow}
    (read : PayloadFieldsRead arows imports wire raw)
    (decode : Model.decodeRow names levels terms member wire = some sr) :
    DenotesArtifactIdentity s ν deps sr.identity raw.identity := by
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨identity, atIdentity, equal⟩ := Option.bind_eq_some_iff.mp decode
  cases Option.some.inj equal
  exact ctx.identity read.2.2.2.2.2 atIdentity

private theorem PayloadDenotation.row (ctx : PayloadDenotation s arows imports names levels terms ν deps)
    {wire : ModuleWire.PayloadRec} {member : ModuleWire.DirMember} {raw : env.Decl} {sr : Model.SRow}
    {index : Nat} (nameAt : arows.declarations.val[index]? = some raw.name)
    (read : PayloadFieldsRead arows imports wire raw) (decode : Model.decodeRow names levels terms member wire = some sr) :
    DenotesRow s raw (sr.inst ν deps index) := by
  obtain ⟨display, _, following⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨params, paramsAt, following⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨ty, tyAt, following⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨kind, kindAt, following⟩ := Option.bind_eq_some_iff.mp following
  obtain ⟨id, _, result⟩ := Option.bind_eq_some_iff.mp following
  cases Option.some.inj result
  obtain ⟨unsafeEq, partialEq, paramReads, typeRead, kindRead, _⟩ := read
  exact ⟨ctx.declAt _ _ nameAt,
    payloadMapM paramReads (fun _ _ _ found decoded => ctx.nameOperand found decoded) paramsAt,
    ctx.termOperand typeRead tyAt, ctx.kind kindRead kindAt, unsafeEq.symm, partialEq.symm⟩

end

end

section
open KernelModel
open Leap.Refinement.Models (usize_wrapping_add_val usize_wrapping_succ_val)
open Leap.Refinement.Fixpoint Leap.Refinement.Levels
open Layered.Terms Layered.Check.ModuleCodec

private theorem blockTermIn {br : parse.artifact.decls.BlockReader} {s : parse.Input}
    {ref : parse.artifact.wire.Row} {allowed : Bool} {key : U32}
    (phys : TermsPhysOK s.t) (read : br.term s ref allowed = .ok (.Ok key)) :
    key.val < termLen s.t.scope := by
  obtain ⟨_, store, metadata, storeAt, metaAt, _, _⟩ := block_term_fields read
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, Result.ok.injEq] at storeAt
  subst store
  unfold scope_backend.Storage.meta_at at metaAt
  simp only [lift, bind_ok] at metaAt
  obtain ⟨packed, indexed, _⟩ := bind_eq_ok metaAt
  have cell := phys.store.terms.store.packed.arenaCell_of_packed_uncached indexed
  have inBounds := phys.store.terms.store.packed.some_lt cell
  have cast : (UScalar.cast .Usize key).val = key.val := by scalar_tac
  rwa [cast] at inBounds

private theorem resolvedColumn {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {table : parse.artifact.arena.Table}
    {ref : ModuleWire.WireRow} {key : U32} {P : U32 → Prop}
    (localBound : ∀ column, arows.table table = .ok column → ∀ h ∈ column.val, P h)
    (importBound : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imports.val[slot]? = some ir →
      ir.get table i = .ok (some h) → P h)
    (read : WireRefResolves arows imports table ref key) :
    P key := by
  obtain ⟨raw, _, read⟩ := read
  rcases resolve_fields read with ⟨_, column, selected, h⟩ | ⟨_, ir, selected, h⟩
  · exact localBound column selected key (List.mem_of_getElem? h)
  · exact importBound _ _ _ _ selected h

private theorem resolvedNamesIn {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {key : U32} {limit : Nat}
    (localBound : ∀ h ∈ arows.names.val, h.val < limit)
    (importBound : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imports.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.name ir i = .ok (some h) → h.val < limit)
    (read : WireRefResolves arows imports .Names ref key) : key.val < limit := by
  refine resolvedColumn (P := fun h => h.val < limit) (table := .Names) ?_ ?_ read
  · intro column selected h mem
    cases Result.ok_injective selected
    exact localBound h (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using mem)
  · intro slot ir i h found lookup
    exact importBound slot ir i h found (by simpa only [parse.artifact.InstalledRows.get] using lookup)

private theorem resolvedDeclOperand {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {key : U32} {P : U32 → Prop}
    (localBound : ∀ h ∈ arows.declarations.val, P h)
    (importBound : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
      imports.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) → P h)
    (read : WireRefResolves arows imports .Declarations ref key) : P key := by
  refine resolvedColumn (table := .Declarations) ?_ ?_ read
  · intro column selected h mem
    cases Result.ok_injective selected
    exact localBound h (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using mem)
  · intro slot ir i h found lookup
    exact importBound slot ir i h found (by simpa only [parse.artifact.InstalledRows.get] using lookup)

private theorem resolvedLevelsIn {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {ref : ModuleWire.WireRow} {key : U32} {limit : Nat}
    (localBound : ∀ h ∈ arows.levels.val, h.val < limit)
    (importBound : ∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
      imports.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) → h.val < limit)
    (read : WireRefResolves arows imports .Levels ref key) : key.val < limit := by
  refine resolvedColumn (P := fun h => h.val < limit) (table := .Levels) ?_ ?_ read
  · intro column selected h mem
    cases Result.ok_injective selected
    exact localBound h (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using mem)
  · intro slot ir i h found lookup
    unfold parse.artifact.InstalledRows.get at lookup
    obtain ⟨entry, lookedUp, lookup⟩ := bind_eq_ok lookup
    cases entry with
    | none => cases Result.ok_injective lookup
    | some e =>
      obtain ⟨level, poly⟩ := e
      simp [core.option.Option.map,
        parse.artifact.InstalledRows.get.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32BoolU32.call_once] at lookup
      subst level
      exact importBound slot ir i h poly found lookedUp

private theorem payloadForall₂_right {α β : Type} {R : α → β → Prop} {P : β → Prop}
    {refs : List α} {handles : List β} (reads : List.Forall₂ R refs handles)
    (step : ∀ a b, R a b → P b) :
    ∀ b ∈ handles, P b := by
  induction reads with
  | nil => simp
  | cons h _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact step _ _ h
    · exact ih b rest

private abbrev BlockHandleBounds (s : parse.Input) (arows : parse.artifact.arena.Rows)
    (imports : Slice parse.artifact.InstalledRows) : Prop :=
  (∀ h ∈ arows.names.val, h.val < arenaLen s.env.names) ∧
  (∀ h ∈ arows.declarations.val, h.val < arenaLen s.env.names) ∧
  (∀ h ∈ arows.levels.val, h.val < arenaLen s.t.u.levels) ∧
  (∀ h ∈ arows.terms.val, h.val < termLen s.t.scope) ∧
  (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
    imports.val[slot]? = some ir →
    storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
    h.val < arenaLen s.env.names) ∧
  (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
    imports.val[slot]? = some ir →
    storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
    h.val < arenaLen s.env.names) ∧
  (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
    imports.val[slot]? = some ir →
    storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
    h.val < arenaLen s.t.u.levels)

private theorem readPackedDecl {br : parse.artifact.decls.BlockReader}
    {s : parse.Input} {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {idx : Usize} {d : env.Decl} (phys : TermsPhysOK s.t)
    (bounds : BlockHandleBounds s br.rows br.imported)
    (call : br.declaration s rd grp idx = .ok (.Ok d, rd')) : PackedDeclOK s d := by
  obtain ⟨names, decls, levels, _, depD, depN, depL⟩ := bounds
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nameAt, _⟩ :=
    declaration_payload_header call
  obtain ⟨payload, _, _, _, paramReads, _, kindRead, _⟩ := declaration_payload_decoded call
  obtain ⟨⟨tyRef, tyAllowed, tyRead⟩, termReads⟩ := declaration_payload_term_reads call
  have refs {w h} (read : WireRefResolves br.rows br.imported .Declarations w h) :
      h.val < arenaLen s.env.names := resolvedDeclOperand decls depD read
  have univs {w h} (read : WireRefResolves br.rows br.imported .Levels w h) :
      h.val < arenaLen s.t.u.levels := resolvedLevelsIn levels depL read
  refine ⟨⟨decls _ (List.mem_of_getElem? (vector_index_at nameAt)),
    payloadForall₂_right paramReads (fun _ _ h => resolvedNamesIn names depN h), ?_⟩,
    ⟨blockTermIn phys tyRead, ?_⟩, ?_⟩
  · cases kind : d.kind <;> simp only [kind] at kindRead ⊢
    all_goals cases wire : payload.kind <;> simp only [wire, PayloadKindRead] at kindRead
    · exact ⟨payloadForall₂_right kindRead.2.2.2.2.2.1 (fun _ _ h => refs h),
        payloadForall₂_right kindRead.2.2.2.2.2.2.1 (fun _ _ h => refs h)⟩
    · exact refs kindRead.1
    · exact ⟨refs kindRead.2.2.2.2.2.1,
        payloadForall₂_right kindRead.2.2.2.2.2.2 (fun _ _ h => refs h.1)⟩
  · cases kind : d.kind <;> simp only [kind, PayloadTermReads] at termReads kindRead ⊢
    · obtain ⟨ref, allowed, read⟩ := termReads
      exact blockTermIn phys read
    · cases wire : payload.kind <;> simp only [wire, PayloadKindRead] at kindRead
      exact ⟨univs kindRead.2.2.2.2.2.2.2.1, univs kindRead.2.2.2.2.2.2.2.2⟩
    · intro rule mem
      obtain ⟨ref, read⟩ := termReads rule mem
      exact blockTermIn phys read
  · intro tag kind
    rw [kind] at kindRead
    cases wire : payload.kind <;> simp only [wire, PayloadKindRead] at kindRead
    rename_i q
    cases q <;> cases kindRead <;> decide

private theorem declarationReadOffsetFits {block input group start index reader decoded tail}
    (read : DeclarationReads block input group start index reader decoded tail)
    (entry : start.val + index.val ≤ Usize.max) :
    start.val + index.val + decoded.length ≤ Usize.max := by
  induction read with
  | nil => simpa using entry
  | @cons index reader middle tail row rows accepted _ ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, named, _⟩ :=
      declaration_payload_header accepted
    have lookup := vector_index_at named
    rw [usize_wrapping_add_val start index entry] at lookup
    have room := (List.getElem?_eq_some_iff.mp lookup).1
    have columnBound := block.rows.declarations.property
    have next : (index.wrapping_add 1#usize).val = index.val + 1 := by
      exact usize_wrapping_succ_val index (len := block.rows.declarations.val.length) (by omega) columnBound
    have rest := ih (by omega)
    simp only [List.length_cons]
    omega

private theorem declarationReadKeys {block input group start reader decoded tail}
    (read : DeclarationReads block input group start 0#usize reader decoded tail) :
    ∀ j d, decoded[j]? = some d → block.rows.declarations.val[start.val + j]? = some d.name := by
  intro j d atRow
  have inBounds := (List.getElem?_eq_some_iff.mp atRow).1
  have fits := declarationReadOffsetFits read (by simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero]; scalar_tac)
  have key := read.key_at atRow (by omega)
  simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero] using key

private abbrev BlockVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

private theorem insert_decl_env_err {inp out : parse.Input} {d : env.Decl} {e : error_ast.Error error.Diagnostic}
    (call : inp.insert_decl d = Result.ok (.Err e, out)) :
    inp.env.insert d = Result.ok (.Err e, out.env) := by
  unfold parse.Input.insert_decl parse.Input.insert_decl_arc at call
  simp only [lift, bind_ok, alloc.sync.Arc.new, alloc.sync.Arc.deref] at call
  obtain ⟨⟨status, environment⟩, inserted, call⟩ := bind_eq_ok call
  cases status with
  | Err err =>
    cases Result.ok_injective call
    simpa only [env.Environment.insert, lift, bind_ok, alloc.sync.Arc.new] using inserted
  | Ok _ =>
    unwind call
    all_goals have impossible := (Prod.mk.inj (Result.ok_injective call)).1
    all_goals cases impossible

private def BlockInsertResult (input : parse.Input) (prior : U32 → Option env.Decl)
    (declarations : List env.Decl) :
    (parse.Input × parse.artifact.wire.Reader) ⊕
      (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × parse.artifact.wire.Reader) →
    Prop
  | .inl (output, _) =>
      ∃ rows, output.t = input.t ∧ ArenasExtend input output ∧ RepPacked output rows ∧
        (∀ key d, prior key = some d → rows key = some d) ∧
        (∀ key d, rows key = some d → prior key = some d ∨ (d ∈ declarations ∧ d.name = key)) ∧
        ∀ d ∈ declarations, rows d.name = some d
  | .inr (status, output, _) =>
      status ≠ .Ok () ∧ ∃ rows, output.t = input.t ∧ ArenasExtend input output ∧ RepPacked output rows ∧
        (∀ key d, prior key = some d → rows key = some d) ∧
        (∀ key d, rows key = some d → prior key = some d ∨ (d ∈ declarations ∧ d.name = key))

private theorem packedDeclOfUnchanged {a b : parse.Input} {d : env.Decl}
    (names : b.env.names = a.env.names) (terms : b.t = a.t) (h : PackedDeclOK a d) :
    PackedDeclOK b d :=
  ⟨by simpa only [names] using h.names, by simpa only [terms] using h.handles, h.quotTag⟩

private theorem insertBlockRowsPacked {directory : parse.artifact.decls.Directory}
    {reader : parse.artifact.wire.Reader} {start : Usize} :
    ∀ declarations input index returned prior,
      RepPacked input prior → (∀ d ∈ declarations.val, PackedDeclOK input d) →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        Result.ok returned → BlockInsertResult input prior declarations.val returned := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index returned prior before rowOK call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨restEq, itemEq⟩ := vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    have empty := List.getLast?_eq_none_iff.mp itemEq.symm
    exact ⟨prior, rfl, ArenasExtend.refl _, before, fun _ _ h => h, fun _ _ h => .inl h, by simp [empty]⟩
  | some row =>
    obtain ⟨preceding, order⟩ := List.getLast?_eq_some_iff.mp itemEq.symm
    have restList : rest.val = preceding := by simp [restEq, order]
    have added : row ∈ declarations.val := by simp [order]
    have fromRest {d : env.Decl} (mem : d ∈ rest.val) : d ∈ declarations.val := by
      rw [order, ← restList]
      exact List.mem_append_left _ mem
    obtain ⟨⟨status, insertedInput⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err e =>
      cases Result.ok_injective call
      have env := env_insert_err (insert_decl_env_err inserted)
      have unchanged := insert_decl_frame inserted
      have terms : insertedInput.t = input.t := congrArg (·.t) unchanged.1
      have owners : insertedInput.views.owners = input.views.owners :=
        by rw [unchanged.1]
      have grow : ArenasExtend input insertedInput := by
        simpa only [ArenasExtend, env, terms] using ArenasExtend.refl input
      exact ⟨(by intro bad; cases bad), prior, terms, grow, before.store_congr env terms owners (congrArg (·.dependencies) unchanged.1),
        fun _ _ h => h, fun _ _ h => .inl h⟩
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨display, _, call⟩ := bind_eq_ok call
      obtain ⟨next, registered, call⟩ := bind_eq_ok call
      obtain ⟨absent, put⟩ := insertDeclPacked before (rowOK row added) inserted
      obtain ⟨termsKept, envKept, ready⟩ := register_artifact_declaration_sim put registered
      have frames := insert_decl_frame inserted
      have nextTerms : next.t = input.t := termsKept.trans (congrArg (·.t) frames.1)
      have envFrames := env_insert_rows before.envRows (insert_decl_env inserted)
      have nextNames := (congrArg (·.names) envKept).trans envFrames.2.2.1
      have nextKeys := (congrArg (·.name_keys) envKept).trans envFrames.2.2.2.2.1
      have nextArenas : ArenasExtend input next := by
        simpa only [ArenasExtend, NamesPrefix, nextTerms, nextNames, nextKeys] using ArenasExtend.refl input
      have nextRowOK : ∀ d ∈ rest.val, PackedDeclOK next d :=
        fun d mem => packedDeclOfUnchanged nextNames nextTerms (rowOK d (fromRest mem))
      have extend := ih rest next _ returned _ ready nextRowOK call
      have keepOld (key) (d) (read : prior key = some d) :
          Function.update prior row.name (some row) key = some d := by
        by_cases hit : key = row.name
        · rw [hit, absent] at read
          cases read
        · rwa [Function.update_of_ne hit]
      have fromUpdate (key) (d) (read : Function.update prior row.name (some row) key = some d) :
          prior key = some d ∨ (d ∈ declarations.val ∧ d.name = key) := by
        by_cases hit : key = row.name
        · subst key
          simp only [Function.update_self, Option.some.injEq] at read
          subst d
          exact .inr ⟨added, rfl⟩
        · exact .inl (by rwa [Function.update_of_ne hit] at read)
      cases returned with
      | inl complete =>
        obtain ⟨out, tail⟩ := complete
        obtain ⟨rows, logical, grows, physical, stored, newRows, allStored⟩ := extend
        refine ⟨rows, logical.trans nextTerms, nextArenas.trans grows, physical,
          fun key d read => stored key d (keepOld key d read), ?_, ?_⟩
        · intro key d read
          rcases newRows key d read with old | ⟨mem, named⟩
          · exact fromUpdate key d old
          · exact .inr ⟨fromRest mem, named⟩
        · intro d mem
          rw [order, ← restList, List.mem_append, List.mem_singleton] at mem
          rcases mem with prev | rfl
          · exact allStored d prev
          · exact stored _ _ (Function.update_self _ _ _)
      | inr stopped =>
        obtain ⟨status, output, tail⟩ := stopped
        obtain ⟨bad, rows, logical, grows, physical, stored, newRows⟩ := extend
        refine ⟨bad, rows, logical.trans nextTerms, nextArenas.trans grows, physical,
          fun key d read => stored key d (keepOld key d read), ?_⟩
        intro key d read
        rcases newRows key d read with old | ⟨mem, named⟩
        · exact fromUpdate key d old
        · exact .inr ⟨fromRest mem, named⟩

private structure RecheckedRows (input output : parse.Input)
    (before : U32 → Option env.Decl) (members : List (env.Decl × U32)) (status : BlockVerdict) : Prop where
  terms : output.t = input.t
  names : output.env.names = input.env.names
  views : output.views = input.views
  grows : ArenasExtend input output
  packed : ∃ after, RepPacked output after ∧
    (∀ key d, before key = some d → after key = some d) ∧
    (∀ key d, after key = some d → before key = some d ∨
      (∃ pair ∈ members, pair.1 = d ∧ d.name = key)) ∧
    (status = .Ok () → ∀ pair ∈ members, after pair.1.name = some pair.1)

private theorem RecheckedRows.unchanged {input output : parse.Input} {before : U32 → Option env.Decl}
    {members : List (env.Decl × U32)} {status : BlockVerdict}
    (env : output.env = input.env) (terms : output.t = input.t)
    (views : output.views = input.views) (deps : output.dependencies = input.dependencies)
    (hp : RepPacked input before)
    (none : status = .Ok () → members = []) :
    RecheckedRows input output before members status := by
  refine ⟨terms, by rw [env], views, ?_, ⟨before, hp.store_congr env terms (congrArg (·.owners) views) deps,
    fun _ _ h => h, fun _ _ h => .inl h, ?_⟩⟩
  · simpa only [ArenasExtend, env, terms] using ArenasExtend.refl input
  · intro success pair mem
    rw [none success] at mem
    cases mem

private theorem RecheckedRows.refusedCore {input output : parse.Input}
    {before : U32 → Option env.Decl} {members : List (env.Decl × U32)}
    {err : error_ast.Error error.Diagnostic}
    (hp : RepPacked input before) (frame : RepFieldsEq input output) :
    RecheckedRows input output before members (.Err err) :=
  .unchanged frame.env frame.t frame.views frame.dependencies
    hp (by intro bad; cases bad)

private theorem RecheckedRows.input_congr {input middle output : parse.Input} {before : U32 → Option env.Decl}
    {members : List (env.Decl × U32)} {status : BlockVerdict}
    (env : middle.env = input.env) (terms : middle.t = input.t) (views : middle.views = input.views)
    (frame : RecheckedRows middle output before members status) :
    RecheckedRows input output before members status := by
  refine ⟨frame.terms.trans terms, frame.names.trans (congrArg (·.names) env), frame.views.trans views, ?_, frame.packed⟩
  simpa only [ArenasExtend, env, terms] using frame.grows

private theorem insertRecheckedRows {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter input result before,
      RepPacked input before →
      (∀ pair ∈ iter.val, PackedDeclOK input pair.1) →
      parse.Input.mutual_definitions_loop0_loop0 iter input names scope = .ok result →
      match result with
      | .inl output => RecheckedRows input output before iter.val (.Ok ())
      | .inr (status, output) => status ≠ .Ok () ∧ RecheckedRows input output before iter.val status := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter input result before hp rowOK call
  obtain ⟨⟨item, rest⟩, nextAt, call⟩ := bind_eq_ok call
  rcases intoIter_next nextAt with ⟨rfl, empty⟩ | ⟨⟨row, value⟩, rfl, order⟩
  · cases Result.ok_injective call
    exact .unchanged rfl rfl rfl rfl hp (fun _ => empty)
  · obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
    cases status with
    | Err err =>
      cases Result.ok_injective call
      have env := env_insert_err (insert_decl_env_err inserted)
      have unchanged := insert_decl_frame inserted
      exact ⟨(by intro bad; cases bad), .unchanged env
        (congrArg (·.t) unchanged.1) (congrArg (·.views) unchanged.1)
        (congrArg (·.dependencies) unchanged.1) hp (by intro bad; cases bad)⟩
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      have currentMember : (row, value) ∈ iter.val := by simp [order]
      have fromRest {pair : env.Decl × U32} (mem : pair ∈ rest.val) : pair ∈ iter.val := by
        rw [order]
        exact .tail _ mem
      obtain ⟨absent, put⟩ := insertDeclPacked hp (rowOK _ currentMember) inserted
      obtain ⟨_, _, nameArena, _, keys, _⟩ := env_insert_rows hp.envRows (insert_decl_env inserted)
      have shape := (insert_decl_frame inserted).1
      have terms := congrArg (·.t) shape
      have views := congrArg (·.views) shape
      have nextGrow : ArenasExtend input next := by
        simpa only [ArenasExtend, NamesPrefix, terms, nameArena, keys] using ArenasExtend.refl input
      have step := ih rest { next with count := next.count.wrapping_add 1#usize } result _
        (put.store_congr rfl rfl rfl rfl)
        (fun pair mem => packedDeclOfUnchanged nameArena terms (rowOK _ (fromRest mem))) call
      have compose (out : parse.Input) (res : BlockVerdict)
          (rec : RecheckedRows
            { next with count := next.count.wrapping_add 1#usize }
            out (Function.update before row.name (some row)) rest.val res) :
          RecheckedRows input out before iter.val res := by
        obtain ⟨rows, hrows, old, origin, allRows⟩ := rec.packed
        refine ⟨rec.terms.trans terms, rec.names.trans nameArena, rec.views.trans views, nextGrow.trans rec.grows,
          ⟨rows, hrows, ?_, ?_, ?_⟩⟩
        · intro key d read
          apply old
          by_cases same : key = row.name
          · rw [same, absent] at read
            cases read
          · rwa [Function.update_of_ne same]
        · intro key d read
          rcases origin key d read with fromPrior | ⟨pair, mem, isRow, keyEq⟩
          · by_cases same : key = row.name
            · subst key
              simp only [Function.update_self, Option.some.injEq] at fromPrior
              subst d
              exact .inr ⟨(row, value), currentMember, rfl, rfl⟩
            · exact .inl (by rwa [Function.update_of_ne same] at fromPrior)
          · exact .inr ⟨pair, fromRest mem, isRow, keyEq⟩
        · intro accepted pair mem
          rw [order] at mem
          rcases List.mem_cons.mp mem with rfl | restMem
          · exact old _ _ (Function.update_self _ _ _)
          · exact allRows accepted pair restMem
      cases result with
      | inl out => exact compose out (.Ok ()) step
      | inr stopped =>
        obtain ⟨status, out⟩ := stopped
        exact ⟨step.1, compose out status step.2⟩

private theorem validateRecheckedRows
    {defs : alloc.vec.Vec (env.Decl × U32)} {names : alloc.vec.Vec U32}
    {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ input iter result before,
      RepPacked input before →
      (∀ pair ∈ defs.val, PackedDeclOK input pair.1) →
      (∀ pair ∈ sliceRest iter, ∃ hints, pair.1.kind = .Definition pair.2 hints) →
      parse.Input.mutual_definitions_loop0 input defs names scope iter = .ok result →
      match result with
      | .inr output => RecheckedRows input output before defs.val (.Ok ())
      | .inl (status, output) => status ≠ .Ok () ∧ RecheckedRows input output before defs.val status := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih input iter result before hp wellFormed definitions call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨step, checked, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨iter, began, checked⟩ := bind_eq_ok checked
    obtain ⟨inserted, write, checked⟩ := bind_eq_ok checked
    have contents : iter.val = defs.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at began
      cases Result.ok_injective began
      rfl
    have posted := insertRecheckedRows iter input inserted before hp
      (fun p mem => wellFormed p (contents ▸ mem)) write
    cases inserted with
    | inr stopped =>
      obtain ⟨status, out⟩ := stopped
      cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      simpa only [contents] using posted
    | inl out =>
      cases Result.ok_injective checked
      simp only at call
      cases Result.ok_injective call
      simpa only [contents] using posted
  | some member =>
    obtain ⟨head, remainder⟩ := slice_next_rest popped
    have mem : member ∈ sliceRest iter := List.mem_of_head? head.symm
    obtain ⟨hints, defKind⟩ := definitions member mem
    have restDefs : ∀ pair ∈ sliceRest rest, ∃ hints, pair.1.kind = .Definition pair.2 hints := by
      intro pair present
      rw [remainder] at present
      exact definitions pair (List.mem_of_mem_tail present)
    obtain ⟨row, term⟩ := member
    cases step with
    | inl rejected =>
      simp only at call
      cases Result.ok_injective call
      unwind checked
      all_goals (cases Result.ok_injective checked)
      all_goals
        refine ⟨(by intro bad; cases bad), ?_⟩
        first
        | exact .unchanged rfl rfl rfl rfl hp (by intro bad; cases bad)
        | (have first := check_uninterpreted_expr_repStep hp.keys.keys.tables (by assumption)
           first
           | exact RecheckedRows.refusedCore hp first.fields
           | (have next := check_uninterpreted_expr_repStep
                (by rw [first.fields.env]; exact hp.keys.keys.tables) (by assumption)
              have frame := first.fields.trans next.fields
              first
              | exact RecheckedRows.refusedCore hp frame
              | exact .unchanged frame.env ((Layered.Check.validate_definition_terms defKind ‹_›).trans frame.t)
                  frame.views frame.dependencies hp (by intro bad; cases bad)))
    | inr success =>
      cases success with
      | inr _ =>
        unwind checked
        all_goals cases Result.ok_injective checked
      | inl state =>
        obtain ⟨next, nextDecls, nextNames, nextScope, nextIter⟩ := state
        have same : next.env = input.env ∧ next.views = input.views ∧ next.t = input.t ∧
            next.dependencies = input.dependencies ∧
            nextDecls = defs ∧ nextNames = names ∧ nextScope = scope ∧ nextIter = rest := by
          unwind checked
          all_goals (cases Result.ok_injective checked)
          have first := check_uninterpreted_expr_repStep hp.keys.keys.tables (by assumption)
          have next := check_uninterpreted_expr_repStep
            (by rw [first.fields.env]; exact hp.keys.keys.tables) (by assumption)
          have frame := first.fields.trans next.fields
          exact ⟨frame.env, frame.views, (Layered.Check.validate_definition_terms defKind ‹_›).trans frame.t,
            frame.dependencies, rfl, rfl, rfl, rfl⟩
        obtain ⟨env, views, terms, deps, defsEq, namesEq, scopeEq, iterEq⟩ := same
        simp only [defsEq, namesEq, scopeEq, iterEq] at call
        have transported : ∀ (pair : Kernel.env.Decl × U32), pair ∈ defs.val → PackedDeclOK next pair.1 :=
          fun pair h => packedDeclOfUnchanged (congrArg (·.names) env) terms (wellFormed pair h)
        have tail := ih next rest result before (hp.store_congr env terms (congrArg (·.owners) views) deps)
          transported restDefs call
        cases result with
        | inr out => exact tail.input_congr env terms views
        | inl stopped =>
          obtain ⟨status, out⟩ := stopped
          exact ⟨tail.1, tail.2.input_congr env terms views⟩

private theorem recheckRowsPacked {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {defs : alloc.vec.Vec (env.Decl × U32)} {status : BlockVerdict}
    (hp : RepPacked s rows) (wellFormed : ∀ pair ∈ defs.val, PackedDeclOK s pair.1)
    (definitions : ∀ pair ∈ defs.val, ∃ hints, pair.1.kind = .Definition pair.2 hints)
    (call : s.mutual_definitions defs = .ok (status, s')) :
    RecheckedRows s s' rows defs.val status := by
  unfold parse.Input.mutual_definitions at call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .unchanged rfl rfl rfl rfl hp (by intro bad; cases bad)
  · iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨it, started, call⟩ := bind_eq_ok call
    obtain ⟨returned, validated, call⟩ := bind_eq_ok call
    have contents : sliceRest it = defs.val := by
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
        core.slice.Slice.iter at started
      cases Result.ok_injective started
      simp [sliceRest, alloc.vec.Vec.val]
    have frame := validateRecheckedRows s it returned rows hp wellFormed
      (fun p mem => definitions p (contents ▸ mem)) validated
    cases returned with
    | inr out =>
      cases Result.ok_injective call
      exact frame
    | inl stopped =>
      obtain ⟨verdict, out⟩ := stopped
      cases Result.ok_injective call
      exact frame.2

private theorem splitBlockDecoding {cfg : limits.Config} {br : parse.artifact.decls.BlockReader} {s s' : parse.Input}
    {grp : parse.artifact.decls.Group} {size start : Usize} {rd' : parse.artifact.wire.Reader}
    {res : BlockVerdict} :
    ∀ index reader declarations,
      index.val ≤ size.val →
      readBlockLoop0At cfg br br.block s reader grp size start declarations index = .ok (res, s', rd') →
      (s' = s ∧ res ≠ .Ok ()) ∨
      ∃ (decoded : List env.Decl) (after : parse.artifact.wire.Reader) (complete : alloc.vec.Vec env.Decl),
        decoded.length = size.val - index.val ∧
        DeclarationReads br s grp start index reader decoded after ∧
        complete.val = declarations.val ++ decoded ∧
        readBlockLoop0At cfg br br.block s after grp size start complete size = .ok (res, s', rd') := by
  intro index reader declarations inBounds
  generalize measured : size.val - index.val = remaining
  induction remaining using Nat.strong_induction_on generalizing index reader declarations with
  | ind remaining ih =>
    intro call
    by_cases more : index.val < size.val
    · have step := call
      rw [readBlockLoop0At.eq_def] at step
      have test : index < size := more
      simp only [test, ↓reduceIte, lift, bind_ok] at step
      obtain ⟨⟨status, middle⟩, read, step⟩ := bind_eq_ok step
      cases status with
      | Err failure =>
        cases Result.ok_injective step
        exact .inl ⟨rfl, by intro impossible; cases impossible⟩
      | Ok row =>
        obtain ⟨extended, pushed, step⟩ := bind_eq_ok step
        let next := index.wrapping_add 1#usize
        have advance : next.val = index.val + 1 := usize_wrapping_succ_val index more (by scalar_tac)
        have smaller : size.val - next.val < remaining := by omega
        rcases ih _ smaller next middle extended (by omega) rfl step with unchanged | decoded
        · exact .inl unchanged
        · obtain ⟨decoded, after, complete, len, readRest, membersAt, finalized⟩ := decoded
          refine .inr ⟨row :: decoded, after, complete, by simp only [List.length_cons]; omega,
            .cons read readRest, ?_, finalized⟩
          rw [membersAt, Leap.Refinement.Models.vec_push_val pushed, List.append_assoc, List.singleton_append]
    · have atEnd : index = size := UScalar.eq_of_val_eq (by omega)
      subst index
      exact .inr ⟨[], reader, declarations, (Nat.sub_self _).symm.trans measured, .nil, by simp, call⟩

private theorem packedDecodedBlock {br : parse.artifact.decls.BlockReader}
    {s : parse.Input} {group : parse.artifact.decls.Group} {start index : Usize}
    {reader tail : parse.artifact.wire.Reader} {decoded : List env.Decl}
    (phys : TermsPhysOK s.t) (bounds : BlockHandleBounds s br.rows br.imported)
    (trace : DeclarationReads br s group start index reader decoded tail) :
    ∀ d ∈ decoded, PackedDeclOK s d := by
  induction trace with
  | nil => simp
  | cons read _ ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact readPackedDecl phys bounds read
    · exact ih d rest

private theorem registerRecheckedRows {br : parse.artifact.decls.BlockReader}
    {number : U32} {group : parse.artifact.decls.Group} {size start index : Usize}
    {reader : parse.artifact.wire.Reader} :
    ∀ iter input output tail rows,
      RepPacked input rows →
      br.read_block_loop0_loop0 iter number input reader group size start index .Partial =
        .ok (output, tail) →
      ArenasExtend input output ∧ RepPacked output rows := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro loop ih iter input output tail rows hp call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨ArenasExtend.refl _, hp⟩
  | some entry =>
    rcases entry with ⟨_, _⟩
    simp only [lift, bind_ok] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨next, registered, call⟩ := bind_eq_ok call
    obtain ⟨terms, env, packed⟩ := register_artifact_declaration_sim hp registered
    have grow : ArenasExtend input next := by
      simpa only [ArenasExtend, terms, env] using ArenasExtend.refl input
    obtain ⟨restGrow, post⟩ := ih rest next output tail rows packed call
    exact ⟨grow.trans restGrow, post⟩

private structure BlockFinishFrame (input : parse.Input) (before : U32 → Option env.Decl)
    (declarations : List env.Decl) (status : BlockVerdict) (output : parse.Input) : Prop where
  rows : ∃ after, ArenasExtend input output ∧ RepPacked output after ∧
    (∀ n d, before n = some d → after n = some d) ∧
    (∀ n d, after n = some d → before n = some d ∨ (d ∈ declarations ∧ d.name = n)) ∧
    (status = .Ok () → ∀ d ∈ declarations, after d.name = some d)

private theorem BlockFinishFrame.refused {input : parse.Input} {before : U32 → Option env.Decl}
    {declarations : List env.Decl} {err : error_ast.Error error.Diagnostic}
    (hp : RepPacked input before) : BlockFinishFrame input before declarations (.Err err) input :=
  ⟨⟨before, ArenasExtend.refl _, hp, fun _ _ h => h, fun _ _ h => .inl h, by intro impossible; cases impossible⟩⟩

private theorem recheckedColumns {input : parse.Input} {declarations : List env.Decl}
    {defs : List (env.Decl × U32)}
    (form : ∀ d ∈ declarations, PackedDeclOK input d)
    (operands : List.Forall₂ RecheckedDefinition declarations defs) :
    defs.map Prod.fst = declarations ∧
      ∀ pair ∈ defs, PackedDeclOK input pair.1 ∧ ∃ hints, pair.1.kind = .Definition pair.2 hints := by
  induction operands with
  | nil => simp
  | @cons d pair ds pairs binding rest ih =>
    obtain ⟨first, shape⟩ := binding
    obtain ⟨list, more⟩ := ih (fun d mem => form d (.tail _ mem))
    refine ⟨by simp only [List.map_cons, list, first], ?_⟩
    intro member mem
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact ⟨first.symm ▸ form d (by simp), first.symm ▸ shape⟩
    · exact more member inTail

private theorem BlockFinishFrame.rechecked {input checked output : parse.Input}
    {before : U32 → Option env.Decl} {declarations : List env.Decl} {defs : List (env.Decl × U32)}
    {status : BlockVerdict}
    (columns : defs.map Prod.fst = declarations)
    (trace : RecheckedRows input checked before defs status)
    (register : ∀ after, RepPacked checked after → ArenasExtend checked output ∧ RepPacked output after) :
    BlockFinishFrame input before declarations status output := by
  obtain ⟨after, ready, oldRows, newRows, allRows⟩ := trace.packed
  obtain ⟨grow, packed⟩ := register after ready
  refine ⟨⟨after, trace.grows.trans grow, packed, oldRows, ?_, ?_⟩⟩
  · intro key d read
    rcases newRows key d read with old | ⟨pair, mem, represented, keyEq⟩
    · exact .inl old
    · subst d
      exact .inr ⟨columns ▸ List.mem_map_of_mem mem, keyEq⟩
  · intro accepted d mem
    rw [← columns] at mem
    obtain ⟨pair, inDefs, rfl⟩ := List.mem_map.mp mem
    exact allRows accepted pair inDefs

private def BlockQuotientFrame (input : parse.Input) (before : U32 → Option env.Decl)
    (declarations : List env.Decl) :
    (parse.artifact.decls.Directory × parse.Input) ⊕
      (BlockVerdict × parse.Input × parse.artifact.wire.Reader) → Prop
  | .inl (_, checked) => ArenasExtend input checked ∧ RepPacked checked before ∧
      ∀ d ∈ declarations, PackedDeclOK checked d
  | .inr (status, checked, _) => status ≠ .Ok () ∧ ArenasExtend input checked ∧ RepPacked checked before

private theorem finishBlockPacked {cfg : limits.Config} {br : parse.artifact.decls.BlockReader}
    {input output : parse.Input} {before : U32 → Option env.Decl} {grp : parse.artifact.decls.Group}
    {reader tail : parse.artifact.wire.Reader} {size start : Usize}
    {declarations : alloc.vec.Vec env.Decl} {res : BlockVerdict}
    (hp : RepPacked input before) (wellFormed : ∀ d ∈ declarations.val, PackedDeclOK input d)
    (quotients : ∀ row display status checked,
      row ∈ declarations.val → quotientReplayedAt cfg input row display = Result.ok (status, checked) →
      ArenasExtend input checked ∧ RepPacked checked before ∧
        ∀ d ∈ declarations.val, PackedDeclOK checked d)
    (call : readBlockLoop0At cfg br br.block input reader grp size start declarations size =
      .ok (res, output, tail)) : BlockFinishFrame input before declarations.val res output := by
  rw [readBlockLoop0At.eq_def] at call
  simp only [lt_irrefl, ↓reduceIte] at call
  obtain ⟨isPartial, _, call⟩ := bind_eq_ok call
  obtain ⟨partialStep, partialAt, call⟩ := bind_eq_ok call
  cases partialStep with
  | inr rejected =>
    cases Result.ok_injective call
    split at partialAt
    · obtain ⟨enabled, _, partialAt⟩ := bind_eq_ok partialAt
      split at partialAt
      · iterate 3 obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨native, started, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨mapped, mappedAt, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨definitions, collected, partialAt⟩ := bind_eq_ok partialAt
        have readAt : mapped.iter = declarations := by
          cases Result.ok_injective mappedAt
          exact (Result.ok_injective started).symm
        have operands := partial_definitions_in_order readAt collected
        obtain ⟨columns, members⟩ := recheckedColumns wellFormed operands
        obtain ⟨⟨status, checked⟩, rechecked, partialAt⟩ := bind_eq_ok partialAt
        have after := recheckRowsPacked hp (fun _ h => (members _ h).1) (fun _ h => (members _ h).2) rechecked
        cases status with
        | Err error =>
          cases Result.ok_injective partialAt
          exact .rechecked columns after (fun _ h => ⟨ArenasExtend.refl _, h⟩)
        | Ok admitted =>
          open_block_finish partialAt
          iterate 2 obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨⟨_, _⟩, registered, partialAt⟩ := bind_eq_ok partialAt
          cases Result.ok_injective partialAt
          cases admitted
          exact .rechecked columns after (fun _ h => registerRecheckedRows _ _ _ _ _ h registered)
      · cases Result.ok_injective partialAt
    · cases Result.ok_injective partialAt
  | inl proceed =>
    cases proceed
    open_block_finish call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨links, linksAt, call⟩ := bind_eq_ok call
    cases links with
    | inr rejected =>
      cases Result.ok_injective call
      unwind linksAt
      all_goals first | (cases Result.ok_injective linksAt; exact .refused hp) | cases Result.ok_injective linksAt
    | inl proceed =>
      cases proceed
      open_block_finish call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨bootstrap, bootstrapAt, call⟩ := bind_eq_ok call
      cases bootstrap with
      | inr rejected =>
        cases Result.ok_injective call
        unwind bootstrapAt
        all_goals first | (cases Result.ok_injective bootstrapAt; exact .refused hp) | cases Result.ok_injective bootstrapAt
      | inl proceed =>
        cases proceed
        open_block_finish call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨quotientStep, quotientAt, call⟩ := bind_eq_ok call
        have checkedFrame : BlockQuotientFrame input before declarations.val quotientStep := by
          split at quotientAt
          · iterate 2 obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨selected, selectedAt, quotientAt⟩ := bind_eq_ok quotientAt
            have stepEq : selected = quotientStep := by
              cases selected <;> exact Result.ok_injective quotientAt
            subst quotientStep
            split at selectedAt
            · obtain ⟨row, rowAt, selectedAt⟩ := bind_eq_ok selectedAt
              obtain ⟨display, _, selectedAt⟩ := bind_eq_ok selectedAt
              obtain ⟨⟨status, checked⟩, check, selectedAt⟩ := bind_eq_ok selectedAt
              have post := quotients row display status checked
                (List.mem_of_getElem? (vector_index_at rowAt)) check
              cases status with
              | Err err =>
                cases Result.ok_injective selectedAt
                exact ⟨(by intro bad; cases bad), post.1, post.2.1⟩
              | Ok _ =>
                cases Result.ok_injective selectedAt
                exact post
            · cases Result.ok_injective selectedAt
              exact ⟨ArenasExtend.refl _, hp, wellFormed⟩
          · cases Result.ok_injective quotientAt
            exact ⟨ArenasExtend.refl _, hp, wellFormed⟩
        cases quotientStep with
        | inr stopped =>
          obtain ⟨status, checked, _⟩ := stopped
          cases Result.ok_injective call
          exact ⟨⟨before, checkedFrame.2.1, checkedFrame.2.2, fun _ _ h => h,
            fun _ _ h => .inl h, fun bad => (checkedFrame.1 bad).elim⟩⟩
        | inl selected =>
          obtain ⟨directory, checked⟩ := selected
          obtain ⟨grows, physical, rowOK⟩ := checkedFrame
          open_block_finish call
          iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨status, _, call⟩ := bind_eq_ok call
          cases status with
          | Err _ =>
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            exact ⟨⟨before, grows, physical, fun _ _ h => h, fun _ _ h => .inl h, by intro bad; cases bad⟩⟩
          | Ok count =>
            open_block_finish call
            obtain ⟨installed, registered, call⟩ := bind_eq_ok call
            have order :
                ((alloc.vec.Vec.deref_mut declarations).2
                  (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut declarations).1)).val =
                  declarations.val.reverse := by
              simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse, Slice.from_val]
            have physicalCount : RepPacked { checked with count } before := physical.store_congr rfl rfl rfl rfl
            have installedRows := insertBlockRowsPacked _ { checked with count } 0#usize installed _ physicalCount
              (fun d mem => packedDeclOfUnchanged (a := checked) (b := { checked with count }) rfl rfl (rowOK d (by simpa only [order, List.mem_reverse] using mem))) registered
            cases installed with
            | inl returned =>
              obtain ⟨out, last⟩ := returned
              cases Result.ok_injective call
              obtain ⟨after, _, ext, hp', kept, origins, complete⟩ := installedRows
              exact ⟨⟨after, grows.trans ext, hp', kept,
                by simpa only [order, List.mem_reverse] using origins,
                fun _ => by simpa only [order, List.mem_reverse] using complete⟩⟩
            | inr stopped =>
              obtain ⟨status, out, last⟩ := stopped
              cases Result.ok_injective call
              obtain ⟨bad, after, _, ext, hp', kept, origins⟩ := installedRows
              exact ⟨⟨after, grows.trans ext, hp', kept,
                by simpa only [order, List.mem_reverse] using origins, fun success => (bad success).elim⟩⟩

private theorem blockReadPayloadFacts {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {size start : Usize} {decoded : List env.Decl} {rows' : U32 → Option env.Decl}
    (read : DeclarationReads br s grp start 0#usize rd decoded rd')
    (length : decoded.length = size.val)
    (grows : ArenasExtend s s')
    (installed : ∀ d ∈ decoded, rows' d.name = some d) :
    ∃ pls,
      ModuleWire.readMany size.val ModuleWire.readPayload (MultiProcess.bytesOfU8List rd.remaining.val) =
        some (pls, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
      (∀ j < size.val, ∃ h d, br.rows.declarations.val[start.val + j]? = some h ∧ rows' h = some d) ∧
      (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
          (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
        PayloadDenotation s br.rows br.imported decNames decLevels decTerms ν deps →
        ∀ (j : Nat) dm pl sr, j < size.val → pls[j]? = some pl →
          Model.decodeRow decNames decLevels decTerms dm pl = some sr →
          ∃ h d, br.rows.declarations.val[start.val + j]? = some h ∧
            rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps (start.val + j))) := by
  obtain ⟨records, actual, consumed, semantics⟩ := read.decoded
  refine ⟨records.map Prod.fst, ?_, ?_, ?_⟩
  · rw [← length]
    exact consumed
  · intro j inBounds
    have inside : j < decoded.length := by rwa [length]
    let d := decoded[j]
    have atRow : decoded[j]? = some d := List.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩
    exact ⟨d.name, d, declarationReadKeys read j d atRow, installed d (List.mem_of_getElem? atRow)⟩
  · intro _ _ _ _ _ tables j dm pl sr _ atPayload decode
    rw [List.getElem?_map] at atPayload
    obtain ⟨pair, atRecord, rfl⟩ := Option.map_eq_some_iff.mp atPayload
    have atRow : decoded[j]? = some pair.2 := by rw [← actual, List.getElem?_map, atRecord]; rfl
    have recAt : (records.map Prod.fst)[j]? = some pair.1 := by rw [List.getElem?_map, atRecord]; rfl
    have located := declarationReadKeys read j pair.2 atRow
    have reads : PayloadFieldsRead br.rows br.imported pair.1 pair.2 := by
      obtain ⟨i, samePayload⟩ := List.getElem?_eq_some_iff.mp recAt
      obtain ⟨k, sameRow⟩ := List.getElem?_eq_some_iff.mp atRow
      rw [← samePayload, ← sameRow]
      exact (List.forall₂_iff_get.mp semantics).2 j i k
    exact ⟨pair.2.name, pair.2, located, installed pair.2 (List.mem_of_getElem? atRow),
      (tables.row located reads decode).mono grows⟩

private theorem readBlockPackedFromFrames {cfg : limits.Config} {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {size start : Usize}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ br.rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ br.rows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (quotients : ∀ row display status checked,
      PackedDeclOK s row →
      quotientReplayedAt cfg s row display = Result.ok (status, checked) →
      ArenasExtend s checked ∧ RepPacked checked rows ∧
        ∀ d, PackedDeclOK s d → PackedDeclOK checked d)
    (hcall : readBlockAt cfg br s rd grp size start =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ ∃ j < size.val, br.rows.declarations.val[start.val + j]? = some h) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany size.val ModuleWire.readPayload (MultiProcess.bytesOfU8List rd.remaining.val) =
            some (pls, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
          (∀ j < size.val, ∃ h d,
            br.rows.declarations.val[start.val + j]? = some h ∧ rows' h = some d) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) br.rows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) br.rows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              br.rows.terms.val decTerms.toList →
            (∀ i h, br.rows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              br.imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (j : Nat) dm pl sr, j < size.val → pls[j]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, br.rows.declarations.val[start.val + j]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps (start.val + j)))) := by
  obtain unchanged | terminal := splitBlockDecoding 0#usize rd (alloc.vec.Vec.new env.Decl)
    (by scalar_tac) hcall
  · obtain ⟨rfl, rejected⟩ := unchanged
    exact ⟨rows, ArenasExtend.refl _, hp, fun _ _ h => h, fun _ _ h => .inl h,
      fun accepted => (rejected accepted).elim⟩
  · obtain ⟨decoded, after, complete, count, trace, members, finalize⟩ := terminal
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, alloc.vec.Vec.new,
      alloc.vec.Vec.from_val, List.nil_append] at count members
    have wellFormed := packedDecodedBlock hp.terms.phys hbounds trace
    have ready : ∀ d ∈ complete.val, PackedDeclOK s d := by simpa only [members] using wellFormed
    have published := finishBlockPacked hp ready
      (fun row display verdict checked mem call => by
        obtain ⟨grow, phys, good⟩ := quotients row display verdict checked (ready row mem) call
        exact ⟨grow, phys, fun d mem => good d (ready d mem)⟩) finalize
    obtain ⟨rows', frame, physically, keep, origins, completeRows⟩ := published.rows
    rw [members] at origins completeRows
    refine ⟨rows', frame, physically, keep, ?_, ?_⟩
    · intro key d read
      rcases origins key d read with old | ⟨mem, keyEq⟩
      · exact .inl old
      · obtain ⟨j, inRange, atRow⟩ := List.getElem_of_mem mem
        have hcell := List.getElem?_eq_some_iff.mpr ⟨inRange, atRow⟩
        exact .inr ⟨j, count ▸ inRange, keyEq ▸ declarationReadKeys trace j d hcell⟩
    · intro accepted
      subst res
      obtain ⟨rfl, _⟩ := block_publication_calls finalize
      obtain ⟨payloads, bytes, present, semantics⟩ :=
        blockReadPayloadFacts trace count frame (completeRows rfl)
      refine ⟨payloads, bytes, present, ?_⟩
      intro names levels terms ν deps nms lvs tms decls imports j dm pl sr inBounds payload decoded
      exact semantics _ _ _ _ _ ⟨nms, lvs, tms, decls, imports⟩ j dm pl sr inBounds payload decoded

private def HintEdit (s : scope_backend.Storage) (out : Option U32 × scope_backend.Storage) : Prop :=
  out.2.hints = s.hints ∨ ∃ id tag, out.1 = some id ∧ id.val = termLen s ∧
    scope_backend.TermHints.insert s.hints tag id = .ok out.2.hints

private theorem HintEdit.apply {s : scope_backend.Storage} {out : Option U32 × scope_backend.Storage}
    {node : expr_ast.Node} (wf : TermStoreWF s) (spec : NodeSpec s node out)
    (prior : Layered.Check.HintChainsOK s)
    (headsFlat : s.hints.heads.base.flat = none) (prevFlat : s.hints.previous.base.flat = none)
    (edit : HintEdit s out) :
    TermStoreWF out.2 ∧ Layered.Check.HintChainsOK out.2 ∧
      out.2.hints.heads.base.flat = none ∧ out.2.hints.previous.base.flat = none := by
  obtain ⟨index, next⟩ := out
  cases index with
  | none =>
    have same : next = s := spec
    subst next
    exact ⟨wf, prior, headsFlat, prevFlat⟩
  | some id =>
    have hw := spec.1
    have grow := arenaLen_le_of_extends wf.packed hw.packed spec.2.1.packed
    refine ⟨hw, ?_⟩
    rcases edit with same | ⟨key, tag, equals, fresh, inserted⟩
    · change next.hints = s.hints at same
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, same.symm ▸ headsFlat, same.symm ▸ prevFlat⟩
      · intro k n read
        exact (prior.headsIn k n (by rwa [same] at read)).trans_le grow
      · rw [same]
        exact prior.prevDown
      · intro n p read
        exact (prior.prevKeysIn n p (by rwa [same] at read)).trans_le grow
      · rw [same]
        exact prior.prevInj
      · rw [same]
        exact prior.headNotPrev
      · rw [same]
        exact prior.headsInj
    · cases Option.some.inj equals
      obtain ⟨head, atHead, heads, prev, _⟩ := hintInsertLookup inserted
      obtain ⟨headsBase, prevBase⟩ := hintInsert_flats inserted
      have headsNone := headsBase.trans headsFlat
      have prevNone := prevBase.trans prevFlat
      obtain ⟨stored, atKey, _⟩ := spec.2.2.1
      have bound := termCell_some_lt hw.packed atKey
      exact ⟨hintChains_after_insert prior fresh.symm bound grow atHead heads prev,
        headsNone, prevNone⟩

private theorem storageNodeHintEdit {s : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {out : Option U32 × scope_backend.Storage} (wf : TermStoreWF s)
    (call : s.node node poly true = .ok out) : HintEdit s out := by
  obtain ⟨index, next⟩ := out
  cases index with
  | none =>
    have same : next = s := storage_node_none wf call
    subst next
    exact .inl rfl
  | some id =>
    rcases constructArtifact_hints wf (show s.construct_artifact node poly = _ from call)
      with same | ⟨fresh, tag, inserted⟩
    · exact .inl same
    · exact .inr ⟨id, tag, rfl, fresh, inserted⟩

private def FastStoreEdit (s : scope_backend.Storage) (out : Option U32 × scope_backend.Storage) : Prop :=
  HintEdit s out ∧ out.2.strs = s.strs

private def CandidateHintEdit (s : scope_backend.Storage) : Unit ⊕ (U32 × scope_backend.Storage) → Prop
  | .inl _ => True
  | .inr (_, found) => found.hints = s.hints ∧ found.strs = s.strs

private theorem boundCandidatesHints (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (ph : alloc.sync.Arc hint_index.HintIndex) (idx : U32) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph idx hi = .ok out →
      CandidateHintEdit s out := by
  partial_induct scope_backend.Storage.intern_bound_loop0_loop0
  intro loop ih iter out call
  unwind call
  all_goals first | exact ih _ _ call | (cases Result.ok_injective call; trivial)

private theorem binaryCandidatesHints (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32)
    (ib : Bool) (ph : alloc.sync.Arc hint_index.HintIndex) (nd : expr_ast.Node) (hi : hint_index.HintIndex) :
    ∀ iter out, scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = .ok out → CandidateHintEdit s out := by
  partial_induct scope_backend.Storage.intern_binary_loop0_loop0
  intro loop ih iter out call
  unwind call
  all_goals first | exact ih _ _ call | (cases Result.ok_injective call; trivial)

private theorem boundCandidatesHints' {s : scope_backend.Storage} {i : U32} {hash : U64} {tag : U32}
    {ph : alloc.sync.Arc hint_index.HintIndex} {idx : U32} {hi : hint_index.HintIndex} {iter out}
    (call : scope_backend.Storage.intern_bound_loop0_loop0 iter s i hash tag ph idx hi = .ok out) :
    CandidateHintEdit s out :=
  boundCandidatesHints s i hash tag ph idx hi iter out call

private theorem binaryCandidatesHints' {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {len : Usize} {hash : U64} {tag : U32} {ib : Bool}
    {ph : alloc.sync.Arc hint_index.HintIndex} {nd : expr_ast.Node} {hi : hint_index.HintIndex} {iter out}
    (call : scope_backend.Storage.intern_binary_loop0_loop0 iter s kind binder tw a b len hash tag ib
      ph nd hi = .ok out) : CandidateHintEdit s out :=
  binaryCandidatesHints s kind binder tw a b len hash tag ib ph nd hi iter out call

private theorem slowPushHints {s : scope_backend.Storage} {node : expr_ast.Node} {poly : Bool}
    {out : Option U32 × scope_backend.Storage} (wf : TermStoreWF s)
    (call : s.push_node_slow node poly = .ok out) :
    out.2.hints = s.hints ∧ ∀ id, out.1 = some id → id.val = termLen s := by
  obtain ⟨idx, after⟩ := out
  cases idx with
  | none =>
    have same : after = s := push_node_slow_spec wf call
    exact ⟨congrArg scope_backend.Storage.hints same, fun _ impossible => by cases impossible⟩
  | some id =>
    obtain ⟨index, hints⟩ := pushSlow_fresh_hints wf call
    exact ⟨hints, fun _ h => Option.some.inj h ▸ index⟩

private theorem binaryPushHints {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {a b : U32} {out : Option (Option U32) × scope_backend.Storage}
    (wf : TermStoreWF s) (isBinary : BinKind kind)
    (call : s.push_binary_inline kind binder a b = .ok out) :
    out.2.hints = s.hints ∧ ∀ id, out.1 = some (some id) → id.val = termLen s := by
  obtain ⟨idx, after⟩ := out
  refine ⟨binaryInline_hints call, ?_⟩
  intro id found
  change idx = some (some id) at found
  subst idx
  exact (push_binary_inline_spec wf (binNode_packed isBinary a b) call).2.2.2.2.1

private theorem nextHintIndex {s : scope_backend.Storage} {len : Usize} {id : U32}
    (wf : TermStoreWF s) (current : verified_arena.Arena.len s.packed = .ok len)
    (call : scope_backend.next_index len = .ok (some id)) : id.val = termLen s :=
  (next_index_some call).1.trans (arena_len_of_bounded wf.packed.bounded current)

private theorem boundLoopHintEdit (s : scope_backend.Storage) (i : U32) (hash : U64) (tag : U32)
    (wf : TermStoreWF s) :
    ∀ next out, scope_backend.Storage.intern_bound_loop0 next s i hash tag = .ok out → FastStoreEdit s out := by
  partial_induct scope_backend.Storage.intern_bound_loop0
  intro loop ih next out call
  cases next with
  | none =>
    obtain ⟨packed, _, call⟩ := bind_eq_ok call
    obtain ⟨picked, pickedAt, call⟩ := bind_eq_ok call
    cases picked with
    | inr out' =>
      cases Result.ok_injective call
      cases packed with
      | none => cases Result.ok_injective pickedAt
      | some found =>
        simp only [lift, bind_ok] at pickedAt
        obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
        obtain ⟨scan, scanned, pickedAt⟩ := bind_eq_ok pickedAt
        cases scan with
        | inl missed => cases Result.ok_injective pickedAt
        | inr found =>
          obtain ⟨_, _⟩ := found
          cases Result.ok_injective pickedAt
          obtain ⟨hints, strs⟩ := boundCandidatesHints' scanned
          exact ⟨.inl hints, strs⟩
    | inl missed =>
      simp only at call
      rcases ite_ok call with ⟨small, call⟩ | ⟨large, call⟩
      · wind call
        all_goals
          cases Result.ok_injective call
          first
          | exact ⟨.inl rfl, rfl⟩
          | exact ⟨.inr ⟨_, tag, rfl, nextHintIndex wf (by assumption) (by assumption),
              by assumption⟩, rfl⟩
      · rcases ite_ok call with ⟨wide, call⟩ | ⟨huge, call⟩
        · wind call
          all_goals
            cases Result.ok_injective call
            first
            | exact ⟨.inl rfl, rfl⟩
            | exact ⟨.inr ⟨_, tag, rfl, nextHintIndex wf (by assumption) (by assumption),
                by assumption⟩, rfl⟩
        · simp only [lift, bind_ok] at call
          rcases ite_ok call with ⟨inline, call⟩ | ⟨slow, call⟩
          · wind call
            all_goals
              cases Result.ok_injective call
              first
              | exact ⟨.inl rfl, rfl⟩
              | exact ⟨.inr ⟨_, tag, rfl, nextHintIndex wf (by assumption) (by assumption),
                  by assumption⟩, rfl⟩
          · obtain ⟨⟨found, store⟩, write, call⟩ := bind_eq_ok call
            obtain ⟨hints, fresh⟩ := slowPushHints wf write
            have strs := storage_push_node_slow_strs (by intro str impossible; cases impossible) write
            cases found with
            | none => cases Result.ok_injective call; exact ⟨.inl hints, strs⟩
            | some id =>
              obtain ⟨_, entered, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
              exact ⟨.inr ⟨id, tag, rfl, fresh id rfl, by rwa [hints] at entered⟩, strs⟩
  | some id =>
    simp only [lift, bind_ok] at call
    obtain ⟨row, _, call⟩ := bind_eq_ok call
    obtain ⟨picked, pickedAt, call⟩ := bind_eq_ok call
    cases picked with
    | inl missed =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      exact ih _ _ call
    | inr found =>
      cases Result.ok_injective call
      cases row with
      | none => cases Result.ok_injective pickedAt
      | some row =>
        obtain ⟨kind, _, pickedAt⟩ := bind_eq_ok pickedAt
        obtain ⟨hit, hitAt, pickedAt⟩ := bind_eq_ok pickedAt
        cases kind with
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hitAt
          cases Result.ok_injective hitAt
          cases Result.ok_injective pickedAt
        | true =>
          rw [ite_eq_left rfl] at hitAt
          split at hitAt
          · cases Result.ok_injective hitAt
            cases Result.ok_injective pickedAt
            exact ⟨.inl rfl, rfl⟩
          · cases Result.ok_injective hitAt
            cases Result.ok_injective pickedAt

private theorem boundHintEdit {s : scope_backend.Storage} {i : U32} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s) (call : s.intern_bound i = .ok out) : FastStoreEdit s out := by
  unfold scope_backend.Storage.intern_bound at call
  unwind call
  exact boundLoopHintEdit s i _ _ wf _ _ call


private def BinaryLoopHintEdit (s : scope_backend.Storage) :
    (Option U32 × scope_backend.Storage) ⊕ (U32 × scope_backend.Storage) → Prop
  | .inl out => FastStoreEdit s out
  | .inr (id, out) => FastStoreEdit s (some id, out)

private theorem binaryLoopHintEdit (s : scope_backend.Storage) (kind : scope_backend.PackedKind)
    (binder : Bool) (tw : U64) (a b : U32) (len : Usize) (hash : U64) (tag : U32) (base : Bool)
    (wf : TermStoreWF s) (isBinary : BinKind kind) :
    ∀ next out, scope_backend.Storage.intern_binary_loop0 s kind binder tw a b len hash tag base next =
      .ok out → BinaryLoopHintEdit s out := by
  partial_induct scope_backend.Storage.intern_binary_loop0
  intro loop ih next out call
  obtain ⟨step, stepAt, call⟩ := bind_eq_ok call
  cases next with
  | none =>
    obtain ⟨picked, pickedAt, stepAt⟩ := bind_eq_ok stepAt
    cases picked with
    | inr found =>
      cases Result.ok_injective stepAt
      cases Result.ok_injective call
      split at pickedAt
      · obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
        split at pickedAt
        · cases Result.ok_injective pickedAt
        · simp only [lift, bind_ok] at pickedAt
          obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
          obtain ⟨_, _, pickedAt⟩ := bind_eq_ok pickedAt
          obtain ⟨hit, scanned, pickedAt⟩ := bind_eq_ok pickedAt
          cases hit with
          | inl _ => cases Result.ok_injective pickedAt
          | inr returned =>
            obtain ⟨_, _⟩ := returned
            cases Result.ok_injective pickedAt
            obtain ⟨hints, strs⟩ := binaryCandidatesHints' scanned
            exact ⟨.inl hints, strs⟩
      · cases Result.ok_injective pickedAt
    | inl kind' =>
      have sameKind : kind' = kind := by
        unwind pickedAt
        all_goals first | (cases Result.ok_injective pickedAt; rfl) | cases Result.ok_injective pickedAt
      subst kind'
      obtain ⟨⟨inline, store⟩, inlineAt, stepAt⟩ := bind_eq_ok stepAt
      obtain ⟨selected, selectedAt, stepAt⟩ := bind_eq_ok stepAt
      obtain ⟨written, writtenAt, stepAt⟩ := bind_eq_ok stepAt
      have selection : match selected with
        | .inl (next, key) => next.hints = s.hints ∧ key.val = termLen s ∧ next.strs = s.strs
        | .inr (_, next) => next.hints = s.hints ∧ next.strs = s.strs := by
        cases inline with
        | none =>
          cases (push_binary_inline_spec wf (binNode_packed isBinary a b) inlineAt : store = s)
          obtain ⟨built, builtAt, selectedAt⟩ := bind_eq_ok selectedAt
          obtain ⟨⟨key, next⟩, appended, selectedAt⟩ := bind_eq_ok selectedAt
          have both := slowPushHints wf appended
          have noString : ∀ str, built ≠ .Str str := by
            rcases isBinary with rfl | rfl | rfl <;> cases Result.ok_injective builtAt <;> intro _ impossible <;> cases impossible
          have strs := storage_push_node_slow_strs noString appended
          cases key with
          | none =>
            cases Result.ok_injective selectedAt
            exact ⟨both.1, strs⟩
          | some id =>
            cases Result.ok_injective selectedAt
            exact ⟨both.1, both.2 id rfl, strs⟩
        | some res =>
          have both := binaryPushHints wf isBinary inlineAt
          have strs := storage_push_binary_inline_strs inlineAt
          cases res with
          | none =>
            cases Result.ok_injective selectedAt
            exact ⟨both.1, strs⟩
          | some id =>
            cases Result.ok_injective selectedAt
            exact ⟨both.1, both.2 id rfl, strs⟩
      cases selected with
      | inl next =>
        obtain ⟨next, key⟩ := next
        simp only at writtenAt
        obtain ⟨hints, inserted, writtenAt⟩ := bind_eq_ok writtenAt
        cases Result.ok_injective writtenAt
        cases Result.ok_injective stepAt
        cases Result.ok_injective call
        exact ⟨.inr ⟨key, tag, rfl, selection.2.1, by rwa [selection.1] at inserted⟩, selection.2.2⟩
      | inr next =>
        cases Result.ok_injective writtenAt
        cases Result.ok_injective stepAt
        cases Result.ok_injective call
        exact ⟨.inl selection.1, selection.2⟩
  | some id =>
    unwind stepAt
    all_goals
      cases Result.ok_injective stepAt
      first | exact ih _ _ call | (cases Result.ok_injective call; exact ⟨.inl rfl, rfl⟩)

private theorem binaryHintEdit {s : scope_backend.Storage} {kind : scope_backend.PackedKind}
    {binder : Bool} {tw : U64} {a b : U32} {out : Option U32 × scope_backend.Storage}
    (wf : TermStoreWF s) (isBinary : BinKind kind)
    (call : s.intern_binary kind binder tw a b = .ok out) :
    FastStoreEdit s out := by
  unfold scope_backend.Storage.intern_binary at call
  simp only [lift, bind_ok] at call
  obtain ⟨len, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call
    exact ⟨.inl rfl, rfl⟩
  · split at call
    · cases Result.ok_injective call
      exact ⟨.inl rfl, rfl⟩
    · iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨result, step, call⟩ := bind_eq_ok call
      have edit := binaryLoopHintEdit s kind binder tw a b len _ _ _ wf isBinary _ result step
      cases result with
      | inl ended => cases Result.ok_injective call; exact edit
      | inr next =>
        obtain ⟨index, store⟩ := next
        cases Result.ok_injective call
        exact edit


private structure ReplayScopeSupport (s : scope_backend.Storage) : Prop where
  store : TermStoreWF s
  chains : Layered.Check.HintChainsOK s
  heads : s.hints.heads.base.flat = none
  previous : s.hints.previous.base.flat = none
  strings : ∀ i (str : alloc.sync.Arc String), arenaCell s.strs i = some str →
    ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
      alloc.string.String.from_utf8 v = .ok (.Ok str)

private theorem storageNodeSupport {s : scope_backend.Storage} {node : expr_ast.Node}
    {poly : Bool} {out : Option U32 × scope_backend.Storage}
    (call : s.node node poly true = .ok out) :
    ReplayScopeSupport s → ReplayScopeSupport out.2 := by
  intro prior
  obtain ⟨index, next⟩ := out
  cases index with
  | none =>
    have same := storage_node_none prior.store call
    subst next
    exact prior
  | some id =>
    obtain ⟨wf, hints, heads, prev⟩ :=
      (storageNodeHintEdit prior.store call).apply prior.store (storage_node_spec prior.store call)
        prior.chains prior.heads prior.previous
    exact ⟨wf, hints, heads, prev, storage_node_strs_utf8 prior.store prior.strings call⟩

private theorem termsNodeSupport {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
    (call : term.Terms.node t node = .ok out) :
    ReplayScopeSupport t.scope → ReplayScopeSupport out.2.scope := by
  obtain ⟨key, next⟩ := out
  unfold term.Terms.node scope_backend.Storage.construct at call
  obtain ⟨⟨idx, after⟩, made, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨_, _, made⟩ := bind_eq_ok made
  obtain ⟨ready, _, made⟩ := bind_eq_ok made
  cases ready with
  | true =>
    simp only [↓reduceIte] at made
    obtain ⟨_, _, made⟩ := bind_eq_ok made
    exact storageNodeSupport made
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    cases Result.ok_injective made
    exact id

private structure ScopeSupports (a b : scope_backend.Storage) : Prop where
  keep : ReplayScopeSupport a → ReplayScopeSupport b

private theorem ScopeSupports.refl (a : scope_backend.Storage) : ScopeSupports a a := ⟨id⟩

private theorem ScopeSupports.trans {a b c : scope_backend.Storage}
    (first : ScopeSupports a b) (following : ScopeSupports b c) : ScopeSupports a c :=
  ⟨following.keep ∘ first.keep⟩

open Lean Elab Tactic Meta in
elab "join_frame_steps " rel:ident identity:ident compose:ident : tactic => withMainContext do
  let relation ← realizeGlobalConstNoOverloadWithInfo rel
  let reflexive ← realizeGlobalConstNoOverloadWithInfo identity
  let transitive ← realizeGlobalConstNoOverloadWithInfo compose
  let frame (type : Expr) : MetaM (Option (Expr × Expr)) := do
    let type ← whnfR type
    if type.isAppOfArity relation 2 then
      return some (← whnf type.appFn!.appArg!, ← whnf type.appArg!)
    return none
  let some (start, finish) ← frame (← getMainTarget)
    | throwError "expected a frame relation"
  let mut edges := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if let some (a, b) ← frame decl.type then
        edges := edges.push (a, b, decl.toExpr)
  let mut reached := #[(start, ← mkAppM reflexive #[start])]
  for _ in [:edges.size + 1] do
    for (node, proof) in reached do
      if node == finish || (← isDefEq node finish) then
        closeMainGoal `join_frame_steps proof
        return
    let mut next := reached
    for (a, b, edge) in edges do
      unless next.any (fun (node, _) => node == b) do
        for (node, proof) in reached do
          if node == a || (← isDefEq node a) then
            let combined ← mkAppM transitive #[proof, edge]
            next := next.push (b, combined)
            break
    if next.size == reached.size then
      break
    reached := next
  throwError m!"the recorded calls do not connect {start} to {finish}"

open Lean.Parser.Tactic in
local macro "join_scope_steps" : tactic =>
  `(tactic| join_frame_steps ScopeSupports ScopeSupports.refl ScopeSupports.trans)

private theorem keepFastSupport {s : scope_backend.Storage} {node : expr_ast.Node}
    {out : Option U32 × scope_backend.Storage}
    (prior : ReplayScopeSupport s) (spec : NodeSpec s node out)
    (edit : FastStoreEdit s out) : ReplayScopeSupport out.2 := by
  obtain ⟨layout, hints, heads, prev⟩ :=
    edit.1.apply prior.store spec prior.chains prior.heads prior.previous
  exact ⟨layout, hints, heads, prev, fun _ _ cell => prior.strings _ _ (edit.2 ▸ cell)⟩

private theorem storageInternSupport {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32 × scope_backend.Storage}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = .ok out) :
    ScopeSupports s out.2 := by
  constructor
  intro prior
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern at call
  cases shape with
  | Bound index =>
    exact keepFastSupport prior (intern_bound_spec prior.store call) (boundHintEdit prior.store call)
  | Rigid key =>
    unwind call
    all_goals (cases Result.ok_injective call; exact prior)
  | App a b =>
    exact keepFastSupport prior (intern_binary_spec (Or.inl rfl) prior.store call)
      (binaryHintEdit prior.store (Or.inl rfl) call)
  | Bind lambda a b =>
    cases lambda with
    | false =>
      exact keepFastSupport prior (intern_binary_spec (Or.inr (Or.inr rfl)) prior.store call)
        (binaryHintEdit prior.store (Or.inr (Or.inr rfl)) call)
    | true =>
      exact keepFastSupport prior (intern_binary_spec (Or.inr (Or.inl rfl)) prior.store call)
        (binaryHintEdit prior.store (Or.inr (Or.inl rfl)) call)
  | Let a v b =>
    simp only [scope_backend.make_node, bind_ok] at call
    exact storageNodeSupport call prior
  | Proj n i a =>
    simp only [scope_backend.make_node, bind_ok] at call
    exact storageNodeSupport call prior

open Lean.Parser.Tactic in
local macro "keep_scope_support " prior:ident : tactic => `(tactic|
  (have source := $prior:ident
   refine ⟨⟨source.store.packed, source.store.extra, source.store.level_args,
    source.store.wide_masks, source.store.nats, source.store.strs,
    source.store.free_bounds, source.store.packedBound, source.store.extraLe,
    source.store.natsLe, source.store.strsLe, source.store.levelArgsBound,
    source.store.wideMasksBound⟩, ?_, source.heads, source.previous, source.strings⟩
   exact ⟨source.chains.headsIn, source.chains.prevDown, source.chains.prevKeysIn,
     source.chains.prevInj, source.chains.headNotPrev,
     source.chains.headsInj⟩))

private theorem saveBlockSupport {s s' : scope_backend.Storage} {e d r : U32}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block s e d r = .ok s') :
    ScopeSupports s s' := by
  constructor
  intro prior
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block at call
  unwind call
  (cases Result.ok_injective call; keep_scope_support prior)

private theorem saveSubstSupport {s s' : scope_backend.Storage} {e v d r : U32}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst s e v d r = .ok s') :
    ScopeSupports s s' := by
  constructor
  intro prior
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst at call
  unwind call
  all_goals (cases Result.ok_injective call; keep_scope_support prior)

private theorem saveAbstractSupport {s s' : scope_backend.Storage} {e target depth v : U32}
    (call : scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract s e target depth v = .ok s') :
    ScopeSupports s s' := by
  constructor
  intro prior
  unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at call
  unwind call
  (cases Result.ok_injective call; keep_scope_support prior)

private theorem setArgsSupport {s s' : scope_backend.Storage} {vs : alloc.vec.Vec U32}
    (call : scope_backend.Storage.set_arguments s vs = .ok s') :
    ScopeSupports s s' := by
  constructor
  intro prior
  unfold scope_backend.Storage.set_arguments at call
  unwind call
  all_goals (cases Result.ok_injective call; keep_scope_support prior)

private abbrev ReplaySupport (a b : term.Terms) : Prop :=
  ScopeSupports a.scope b.scope

private theorem ReplaySupport.refl (a : term.Terms) : ReplaySupport a a := ScopeSupports.refl a.scope

private theorem ReplaySupport.trans {a b c : term.Terms}
    (first : ReplaySupport a b) (following : ReplaySupport b c) : ReplaySupport a c :=
  ScopeSupports.trans first following

private theorem ReplaySupport.of_scope {a b : term.Terms} (same : b.scope = a.scope) :
    ReplaySupport a b := by
  change ScopeSupports a.scope b.scope
  rw [same]
  exact .refl _

private theorem substLevelSupport {t : term.Terms} {l : U32} {ps us : Slice U32}
    {out : U32 × term.Terms} (call : term.Terms.subst_level t l ps us = .ok out) :
    ReplaySupport t out.2 := by
  unfold term.Terms.subst_level at call
  unwind call
  (cases Result.ok_injective call; exact .refl _)

private theorem substLevelsLoopSupport (ps us : Slice U32) :
    ∀ it t keys out, term.Terms.instantiate_levels.subst_levels_loop ps us it t keys = .ok out →
      ReplaySupport t out.1 := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih it t keys out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact ReplaySupport.trans (substLevelSupport sub) (ih next t' v' out call)

private theorem substLevelsSupport {t : term.Terms} {ls ps us : Slice U32}
    {out : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = .ok out) :
    ReplaySupport t out.2 := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨mid, keys⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact substLevelsLoopSupport ps us iter t _ (mid, keys) loop

private theorem replayNodeSupport {t : term.Terms} {node : expr_ast.Node} {out : U32 × term.Terms}
    (call : term.Terms.node t node = .ok out) : ReplaySupport t out.2 :=
  ⟨termsNodeSupport call⟩

private theorem instantiateGoFrame (ps us : Slice U32) (R : term.Terms → term.Terms → Prop)
    (refl : ∀ t, R t t) (trans : ∀ {t mid out}, R t mid → R mid out → R t out)
    (level : ∀ {t l out}, term.Terms.subst_level t l ps us = .ok out → R t out.2)
    (levels : ∀ {t ls out}, term.Terms.instantiate_levels.subst_levels t ls ps us = .ok out → R t out.2)
    (node : ∀ {t n out}, term.Terms.node t n = .ok out → R t out.2) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = .ok out → R t out.2.1 := by
  partial_induct term.Terms.instantiate_levels.go
  intro loop ih t e cache out call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨cached, _, call⟩ := bind_eq_ok call
    cases cached with
    | some found => cases Result.ok_injective call; exact refl t
    | none =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨view, _, call⟩ := bind_eq_ok call
      obtain ⟨step, inspect, call⟩ := bind_eq_ok call
      cases step with
      | inr reused =>
        have same : reused.2.1 = t := by
          cases view with
          | «Sort» _ | Const _ _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ =>
            unwind inspect
            all_goals cases Result.ok_injective inspect
          | _ => cases Result.ok_injective inspect; rfl
        cases Result.ok_injective call
        rw [same]
        exact refl t
      | inl built =>
        obtain ⟨mid, scratch, next⟩ := built
        have update : R t mid := by
          cases view with
          | «Sort» l =>
            obtain ⟨⟨_, _⟩, subst, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact level subst
          | Const c empty =>
            obtain ⟨⟨_, _⟩, args, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            split at args
            · obtain ⟨_, _, args⟩ := bind_eq_ok args
              cases Result.ok_injective args
              exact refl t
            · iterate 3 obtain ⟨_, _, args⟩ := bind_eq_ok args
              obtain ⟨⟨_, _⟩, subst, args⟩ := bind_eq_ok args
              cases Result.ok_injective args
              exact levels subst
          | App a b | Lam a b | Pi a b =>
            obtain ⟨⟨_, _, _⟩, left, inspect⟩ := bind_eq_ok inspect
            obtain ⟨⟨_, _, _⟩, right, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact trans (ih _ _ _ _ left) (ih _ _ _ _ right)
          | Let a b c =>
            obtain ⟨⟨_, _, _⟩, type, inspect⟩ := bind_eq_ok inspect
            obtain ⟨⟨_, _, _⟩, value, inspect⟩ := bind_eq_ok inspect
            obtain ⟨⟨_, _, _⟩, body, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact trans (ih _ _ _ _ type) (trans (ih _ _ _ _ value) (ih _ _ _ _ body))
          | Proj n i a =>
            obtain ⟨⟨_, _, _⟩, child, inspect⟩ := bind_eq_ok inspect
            cases Result.ok_injective inspect
            exact ih _ _ _ _ child
          | _ => cases Result.ok_injective inspect
        iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact update
        · obtain ⟨⟨_, _⟩, made, call⟩ := bind_eq_ok call
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact trans update (node made)
  · cases Result.ok_injective call
    exact refl t

private theorem instantiateGoSupport (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = .ok out →
        ReplaySupport t out.2.1 :=
  instantiateGoFrame ps us ReplaySupport ReplaySupport.refl ReplaySupport.trans
    substLevelSupport substLevelsSupport replayNodeSupport

private theorem instantiateGoSupport' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = .ok out) :
    ReplaySupport t out.2.1 :=
  instantiateGoSupport ps us t e cache out call

private theorem instantiateSupport {t t' : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels t e ps us = .ok (i, t')) :
    ReplaySupport t t' := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [instantiateGoSupport']
  all_goals
    cases Result.ok_injective call
    first | exact ReplaySupport.refl _ | assumption

private theorem levelSupport {t : term.Terms} {node : level_ast.Univ} {out : U32 × term.Terms}
    (call : term.Terms.level t node = .ok out) : ReplaySupport t out.2 :=
  ReplaySupport.of_scope (terms_level_backing (l := out.1) call).1

open Lean.Parser.Tactic in
local macro "close_scope_support " h:ident : tactic => `(tactic|
  (subst_pairs
   try (cases Result.ok_injective $h:ident)
   first
   | exact ScopeSupports.refl _
   | assumption
   | join_scope_steps))

private theorem shiftSupport (amount : U32) :
    ∀ (s : scope_backend.Storage) (e cutoff : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e cutoff amount =
        .ok out → ScopeSupports s out.2 := by
  partial_induct verified_scope_engine.shift
  intro shift ih s e cutoff out call
  unwind call using [storageInternSupport]
  all_goals steps_with (ih _ _ _ _)
  all_goals close_scope_support call

private theorem shiftSupport' {s : scope_backend.Storage} {e cutoff amount : U32}
    {out : Option U32 × scope_backend.Storage}
    (call : verified_scope_engine.shift scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e cutoff amount = .ok out) : ScopeSupports s out.2 :=
  shiftSupport amount s e cutoff out call

private def scopeReadStore :
    (scope_backend.Storage × scope_store.Shape) ⊕ (Option U32 × scope_backend.Storage) →
      scope_backend.Storage
  | .inl rebuilt => rebuilt.1
  | .inr stopped => stopped.2

private theorem finishScopeSupport {s next : scope_backend.Storage} {found : Option U32}
    {out : Option U32 × scope_backend.Storage}
    (save : scope_backend.Storage → U32 → Result scope_backend.Storage)
    (saved : ∀ {before key after}, save before key = .ok after → ScopeSupports before after)
    (prior : ScopeSupports s next)
    (call : (match found with
      | some key => do
        let post ← save next key
        Result.ok (found, post)
      | none => Result.ok (none, next)) = .ok out) :
    ScopeSupports s out.2 := by
  cases found with
  | none => cases Result.ok_injective call; exact prior
  | some key =>
    obtain ⟨post, wrote, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact prior.trans (saved wrote)

open Lean.Parser.Tactic in
local macro "read_scope_child " h:ident " using " ih:ident "," prior:term " => " frame:ident : tactic =>
  `(tactic|
    (obtain ⟨⟨found, _⟩, visited, $h:ident⟩ := bind_eq_ok $h:ident
     have $frame:ident := ScopeSupports.trans $prior ($ih _ _ _ _ visited)
     cases found
     · cases Result.ok_injective $h:ident
       exact $frame:ident))

open Lean.Parser.Tactic in
local macro "scope_children " h:ident " using " ih:ident " from " s:ident : tactic =>
  `(tactic|
    (first
     | case App =>
        read_scope_child $h using $ih, (ScopeSupports.refl $s) => kept
        read_scope_child $h using $ih, kept => kept
        cases Result.ok_injective $h
        exact kept
     | case Bind =>
        simp only [lift, bind_ok] at $h:ident
        split at $h:ident
        · read_scope_child $h using $ih, (ScopeSupports.refl $s) => kept
          read_scope_child $h using $ih, kept => kept
          cases Result.ok_injective $h
          exact kept
        · cases Result.ok_injective $h; exact ScopeSupports.refl $s
     | case Let =>
        simp only [lift, bind_ok] at $h:ident
        split at $h:ident
        · read_scope_child $h using $ih, (ScopeSupports.refl $s) => kept
          read_scope_child $h using $ih, kept => kept
          read_scope_child $h using $ih, kept => kept
          cases Result.ok_injective $h
          exact kept
        · cases Result.ok_injective $h; exact ScopeSupports.refl $s
     | case Proj =>
        read_scope_child $h using $ih, (ScopeSupports.refl $s) => kept
        cases Result.ok_injective $h
        exact kept))

private theorem blockSupport :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e d =
        .ok out → ScopeSupports s out.2 := by
  partial_induct verified_scope_engine.block
  intro block ih s e d out call
  obtain ⟨bound, _, call⟩ := bind_eq_ok call
  simp only [lift, bind_ok] at call
  split at call
  · cases Result.ok_injective call; exact .refl s
  · obtain ⟨cached, _, call⟩ := bind_eq_ok call
    cases cached with
    | some found => cases Result.ok_injective call; exact .refl s
    | none =>
      obtain ⟨shape, _, call⟩ := bind_eq_ok call
      obtain ⟨step, read, call⟩ := bind_eq_ok call
      have prior : ScopeSupports s (scopeReadStore step) := by
        cases shape
        case Rigid => cases Result.ok_injective read; exact .refl s
        case Bound =>
          obtain ⟨count, _, read⟩ := bind_eq_ok read
          split at read
          · cases Result.ok_injective read; exact .refl s
          · obtain ⟨⟨replace, index⟩, _, read⟩ := bind_eq_ok read
            by_cases selected : replace = true
            · simp only [Aeneas.Std.uncurry_apply_pair, selected, ↓reduceIte] at read
              obtain ⟨arg, _, read⟩ := bind_eq_ok read
              obtain ⟨⟨found, next⟩, moved, read⟩ := bind_eq_ok read
              cases Result.ok_injective read
              exact shiftSupport' moved
            · simp only [Aeneas.Std.uncurry_apply_pair, selected] at read
              cases Result.ok_injective read
              exact .refl s
        all_goals scope_children read using ih from s
      cases step with
      | inr stopped =>
        cases Result.ok_injective call
        exact prior
      | inl built =>
        obtain ⟨mid, shape⟩ := built
        obtain ⟨⟨found, next⟩, interned, call⟩ := bind_eq_ok call
        exact finishScopeSupport
          (fun next key => scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_block next e d key)
          (fun wrote => saveBlockSupport wrote) (prior.trans (storageInternSupport interned)) call

private theorem blockSupport' {s : scope_backend.Storage} {e d : U32}
    {out : Option U32 × scope_backend.Storage}
    (call : verified_scope_engine.block scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e d = .ok out) : ScopeSupports s out.2 :=
  blockSupport s e d out call

private theorem substSupport (v : U32) :
    ∀ (s : scope_backend.Storage) (e d : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.subst scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e v d =
        .ok out → ScopeSupports s out.2 := by
  partial_induct verified_scope_engine.subst
  intro substOne ih s e d out call
  obtain ⟨bound, _, call⟩ := bind_eq_ok call
  simp only [lift, bind_ok] at call
  split at call
  · cases Result.ok_injective call; exact .refl s
  · obtain ⟨cached, _, call⟩ := bind_eq_ok call
    cases cached with
    | some found => cases Result.ok_injective call; exact .refl s
    | none =>
      obtain ⟨shape, _, call⟩ := bind_eq_ok call
      obtain ⟨step, read, call⟩ := bind_eq_ok call
      have prior : ScopeSupports s (scopeReadStore step) := by
        cases shape
        case Rigid => cases Result.ok_injective read; exact .refl s
        case Bound =>
          obtain ⟨⟨replace, index⟩, _, read⟩ := bind_eq_ok read
          change (if replace = true then _ else _) = _ at read
          split at read
          · obtain ⟨⟨found, next⟩, moved, read⟩ := bind_eq_ok read
            cases Result.ok_injective read
            exact shiftSupport' moved
          · cases Result.ok_injective read
            exact .refl s
        all_goals scope_children read using ih from s
      cases step with
      | inr stopped =>
        cases Result.ok_injective call
        exact prior
      | inl built =>
        obtain ⟨mid, shape⟩ := built
        obtain ⟨⟨found, next⟩, interned, call⟩ := bind_eq_ok call
        exact finishScopeSupport
          (fun next key => scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_subst next e v d key)
          (fun wrote => saveSubstSupport wrote) (prior.trans (storageInternSupport interned)) call

private theorem singleSupport {s : scope_backend.Storage} {e v d : U32}
    {out : Option U32 × scope_backend.Storage}
    (call : s.single e v d = .ok out) : ScopeSupports s out.2 :=
  substSupport v s e d out call

private theorem manySupport {s : scope_backend.Storage} {e : U32} {vs : alloc.vec.Vec U32}
    {out : Option U32 × scope_backend.Storage}
    (call : s.many e vs = .ok out) : ScopeSupports s out.2 := by
  unfold scope_backend.Storage.many at call
  wind_using call [setArgsSupport]
  all_goals first
    | exact singleSupport call
    | (have := blockSupport' call
       join_scope_steps)
    | close_scope_support call

private theorem termsSubstSupport {t t' : term.Terms} {e r : U32} {vs : Slice U32}
    (call : term.Terms.subst_many t e vs = .ok (r, t')) : ReplaySupport t t' := by
  unfold term.Terms.subst_many term.scope_adapter.many at call
  dsimp only at call
  split at call
  · peel call as ⟨value, _ignored⟩
    unfold term.scope_adapter.single at call
    peel call as ⟨out, step⟩
    obtain ⟨_, _⟩ := out
    peel call as ⟨value, _ignored⟩
    cases Result.ok_injective call
    exact singleSupport step
  · peel call as ⟨value, _ignored⟩
    peel call as ⟨out, step⟩
    obtain ⟨_, _⟩ := out
    peel call as ⟨value, _ignored⟩
    cases Result.ok_injective call
    exact manySupport step

private theorem closeAtomSupport (target : U32) :
    ∀ (s : scope_backend.Storage) (e depth : U32) (out : Option U32 × scope_backend.Storage),
      verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore s e target depth =
        .ok out → ScopeSupports s out.2 := by
  partial_induct verified_scope_engine.close_atom
  intro closeAtom ih s e depth out call
  obtain ⟨marked, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨cached, _, call⟩ := bind_eq_ok call
    cases cached with
    | some found => cases Result.ok_injective call; exact .refl s
    | none =>
      obtain ⟨shape, _, call⟩ := bind_eq_ok call
      obtain ⟨step, read, call⟩ := bind_eq_ok call
      have prior : ScopeSupports s (scopeReadStore step) := by
        cases shape
        case Bound => cases Result.ok_injective read; exact .refl s
        case Rigid token readAt =>
          dsimp only at read
          by_cases different : (token != target) = true
          · rw [ite_eq_left different] at read
            cases Result.ok_injective read
            exact .refl s
          · rw [ite_eq_right different] at read
            cases Result.ok_injective read
            exact .refl s
        all_goals scope_children read using ih from s
      cases step with
      | inr stopped =>
        cases Result.ok_injective call
        exact prior
      | inl built =>
        obtain ⟨mid, shape⟩ := built
        obtain ⟨⟨found, next⟩, interned, call⟩ := bind_eq_ok call
        exact finishScopeSupport
          (fun next key => scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract next e target depth key)
          (fun wrote => saveAbstractSupport wrote) (prior.trans (storageInternSupport interned)) call
  · cases Result.ok_injective call
    exact .refl s

private theorem closeAtomSupport' {s : scope_backend.Storage} {e target depth : U32}
    {out : Option U32 × scope_backend.Storage}
    (call : verified_scope_engine.close_atom scope_backend.Storage.Insts.Leap_kernelScope_storeStore
      s e target depth = .ok out) : ScopeSupports s out.2 :=
  closeAtomSupport target s e depth out call

private theorem abstractFreeSupport {t t' : term.Terms} {e var depth r : U32}
    (call : term.Terms.abstract_free t e var depth = .ok (r, t')) : ReplaySupport t t' := by
  unfold term.Terms.abstract_free at call
  peel call as ⟨value, _ignored⟩
  peel call as ⟨value, _ignored⟩
  split at call
  · cases Result.ok_injective call
    exact .refl _
  · unfold term.scope_adapter.close scope_backend.Storage.close at call
    peel call as ⟨target, node⟩
    obtain ⟨_, _⟩ := target
    peel call as ⟨closed, close⟩
    obtain ⟨_, _⟩ := closed
    peel call as ⟨value, _ignored⟩
    cases Result.ok_injective call
    exact ScopeSupports.trans (replayNodeSupport node) (closeAtomSupport' close)

private theorem abstractRangeGoSupport (bounds : U32 × U32) :
    ∀ (t : term.Terms) (e depth : U32) (cache : RangeMap) (out : U32 × term.Terms × RangeMap),
      term.Terms.abstract_range.go t e bounds depth cache = .ok out → ReplaySupport t out.2.1 := by
  partial_induct term.Terms.abstract_range.go
  intro go ih t e depth cache out call
  unwind call using [replayNodeSupport]
  all_goals steps_with (ih _ _ _ _ _)
  all_goals
    subst_pairs
    cases Result.ok_injective call
    first | exact .refl _ | assumption | join_scope_steps

private theorem abstractRangeSupport {t t' : term.Terms} {e lo hi r : U32}
    (call : term.Terms.abstract_range t e lo hi = .ok (r, t')) : ReplaySupport t t' := by
  unfold term.Terms.abstract_range at call
  peel call as ⟨value, _ignored⟩
  peel call as ⟨out, step⟩
  obtain ⟨_, _, _⟩ := out
  cases Result.ok_injective call
  exact abstractRangeGoSupport _ _ _ _ _ _ step

private theorem localSupport {ck ck' : check.Checker} {ty r : U32} {val binder : Option U32}
    (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) : ReplaySupport ck.en.t ck'.en.t := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpush, h⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpush
  obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨idx, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨v, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpush)
  cases binder with
  | none =>
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact replayNodeSupport hnd
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact replayNodeSupport hnd

private theorem bindRangeLoopSupport {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure}
    {o2 : Option inductive.Gadgets}
    {lambda : Bool} {first last first1 last1 lo : U32} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o1 b4 fl o2 body lambda first last first1 last1 lo = Result.ok res →
      ReplaySupport t res.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body res h
  obtain ⟨⟨o3, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o3 with
  | none => cases Result.ok_injective h; exact .refl _
  | some i5 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨i6, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨ty, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t3, ty1⟩, htyStep, h⟩ := bind_eq_ok h
    have g3 : ReplaySupport t t3 := by
      split at htyStep
      · obtain ⟨_, _, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨⟨ty2, t4⟩, habs, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact abstractRangeSupport habs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact .refl _
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    exact ReplaySupport.trans (ReplaySupport.trans g3 (replayNodeSupport hnode)) (ih iter1 t4 body1 res h)

private theorem bindFreeLoopSupport {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure}
    {lambda : Bool} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o1 b4 fl body lambda = Result.ok res →
      ReplaySupport t res.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body res h
  obtain ⟨⟨o2, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none => cases Result.ok_injective h; exact .refl _
  | some v5 =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    cases nd with
    | Free i6 =>
      obtain ⟨⟨body1, t3⟩, habs, h⟩ := bind_eq_ok h
      obtain ⟨s2, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨ty, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      exact ReplaySupport.trans (ReplaySupport.trans (abstractFreeSupport habs) (replayNodeSupport hnode))
        (ih iter1 t4 body2 res h)
    | _ => simp at h

private theorem bindSupport {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : ReplaySupport ck.en.t ck'.en.t := by
  obtain ⟨t', rfl, -⟩ := checker_bind_scope h
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hInr : ∀ p, sm = Sum.inr p → ReplaySupport ck.en.t p.2.en.t := by
    intro p hEq
    cases o with
    | none => rw [hEq] at hsm; cases Result.ok_injective hsm
    | some first =>
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      cases s1 with
      | inl _ => rw [hEq] at hsm; cases Result.ok_injective hsm
      | inr p1 =>
        have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hsm).trans hEq)
        subst hp1
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some last =>
          obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · obtain ⟨lo, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨i, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨body1, t1⟩, habs, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨iter, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨t2, body2⟩, hlp0, hs1⟩ := bind_eq_ok hs1
            cases Sum.inr.inj (Result.ok_injective hs1)
            exact ReplaySupport.trans (abstractRangeSupport habs) (bindRangeLoopSupport _ t1 body1 _ hlp0)
          · cases Result.ok_injective hs1
  cases sm with
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, body1⟩, hlp1, h⟩ := bind_eq_ok h
    have hck := (Prod.mk.inj (Result.ok_injective h)).2
    rw [← hck]
    exact bindFreeLoopSupport _ ck.en.t body _ hlp1
  | inr p =>
    have hp := hInr p rfl
    have hck := (Prod.mk.inj (Result.ok_injective h)).2
    rw [← hck]
    exact hp

private theorem constantSupport {t : term.Terms} {n : U32} {levels : Slice U32}
    {out : U32 × term.Terms} (call : term.Terms.constant t n levels = .ok out) :
    ReplaySupport t out.2 := by
  unfold term.Terms.constant at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact replayNodeSupport call

private theorem appSupport {t : term.Terms} {fn arg : U32}
    {out : U32 × term.Terms} (call : term.Terms.app t fn arg = .ok out) :
    ReplaySupport t out.2 :=
  replayNodeSupport call

private theorem appsLoopSupport : ∀ (it : core.slice.iter.Iter U32) (t : term.Terms) (fn : U32)
    (out : U32 × term.Terms), term.Terms.apps_loop it t fn = .ok out → ReplaySupport t out.2 := by
  partial_induct term.Terms.apps_loop
  intro apps ih it t fn out call
  obtain ⟨⟨arg, rest⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some arg =>
    obtain ⟨⟨next, t'⟩, applied, call⟩ := bind_eq_ok call
    exact ReplaySupport.trans (appSupport applied) (ih rest t' next out call)

private theorem appsSupport {t : term.Terms} {fn : U32} {args : Slice U32}
    {out : U32 × term.Terms} (call : term.Terms.apps t fn args = .ok out) :
    ReplaySupport t out.2 := by
  unfold term.Terms.apps at call
  obtain ⟨it, _, call⟩ := bind_eq_ok call
  exact appsLoopSupport it t fn out call

private theorem localSupport' {ck : check.Checker} {ty : U32} {val binder : Option U32}
    {out : U32 × check.Checker} (call : check.Checker.local ck ty val binder = .ok out) :
    ReplaySupport ck.en.t out.2.en.t :=
  localSupport (r := out.1) call

private theorem bindSupport' {ck : check.Checker} {vars : Slice U32} {body : U32} {lambda : Bool}
    {out : U32 × check.Checker} (call : check.Checker.bind ck vars body lambda = .ok out) :
    ReplaySupport ck.en.t out.2.en.t :=
  bindSupport (r := out.1) call

private theorem replaySupportFrame : CheckerTermFrame ReplaySupport where
  sameStores := fun scope _ => ReplaySupport.of_scope scope
  trans := ReplaySupport.trans
  node := replayNodeSupport
  level := levelSupport
  instantiate := instantiateSupport
  substMany := termsSubstSupport

private theorem inferSortSupport {ck : check.Checker} {e : U32} {checkFlag : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (call : check.Checker.infer_sort ck e checkFlag = .ok out) :
    ReplaySupport ck.en.t out.2.en.t :=
  checkerInferSortFrame replaySupportFrame (r := out.1) call

private theorem replayQuotientEqSupport {ck checked : check.Checker} {eq eu : U32}
    {former ctor : env.Decl} {status : BlockVerdict}
    (call : quotient.check_eq ck eq eu former ctor = .ok (status, checked)) :
    ReplaySupport ck.en.t checked.en.t := by
  unfold quotient.check_eq at call
  simp only [lift, bind_ok] at call
  repeat' (first
    | ite_split call
    | unwind_step call replayNodeSupport localSupport' bindSupport' constantSupport appsSupport
    instantiateSupport)
  all_goals
    cases Result.ok_injective call
    join_scope_steps

private noncomputable def quotientLiftExpectedTail
    (ck : check.Checker) (alpha rel a b q v eq beta f h : U32) : Result (check.Checker × U32) := do
  let (fa, terms) ← ck.en.t.app f a
  let (fb, terms) ← terms.app f b
  let levels ← lift (Array.to_slice (Array.make 1#usize ((v :: List.nil) : List U32)))
  let (eqHead, terms) ← terms.constant eq levels
  let args ← lift (Array.to_slice (Array.make 3#usize ((beta :: fa :: fb :: List.nil) : List U32)))
  let (eqType, terms) ← terms.apps eqHead args
  let args ← lift (Array.to_slice (Array.make 3#usize ((a :: b :: h :: List.nil) : List U32)))
  let (ht, ck) ← check.Checker.bind { ck with en := { ck.en with t := terms } } args eqType false
  let (h1, ck) ← ck.local ht none none
  let (x, ck) ← ck.local q none none
  let args ← lift (Array.to_slice (Array.make 6#usize ((alpha :: rel :: beta :: f :: h1 :: x :: List.nil) : List U32)))
  let (expected, ck) ← ck.bind args beta false
  .ok (ck, expected)

private noncomputable def quotientLiftExpected (ck : check.Checker) (alpha rel a b q v eq : U32) : Result (check.Checker × U32) := do
  let (sv, terms) ← ck.en.t.node (.Sort v)
  let (beta, ck) ← check.Checker.local { ck with en := { ck.en with t := terms } } sv none none
  let args ← lift (Array.to_slice (Array.make 1#usize ((a :: List.nil) : List U32)))
  let (ft, ck) ← ck.bind args beta false
  let (f, ck) ← ck.local ft none none
  let args ← lift (Array.to_slice (Array.make 2#usize ((a :: b :: List.nil) : List U32)))
  let (rab, terms) ← ck.en.t.apps rel args
  let (h, ck) ← check.Checker.local { ck with en := { ck.en with t := terms } } rab none none
  quotientLiftExpectedTail ck alpha rel a b q v eq beta f h

private noncomputable def quotientIndExpectedTail
    (ck : check.Checker) (alpha rel a q beta ctorApplied : U32) : Result (check.Checker × U32) := do
  let (ba, terms) ← ck.en.t.app beta ctorApplied
  let args ← lift (Array.to_slice (Array.make 1#usize ((a :: List.nil) : List U32)))
  let (ht, ck) ← check.Checker.bind { ck with en := { ck.en with t := terms } } args ba false
  let (h, ck) ← ck.local ht none none
  let (x1, ck) ← ck.local q none none
  let (bx, terms) ← ck.en.t.app beta x1
  let args ← lift (Array.to_slice (Array.make 5#usize ((alpha :: rel :: beta :: h :: x1 :: List.nil) : List U32)))
  let (expected, ck) ← check.Checker.bind { ck with en := { ck.en with t := terms } } args bx false
  .ok (ck, expected)

private noncomputable def quotientIndExpected (ck : check.Checker) (kind : Str) (alpha rel a q prop u mk : U32) :
    Result (check.Checker × U32) := do
  let ind ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "ind")
  massert ind
  let (x, ck) ← ck.local q none none
  let args ← lift (Array.to_slice (Array.make 1#usize ((x :: List.nil) : List U32)))
  let (bt, ck) ← ck.bind args prop false
  let (beta, ck) ← ck.local bt none none
  let levels ← lift (Array.to_slice (Array.make 1#usize ((u :: List.nil) : List U32)))
  let (ctor, terms) ← ck.en.t.constant mk levels
  let args ← lift (Array.to_slice (Array.make 3#usize ((alpha :: rel :: a :: List.nil) : List U32)))
  let (ctorApplied, terms) ← terms.apps ctor args
  quotientIndExpectedTail { ck with en := { ck.en with t := terms } } alpha rel a q beta ctorApplied

open Lean.Parser.Tactic in
local macro "quotient_type_frame_step " run:ident frame:ident laws:ident law:term " => " value:ident state:ident : tactic =>
  `(tactic|
    (obtain ⟨⟨$value:ident, $state:ident⟩, step, $run:ident⟩ := bind_eq_ok $run:ident
     have $frame:ident := ($laws:ident).trans $frame:ident ($law step)))

private theorem quotient_lift_type_frame
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    (localFrame : ∀ {ck ty value binder out}, check.Checker.local ck ty value binder = .ok out →
      keeps ck.en.t out.2.en.t)
    (bindFrame : ∀ {ck vars body lambda out}, check.Checker.bind ck vars body lambda = .ok out →
      keeps ck.en.t out.2.en.t)
    (constantFrame : ∀ {t head args out}, term.Terms.constant t head args = .ok out → keeps t out.2)
    (appsFrame : ∀ {t head args out}, term.Terms.apps t head args = .ok out → keeps t out.2)
    (appFrame : ∀ {t head arg out}, term.Terms.app t head arg = .ok out → keeps t out.2)
    {ck stage : check.Checker} {alpha rel a b q v eq expected : U32}
    (call : quotientLiftExpected ck alpha rel a b q v eq = .ok (stage, expected)) :
    keeps ck.en.t stage.en.t := by
  unfold quotientLiftExpected quotientLiftExpectedTail at call
  simp only [lift, bind_ok] at call
  have kept : keeps ck.en.t ck.en.t := laws.sameStores rfl rfl
  quotient_type_frame_step call kept laws laws.node => sort terms
  quotient_type_frame_step call kept laws localFrame => beta ck
  quotient_type_frame_step call kept laws bindFrame => ft ck
  quotient_type_frame_step call kept laws localFrame => f ck
  quotient_type_frame_step call kept laws appsFrame => rab terms
  quotient_type_frame_step call kept laws localFrame => h ck
  quotient_type_frame_step call kept laws appFrame => fa terms
  quotient_type_frame_step call kept laws appFrame => fb terms
  quotient_type_frame_step call kept laws constantFrame => eqHead terms
  quotient_type_frame_step call kept laws appsFrame => eqType terms
  quotient_type_frame_step call kept laws bindFrame => ht ck
  quotient_type_frame_step call kept laws localFrame => h1 ck
  quotient_type_frame_step call kept laws localFrame => x ck
  quotient_type_frame_step call kept laws bindFrame => actual next
  cases Result.ok_injective call
  exact kept

private theorem quotient_ind_type_frame
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    (localFrame : ∀ {ck ty value binder out}, check.Checker.local ck ty value binder = .ok out →
      keeps ck.en.t out.2.en.t)
    (bindFrame : ∀ {ck vars body lambda out}, check.Checker.bind ck vars body lambda = .ok out →
      keeps ck.en.t out.2.en.t)
    (constantFrame : ∀ {t head args out}, term.Terms.constant t head args = .ok out → keeps t out.2)
    (appsFrame : ∀ {t head args out}, term.Terms.apps t head args = .ok out → keeps t out.2)
    (appFrame : ∀ {t head arg out}, term.Terms.app t head arg = .ok out → keeps t out.2)
    {ck stage : check.Checker} {kind : Str} {alpha rel a q prop u mk expected : U32}
    (call : quotientIndExpected ck kind alpha rel a q prop u mk = .ok (stage, expected)) :
    keeps ck.en.t stage.en.t := by
  unfold quotientIndExpected quotientIndExpectedTail at call
  simp only [lift, bind_ok] at call
  iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
  have kept : keeps ck.en.t ck.en.t := laws.sameStores rfl rfl
  quotient_type_frame_step call kept laws localFrame => x ck
  quotient_type_frame_step call kept laws bindFrame => bt ck
  quotient_type_frame_step call kept laws localFrame => beta ck
  quotient_type_frame_step call kept laws constantFrame => ctor terms
  quotient_type_frame_step call kept laws appsFrame => ctorApplied terms
  quotient_type_frame_step call kept laws appFrame => ba terms
  quotient_type_frame_step call kept laws bindFrame => ht ck
  quotient_type_frame_step call kept laws localFrame => h ck
  quotient_type_frame_step call kept laws localFrame => x1 ck
  quotient_type_frame_step call kept laws appFrame => bx terms
  quotient_type_frame_step call kept laws bindFrame => actual next
  cases Result.ok_injective call
  exact kept

private theorem quotient_type_frame
    {keeps : term.Terms → term.Terms → Prop} (laws : CheckerTermFrame keeps)
    (localFrame : ∀ {ck ty value binder out}, check.Checker.local ck ty value binder = .ok out →
      keeps ck.en.t out.2.en.t)
    (bindFrame : ∀ {ck vars body lambda out}, check.Checker.bind ck vars body lambda = .ok out →
      keeps ck.en.t out.2.en.t)
    (constantFrame : ∀ {t head args out}, term.Terms.constant t head args = .ok out → keeps t out.2)
    (appsFrame : ∀ {t head args out}, term.Terms.apps t head args = .ok out → keeps t out.2)
    (appFrame : ∀ {t head arg out}, term.Terms.app t head arg = .ok out → keeps t out.2)
    {ck checked : check.Checker} {d : env.Decl} {kind : Str} {quot mk eq u v : U32} {status : BlockVerdict}
    (call : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (status, checked)) :
    keeps ck.en.t checked.en.t := by
  unfold quotient.check_quotient_type at call
  simp only [lift, bind_ok] at call
  have kept : keeps ck.en.t ck.en.t := laws.sameStores rfl rfl
  quotient_type_frame_step call kept laws laws.node => sort terms
  quotient_type_frame_step call kept laws laws.node => prop terms
  quotient_type_frame_step call kept laws localFrame => alpha opened
  quotient_type_frame_step call kept laws localFrame => a opened
  quotient_type_frame_step call kept laws localFrame => b opened
  quotient_type_frame_step call kept laws bindFrame => rt opened
  quotient_type_frame_step call kept laws localFrame => rel opened
  quotient_type_frame_step call kept laws constantFrame => head terms
  quotient_type_frame_step call kept laws appsFrame => qTy terms
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨stage, expected⟩, shaped, call⟩ := bind_eq_ok call
  have branch : keeps terms stage.en.t := by
    split at shaped
    · obtain ⟨⟨_, _⟩, wrote, shaped⟩ := bind_eq_ok shaped
      cases Result.ok_injective shaped
      exact bindFrame wrote
    · obtain ⟨_, _, shaped⟩ := bind_eq_ok shaped
      split at shaped
      · obtain ⟨⟨_, _⟩, wrote, shaped⟩ := bind_eq_ok shaped
        cases Result.ok_injective shaped
        exact bindFrame wrote
      · obtain ⟨_, _, shaped⟩ := bind_eq_ok shaped
        split at shaped
        · exact quotient_lift_type_frame (ck := { opened with en := { opened.en with t := terms } })
            (alpha := alpha) (rel := rel) (a := a) (b := b) (q := qTy) (v := v) (eq := eq)
            laws localFrame bindFrame constantFrame appsFrame appFrame (by
              simpa only [quotientLiftExpected, quotientLiftExpectedTail, lift, bind_ok] using shaped)
        · exact quotient_ind_type_frame (ck := { opened with en := { opened.en with t := terms } })
            (kind := kind) (alpha := alpha) (rel := rel) (a := a) (q := qTy) (prop := prop) (u := u) (mk := mk)
            laws localFrame bindFrame constantFrame appsFrame appFrame (by
              simpa only [quotientIndExpected, quotientIndExpectedTail, lift, bind_ok] using shaped)
  have kept := laws.trans kept branch
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨⟨result, out⟩, inferred, call⟩ := bind_eq_ok call
    have sortFrame := checkerInferSortFrame laws inferred
    cases result <;> (cases Result.ok_injective call; exact laws.trans kept sortFrame)
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact kept

private theorem replayQuotientTypeSupport {ck checked : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {status : BlockVerdict}
    (call : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (status, checked)) :
    ReplaySupport ck.en.t checked.en.t :=
  quotient_type_frame replaySupportFrame localSupport' bindSupport' constantSupport appsSupport appSupport call

private theorem packedRowKeyIn {s : parse.Input} {rows : U32 → Option env.Decl} {key : U32} {d : env.Decl}
    (hp : RepPacked s rows) (read : lookupDeclInMap s.env.decls key = Result.ok (some d)) :
    key.val < arenaLen s.env.names := by
  have found := Result.ok_injective ((hp.envRows.map key).symm.trans read)
  exact (hp.envRows.names key d found) ▸ (hp.envNames key d found).1

private theorem singleConstantLoopBound {T : Type} (wantedFn : core.ops.function.Fn T env.Kind Bool)
    {s : parse.Input} {rows : U32 → Option env.Decl} (hp : RepPacked s rows) (wanted : T) :
    ∀ todo found seen out,
      quotient.single_constant_loop wantedFn todo s wanted found seen = Result.ok out →
      (∀ key, found = some key → key.val < arenaLen s.env.names) →
      ∀ key, out = some key → key.val < arenaLen s.env.names := by
  partial_induct quotient.single_constant_loop
  intro loop ih todo found seen out call bound key returned
  dsimp only at call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact bound key returned
  | some expr =>
    obtain ⟨⟨fresh, seen'⟩, _, call⟩ := bind_eq_ok call
    simp only [Aeneas.Std.uncurry_apply_pair] at call
    split at call
    · obtain ⟨store, _, call⟩ := bind_eq_ok call
      obtain ⟨node, _, call⟩ := bind_eq_ok call
      cases node
      case' Const n ls =>
        obtain ⟨selection, selected, call⟩ := bind_eq_ok call
        obtain ⟨map, mapAt, selected⟩ := bind_eq_ok selected
        unfold env.Environment.impl.decls at mapAt
        cases Result.ok_injective mapAt
        obtain ⟨candidate, lookedUp, selected⟩ := bind_eq_ok selected
        obtain ⟨accepted, test, selected⟩ := bind_eq_ok selected
        split at selected
        · have valid : accepted = true := by assumption
          obtain ⟨_, _, selected⟩ := bind_eq_ok selected
          split at selected
          · cases Result.ok_injective selected
            simp only [bind_ok] at call
            cases Result.ok_injective call
            cases returned
          · cases Result.ok_injective selected
            simp only [bind_ok] at call
            cases candidate with
            | none =>
              simp only [core.option.Option.is_some_and] at test
              rw [valid] at test
              cases Result.ok_injective test
            | some d =>
              have below := packedRowKeyIn hp lookedUp
              exact ih _ _ _ _ call (fun new eq => by cases Option.some.inj eq; exact below) key returned
        · cases Result.ok_injective selected
          simp only [bind_ok] at call
          exact ih _ _ _ _ call bound key returned
      all_goals (unwind call; exact ih _ _ _ _ call bound key returned)
    · exact ih _ _ _ _ call bound key returned

private theorem singleConstantPackedBound {T : Type} {fn : core.ops.function.Fn T env.Kind Bool}
    {s : parse.Input} {rows : U32 → Option env.Decl} {wanted : T} {ty key : U32}
    (hp : RepPacked s rows)
    (call : quotient.single_constant fn s ty wanted = Result.ok (some key)) :
    key.val < arenaLen s.env.names := by
  unfold quotient.single_constant at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  exact singleConstantLoopBound fn hp wanted _ _ _ _ call (by intro _ impossible; cases impossible) key rfl

private theorem quotientFamilyPackedBound {s : parse.Input} {rows : U32 → Option env.Decl}
    {row : env.Decl} {key : U32} (hp : RepPacked s rows)
    (bounded : row.name.val < arenaLen s.env.names)
    (call : quotient.family s row = Result.ok (some key)) :
    key.val < arenaLen s.env.names := by
  unfold quotient.family at call
  cases kind : row.kind <;> simp only [kind] at call
  all_goals try cases Result.ok_injective call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Option.some.inj (Result.ok_injective call)
    exact bounded
  · exact singleConstantPackedBound hp call

private theorem quotientMemberPackedBound {s : parse.Input} {rows : U32 → Option env.Decl}
    {quot display key : U32} {kind : Str} (hp : RepPacked s rows)
    (call : parse.views.Input.quotient_member s quot kind display = Result.ok (some key)) :
    key.val < arenaLen s.env.names := by
  obtain ⟨candidates, _, read⟩ := quotient_member_slice call
  have actual := quotient_member_among_first read
  have chosen : @decide (QuotientMemberAt s quot kind key) (Classical.propDecidable _) = true :=
    List.find?_some (p := fun n => @decide (QuotientMemberAt s quot kind n) (Classical.propDecidable _)) actual.symm
  obtain ⟨d, _, found, _⟩ := @of_decide_eq_true (QuotientMemberAt s quot kind key) (Classical.propDecidable _) chosen
  exact packedRowKeyIn hp found

private abbrev ReplayLevelMap := verified_interner.Interner level_ast.Univ U32

private def ReplayLevelMapOK (map : ReplayLevelMap) : Prop :=
  FlatMapOK PairUnivU32.Insts.Leap_kernelStoragePageRecord lookupLevelMap map.base false (fun _ => True)

private structure ReplayLevelMapFrame (before after : ReplayLevelMap) : Prop where
  flat : after.base.flat = before.base.flat
  packed : ReplayLevelMapOK before → ReplayLevelMapOK after

private theorem ReplayLevelMapFrame.refl (m : ReplayLevelMap) : ReplayLevelMapFrame m m := ⟨rfl, id⟩

private theorem ReplayLevelMapFrame.trans {a b c : ReplayLevelMap}
    (first : ReplayLevelMapFrame a b) (following : ReplayLevelMapFrame b c) :
    ReplayLevelMapFrame a c :=
  ⟨following.flat.trans first.flat, following.packed ∘ first.packed⟩

private theorem ReplayLevelMapFrame.of_eq {a b : ReplayLevelMap}
    (same : b = a) : ReplayLevelMapFrame a b := same ▸ .refl _

private theorem replayInternLevelMap {a a' : verified_arena.Arena level_ast.Univ}
    {m m' : ReplayLevelMap} {node : level_ast.Univ} {result : Option U32}
    (call : verified_level_store.intern a m node = .ok (result, a', m')) :
    ReplayLevelMapFrame m m' := by
  classical
  rcases levelInternWrites call with rfl | ⟨key, _, write⟩
  · exact .refl _
  · rcases internerInsertBase write with same | put
    · exact ⟨congrArg storage.Map.flat same, fun prior => by simpa only [ReplayLevelMapOK, same] using prior⟩
    · exact ⟨map_insert_flat put, fun prior => prior.insert lawfulEq_universe lawfulEq_universe (fun _ => rfl) put⟩

private theorem replayMaxLevelMap {a h x y o b k} (call : verified_level_store.make_max a h x y = Result.ok (o, b, k)) :
    ReplayLevelMapFrame h k := by
  unfold verified_level_store.make_max at call
  repeat' split at call
  all_goals first | exact replayInternLevelMap call | cases Result.ok_injective call; exact .refl _

private theorem replayIMaxLevelMap {a h x y o b k} (call : verified_level_store.make_imax a h x y = Result.ok (o, b, k)) :
    ReplayLevelMapFrame h k := by
  unfold verified_level_store.make_imax at call
  repeat' split at call
  all_goals try (cases Result.ok_injective call; exact .refl _)
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · exact replayMaxLevelMap call
  · exact replayInternLevelMap call

private theorem replayLevelSubstituteMap (ps us : Slice U32) : ∀ a h i out,
    verified_level_subst.substitute a h i ps us = Result.ok out → ReplayLevelMapFrame h out.2.2 := by
  partial_induct verified_level_subst.substitute
  intro sub ih a h i out call
  rcases out with ⟨o, b, k⟩
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨node, _, call⟩ := bind_eq_ok call
  obtain ⟨path, choose, call⟩ := bind_eq_ok call
  cases node with
  | Zero => cases Result.ok_injective choose; cases Result.ok_injective call; exact .refl _
  | Param n =>
    obtain ⟨v, _, choose⟩ := bind_eq_ok choose
    cases v <;> cases Result.ok_injective choose <;> cases Result.ok_injective call <;> exact .refl _
  | Succ j =>
    obtain ⟨⟨idx, a1, h1⟩, left, choose⟩ := bind_eq_ok choose
    cases idx with
    | none => cases Result.ok_injective choose; cases Result.ok_injective call; exact ih _ _ _ _ left
    | some v =>
      obtain ⟨⟨_, _, _⟩, intern, choose⟩ := bind_eq_ok choose
      cases Result.ok_injective choose
      cases Result.ok_injective call
      exact (ih _ _ _ _ left).trans (replayInternLevelMap intern)
  | Max x y | IMax x y =>
    cases Result.ok_injective choose
    obtain ⟨⟨v, a1, h1⟩, left, call⟩ := bind_eq_ok call
    have first := ih _ _ _ _ left
    cases v with
    | none => cases Result.ok_injective call; exact first
    | some u =>
      obtain ⟨⟨w, a2, h2⟩, right, call⟩ := bind_eq_ok call
      have both := first.trans (ih _ _ _ _ right)
      cases w with
      | none => cases Result.ok_injective call; exact both
      | some v => first | exact both.trans (replayMaxLevelMap call) | exact both.trans (replayIMaxLevelMap call)

private theorem replaySubstLevelMap {t : term.Terms} {e : U32} {ps us : Slice U32} {out : U32 × term.Terms}
    (call : term.Terms.subst_level t e ps us = Result.ok out) :
    ReplayLevelMapFrame t.u.map out.2.u.map := by
  obtain ⟨key, after⟩ := out
  unfold term.Terms.subst_level at call
  obtain ⟨⟨_, _⟩, sub, call⟩ := bind_eq_ok call
  unfold term.Universes.subst_level at sub
  dsimp only at sub
  split at sub
  · obtain ⟨⟨_, _, _⟩, run, sub⟩ := bind_eq_ok sub
    obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    cases Result.ok_injective sub
    cases Result.ok_injective call
    exact replayLevelSubstituteMap _ _ _ _ _ _ run
  · obtain ⟨_, _, sub⟩ := bind_eq_ok sub
    exact (fail_not_ok sub).elim

private theorem replaySubstLevelsLoopMap (ps us : Slice U32) :
    ∀ iter t v (out : term.Terms × alloc.vec.Vec U32),
      term.Terms.instantiate_levels.subst_levels_loop ps us iter t v = Result.ok out →
      ReplayLevelMapFrame t.u.map out.1.u.map := by
  partial_induct term.Terms.instantiate_levels.subst_levels_loop
  intro loop ih iter t v out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some l =>
    obtain ⟨⟨i, t'⟩, sub, call⟩ := bind_eq_ok call
    obtain ⟨v', _, call⟩ := bind_eq_ok call
    exact (replaySubstLevelMap sub).trans (ih next t' v' out call)

private theorem replaySubstLevelsMap {t : term.Terms} {ls ps us : Slice U32}
    {out : expr_ast.universe_args.UniverseArgs × term.Terms}
    (call : term.Terms.instantiate_levels.subst_levels t ls ps us = Result.ok out) :
    ReplayLevelMapFrame t.u.map out.2.u.map := by
  unfold term.Terms.instantiate_levels.subst_levels at call
  obtain ⟨iter, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨t1, v1⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact replaySubstLevelsLoopMap ps us iter t _ (t1, v1) loop

private theorem replayNodeMap {t : term.Terms} {nd : expr_ast.Node} {out : U32 × term.Terms}
    (call : term.Terms.node t nd = Result.ok out) :
    ReplayLevelMapFrame t.u.map out.2.u.map :=
  .of_eq (congrArg (·.map) (terms_node_scope (i := out.1) call).u)

open Lean.Parser.Tactic in
local macro "close_replay_map " h:ident : tactic => `(tactic|
  (try (cases Result.ok_injective $h:ident)
   first
   | exact ReplayLevelMapFrame.refl _
   | assumption
   | solve_by_elim (maxDepth := 8) [ReplayLevelMapFrame.trans]))

private theorem replayInstantiateGoMap (ps us : Slice U32) :
    ∀ t e cache (out : U32 × term.Terms × InstMap),
      term.Terms.instantiate_levels.go t e ps us cache = Result.ok out →
      ReplayLevelMapFrame t.u.map out.2.1.u.map :=
  instantiateGoFrame ps us (fun t out => ReplayLevelMapFrame t.u.map out.u.map)
    (fun t => ReplayLevelMapFrame.refl t.u.map) (fun first next => first.trans next)
    replaySubstLevelMap replaySubstLevelsMap replayNodeMap

private theorem replayInstantiateGoMap' {t : term.Terms} {e : U32} {ps us : Slice U32} {cache : InstMap}
    {out : U32 × term.Terms × InstMap}
    (call : term.Terms.instantiate_levels.go t e ps us cache = Result.ok out) :
    ReplayLevelMapFrame t.u.map out.2.1.u.map :=
  replayInstantiateGoMap ps us t e cache out call

private theorem replayInstantiateMap {a b : term.Terms} {e i : U32} {ps us : Slice U32}
    (call : term.Terms.instantiate_levels a e ps us = Result.ok (i, b)) :
    ReplayLevelMapFrame a.u.map b.u.map := by
  unfold term.Terms.instantiate_levels at call
  wind_using call [replayInstantiateGoMap']
  all_goals close_replay_map call

private theorem replayQuotientEqWrites {ck checked : check.Checker} {eq eu : U32}
    {former ctor : env.Decl} {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : quotient.check_eq ck eq eu former ctor = Result.ok (status, checked)) :
    TermArenaGrowth ck.en.t checked.en.t ∧ ReplayLevelMapFrame ck.en.t.u.map checked.en.t.u.map := by
  unfold quotient.check_eq at call
  simp only [lift, bind_ok] at call
  obtain ⟨⟨sort, t⟩, hsort, call⟩ := bind_eq_ok call
  obtain ⟨⟨prop, t₁⟩, hprop, call⟩ := bind_eq_ok call
  obtain ⟨⟨a, ck₁⟩, aLocal, call⟩ := bind_eq_ok call
  obtain ⟨⟨x, ck₂⟩, xLocal, call⟩ := bind_eq_ok call
  obtain ⟨⟨y, ck₃⟩, yLocal, call⟩ := bind_eq_ok call
  obtain ⟨⟨expected, ck₄⟩, bound, call⟩ := bind_eq_ok call
  have grow := (term_node_arena_growth hsort).trans ((term_node_arena_growth hprop).trans
    ((checker_local_growth aLocal).trans ((checker_local_growth xLocal).trans
      ((checker_local_growth yLocal).trans (checker_bind_growth bound)))))
  have localScope : ScopeOnly ck.en.t ck₄.en.t :=
    (terms_node_scope hsort).trans ((terms_node_scope hprop).trans
      ((checker_local_scope aLocal).trans ((checker_local_scope xLocal).trans
        ((checker_local_scope yLocal).trans (checker_bind_scopeOnly bound)))))
  obtain ⟨matched, _, call⟩ := bind_eq_ok call
  cases matched with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨grow, .of_eq (congrArg term.Universes.map localScope.u)⟩
  | true =>
    simp only [↓reduceIte] at call
    obtain ⟨⟨eqTerm, t₂⟩, made, call⟩ := bind_eq_ok call
    obtain ⟨⟨app, t₃⟩, applied, call⟩ := bind_eq_ok call
    obtain ⟨⟨expectedCtor, ck₅⟩, bound, call⟩ := bind_eq_ok call
    obtain ⟨⟨actual, t₄⟩, inst, call⟩ := bind_eq_ok call
    have grow := grow.trans ((terms_constant_growth made).trans
      ((terms_apps_growth applied).trans ((checker_bind_growth bound).trans
        (terms_instantiate_levels_growth inst))))
    have scope := localScope.trans ((constant_scope made).trans
      ((apps_scope applied).trans (checker_bind_scopeOnly bound)))
    have map := (ReplayLevelMapFrame.of_eq (congrArg term.Universes.map scope.u)).trans
      (replayInstantiateMap inst)
    obtain ⟨matched, _, call⟩ := bind_eq_ok call
    cases matched with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨grow, map⟩
    | true =>
      simp only [↓reduceIte] at call
      cases Result.ok_injective call
      exact ⟨grow, map⟩

private structure ReplayTermLayout (before after : term.Terms) : Prop where
  bases : replayArenaBases after = replayArenaBases before
  levelMap : ReplayLevelMapFrame before.u.map after.u.map

private theorem ReplayTermLayout.of_growth {a b : term.Terms} (grow : TermArenaGrowth a b)
    (levelMap : ReplayLevelMapFrame a.u.map b.u.map) : ReplayTermLayout a b :=
  ⟨by simp only [replayArenaBases, grow.scope.packed.base, grow.scope.extra.base,
    grow.scope.level_args.base, grow.scope.wide_masks.base, grow.scope.nats.base,
    grow.scope.strs.base, grow.scope.freeBounds, grow.levels.base], levelMap⟩

private theorem replayLevelMap {a : term.Terms} {node : level_ast.Univ} {out : U32 × term.Terms}
    (call : term.Terms.level a node = Result.ok out) : ReplayLevelMapFrame a.u.map out.2.u.map := by
  obtain ⟨idx, after⟩ := out
  unfold term.Terms.level at call
  obtain ⟨⟨_, _⟩, level, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.level at level
  obtain ⟨⟨_, _, _⟩, interned, level⟩ := bind_eq_ok level
  obtain ⟨_, _, level⟩ := bind_eq_ok level
  cases Result.ok_injective level
  exact replayInternLevelMap interned

private theorem replayTermLayout : CheckerTermFrame ReplayTermLayout where
  sameStores := fun scope levels => ⟨by simp only [replayArenaBases, scope, levels],
    .of_eq (congrArg term.Universes.map levels)⟩
  trans := fun h k => ⟨k.bases.trans h.bases, h.levelMap.trans k.levelMap⟩
  node := fun run => .of_growth (term_node_arena_growth run)
    (.of_eq (congrArg term.Universes.map (terms_node_scope run).u))
  level := fun run => .of_growth (term_level_arena_growth run) (replayLevelMap run)
  instantiate := fun run => .of_growth (terms_instantiate_levels_growth run) (replayInstantiateMap run)
  substMany := by
    intro _ _ _ _ _ call
    obtain ⟨packed, extra, args, masks, nats, strs, bounds, u⟩ := terms_subst_many_bases call
    exact ⟨by simp only [replayArenaBases, packed, extra, args, masks, nats, strs, bounds, u],
      .of_eq (congrArg term.Universes.map u)⟩

private theorem extendArenaCells {α : Type} [ArenaRecord α] {a b : verified_arena.Arena α}
    (wa : ArenaWF a) (wb : ArenaWF b) (initial : arenaVals a <+: arenaVals b) : ArenaExtends a b := by
  intro i x read
  rw [arenaCell_eq_vals wa] at read
  rw [arenaCell_eq_vals wb]
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨rest, appendRest⟩ := initial
  rw [← appendRest, List.getElem?_append_left inside]
  exact read

private theorem replayQuotientEqLayout {ck checked : check.Checker} {eq eu : U32}
    {former ctor : env.Decl} {status : BlockVerdict}
    (call : quotient.check_eq ck eq eu former ctor = .ok (status, checked)) :
    ReplayTermLayout ck.en.t checked.en.t := by
  obtain ⟨grow, levelMap⟩ := replayQuotientEqWrites call
  exact .of_growth grow levelMap

private theorem ReplayTermLayout.refl (t : term.Terms) : ReplayTermLayout t t :=
  ⟨rfl, .refl _⟩

private theorem ReplayTermLayout.trans {a b c : term.Terms}
    (h : ReplayTermLayout a b) (k : ReplayTermLayout b c) : ReplayTermLayout a c :=
  replayTermLayout.trans h k

private theorem replayNodeLayout {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} (run : term.Terms.node t node = .ok out) :
    ReplayTermLayout t out.2 :=
  replayTermLayout.node run

private theorem replayLocalLayout {ck : check.Checker} {ty : U32} {value binder : Option U32}
    {out : U32 × check.Checker} (run : check.Checker.local ck ty value binder = .ok out) :
    ReplayTermLayout ck.en.t out.2.en.t :=
  .of_growth (checker_local_growth run)
    (.of_eq (congrArg term.Universes.map (checker_local_scope run).u))

private theorem replayBindLayout {ck : check.Checker} {vs : Slice U32} {body : U32} {lam : Bool}
    {out : U32 × check.Checker} (run : check.Checker.bind ck vs body lam = .ok out) :
    ReplayTermLayout ck.en.t out.2.en.t :=
  .of_growth (checker_bind_growth run) (.of_eq (congrArg term.Universes.map (checker_bind_scopeOnly run).u))

private theorem replayConstantLayout {t : term.Terms} {head : U32} {levels : Slice U32}
    {out : U32 × term.Terms} (run : term.Terms.constant t head levels = .ok out) :
    ReplayTermLayout t out.2 :=
  .of_growth (terms_constant_growth run) (.of_eq (congrArg term.Universes.map (constant_scope run).u))

private theorem replayAppsLayout {t : term.Terms} {fn : U32} {args : Slice U32}
    {out : U32 × term.Terms} (run : term.Terms.apps t fn args = .ok out) :
    ReplayTermLayout t out.2 :=
  .of_growth (terms_apps_growth run) (.of_eq (congrArg term.Universes.map (apps_scope run).u))

private theorem replayAppLayout {t : term.Terms} {fn arg : U32} {out : U32 × term.Terms}
    (run : term.Terms.app t fn arg = .ok out) : ReplayTermLayout t out.2 :=
  .of_growth (terms_app_growth run) (.of_eq (congrArg term.Universes.map (app_scope run).u))

private theorem inferSortLayout {ck : check.Checker} {e : U32} {flag : Bool}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (run : check.Checker.infer_sort ck e flag = .ok out) :
    ReplayTermLayout ck.en.t out.2.en.t :=
  checkerInferSortFrame replayTermLayout (r := out.1) run

private theorem replayQuotientTypeLayout {ck checked : check.Checker} {d : env.Decl} {kind : Str}
    {quot mk eq u v : U32} {status : BlockVerdict}
    (call : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (status, checked)) :
    ReplayTermLayout ck.en.t checked.en.t :=
  quotient_type_frame replayTermLayout replayLocalLayout replayBindLayout replayConstantLayout
    replayAppsLayout replayAppLayout call

private theorem replayTermsPacked {s : parse.Input} {t : term.Terms} {rows : U32 → Option env.Decl}
    (prior : RepPacked s rows) (phys : TermsPhysOK t) (termNames : TermNamesIn t s.env.names)
    (initial : TermsPrefix s.t t) (layout : ReplayTermLayout s.t t)
    (backing : TermsBackingKept s.t t)
    (strsUtf8 : ∀ i (str : alloc.sync.Arc String), arenaCell t.scope.strs i = some str →
      ∃ bs v, alloc.string.String.as_bytes str = .ok bs ∧
        alloc.slice.Slice.to_vec core.clone.CloneU8 bs = .ok v ∧
        alloc.string.String.from_utf8 v = .ok (.Ok str))
    (hintChains : Layered.Check.HintChainsOK t.scope)
    (hintBases : t.scope.hints.heads.base.flat = none ∧ t.scope.hints.previous.base.flat = none) :
    ArenasExtend s { s with t } ∧ RepPacked { s with t } rows := by
  let before := prior.terms.phys.store.terms.store
  let after := phys.store.terms.store
  have termGrow : TermArenasExtend s.t.scope t.scope :=
    ⟨extendArenaCells before.packed after.packed initial.packed,
      extendArenaCells before.extra after.extra initial.extra,
      extendArenaCells before.level_args after.level_args initial.level_args,
      extendArenaCells before.wide_masks after.wide_masks initial.wide_masks,
      extendArenaCells before.nats after.nats initial.nats,
      extendArenaCells before.strs after.strs initial.strs⟩
  have levelsGrow : ArenaExtends s.t.u.levels t.u.levels :=
    extendArenaCells prior.terms.phys.levels.mem phys.levels.mem initial.levels
  have bases := layout.bases
  simp only [replayArenaBases, Prod.mk.injEq] at bases
  obtain ⟨packedBase, extraBase, argsBase, masksBase, natsBase, strsBase, freeBase, levelsBase⟩ := bases
  have grow : ArenasExtend s { s with t } :=
    ⟨initial, (ArenasExtend.refl s).2.1, termGrow, levelsGrow, .refl _, .refl _⟩
  obtain ⟨img, paired, base⟩ := prior.baseCoherence
  have hintsAt := backing
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hintPacked, _⟩ := hintsAt
  have levelsLe := arenaLen_le_of_extends prior.terms.phys.levels.mem phys.levels.mem levelsGrow
  let mid : parse.Input := { s with t := { s.t with u := t.u } }
  have midGrow : ArenasExtend s mid := levelArenaStep prior.terms.phys.levels phys.levels levelsGrow
  have ⟨midImage, midBase⟩ := tableBaseCoherence (s' := mid) paired base rfl rfl rfl rfl
    levelsBase rfl rfl layout.levelMap.flat midGrow le_rfl levelsLe
  have ⟨coherent, extending⟩ := artifactBaseCoherence (s := mid) midImage midBase before after termGrow
    packedBase extraBase argsBase masksBase
    natsBase strsBase freeBase hintPacked
  have extending' (i : alloc.sync.Arc flat.Image) (same : img = some i) :
      ExtendingBaseOK { s with t } i := by
    obtain ⟨old⟩ := extending i same
    exact ⟨{ old with }⟩
  refine ⟨grow, { prior with
    terms := ⟨phys, strsUtf8⟩
    bounded := { prior.bounded with
      packed := after.packed.bounded
      extra := after.extra.bounded
      levelArgs := after.level_args.bounded
      wideMasks := after.wide_masks.bounded
      nats := after.nats.bounded
      strs := after.strs.bounded
      freeBounds := after.free_bounds.bounded
      levels := phys.levels.mem.bounded }
    termNames := termNames
    envHandles := envHandlesIn_mono_terms before after prior.terms.phys.levels.mem phys.levels.mem prior.envHandles initial
    unleased := prior.unleased.of_backing (by unfold EnvBackingKept; repeat' constructor) backing
    packedNodesBase := packedBase.symm ▸ prior.packedNodesBase
    extraBase := extraBase.symm ▸ prior.extraBase
    levelArgsBase := argsBase.symm ▸ prior.levelArgsBase
    wideMasksBase := masksBase.symm ▸ prior.wideMasksBase
    natsBase := natsBase.symm ▸ prior.natsBase
    strsBase := strsBase.symm ▸ prior.strsBase
    freeBoundsBase := freeBase.symm ▸ prior.freeBoundsBase
    levelsBase := levelsBase.symm ▸ prior.levelsBase
    levelMapFlat := layout.levelMap.packed prior.levelMapFlat
    baseCoherence := ⟨img, coherent, extending'⟩
    hintsOK := fun hi h => by
      obtain ⟨nodes, names, count⟩ := prior.hintsOK hi (hintPacked ▸ h)
      exact ⟨nodes.trans (termLen_le_of_prefix before after initial), names, count⟩
    hintChains := hintChains
    hintBasesUnpacked := hintBases }⟩

private theorem replayLevelPacked {s : parse.Input} {t : term.Terms} {node : level_ast.Univ}
    {key : U32} {rows : U32 → Option env.Decl} (hp : RepPacked s rows)
    (names : UnivNamesIn (arenaLen s.env.names) node)
    (call : term.Terms.level s.t node = .ok (key, t)) :
    ArenasExtend s { s with t } ∧ RepPacked { s with t } rows ∧ ReplayTermBacking s.t t := by
  unfold term.Terms.level at call
  obtain ⟨⟨level, universes⟩, written, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold term.Universes.level at written
  obtain ⟨⟨out, levels, map⟩, interned, written⟩ := bind_eq_ok written
  unfold core.option.Option.expect at written
  cases out with
  | none =>
    obtain ⟨_, refused, _⟩ := bind_eq_ok written
    exact (fail_not_ok refused).elim
  | some id =>
    obtain ⟨_, _, written⟩ := bind_eq_ok written
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective written)
    have post := tableLevelPacked (u := { levels := levels, map := map }) hp names interned
    have growth := (Leap.Refinement.Levels.intern_spec hp.terms.phys.levels interned).2.1
    exact ⟨levelArenaStep hp.terms.phys.levels post.terms.phys.levels growth, post, .of_intern hp.levelMapFlat interned⟩

private theorem levelParamsOK {t t' : term.Terms} {ps : alloc.vec.Vec U32} {n : Usize} {v : U32}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (form : ∀ p ∈ ps.val, p.val < arenaLen names)
    (second : (if n = 2#usize then do
      let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ps 1#usize
      let (v', t'') ← term.Terms.level t (.Param p)
      .ok (t'', v')
    else .ok (t, 0#u32)) = .ok (t', v)) :
    t' = t ∧ v = 0#u32 ∨ ∃ p, p.val < arenaLen names ∧ term.Terms.level t (.Param p) = .ok (v, t') := by
  split at second
  · obtain ⟨p, read, second⟩ := bind_eq_ok second
    obtain ⟨⟨v', t''⟩, made, second⟩ := bind_eq_ok second
    cases Result.ok_injective second
    exact .inr ⟨p, form p (List.mem_of_getElem? (vector_index_at read)), made⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective second)
    exact .inl ⟨rfl, rfl⟩

private theorem PackedDeclOK.mono {s t : parse.Input} {before after : U32 → Option env.Decl} {d : env.Decl}
    (h : PackedDeclOK s d) (hp : RepPacked s before) (hq : RepPacked t after)
    (grow : ArenasExtend s t) : PackedDeclOK t d := by
  have names := grow.2.1.1.length_le
  rw [arenaVals_length hp.keys.keys.tables.1, arenaVals_length hq.keys.keys.tables.1] at names
  have levels := grow.1.levels.length_le
  rw [arenaVals_length hp.terms.phys.levels.mem, arenaVals_length hq.terms.phys.levels.mem] at levels
  have terms := termLen_le_of_prefix hp.terms.phys.store.terms.store hq.terms.phys.store.terms.store grow.1
  obtain ⟨⟨nameIn, paramsIn, kindNames⟩, ⟨typeIn, kindTerms⟩, tags⟩ := h
  refine ⟨⟨nameIn.trans_le names, fun p h => (paramsIn p h).trans_le names, ?_⟩,
    ⟨typeIn.trans_le terms, ?_⟩, tags⟩
  · cases kind : d.kind <;> simp only [kind] at kindNames ⊢
    · exact ⟨fun c h => (kindNames.1 c h).trans_le names, fun a h => (kindNames.2 a h).trans_le names⟩
    · exact kindNames.trans_le names
    · exact ⟨kindNames.1.trans_le names, fun rule h => (kindNames.2 rule h).trans_le names⟩
  · cases kind : d.kind <;> simp only [kind] at kindTerms ⊢
    · exact kindTerms.trans_le terms
    · exact ⟨kindTerms.1.trans_le levels, kindTerms.2.trans_le levels⟩
    · exact fun rule h => (kindTerms rule h).trans_le terms

private theorem replayCheckerSupport {s : parse.Input} {rows : U32 → Option env.Decl} (hp : RepPacked s rows) :
    ReplayScopeSupport s.t.scope :=
  ⟨hp.terms.phys.store.terms.store, hp.hintChains, hp.hintBasesUnpacked.1, hp.hintBasesUnpacked.2,
    hp.terms.strsUtf8⟩

private theorem replayCheckerPacked {s : parse.Input} {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    (hp : RepPacked s rows) (startTerms : ck.en.t = s.t) (startEnv : ck.en.env = s.env)
    (phys : EnginePhysOK rows ck'.en) (pref : TermsPrefix ck.en.t ck'.en.t)
    (keptEnv : ck'.en.env = ck.en.env) (backing : TermsBackingKept ck.en.t ck'.en.t)
    (layout : ReplayTermLayout ck.en.t ck'.en.t) (support : ReplaySupport ck.en.t ck'.en.t) :
    ArenasExtend s { s with t := ck'.en.t } ∧ RepPacked { s with t := ck'.en.t } rows ∧
      ReplayTermBacking s.t ck'.en.t := by
  rw [startTerms] at pref backing layout support
  have named := phys.names.tNames
  rw [keptEnv, startEnv] at named
  have supported := support.keep (replayCheckerSupport hp)
  obtain ⟨growth, packed⟩ := replayTermsPacked hp phys.terms.terms named pref layout backing
    supported.strings supported.chains ⟨supported.heads, supported.previous⟩
  exact ⟨growth, packed, .of_parts backing layout.bases layout.levelMap.flat⟩

private theorem replayEqPacked {cfg : limits.Config} {s : parse.Input} {rows : U32 → Option env.Decl}
    {key eu formerKey ctorKey : U32} {former ctor : env.Decl}
    {params : alloc.vec.Vec U32} {st : nbe.Store} {ck checked : check.Checker} {status : BlockVerdict}
    (hp : RepPacked s rows) (eqBound : key.val < arenaLen s.env.names)
    (levelBound : eu.val < arenaLen s.t.u.levels)
    (formerRead : env.Environment.get s.env formerKey = .ok (.Ok former))
    (ctorRead : env.Environment.get s.env ctorKey = .ok (.Ok ctor))
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (cloned : alloc.vec.CloneVec.clone core.clone.CloneU32 former.params = .ok params)
    (opened : check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params = .ok ck)
    (call : quotient.check_eq ck key eu former ctor = .ok (status, checked)) :
    ArenasExtend s { s with t := checked.en.t } ∧ RepPacked { s with t := checked.en.t } rows ∧
    ReplayTermBacking s.t checked.en.t := by
  have formerAt := (env_get_rows hp.envRows _ _).mp formerRead
  have ctorAt := (env_get_rows hp.envRows _ _).mp ctorRead
  have paramsAt : ∀ p ∈ params.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact (hp.envNames _ _ formerAt).2.1
  obtain ⟨pre, termsAt, envAt⟩ :=
    quotientCheckerNew hp.terms.phys hp.termNames hp.envRows hp.envNames hp.keys.keys
      defaulted paramsAt opened
  have formerBound := (hp.envHandles _ _ formerAt).1
  have ctorBound := (hp.envHandles _ _ ctorAt).1
  obtain ⟨rawFormer, denFormer⟩ := hp.terms.phys.store.terms.decodes _ formerBound
  obtain ⟨rawCtor, denCtor⟩ := hp.terms.phys.store.terms.decodes _ ctorBound
  obtain ⟨phys, pref, keptEnv, backing, _⟩ :=
    quotientEqPhysical pre (envAt.symm ▸ eqBound) (termsAt.symm ▸ ctorBound)
      (termsAt.symm ▸ levelBound) (termsAt.symm ▸ denFormer) (termsAt.symm ▸ denCtor) call
  have layout := replayQuotientEqLayout call
  exact replayCheckerPacked hp termsAt envAt phys pref keptEnv backing
    layout (replayQuotientEqSupport call)

private theorem replayTypePacked {cfg : limits.Config} {s : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    {quot mk eq u v : U32} {kind : Str} {params : alloc.vec.Vec U32} {st : nbe.Store}
    {ck checked : check.Checker} {status : BlockVerdict}
    (hp : RepPacked s rows) (row : PackedDeclOK s d)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : eq.val < arenaLen s.env.names)
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (cloned : alloc.vec.CloneVec.clone core.clone.CloneU32 d.params = .ok params)
    (opened : check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params = .ok ck)
    (call : quotient.check_quotient_type ck d kind quot mk eq u v = .ok (status, checked)) :
    ArenasExtend s { s with t := checked.en.t } ∧ RepPacked { s with t := checked.en.t } rows ∧
    ReplayTermBacking s.t checked.en.t := by
  have paramsAt : ∀ p ∈ params.val, p.val < arenaLen s.env.names := by
    rw [quotientCloneParams cloned]
    exact row.names.2.1
  obtain ⟨pre, termsAt, envAt⟩ :=
    quotientCheckerNew hp.terms.phys hp.termNames hp.envRows hp.envNames hp.keys.keys
      defaulted paramsAt opened
  obtain ⟨phys, pref, keptEnv, backing⟩ :=
    quotientTypePhysical pre (termsAt.symm ▸ row.handles.1) (envAt.symm ▸ quotBound)
      (envAt.symm ▸ mkBound) (fun _ => envAt.symm ▸ eqBound) call
  have layout := replayQuotientTypeLayout call
  exact replayCheckerPacked hp termsAt envAt phys pref keptEnv backing
    layout (replayQuotientTypeSupport call)

private def ReplayEqGate (s : parse.Input) (rows : U32 → Option env.Decl) (eq : Option U32) :
    (term.Terms × Option U32) ⊕ (BlockVerdict × parse.Input) → Prop
  | .inl (terms, chosen) =>
    ArenasExtend s { s with t := terms } ∧ RepPacked { s with t := terms } rows ∧
      ReplayTermBacking s.t terms ∧ chosen = eq
  | .inr (_, output) => ArenasExtend s output ∧ RepPacked output rows ∧ ReplayTermBacking s.t output.t

section
open Layered.Stateful.EvalPollSim Layered.Check Leap.Refinement.Fixpoint

open Leap.Host Leap.Host.PureRun Leap.Host.Occurrence Leap.Statement Leap.EndStatement

open QuotientReplay

set_option hygiene false in
local macro "quotient_lift" : tactic => `(tactic| (
  obtain ⟨_, eq, run⟩ := body_bind_lift_ok run
  rw [eq, bind_ok]
))

open Layered.Stateful.EvalPollSim.Rec

private structure QuotientReplayBuild (rows : U32 → Option env.Decl)
    (start current : check.Checker) (roots : List U32) : Prop where
  phys : QuotBuild rows start current roots
  layout : ReplayTermLayout start.en.t current.en.t
  support : ReplaySupport start.en.t current.en.t

set_option hygiene false in
local macro "quotient_term_build " transfer:term ", " phys:term ", " layout:ident ", " support:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨result, state⟩, _, step, run⟩ := body_bind_ok run
    obtain ⟨eq, terms, levels, _⟩ := $transfer (TermsFlatWF.of_evalTransferWF wf) legal step
    erw [eq, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have frame := $phys eq
    have built : QuotientReplayBuild _ _ _ _ :=
      ⟨frame, built.layout.trans ($layout eq), built.support.trans ($support eq)⟩
    have legal := quotientSourceRest legal step
    have wf := EvalTransferWF.withTerms wf terms levels
  ))

set_option hygiene false in
local macro "quotient_checker_build " transfer:term ", " phys:term ", " layout:ident ", " support:ident : tactic =>
  `(tactic| (
    obtain ⟨⟨result, state⟩, _, step, run⟩ := body_bind_ok run
    obtain ⟨sourceStep, wfNext, _, keep⟩ := $transfer tok wf legal step
    erw [sourceStep, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    have frame := $phys sourceStep
    have built : QuotientReplayBuild _ _ _ _ :=
      ⟨frame, built.layout.trans ($layout sourceStep), built.support.trans ($support sourceStep)⟩
    have legal := quotientSourceRest legal step
    have wf := wfNext
    have ready := keep ready
  ))

set_option hygiene false in
local macro "quotient_slice " made:ident : tactic => `(tactic| (
  obtain ⟨_, $made, run⟩ := body_bind_lift_ok run
  rw [($made:ident), bind_ok]
))

local macro "quotient_replay_mem" : tactic =>
  `(tactic| repeat (first | assumption | exact List.Mem.head _ | apply List.Mem.tail))

local macro "quotient_binders " made:term : tactic => `(tactic| (
  intro root mem
  have columns := congrArg Slice.val (Result.ok_injective $made)
  rw [← columns, to_slice_make_val] at mem
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
  repeat' rcases mem with mem | mem
  all_goals try subst root
  all_goals quotient_replay_mem
))

private theorem quotientBuildReturned
    {rows : U32 → Option env.Decl} {tok : limits.CancelToken}
    {start stage valid : check.Checker} {ty expected : U32} {roots : List U32}
    (returned : (valid, ty) = (stage, expected))
    (wf : EvalTransferWF valid.en) (ready : RecordedModeOK valid.en)
    (built : QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok valid) roots) :
    Result.ok (withTokenChecker tok valid, ty) = .ok (withTokenChecker tok stage, expected) ∧
      EvalTransferWF stage.en ∧ RecordedModeOK stage.en ∧
      ∃ roots, QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok stage) roots := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj returned
  exact ⟨rfl, wf, ready, roots, built⟩

set_option hygiene false in
local macro "quotient_finish_build_packed " made:term : tactic => `(tactic| (
  obtain ⟨⟨ty, stage₁⟩, _, binding, finish⟩ := body_bind_ok build
  obtain ⟨source, stageWF, _, stageReady⟩ := checker_bind_flat_sim_gen tok wf legal binding
  erw [source, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have frame := QuotBuild.bind built.phys (by quotient_replay_mem) (by quotient_binders $made) source
  have built : QuotientReplayBuild _ _ _ _ :=
    ⟨frame, built.layout.trans (replayBindLayout source), built.support.trans (bindSupport' source)⟩
  have returned : (stage₁, ty) = (stage, expected) :=
    Result.ok_injective (body_lift_ok finish).1
  exact quotientBuildReturned returned stageWF (stageReady ready) built
))

private theorem quotientBindAcceptingPostFrame {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β}
    {P Q accepted : Prop} (head : x = .ok a ∧ P) (tail : P → (accepted → f a = .ok b) ∧ Q) :
    (accepted → Aeneas.Std.bind x f = .ok b) ∧ Q := by
  rw [head.1, bind_ok]
  exact tail head.2

/-- `replay_source_accepting_bind` before the configuration of the source run is chosen. -/
private theorem replay_source_accepting_bind_ex {γ α β : Type} {x : Result α} {f : γ → α → Result β}
    {a : α} {out : β} {accepted P : Prop}
    (head : x = .ok a) (tail : (accepted → ∃ c, f c a = .ok out) ∧ P) :
    (accepted → ∃ c, Aeneas.Std.bind x (f c) = .ok out) ∧ P :=
  ⟨fun yes => let ⟨c, run⟩ := tail.1 yes; ⟨c, Layered.Check.bind_ok_of head run⟩, tail.2⟩

/-- `quotientBindAcceptingPostFrame` before the configuration of the source run is chosen. -/
private theorem quotientBindAcceptingPostFrame_ex {γ α β : Type} {x : Result α} {f : γ → α → Result β} {a : α}
    {b : β} {P Q accepted : Prop} (head : x = .ok a ∧ P) (tail : P → (accepted → ∃ c, f c a = .ok b) ∧ Q) :
    (accepted → ∃ c, Aeneas.Std.bind x (f c) = .ok b) ∧ Q :=
  replay_source_accepting_bind_ex head.1 (tail head.2)

/-- The configuration of the source run, once its read returned. -/
private theorem replay_accepting_pick {γ β : Type} {g : γ → Result β} {out : β} {accepted P : Prop} (c : γ)
    (tail : (accepted → g c = .ok out) ∧ P) : (accepted → ∃ c, g c = .ok out) ∧ P :=
  ⟨fun yes => ⟨c, tail.1 yes⟩, tail.2⟩

private noncomputable def quotientLiftExpectedTailBody
    (ck : check.Checker) (alpha rel a b q v eq beta f h : U32) : Body pureSignature (check.Checker × U32) :=
  (Twin.Body.Kernel.term.Terms.app ck.en.t f a).bind fun fa =>
  (Twin.Body.Kernel.term.Terms.app fa.2 f b).bind fun fb =>
  (Body.lift (lift (Array.to_slice (Array.make 1#usize ((v :: List.nil) : List U32))))).bind fun levels =>
  (Twin.Body.Kernel.term.Terms.constant fb.2 eq levels).bind fun eqHead =>
  (Body.lift (lift (Array.to_slice (Array.make 3#usize ((beta :: fa.1 :: fb.1 :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.term.Terms.apps eqHead.2 eqHead.1 args).bind fun eqType =>
  (Body.lift (lift (Array.to_slice (Array.make 3#usize ((a :: b :: h :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.check.Checker.bind { ck with en := { ck.en with t := eqType.2 } } args eqType.1 false).bind fun ht =>
  (Twin.Body.Kernel.check.Checker.local ht.2 ht.1 none none).bind fun h1 =>
  (Twin.Body.Kernel.check.Checker.local h1.2 q none none).bind fun x =>
  (Body.lift (lift (Array.to_slice (Array.make 6#usize ((alpha :: rel :: beta :: f :: h1.1 :: x.1 :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.check.Checker.bind x.2 args beta false).bind fun expected =>
  Body.lift (let (ty, stage) := expected; .ok (stage, ty))

private noncomputable def quotientLiftExpectedBody
    (ck : check.Checker) (alpha rel a b q v eq : U32) : Body pureSignature (check.Checker × U32) :=
  (Twin.Body.Kernel.term.Terms.node ck.en.t (.Sort v)).bind fun sort =>
  (Twin.Body.Kernel.check.Checker.local { ck with en := { ck.en with t := sort.2 } } sort.1 none none).bind fun beta =>
  (Body.lift (lift (Array.to_slice (Array.make 1#usize ((a :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.check.Checker.bind beta.2 args beta.1 false).bind fun ft =>
  (Twin.Body.Kernel.check.Checker.local ft.2 ft.1 none none).bind fun f =>
  (Body.lift (lift (Array.to_slice (Array.make 2#usize ((a :: b :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.term.Terms.apps f.2.en.t rel args).bind fun rab =>
  (Twin.Body.Kernel.check.Checker.local { f.2 with en := { f.2.en with t := rab.2 } } rab.1 none none).bind fun h =>
  quotientLiftExpectedTailBody h.2 alpha rel a b q v eq beta.1 f.1 h.1

private noncomputable def quotientIndExpectedTailBody
    (ck : check.Checker) (alpha rel a q beta ctorApplied : U32) : Body pureSignature (check.Checker × U32) :=
  (Twin.Body.Kernel.term.Terms.app ck.en.t beta ctorApplied).bind fun ba =>
  (Body.lift (lift (Array.to_slice (Array.make 1#usize ((a :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.check.Checker.bind { ck with en := { ck.en with t := ba.2 } } args ba.1 false).bind fun ht =>
  (Twin.Body.Kernel.check.Checker.local ht.2 ht.1 none none).bind fun h =>
  (Twin.Body.Kernel.check.Checker.local h.2 q none none).bind fun x1 =>
  (Twin.Body.Kernel.term.Terms.app x1.2.en.t beta x1.1).bind fun bx =>
  (Body.lift (lift (Array.to_slice (Array.make 5#usize ((alpha :: rel :: beta :: h.1 :: x1.1 :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.check.Checker.bind { x1.2 with en := { x1.2.en with t := bx.2 } } args bx.1 false).bind fun expected =>
  Body.lift (let (ty, stage) := expected; .ok (stage, ty))

private noncomputable def quotientIndExpectedBody
    (ck : check.Checker) (kind : Str) (alpha rel a q prop u mk : U32) : Body pureSignature (check.Checker × U32) :=
  (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "ind"))).bind fun ind =>
  (Body.lift (massert (ind = true))).bind fun _ =>
  (Twin.Body.Kernel.check.Checker.local ck q none none).bind fun x =>
  (Body.lift (lift (Array.to_slice (Array.make 1#usize ((x.1 :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.check.Checker.bind x.2 args prop false).bind fun bt =>
  (Twin.Body.Kernel.check.Checker.local bt.2 bt.1 none none).bind fun beta =>
  (Body.lift (lift (Array.to_slice (Array.make 1#usize ((u :: List.nil) : List U32))))).bind fun levels =>
  (Twin.Body.Kernel.term.Terms.constant beta.2.en.t mk levels).bind fun ctor =>
  (Body.lift (lift (Array.to_slice (Array.make 3#usize ((alpha :: rel :: a :: List.nil) : List U32))))).bind fun args =>
  (Twin.Body.Kernel.term.Terms.apps ctor.2 ctor.1 args).bind fun ctorApplied =>
  quotientIndExpectedTailBody { beta.2 with en := { beta.2.en with t := ctorApplied.2 } }
    alpha rel a q beta.1 ctorApplied.1

-- Replay each expected-type construction on its own consumed replies.
private theorem quotientLiftExpectedTailPacked
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {start current stage : check.Checker} {roots : List U32}
    {alpha rel a qTy b v key expected : U32}
    {beta f h : U32}
    (tok : limits.CancelToken)
    (wf : EvalTransferWF current.en) (ready : RecordedModeOK current.en)
    (built : QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok current) roots)
    (alphaAt : alpha ∈ roots) (relAt : rel ∈ roots) (aAt : a ∈ roots)
    (qAt : qTy ∈ roots) (bAt : b ∈ roots)
    (keyBound : key.val < arenaLen start.en.env.names)
    (betaAt : beta ∈ roots) (fAt : f ∈ roots) (hAt : h ∈ roots)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := quotientLiftExpectedTailBody current alpha rel a b qTy v key beta f h
      body.eval body.entry q = .ok ((stage, expected), rest)) :
    quotientLiftExpectedTail (withTokenChecker tok current) alpha rel a b qTy v key beta f h = .ok (withTokenChecker tok stage, expected) ∧
      EvalTransferWF stage.en ∧ RecordedModeOK stage.en ∧
      ∃ roots, QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok stage) roots := by
  dsimp only at run
  unfold quotientLiftExpectedTailBody at run
  unfold quotientLiftExpectedTail
  quotient_term_build terms_app_flat_src, (QuotBuild.app built.phys), replayAppLayout, appSupport
  quotient_term_build terms_app_flat_src, (QuotBuild.app built.phys), replayAppLayout, appSupport
  quotient_lift
  quotient_term_build term_constant_flat_src, QuotBuild.constant built.phys keyBound,
    replayConstantLayout, constantSupport
  quotient_lift
  quotient_term_build terms_apps_flat_src, QuotBuild.apps built.phys (by quotient_replay_mem), replayAppsLayout, appsSupport
  quotient_slice bindersAt
  quotient_checker_build checker_bind_flat_sim_gen, QuotBuild.bind built.phys (by quotient_replay_mem) (by quotient_binders bindersAt), replayBindLayout, bindSupport'
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  quotient_slice finalBindersAt
  have build := run
  quotient_finish_build_packed finalBindersAt

private theorem quotientLiftExpectedPacked
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {start current stage : check.Checker} {roots : List U32}
    {alpha rel a qTy b v key expected : U32}
    (tok : limits.CancelToken)
    (wf : EvalTransferWF current.en) (ready : RecordedModeOK current.en)
    (built : QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok current) roots)
    (alphaAt : alpha ∈ roots) (relAt : rel ∈ roots) (aAt : a ∈ roots)
    (qAt : qTy ∈ roots) (bAt : b ∈ roots)
    (keyBound : key.val < arenaLen start.en.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := quotientLiftExpectedBody current alpha rel a b qTy v key
      body.eval body.entry q = .ok ((stage, expected), rest)) :
    quotientLiftExpected (withTokenChecker tok current) alpha rel a b qTy v key = .ok (withTokenChecker tok stage, expected) ∧
      EvalTransferWF stage.en ∧ RecordedModeOK stage.en ∧
      ∃ roots, QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok stage) roots := by
  dsimp only at run
  unfold quotientLiftExpectedBody at run
  unfold quotientLiftExpected
  quotient_term_build term_node_flat_src, (QuotBuild.sort built.phys), replayNodeLayout, replayNodeSupport
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let beta := result
  quotient_slice bindersAt
  quotient_checker_build checker_bind_flat_sim_gen, QuotBuild.bind built.phys (by quotient_replay_mem) (by quotient_binders bindersAt), replayBindLayout, bindSupport'
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let f := result
  quotient_lift
  quotient_term_build terms_apps_flat_src, QuotBuild.apps built.phys (by quotient_replay_mem), replayAppsLayout, appsSupport
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let h := result
  exact quotientLiftExpectedTailPacked (beta := beta) (f := f) (h := h)
    tok wf ready built (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem)
    keyBound (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem) legal run

-- Replay each expected-type construction on its own consumed replies.
private theorem quotientIndExpectedTailPacked
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {start current stage : check.Checker} {roots : List U32}
    {alpha rel a qTy expected : U32}
    {beta ctorApplied : U32}
    (tok : limits.CancelToken)
    (wf : EvalTransferWF current.en) (ready : RecordedModeOK current.en)
    (built : QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok current) roots)
    (alphaAt : alpha ∈ roots) (relAt : rel ∈ roots) (aAt : a ∈ roots)
    (qAt : qTy ∈ roots)
    (betaAt : beta ∈ roots)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := quotientIndExpectedTailBody current alpha rel a qTy beta ctorApplied
      body.eval body.entry q = .ok ((stage, expected), rest)) :
    quotientIndExpectedTail (withTokenChecker tok current) alpha rel a qTy beta ctorApplied = .ok (withTokenChecker tok stage, expected) ∧
      EvalTransferWF stage.en ∧ RecordedModeOK stage.en ∧
      ∃ roots, QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok stage) roots := by
  dsimp only at run
  unfold quotientIndExpectedTailBody at run
  unfold quotientIndExpectedTail
  quotient_term_build terms_app_flat_src, (QuotBuild.app built.phys), replayAppLayout, appSupport
  quotient_slice bindersAt
  quotient_checker_build checker_bind_flat_sim_gen, QuotBuild.bind built.phys (by quotient_replay_mem) (by quotient_binders bindersAt), replayBindLayout, bindSupport'
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  quotient_term_build terms_app_flat_src, (QuotBuild.app built.phys), replayAppLayout, appSupport
  quotient_slice finalBindersAt
  have build := run
  quotient_finish_build_packed finalBindersAt

private theorem quotientIndExpectedPacked
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {start current stage : check.Checker} {roots : List U32}
    {alpha rel a qTy prop u key expected : U32} {kind : Str}
    (tok : limits.CancelToken)
    (wf : EvalTransferWF current.en) (ready : RecordedModeOK current.en)
    (built : QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok current) roots)
    (alphaAt : alpha ∈ roots) (relAt : rel ∈ roots) (aAt : a ∈ roots)
    (qAt : qTy ∈ roots) (propAt : prop ∈ roots)
    (keyBound : key.val < arenaLen start.en.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := quotientIndExpectedBody current kind alpha rel a qTy prop u key
      body.eval body.entry q = .ok ((stage, expected), rest)) :
    quotientIndExpected (withTokenChecker tok current) kind alpha rel a qTy prop u key = .ok (withTokenChecker tok stage, expected) ∧
      EvalTransferWF stage.en ∧ RecordedModeOK stage.en ∧
      ∃ roots, QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok stage) roots := by
  dsimp only at run
  unfold quotientIndExpectedBody at run
  unfold quotientIndExpected
  quotient_lift
  quotient_lift
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  quotient_slice bindersAt
  quotient_checker_build checker_bind_flat_sim_gen, QuotBuild.bind built.phys (by quotient_replay_mem) (by quotient_binders bindersAt), replayBindLayout, bindSupport'
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let beta := result
  let afterBeta := state
  quotient_lift
  quotient_term_build term_constant_flat_src, QuotBuild.constant built.phys keyBound,
    replayConstantLayout, constantSupport
  quotient_lift
  quotient_term_build terms_apps_flat_src, QuotBuild.apps built.phys (by quotient_replay_mem), replayAppsLayout, appsSupport
  let ctorApplied := result
  exact quotientIndExpectedTailPacked (beta := beta) (ctorApplied := ctorApplied)
    (current := { afterBeta with en := { afterBeta.en with t := state } })
    tok wf ready built (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem)
    (by quotient_replay_mem) legal run

private noncomputable def quotientTypeVerdict (stage : check.Checker) (ty expected : U32) :
    Result (BlockVerdict × check.Checker) := do
  let same ← stage.en.t.same_structure ty expected
  if same = true then do
    let (result, checked) ← stage.infer_sort ty true
    match result with
    | .Ok _ => Result.ok (.Ok (), checked)
    | .Err err => Result.ok (.Err err, checked)
  else do
    let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
      (toStr "quotient declaration type mismatch")
    Result.ok (.Err err, stage)

private noncomputable def quotientTypeVerdictBody (stage : check.Checker) (ty expected : U32) :
    Body pureSignature (BlockVerdict × check.Checker) :=
  (Twin.Body.Kernel.term.Terms.same_structure stage.en.t ty expected).bind fun same =>
    if same = true then
      (Twin.Body.Kernel.check.Checker.infer_sort stage ty true).bind fun checked =>
        Body.lift (let (verdict, output) := checked
          match verdict with
          | .Ok _ => Result.ok (.Ok (), output)
          | .Err err => Result.ok (.Err err, output))
    else Body.lift (do
      let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
        (toStr "quotient declaration type mismatch")
      Result.ok (.Err err, stage))

private theorem quotient_type_verdict_packed
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {input : parse.Input} {rows : U32 → Option env.Decl} {roots : List U32}
    {ck stage out : check.Checker} {ty expected : U32} {status : BlockVerdict}
    (tok : limits.CancelToken) (packed : RepPacked input rows)
    (startTerms : ck.en.t = input.t) (startEnv : ck.en.env = input.env)
    (stageWF : EvalTransferWF stage.en) (stageReady : RecordedModeOK stage.en)
    (built : QuotientReplayBuild rows (withTokenChecker tok ck) (withTokenChecker tok stage) roots)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientTypeVerdictBody stage ty expected).eval
      (quotientTypeVerdictBody stage ty expected).entry q = .ok ((status, out), rest)) :
    (status = .Ok () → quotientTypeVerdict (withTokenChecker tok stage) ty expected =
      .ok (status, withTokenChecker tok out)) ∧
    ArenasExtend input { input with t := out.en.t } ∧ RepPacked { input with t := out.en.t } rows ∧
      ReplayTermBacking input.t out.en.t := by
  unfold quotientTypeVerdictBody at run
  unfold quotientTypeVerdict
  obtain ⟨same, _, check, run⟩ := body_bind_ok run
  have store := stageWF.storeWF
  erw [Leap.Host.Transfer.term.Terms.same_structure_src store.packed store.extra store.level_args store.nats store.strs legal check, bind_ok]
  have legal := quotientSourceRest legal check
  by_cases matching : same = true
  · rw [ite_eq_left matching]
    replace run := (body_dite_pos matching).symm.trans run
    obtain ⟨⟨verdict, checked⟩, _, infer, finish⟩ := body_bind_ok run
    obtain ⟨used, _, inferLegal, infer⟩ := eval_to_consumed _ legal infer
    obtain ⟨result, _⟩ := body_lift_ok finish
    have outEq : checked = out := by
      cases verdict <;> exact (Prod.mk.inj (Result.ok_injective result)).2
    subst out
    have stagePhys : EnginePhysOK rows stage.en :=
      built.phys.phys.of_eqModToken (engineEqModToken_withToken tok stage.en)
    obtain ⟨⟨checkedPhys, pref, keptEnv, _, names⟩, _⟩ :=
      checker_infer_sort_phys_run (rows := rows) stageWF stagePhys.terms
        inferLegal infer
    have hints := built.phys.backing.hintBasesUnpacked (startTerms.symm ▸ packed.hintBasesUnpacked)
    have recorded := (HasRecMode.ofRecordedModeOK stageReady).weaken
    have layout := checker_infer_sort_term_frame_run replayTermLayout stageWF recorded hints inferLegal infer
    have support := checker_infer_sort_term_frame_run replaySupportFrame stageWF recorded hints inferLegal infer
    have stageEnv := built.phys.env
    have finalEnv : checked.en.env = (withTokenChecker tok ck).en.env := keptEnv.trans stageEnv
    refine ⟨?_, replayCheckerPacked (ck := withTokenChecker tok ck) (ck' := checked)
      packed startTerms startEnv
      ⟨checkedPhys, names stagePhys.names⟩ (built.phys.pref.trans pref)
      finalEnv (built.phys.backing.trans layout.backing)
      (built.layout.trans layout.kept) (built.support.trans support.kept)⟩
    intro accepted
    cases verdict with
    | Err _ =>
      have refused := (Prod.mk.inj (Result.ok_injective result)).1
      rw [accepted] at refused
      cases refused
    | Ok lv =>
      have falseRun := checker_infer_sort_false_poll_sim_gen tok stageWF inferLegal
        (fun _ cut => checker_infer_sort_success_false_polls stageReady.1 inferLegal infer cut) infer
      rw [falseRun.1, bind_ok]
      rw [accepted]
      rfl
  · replace run := (body_dite_neg matching).symm.trans run
    obtain ⟨finish, _⟩ := body_lift_ok run
    obtain ⟨_, _, finish⟩ := Leap.Refinement.Fixpoint.bind_eq_ok finish
    obtain ⟨refused, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
    refine ⟨fun accepted => ?_, replayCheckerPacked (ck := withTokenChecker tok ck)
      (ck' := withTokenChecker tok stage) packed startTerms startEnv built.phys.phys
      built.phys.pref built.phys.env built.phys.backing built.layout built.support⟩
    rw [accepted] at refused
    cases refused

private noncomputable def quotientExpectedBranch (ck : check.Checker) (kind : Str) (isType : Bool)
    (alpha rel a b qTy prop sortU u v mk eq : U32) : Result (check.Checker × U32) := do
  if isType = true then
    let args ← lift (Array.to_slice (Array.make 2#usize ((alpha :: rel :: List.nil) : List U32)))
    let (expected, out) ← ck.bind args sortU false
    Result.ok (out, expected)
  else
    let ctor ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "ctor")
    if ctor = true then
      let args ← lift (Array.to_slice (Array.make 3#usize ((alpha :: rel :: a :: List.nil) : List U32)))
      let (expected, out) ← ck.bind args qTy false
      Result.ok (out, expected)
    else
      let liftKind ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "lift")
      if liftKind = true then
        quotientLiftExpected ck alpha rel a b qTy v eq
      else
        quotientIndExpected ck kind alpha rel a qTy prop u mk

private noncomputable def quotientExpectedBranchBody (ck : check.Checker) (kind : Str) (isType : Bool)
    (alpha rel a b qTy prop sortU u v mk eq : U32) : Body pureSignature (check.Checker × U32) :=
  if isType = true then
    (Body.lift (lift (Array.to_slice (Array.make 2#usize ((alpha :: rel :: List.nil) : List U32))))).bind fun args =>
      (Twin.Body.Kernel.check.Checker.bind ck args sortU false).bind fun out =>
        Body.lift (let (ty, stage) := out; Result.ok (stage, ty))
  else
    (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "ctor"))).bind fun ctor =>
      if ctor = true then
        (Body.lift (lift (Array.to_slice (Array.make 3#usize ((alpha :: rel :: a :: List.nil) : List U32))))).bind fun args =>
          (Twin.Body.Kernel.check.Checker.bind ck args qTy false).bind fun out =>
            Body.lift (let (ty, stage) := out; Result.ok (stage, ty))
      else
        (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "lift"))).bind fun liftKind =>
          if liftKind = true then quotientLiftExpectedBody ck alpha rel a b qTy v eq
          else quotientIndExpectedBody ck kind alpha rel a qTy prop u mk

private theorem quotient_expected_branch_packed
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {rows : U32 → Option env.Decl} {start current stage : check.Checker} {roots : List U32}
    {alpha rel a b qTy prop sortU u v mk eq expected : U32} {kind : Str} {isType : Bool}
    (tok : limits.CancelToken) (wf : EvalTransferWF current.en) (ready : RecordedModeOK current.en)
    (built : QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok current) roots)
    (alphaAt : alpha ∈ roots) (relAt : rel ∈ roots) (aAt : a ∈ roots) (bAt : b ∈ roots)
    (qAt : qTy ∈ roots) (propAt : prop ∈ roots) (sortAt : sortU ∈ roots)
    (mkBound : mk.val < arenaLen start.en.env.names) (eqBound : eq.val < arenaLen start.en.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (build : (quotientExpectedBranchBody current kind isType alpha rel a b qTy prop sortU u v mk eq).eval
      (quotientExpectedBranchBody current kind isType alpha rel a b qTy prop sortU u v mk eq).entry q =
        .ok ((stage, expected), rest)) :
    quotientExpectedBranch (withTokenChecker tok current) kind isType alpha rel a b qTy prop sortU u v mk eq =
      .ok (withTokenChecker tok stage, expected) ∧ EvalTransferWF stage.en ∧ RecordedModeOK stage.en ∧
        ∃ roots, QuotientReplayBuild rows (withTokenChecker tok start) (withTokenChecker tok stage) roots := by
  unfold quotientExpectedBranchBody at build
  unfold quotientExpectedBranch
  by_cases typeKind : isType = true
  · rw [ite_eq_left typeKind]
    replace build := (body_dite_pos typeKind).symm.trans build
    obtain ⟨_, made, build⟩ := body_bind_lift_ok build
    rw [made, bind_ok]
    quotient_finish_build_packed made
  · rw [ite_eq_right typeKind]
    replace build := (body_dite_neg typeKind).symm.trans build
    obtain ⟨isCtor, ctorAt, build⟩ := body_bind_lift_ok build
    rw [ctorAt, bind_ok]
    by_cases ctorKind : isCtor = true
    · rw [ite_eq_left ctorKind]
      replace build := (body_dite_pos ctorKind).symm.trans build
      obtain ⟨_, made, build⟩ := body_bind_lift_ok build
      rw [made, bind_ok]
      quotient_finish_build_packed made
    · rw [ite_eq_right ctorKind]
      replace build := (body_dite_neg ctorKind).symm.trans build
      obtain ⟨isLift, liftAt, run⟩ := body_bind_lift_ok build
      rw [liftAt, bind_ok]
      by_cases liftKind : isLift = true
      · rw [ite_eq_left liftKind]
        replace run := (body_dite_pos liftKind).symm.trans run
        exact quotientLiftExpectedPacked tok wf ready built alphaAt relAt aAt qAt bAt eqBound legal run
      · rw [ite_eq_right liftKind]
        replace run := (body_dite_neg liftKind).symm.trans run
        exact quotientIndExpectedPacked tok wf ready built alphaAt relAt aAt qAt propAt mkBound legal run

private noncomputable def quotientCheckTypeBody (ck : check.Checker) (d : env.Decl) (kind : Str)
    (quot mk eq u v : U32) : Body pureSignature (BlockVerdict × check.Checker) :=
  (Twin.Body.Kernel.term.Terms.node ck.en.t (.Sort u)).bind fun sort =>
    (Twin.Body.Kernel.term.Terms.node sort.2 (.Sort 0#u32)).bind fun prop =>
      (Twin.Body.Kernel.check.Checker.local { ck with en := { ck.en with t := prop.2 } } sort.1 none none).bind fun alpha =>
        (Twin.Body.Kernel.check.Checker.local alpha.2 alpha.1 none none).bind fun a =>
          (Twin.Body.Kernel.check.Checker.local a.2 alpha.1 none none).bind fun b =>
            (Body.lift (lift (Array.to_slice (Array.make 2#usize ([a.1, b.1] : List U32))))).bind fun args =>
              (Twin.Body.Kernel.check.Checker.bind b.2 args prop.1 false).bind fun related =>
                (Twin.Body.Kernel.check.Checker.local related.2 related.1 none none).bind fun rel =>
                  (Body.lift (lift (Array.to_slice (Array.make 1#usize ([u] : List U32))))).bind fun levels =>
                    (Twin.Body.Kernel.term.Terms.constant rel.2.en.t quot levels).bind fun head =>
                      (Body.lift (lift (Array.to_slice (Array.make 2#usize ([alpha.1, rel.1] : List U32))))).bind fun args =>
                        (Twin.Body.Kernel.term.Terms.apps head.2 head.1 args).bind fun applied =>
                          (Body.lift (Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "type"))).bind fun isType =>
                            (quotientExpectedBranchBody { rel.2 with en := { rel.2.en with t := applied.2 } }
                                kind isType alpha.1 rel.1 a.1 b.1 applied.1 prop.1 sort.1 u v mk eq).bind fun stage =>
                              quotientTypeVerdictBody stage.1 d.ty stage.2

private theorem quotient_check_type_body_eq (ck : check.Checker) (d : env.Decl) (kind : Str)
    (quot mk eq u v : U32) :
    Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eq u v =
      quotientCheckTypeBody ck d kind quot mk eq u v := rfl

private noncomputable def quotientCheckTypeSource (ck : check.Checker) (d : env.Decl) (kind : Str)
    (quot mk eq u v : U32) : Result (BlockVerdict × check.Checker) := do
  let (sort, terms) ← ck.en.t.node (.Sort u)
  let (prop, terms) ← terms.node (.Sort 0#u32)
  let (alpha, ck) ← check.Checker.local { ck with en := { ck.en with t := terms } } sort none none
  let (a, ck) ← ck.local alpha none none
  let (b, ck) ← ck.local alpha none none
  let args ← lift (Array.to_slice (Array.make 2#usize ((a :: b :: List.nil) : List U32)))
  let (related, ck) ← ck.bind args prop false
  let (rel, ck) ← ck.local related none none
  let levels ← lift (Array.to_slice (Array.make 1#usize ((u :: List.nil) : List U32)))
  let (head, terms) ← ck.en.t.constant quot levels
  let args ← lift (Array.to_slice (Array.make 2#usize ((alpha :: rel :: List.nil) : List U32)))
  let (applied, terms) ← terms.apps head args
  let isType ← Str.Insts.CoreCmpPartialEqStr.eq kind (toStr "type")
  let (stage, expected) ← quotientExpectedBranch { ck with en := { ck.en with t := terms } }
    kind isType alpha rel a b applied prop sort u v mk eq
  quotientTypeVerdict stage d.ty expected

private theorem quotient_check_type_source_eq (ck : check.Checker) (d : env.Decl) (kind : Str)
    (quot mk eq u v : U32) :
    quotient.check_quotient_type ck d kind quot mk eq u v =
      quotientCheckTypeSource ck d kind quot mk eq u v := rfl

-- Compose the expected-type construction with the actual sort verdict.
private theorem quotientCheckTypeRunPacked
    {owner : Option InputId} {q rest : Cursor pureSignature}
    {input : parse.Input} {rows : U32 → Option env.Decl}
    {ck out : check.Checker} {d : env.Decl} {kind : Str} {quot mk eqName u v : U32}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (tok : limits.CancelToken) (packed : RepPacked input rows)
    (phys : EnginePhysOK rows (withTokenChecker tok ck).en)
    (startTerms : ck.en.t = input.t) (startEnv : ck.en.env = input.env)
    (quotBound : quot.val < arenaLen ck.en.env.names) (mkBound : mk.val < arenaLen ck.en.env.names)
    (eqBound : eqName.val < arenaLen ck.en.env.names)
    (wf : EvalTransferWF ck.en) (ready : RecordedModeOK ck.en)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eqName u v).eval
      (Twin.Body.Kernel.quotient.check_quotient_type ck d kind quot mk eqName u v).entry q =
        .ok ((status, out), rest)) :
    (status = .Ok () → quotient.check_quotient_type (withTokenChecker tok ck) d kind quot mk eqName u v =
      .ok (status, withTokenChecker tok out)) ∧
    ArenasExtend input { input with t := out.en.t } ∧ RepPacked { input with t := out.en.t } rows ∧
      ReplayTermBacking input.t out.en.t := by
  have built : QuotientReplayBuild rows (withTokenChecker tok ck) (withTokenChecker tok ck) ([]) :=
    ⟨QuotBuild.mk phys (Layered.Check.TermsPrefix.refl _) rfl
      (by simp [TermsBackingKept]) (by simp), .refl _, .refl _⟩
  rw [quotient_check_type_body_eq] at run
  unfold quotientCheckTypeBody at run
  rw [quotient_check_type_source_eq]
  unfold quotientCheckTypeSource
  quotient_term_build term_node_flat_src, (QuotBuild.sort built.phys), replayNodeLayout, replayNodeSupport
  let sortU := result
  quotient_term_build term_node_flat_src, (QuotBuild.sort built.phys), replayNodeLayout, replayNodeSupport
  let prop := result
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let alpha := result
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let a := result
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let b := result
  obtain ⟨argPair, argPairAt, run⟩ := body_bind_lift_ok run
  rw [argPairAt, bind_ok]
  quotient_checker_build checker_bind_flat_sim_gen, QuotBuild.bind built.phys (by quotient_replay_mem) (by quotient_binders argPairAt), replayBindLayout, bindSupport'
  quotient_checker_build checker_local_flat_sim_gen, QuotBuild.local_ built.phys (by quotient_replay_mem), replayLocalLayout, localSupport'
  let rel := result
  let afterLocals := state
  obtain ⟨levelsU, levelsUAt, run⟩ := body_bind_lift_ok run
  rw [levelsUAt, bind_ok]
  quotient_term_build term_constant_flat_src, QuotBuild.constant built.phys quotBound,
    replayConstantLayout, constantSupport
  obtain ⟨qArgs, qArgsMade, run⟩ := body_bind_lift_ok run
  rw [qArgsMade, bind_ok]
  quotient_term_build terms_apps_flat_src, QuotBuild.apps built.phys (by quotient_replay_mem), replayAppsLayout, appsSupport
  let qTy := result
  let current : check.Checker := { afterLocals with en := { afterLocals.en with t := state } }
  obtain ⟨isType, tested, run⟩ := body_bind_lift_ok run
  rw [tested, bind_ok]
  obtain ⟨⟨stage, expected⟩, _, build, run⟩ := body_bind_ok run
  have checkLegal := quotientSourceRest legal build
  refine quotientBindAcceptingPostFrame (a := (withTokenChecker tok stage, expected))
    (P := EvalTransferWF stage.en ∧ RecordedModeOK stage.en ∧
      ∃ roots, QuotientReplayBuild rows (withTokenChecker tok ck) (withTokenChecker tok stage) roots) ?_ ?_
  · change (quotientExpectedBranchBody current kind isType alpha rel a b qTy prop sortU u v mk eqName).eval
      (quotientExpectedBranchBody current kind isType alpha rel a b qTy prop sortU u v mk eqName).entry _ =
        .ok ((stage, expected), _) at build
    exact quotient_expected_branch_packed (start := ck) (current := current) (stage := stage)
      (alpha := alpha) (rel := rel) (a := a) (b := b) (qTy := qTy) (prop := prop) (sortU := sortU)
      (u := u) (v := v) (mk := mk) (eq := eqName) (expected := expected)
      (kind := kind) (isType := isType) tok wf ready built
      (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem)
      (by quotient_replay_mem) (by quotient_replay_mem) (by quotient_replay_mem)
      mkBound eqBound legal build
  · intro ⟨stageWF, stageReady, roots, built⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact quotient_type_verdict_packed tok packed startTerms startEnv stageWF stageReady
      built checkLegal run

private theorem quotientCheckerNewRun {cfg : limits.Config}
    {s : parse.Input} {rows : U32 → Option env.Decl} {params : alloc.vec.Vec U32}
    {st : nbe.Store} {ck : check.Checker} {owner : Option InputId} {q rest : Cursor pureSignature}
    (rep : RepPacked s rows)
    (defaulted : nbe.Store.Insts.CoreDefaultDefault.default = .ok st)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params).eval
      (Twin.Body.Kernel.check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params).entry q = .ok (ck, rest)) :
    ∃ src, check.Checker.new cfg s.t s.env (liveContext s.views.current_opaque) st params = .ok src ∧
      CheckerEqModToken ck src ∧ RecordedModeOK ck.en ∧ EvalTransferWF ck.en := by
  obtain ⟨_, _, usedLegal, newRun⟩ := eval_to_consumed _ legal run
  obtain ⟨src, built, token, ready, terms, environment⟩ := checker_new_sim
    (fun _ fm packed => (rep.nameMapFlat.flatOK fm packed).1) usedLegal newRun
  have sourceU := quotientCheckerNewUniverses built
  have sameU : ck.en.s.u = src.en.s.u := by
    have := congrArg (fun engine : nbe.Engine => engine.s.u) token.1
    exact this
  have store := store_default_universes defaulted
  have storeLevels := (Layered.Nbe.Physical.universes_default_wf store).mem
  have storeMap := Layered.Nbe.universes_default_uFlat store
  refine ⟨src, built, token, ready, ?_⟩
  refine {
    storeWF := terms.symm ▸ rep.terms.phys.store.terms.store
    termLevelsWF := terms.symm ▸ rep.terms.phys.levels.mem
    termLevelMapFlat := ?_
    namesWF := environment.symm ▸ rep.keys.keys.tables.1
    declsFlat := ?_
    nameMapFlat := ?_
    storeLevelsWF := (sameU.trans sourceU).symm ▸ storeLevels
    storeLevelMapFlat := (sameU.trans sourceU).symm ▸ storeMap }
  · rw [terms]
    exact fun fm packed => (rep.levelMapFlat.flatOK fm packed).1
  · rw [environment]
    exact fun fm packed => (rep.declsFlat.flatOK fm packed).1
  · rw [environment]
    exact fun fm packed => (rep.nameMapFlat.flatOK fm packed).1


open Leap.Host.Transfer

private theorem quotientPrimitiveTailRunPacked {cfg : limits.Config}
    {input output : parse.Input} {d : env.Decl} {kind : Str} {quot mk u v : U32} {eq : Option U32}
    {rows : U32 → Option env.Decl} {owner : Option InputId} {q rest : Cursor pureSignature}
    {status : BlockVerdict}
    (rep : RepPacked input rows) (decl : PackedDeclOK input d)
    (quotBound : quot.val < arenaLen input.env.names) (mkBound : mk.val < arenaLen input.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen input.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientPrimitiveTailBody cfg input d kind quot mk u v eq).eval
      (quotientPrimitiveTailBody cfg input d kind quot mk u v eq).entry q = .ok ((status, output), rest)) :
    (status = .Ok () → quotientPrimitiveTail cfg input d kind quot mk u v eq = .ok (status, output)) ∧
      ArenasExtend input output ∧ RepPacked output rows ∧ ReplayTermBacking input.t output.t ∧
        output = { input with t := output.t } := by
  unfold quotientPrimitiveTailBody at run
  obtain ⟨live, liveAt, run⟩ := body_bind_lift_ok run
  rw [input_live_context] at liveAt
  cases Result.ok_injective liveAt
  unfold quotientPrimitiveTail
  rw [input_live_context, bind_ok]
  obtain ⟨terms, _, takeTerms, run⟩ := body_bind_ok run
  obtain ⟨_, _, makeTerms, takeTerms⟩ := body_bind_ok takeTerms
  have termSource := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
  have legal := quotientSourceRest legal makeTerms
  have legal := quotientSourceRest legal takeTerms
  have termsEq := Result.ok_injective (body_lift_ok takeTerms).1
  subst terms
  simp only [core.mem.take, termSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨store, _, makeStore, run⟩ := body_bind_ok run
  have storeSource := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
  have legal := quotientSourceRest legal makeStore
  rw [storeSource, bind_ok]
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  rw [cloned, bind_ok]
  obtain ⟨ck, _, opened, run⟩ := body_bind_ok run
  have legal' := quotientSourceRest legal opened
  obtain ⟨ck₀, ck₀At, token, ready, wf⟩ := quotientCheckerNewRun rep storeSource legal opened
  obtain ⟨eqKey, optionAt, run⟩ := body_bind_lift_ok run
  rw [ck₀At, bind_ok, optionAt, bind_ok]
  obtain ⟨⟨status, checked⟩, _, check, run⟩ := body_bind_ok run
  obtain ⟨finish, _⟩ := body_lift_ok run
  unfold Kernel.check.Checker.into_parts nbe.Engine.into_parts at finish
  simp only [Aeneas.Std.uncurry_apply_pair, bind_ok] at finish
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective finish)
  have paramsAt : ∀ p ∈ params.val, p.val < arenaLen input.env.names := by
    rw [quotientCloneParams cloned]
    exact decl.names.2.1
  obtain ⟨phys, termsAt, envAt⟩ :=
    quotientCheckerNew rep.terms.phys rep.termNames rep.envRows rep.envNames rep.keys.keys
      storeSource paramsAt ck₀At
  have sourceEq := checkerEqModToken_eq_withToken token
  rw [sourceEq] at phys termsAt envAt
  have selected : eqKey.val < arenaLen input.env.names := by
    have result : core.option.Option.unwrap_or eq 0#u32 = eqKey := by
      exact Result.ok_injective optionAt
    rw [← result]
    cases eq with
    | none => exact rep.keys.keys.tables.1.some_lt rep.keys.keys.tables.2.2.2.2.1
    | some key => exact eqBound key rfl
  obtain ⟨typeAt, growth, after, backing⟩ := quotientCheckTypeRunPacked ck₀.en.budget.cancel rep phys termsAt envAt
    (envAt.symm ▸ quotBound) (envAt.symm ▸ mkBound)
    (envAt.symm ▸ selected) wf ready legal' check
  refine ⟨fun accepted => ?_, growth, after, backing, rfl⟩
  rw [sourceEq, typeAt accepted, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair, Kernel.check.Checker.into_parts,
    nbe.Engine.into_parts, bind_ok]
  rfl

set_option hygiene false in
local macro "quotient_gate_return " run:term : tactic => `(tactic| (
  have returned := (body_lift_ok $run).1
  refine ⟨returned, ?_⟩
  first
   | (obtain ⟨_, _, returned⟩ := Leap.Refinement.Fixpoint.bind_eq_ok returned
      cases Result.ok_injective returned <;> exact
         ⟨(fun h => nomatch h), stageGrowth, staged, stageBacking, rfl⟩)
   | (cases Result.ok_injective returned <;> exact
         ⟨(fun h => nomatch h), stageGrowth, staged, stageBacking, rfl⟩)
))

set_option hygiene false in
local macro "quotient_gate_guard " test:term : tactic => `(tactic| (
  by_cases refused : $test
  · rw [ite_eq_left refused]
    have refusedRun := (body_dite_pos refused).symm.trans eqRun
    quotient_gate_return refusedRun
  rw [ite_eq_right refused]
  replace eqRun := (body_dite_neg refused).symm.trans eqRun
))

private theorem quotient_prerequisite_refusal {stage out : parse.Input}
    {row : env.Decl} {sameKind : Bool} {message : Str} {status : BlockVerdict}
    (returned : (let refuse : Result (Unit ⊕ (BlockVerdict × parse.Input)) := do
      let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str message
      Result.ok (.inr (.Err err, stage))
    if sameKind = true then
      if row.unsafe_ = true then refuse
      else if row.partial = true then refuse else Result.ok (.inl ())
    else refuse) = .ok (.inr (status, out))) :
    status ≠ .Ok () ∧ out = stage := by
  unwind returned
  all_goals cases Result.ok_injective returned
  all_goals exact ⟨(fun h => nomatch h), rfl⟩

set_option hygiene false in
local macro "quotient_prerequisite " needed:ident ", " guardRun:ident ", " message:term : tactic =>
  `(tactic| (
    by_cases check : $needed = true
    · rw [ite_eq_left check]
      replace $guardRun := (body_dite_pos check).symm.trans $guardRun
      obtain ⟨found, _, read, finish⟩ := body_bind_ok $guardRun
      have lookup := env.Environment.get_src (fun fm hf => (packed.declsFlat.flatOK fm hf).1)
        packed.keys.keys.tables.1 legal read
      have returned := (body_lift_ok finish).1
      refine ⟨Layered.Check.bind_ok_of lookup returned, ?_⟩
      intro refusal refused
      rw [refused] at returned
      cases found with
      | Err err => cases Result.ok_injective returned; exact ⟨(fun h => nomatch h), rfl⟩
      | Ok row =>
        obtain ⟨⟨checked, sameKind⟩, _, returned⟩ := bind_eq_ok returned
        exact quotient_prerequisite_refusal (stage := { s with t := t₁ }) (row := checked)
          (sameKind := sameKind) (message := $message) returned
    · rw [ite_eq_right check]
      have returned := (body_lift_ok ((body_dite_neg check).symm.trans $guardRun)).1
      cases Result.ok_injective returned
      exact ⟨rfl, fun refusal impossible => nomatch impossible⟩
  ))

private abbrev QuotientEqGate := (term.Terms × Option U32) ⊕ (BlockVerdict × parse.Input)

private noncomputable def quotientEqGateTail (cfg : limits.Config) (s : parse.Input) (t : term.Terms)
    (param key : U32) (selected : Option U32) (former ctor : env.Decl) : Result QuotientEqGate := do
  let (eu, t) ← term.Terms.level t (.Param param)
  let live ← parse.views.Input.live_context { s with t }
  let (t, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault t
  let store ← nbe.Store.Insts.CoreDefaultDefault.default
  let params ← alloc.vec.CloneVec.clone core.clone.CloneU32 former.params
  let ck ← check.Checker.new cfg t s.env live store params
  let (verdict, checked) ← quotient.check_eq ck key eu former ctor
  let (t, _) ← checked.into_parts
  match verdict with
  | .Ok _ => .ok (.inl (t, selected))
  | .Err _ => .ok (.inr (verdict, { s with t }))

private noncomputable def quotientEqGateTailBody (cfg : limits.Config) (s : parse.Input) (t : term.Terms)
    (param key : U32) (former ctor : env.Decl) : Body pureSignature QuotientEqGate :=
  (Twin.Body.Kernel.term.Terms.level t (.Param param)).bind fun level =>
    (Body.lift (parse.views.Input.live_context { s with t := level.2 })).bind fun live =>
      (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
        Body.lift (.ok (level.2, replacement))).bind fun taken =>
        Twin.Body.Kernel.nbe.Store.Insts.CoreDefaultDefault.default.bind fun store =>
          (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 former.params)).bind fun params =>
            (Twin.Body.Kernel.check.Checker.new cfg taken.1 s.env live store params).bind fun ck =>
              (Twin.Body.Kernel.quotient.check_eq ck key level.1 former ctor).bind fun checked =>
                Body.lift (let (verdict, ck) := checked
                  do
                    let (t, _) ← ck.into_parts
                    match verdict with
                    | .Ok _ => .ok (.inl (t, some key))
                    | .Err _ => .ok (.inr (verdict, { s with t })))

private def QuotientEqGateFrame (s : parse.Input) (rows : U32 → Option env.Decl)
    (eq : Option U32) (gate : QuotientEqGate) : Prop :=
  match gate with
  | .inl (t, selected) => ArenasExtend s { s with t } ∧ RepPacked { s with t } rows ∧
      ReplayTermBacking s.t t ∧ selected = eq
  | .inr (status, out) => status ≠ .Ok () ∧ ArenasExtend s out ∧ RepPacked out rows ∧
      ReplayTermBacking s.t out.t ∧ out = { s with t := out.t }

private theorem quotient_eq_gate_tail_frame {cfg : limits.Config} {owner : Option InputId}
    {s : parse.Input} {t : term.Terms} {rows : U32 → Option env.Decl} {param key ctorKey : U32}
    {former ctor : env.Decl} {q rest : Cursor pureSignature} {gate : QuotientEqGate}
    (staged : RepPacked { s with t } rows) (stageGrowth : ArenasExtend s { s with t })
    (stageBacking : ReplayTermBacking s.t t) (keyBound : key.val < arenaLen s.env.names)
    (bounded : param.val < arenaLen s.env.names)
    (formerAt : env.Environment.get s.env key = .ok (.Ok former))
    (ctorAt : env.Environment.get s.env ctorKey = .ok (.Ok ctor))
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientEqGateTailBody cfg s t param key former ctor).eval
      (quotientEqGateTailBody cfg s t param key former ctor).entry q = .ok (gate, rest)) :
    quotientEqGateTail cfg s t param key (some key) former ctor = .ok gate ∧
      QuotientEqGateFrame s rows (some key) gate := by
  unfold quotientEqGateTailBody at run
  unfold quotientEqGateTail
  obtain ⟨⟨eu, t₂⟩, _, level, run⟩ := body_bind_ok run
  have levelAt := term.Terms.level_src staged.terms.phys.levels.mem
    (fun fm hf => (staged.levelMapFlat.flatOK fm hf).1) legal level
  have legal := quotientSourceRest legal level
  rw [levelAt, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨eqLevelGrowth, before, eqLevelBacking⟩ := replayLevelPacked (node := .Param param) staged bounded levelAt
  have levelBound := (terms_level_phys_frame (u := .Param param) staged.terms.phys
    staged.termNames bounded levelAt).2.2.2
  obtain ⟨live, liveAt, run⟩ := body_bind_lift_ok run
  rw [liveAt, bind_ok]
  rw [input_live_context] at liveAt
  cases Result.ok_injective liveAt
  obtain ⟨taken, _, takeRun, run⟩ := body_bind_ok run
  obtain ⟨replacement, _, makeTerms, takeRun⟩ := body_bind_ok takeRun
  have termsAt := term.Terms.Insts.CoreDefaultDefault.default_src legal makeTerms
  have legal := quotientSourceRest (quotientSourceRest legal makeTerms) takeRun
  have takenAt := Result.ok_injective (body_lift_ok takeRun).1
  subst taken
  simp only [core.mem.take, termsAt, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨store, _, makeStore, run⟩ := body_bind_ok run
  have storeAt := nbe.Store.Insts.CoreDefaultDefault.default_src legal makeStore
  have legal := quotientSourceRest legal makeStore
  rw [storeAt, bind_ok]
  obtain ⟨params, cloned, run⟩ := body_bind_lift_ok run
  rw [cloned, bind_ok]
  obtain ⟨ck, _, opened, run⟩ := body_bind_ok run
  have legal' := quotientSourceRest legal opened
  obtain ⟨src, openedAt, tok, mode, wf⟩ := quotientCheckerNewRun before storeAt legal opened
  rw [openedAt, bind_ok, checkerEqModToken_eq_withToken tok]
  obtain ⟨⟨status, checked⟩, _, eqCheck, run⟩ := body_bind_ok run
  have checkedAt := quotientCheckEqSrc src.en.budget.cancel wf mode legal' eqCheck
  rw [checkedAt, bind_ok]
  have source := checkedAt
  rw [← checkerEqModToken_eq_withToken tok] at source
  obtain ⟨eqGrowth, after, eqBacking⟩ :=
    replayEqPacked before keyBound levelBound formerAt ctorAt storeAt cloned openedAt source
  have returned := (body_lift_ok run).1
  cases status <;>
    simp only [Kernel.check.Checker.into_parts, nbe.Engine.into_parts,
      Aeneas.Std.uncurry_apply_pair, bind_ok] at returned ⊢
  all_goals cases Result.ok_injective returned
  · exact ⟨rfl, (stageGrowth.trans eqLevelGrowth).trans eqGrowth, after,
      (stageBacking.trans eqLevelBacking).trans eqBacking, rfl⟩
  · exact ⟨rfl, (fun accepted => nomatch accepted), (stageGrowth.trans eqLevelGrowth).trans eqGrowth,
      after, (stageBacking.trans eqLevelBacking).trans eqBacking, rfl⟩

private noncomputable def refuseQuotientEq (s : parse.Input) (t : term.Terms) (msg : Str) :
    Result QuotientEqGate := do
  let err ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str msg
  .ok (.inr (.Err err, { s with t }))

private noncomputable def quotientEqCtorShape (key : U32) (row : env.Decl) : Result (env.Decl × Bool) :=
  match row.kind with
  | .Constructor owner params fields =>
    match params.val with
    | 2 =>
      match fields.val with
      | 0 => if owner = key then .ok (row, true) else .ok (row, false)
      | _ => .ok (row, false)
    | _ => .ok (row, false)
  | _ => .ok (row, false)

private noncomputable def checkQuotientEqCtor (cfg : limits.Config) (s : parse.Input) (t : term.Terms) (key : U32) (selected : Option U32)
    (former : env.Decl) (found : core.result.Result env.Decl (error_ast.Error error.Diagnostic)) :
    Result QuotientEqGate := do
  match found with
  | .Ok ctor =>
    let (row, shape) ← quotientEqCtorShape key ctor
    let unsafeEq := refuseQuotientEq s t (toStr "quotient package requires a safe Eq")
    if shape = true then
      if former.unsafe_ = true then unsafeEq
      else if former.partial = true then unsafeEq
      else if row.unsafe_ = true then unsafeEq
      else if row.partial = true then unsafeEq
      else
        let param ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) former.params 0#usize
        quotientEqGateTail cfg s t param key selected former row
    else refuseQuotientEq s t (toStr "quotient package requires Eq's constructor of no fields")
  | .Err err => .ok (.inr (.Err err, { s with t }))

private noncomputable def checkQuotientEqCtorBody (cfg : limits.Config) (s : parse.Input) (t : term.Terms) (key : U32)
    (former : env.Decl) (found : core.result.Result env.Decl (error_ast.Error error.Diagnostic)) :
    Body pureSignature QuotientEqGate :=
  core.result.Result.casesOn found (fun ctor =>
    (Body.lift (quotientEqCtorShape key ctor)).bind fun shape =>
      let unsafeEq := Body.lift (refuseQuotientEq s t (toStr "quotient package requires a safe Eq"))
      if shape.2 = true then
        if former.unsafe_ = true then unsafeEq
        else if former.partial = true then unsafeEq
        else if shape.1.unsafe_ = true then unsafeEq
        else if shape.1.partial = true then unsafeEq
        else
          (Body.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) former.params 0#usize)).bind fun param =>
            quotientEqGateTailBody cfg s t param key former shape.1
      else Body.lift (refuseQuotientEq s t (toStr "quotient package requires Eq's constructor of no fields")))
    (fun err => Body.lift (.ok (.inr (.Err err, { s with t }))))

private noncomputable def quotientEqFormer (cfg : limits.Config) (s : parse.Input) (t : term.Terms) (key : U32) (selected : Option U32)
    (found : core.result.Result env.Decl (error_ast.Error error.Diagnostic)) : Result QuotientEqGate := do
  let badInductive := refuseQuotientEq s t (toStr "quotient package requires the primitive Eq inductive")
  let badBlock := refuseQuotientEq s t (toStr "quotient package requires Eq to be an inductive of its own block")
  let badSignature := refuseQuotientEq s t (toStr "quotient package requires the primitive Eq signature")
  match found with
  | .Ok row =>
    match row.kind with
    | .Inductive params fields ctors _ _ nested all _ _ =>
      match params.val with
      | 2 =>
        match fields.val with
        | 1 =>
          let members ← alloc.vec.Vec.as_slice alloc.alloc.Global all
          let different ← Shared0Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU32 members
            (Array.make 1#usize ((key :: List.nil) : List U32))
          if different = true then badBlock
          else if (nested != 0#usize) = true then badBlock
          else if (row.params.len != 1#usize) = true then badSignature
          else if (ctors.len != 1#usize) = true then badSignature
          else
            let ctor ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ctors 0#usize
            let found ← s.env.get ctor
            checkQuotientEqCtor cfg s t key selected row found
        | _ => badInductive
      | _ => badInductive
    | _ => badInductive
  | .Err err => .ok (.inr (.Err err, { s with t }))

private noncomputable def quotientEqFormerBody (cfg : limits.Config) (s : parse.Input) (t : term.Terms) (key : U32)
    (found : core.result.Result env.Decl (error_ast.Error error.Diagnostic)) : Body pureSignature QuotientEqGate :=
  let badInductive := Body.lift (refuseQuotientEq s t (toStr "quotient package requires the primitive Eq inductive"))
  let badBlock := Body.lift (refuseQuotientEq s t (toStr "quotient package requires Eq to be an inductive of its own block"))
  let badSignature := Body.lift (refuseQuotientEq s t (toStr "quotient package requires the primitive Eq signature"))
  core.result.Result.casesOn found (fun row =>
    env.Kind.casesOn row.kind badInductive (Function.const _ (Function.const _ badInductive))
      badInductive
      (fun params fields ctors =>
        Function.const _ (Function.const _ (fun nested all =>
          Function.const _ (Function.const _ (
            if params.val = 2 then
              if fields.val = 1 then
                (Body.lift (alloc.vec.Vec.as_slice alloc.alloc.Global all)).bind fun members =>
                  (Body.lift (Shared0Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU32 members
                    (Array.make 1#usize ((key :: List.nil) : List U32)))).bind fun different =>
                    if different = true then badBlock
                    else if (nested != 0#usize) = true then badBlock
                    else if (row.params.len != 1#usize) = true then badSignature
                    else if (ctors.len != 1#usize) = true then badSignature
                    else
                      (Body.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ctors 0#usize)).bind fun ctor =>
                        (Twin.Body.Kernel.env.Environment.get s.env ctor).bind fun found =>
                          checkQuotientEqCtorBody cfg s t key row found
              else badInductive
            else badInductive)))))
      (Function.const _ (Function.const _ (Function.const _ badInductive)))
      (Function.const _ (Function.const _ (Function.const _ (Function.const _
        (Function.const _ (Function.const _ (Function.const _ badInductive)))))))
      (Function.const _ badInductive))
    (fun err => Body.lift (.ok (.inr (.Err err, { s with t }))))

private theorem quotient_eq_former_frame {cfg : limits.Config} {owner : Option InputId}
    {s : parse.Input} {t₁ : term.Terms} {rows : U32 → Option env.Decl} {eqKey : U32}
    {found : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature} {gate : QuotientEqGate}
    (packed : RepPacked s rows) (staged : RepPacked { s with t := t₁ } rows)
    (stageGrowth : ArenasExtend s { s with t := t₁ }) (stageBacking : ReplayTermBacking s.t t₁)
    (keyBound : eqKey.val < arenaLen s.env.names)
    (formerAt : s.env.get eqKey = .ok found)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (eqRun : (quotientEqFormerBody cfg s t₁ eqKey found).eval
      (quotientEqFormerBody cfg s t₁ eqKey found).entry q = .ok (gate, rest)) :
    quotientEqFormer cfg s t₁ eqKey (some eqKey) found = .ok gate ∧ QuotientEqGateFrame s rows (some eqKey) gate := by
  unfold quotientEqFormer
  unfold quotientEqFormerBody at eqRun
  cases found with
  | Err err => quotient_gate_return eqRun
  | Ok info =>
    rcases info with ⟨eqName, eqParams, eqTy, familyKind, eqUnsafe, eqPartial, eqIdentity⟩
    cases familyKind
    all_goals try (dsimp only at eqRun ⊢; quotient_gate_return eqRun)
    case Inductive params fields ctors types positions nested all refineCount reflexive =>
      dsimp only at eqRun ⊢
      by_cases paramsAt : params.val = 2
      · replace eqRun := (body_dite_pos paramsAt).symm.trans eqRun
        simp only [paramsAt]
        by_cases fieldsAt : fields.val = 1
        · replace eqRun := (body_dite_pos fieldsAt).symm.trans eqRun
          simp only [fieldsAt]
          obtain ⟨_, sliceAt, eqRun⟩ := body_bind_lift_ok eqRun
          rw [sliceAt, bind_ok]
          obtain ⟨different, membersAt, eqRun⟩ := body_bind_lift_ok eqRun
          rw [membersAt, bind_ok]
          quotient_gate_guard (different = true)
          quotient_gate_guard ((nested != 0#usize) = true)
          quotient_gate_guard ((eqParams.len != 1#usize) = true)
          quotient_gate_guard ((ctors.len != 1#usize) = true)
          obtain ⟨_, ctorAt, eqRun⟩ := body_bind_lift_ok eqRun
          rw [ctorAt, bind_ok]
          obtain ⟨ctorRead, _, read, eqRun⟩ := body_bind_ok eqRun
          have ctorAt := env.Environment.get_src (fun fm hf => (packed.declsFlat.flatOK fm hf).1)
            packed.keys.keys.tables.1 legal read
          have legal := quotientSourceRest legal read
          rw [ctorAt, bind_ok]
          unfold checkQuotientEqCtor
          unfold checkQuotientEqCtorBody at eqRun
          cases ctorRead with
          | Err err => quotient_gate_return eqRun
          | Ok ctor =>
            dsimp only
            obtain ⟨⟨shapeRow, shape⟩, shapeAt, eqRun⟩ := body_bind_lift_ok eqRun
            rw [shapeAt, bind_ok]
            cases shape with
            | false => quotient_gate_return eqRun
            | true =>
              have actual : shapeRow = ctor := by
                clear * - shapeAt
                unfold quotientEqCtorShape at shapeAt
                unwind shapeAt
                all_goals first | (cases Result.ok_injective shapeAt; rfl) | cases Result.ok_injective shapeAt
              subst shapeRow
              simp only [Aeneas.Std.uncurry_apply_pair] at eqRun ⊢
              quotient_gate_guard (eqUnsafe = true)
              quotient_gate_guard (eqPartial = true)
              quotient_gate_guard (ctor.unsafe_ = true)
              quotient_gate_guard (ctor.partial = true)
              obtain ⟨p, param, eqRun⟩ := body_bind_lift_ok eqRun
              rw [param, bind_ok]
              have found := (env_get_rows packed.envRows _ _).mp formerAt
              have bounded := (packed.envNames _ _ found).2.1 p
                (List.mem_of_getElem? (vector_index_at param))
              exact quotient_eq_gate_tail_frame staged stageGrowth stageBacking keyBound bounded formerAt ctorAt legal eqRun
        · replace eqRun := (body_dite_neg fieldsAt).symm.trans eqRun
          split <;> first | contradiction | quotient_gate_return eqRun
      · replace eqRun := (body_dite_neg paramsAt).symm.trans eqRun
        split <;> first | contradiction | quotient_gate_return eqRun

private noncomputable def chooseQuotientEq (cfg : limits.Config) (s : parse.Input) (t : term.Terms) (eq : Option U32) :
    Result QuotientEqGate := do
  match eq with
  | none => .ok (.inl (t, none))
  | some key =>
    let found ← s.env.get key
    quotientEqFormer cfg s t key eq found

private noncomputable def chooseQuotientEqBody (cfg : limits.Config) (s : parse.Input) (t : term.Terms) (eq : Option U32) :
    Body pureSignature QuotientEqGate :=
  Option.casesOn eq (Body.lift (.ok (.inl (t, none)))) (fun key =>
    (Twin.Body.Kernel.env.Environment.get s.env key).bind fun found => quotientEqFormerBody cfg s t key found)

private theorem choose_quotient_eq_frame {cfg : limits.Config} {owner : Option InputId}
    {s : parse.Input} {t : term.Terms} {rows : U32 → Option env.Decl} {eq : Option U32}
    {q rest : Cursor pureSignature} {gate : QuotientEqGate}
    (packed : RepPacked s rows) (staged : RepPacked { s with t } rows)
    (stageGrowth : ArenasExtend s { s with t }) (stageBacking : ReplayTermBacking s.t t)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (chooseQuotientEqBody cfg s t eq).eval (chooseQuotientEqBody cfg s t eq).entry q = .ok (gate, rest)) :
    chooseQuotientEq cfg s t eq = .ok gate ∧ QuotientEqGateFrame s rows eq gate := by
  unfold chooseQuotientEqBody at run
  cases eq with
  | none =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, stageGrowth, staged, stageBacking, rfl⟩
  | some key =>
    obtain ⟨found, _, read, run⟩ := body_bind_ok run
    have lookup := env.Environment.get_src (fun fm hf => (packed.declsFlat.flatOK fm hf).1)
      packed.keys.keys.tables.1 legal read
    obtain ⟨checked, frame⟩ := quotient_eq_former_frame packed staged stageGrowth stageBacking
      (eqBound key rfl) lookup (quotientSourceRest legal read) run
    exact ⟨Layered.Check.bind_ok_of lookup checked, frame⟩

private noncomputable def quotientAfterEq (cfg : limits.Config) (s : parse.Input) (d : env.Decl) (kind : Str)
    (quot mk u v : U32) (gate : QuotientEqGate) : Result (BlockVerdict × parse.Input) :=
  match gate with
  | .inl selected =>
    let (t, key) := selected
    quotientPrimitiveTail cfg { s with t } d kind quot mk u v key
  | .inr stopped => .ok stopped

private noncomputable def quotientAfterEqBody (cfg : limits.Config) (s : parse.Input) (d : env.Decl) (kind : Str)
    (quot mk u v : U32) (gate : QuotientEqGate) : Body pureSignature (BlockVerdict × parse.Input) :=
  Sum.casesOn gate
    (fun selected => quotientPrimitiveTailBody cfg { s with t := selected.1 } d kind quot mk u v selected.2)
    (fun stopped => Body.lift (.ok stopped))

private theorem quotient_after_eq_frame {cfg : limits.Config} {owner : Option InputId}
    {s out : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl} {kind : Str}
    {quot mk u v : U32} {eq : Option U32} {gate : QuotientEqGate}
    {q rest : Cursor pureSignature} {status : BlockVerdict}
    (packed : RepPacked s rows) (wf : PackedDeclOK s d)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (post : QuotientEqGateFrame s rows eq gate) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientAfterEqBody cfg s d kind quot mk u v gate).eval
      (quotientAfterEqBody cfg s d kind quot mk u v gate).entry q = .ok ((status, out), rest)) :
    (status = .Ok () → quotientAfterEq cfg s d kind quot mk u v gate = .ok (status, out)) ∧
      ArenasExtend s out ∧ RepPacked out rows ∧ ReplayTermBacking s.t out.t ∧
      out = { s with t := out.t } := by
  unfold quotientAfterEqBody at run
  cases gate with
  | inr stopped =>
    obtain ⟨refusal, output⟩ := stopped
    obtain ⟨refused, growth, packed, backing, shape⟩ := post
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨fun accepted => (refused accepted).elim, growth, packed, backing, shape⟩
  | inl selected =>
    obtain ⟨t, resolved⟩ := selected
    obtain ⟨growth, after, backing, resolvedEq⟩ := post
    have row := PackedDeclOK.mono wf packed after growth
    have resolvedBound : ∀ key, resolved = some key → key.val < arenaLen s.env.names :=
      fun key found => eqBound key (resolvedEq.symm.trans found)
    obtain ⟨source, tailGrowth, final, tailBacking, shape⟩ := quotientPrimitiveTailRunPacked
      (input := { s with t }) (d := d) (kind := kind) (quot := quot) (mk := mk)
      (u := u) (v := v) (eq := resolved) after row quotBound mkBound resolvedBound legal run
    exact ⟨source, growth.trans tailGrowth, final, backing.trans tailBacking, shape⟩

theorem replay_source_accepting_bind {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {out : β} {accepted P : Prop}
    (head : x = .ok a) (tail : (accepted → f a = .ok out) ∧ P) :
    (accepted → Aeneas.Std.bind x f = .ok out) ∧ P :=
  ⟨fun yes => Layered.Check.bind_ok_of head (tail.1 yes), tail.2⟩

private noncomputable def quotientSecondLevel (terms : term.Terms) (params : alloc.vec.Vec U32)
    (count : Usize) : Result (term.Terms × U32) :=
  if count = 2#usize then do
    let param ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) params 1#usize
    let (level, terms) ← terms.level (.Param param)
    .ok (terms, level)
  else .ok (terms, 0#u32)

private noncomputable def quotientSecondLevelBody (terms : term.Terms) (params : alloc.vec.Vec U32)
    (count : Usize) : Body pureSignature (term.Terms × U32) :=
  if count = 2#usize then
    (Body.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) params 1#usize)).bind fun param =>
      (Twin.Body.Kernel.term.Terms.level terms (.Param param)).bind fun result =>
        Body.lift (let (level, terms) := result; .ok (terms, level))
  else Body.lift (.ok (terms, 0#u32))

private theorem quotient_second_level_frame {owner : Option InputId}
    {s : parse.Input} {t t₁ : term.Terms} {rows : U32 → Option env.Decl} {params : alloc.vec.Vec U32}
    {count : Usize} {v : U32} {q rest : Cursor pureSignature}
    (names : ∀ param ∈ params.val, param.val < arenaLen s.env.names)
    (firstGrowth : ArenasExtend s { s with t }) (firstPhys : RepPacked { s with t } rows)
    (firstBacking : ReplayTermBacking s.t t)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (quotientSecondLevelBody t params count).eval
      (quotientSecondLevelBody t params count).entry q = .ok ((t₁, v), rest)) :
    quotientSecondLevel t params count = .ok (t₁, v) ∧ ArenasExtend s { s with t := t₁ } ∧
      RepPacked { s with t := t₁ } rows ∧ ReplayTermBacking s.t t₁ := by
  unfold quotientSecondLevelBody at run
  unfold quotientSecondLevel
  by_cases two : count = 2#usize
  · rw [ite_eq_left two]
    replace run := (body_dite_pos two).symm.trans run
    obtain ⟨param, read, run⟩ := body_bind_lift_ok run
    rw [read, bind_ok]
    obtain ⟨⟨level, after⟩, _, checked, finish⟩ := body_bind_ok run
    have checkedAt := term.Terms.level_src firstPhys.terms.phys.levels.mem
      (fun fm hf => (firstPhys.levelMapFlat.flatOK fm hf).1) legal checked
    rw [checkedAt, bind_ok]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok finish).1)
    have bound := names param (List.mem_of_getElem? (vector_index_at read))
    obtain ⟨growth, packed, backing⟩ := replayLevelPacked (node := .Param param) firstPhys bound checkedAt
    exact ⟨rfl, firstGrowth.trans growth, packed, firstBacking.trans backing⟩
  · rw [ite_eq_right two]
    replace run := (body_dite_neg two).symm.trans run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)
    exact ⟨rfl, firstGrowth, firstPhys, firstBacking⟩

theorem replayQuotientPrimitiveRunPacked {cfg : limits.Config}
    {s out : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32}
    {owner : Option InputId} {q rest : Cursor pureSignature} {status : BlockVerdict}
    (packed : RepPacked s rows) (wf : PackedDeclOK s d)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).eval
      (Twin.Body.Kernel.quotient.check_primitive cfg s d kind quot mk eq).entry q = .ok ((status, out), rest)) :
    (status = .Ok () → quotient.check_primitive cfg s d kind quot mk eq = .ok (status, out)) ∧
      ArenasExtend s out ∧ RepPacked out rows ∧ ReplayTermBacking s.t out.t ∧
      out = { s with t := out.t } := by
  unfold Twin.Body.Kernel.quotient.check_primitive at run
  unfold quotient.check_primitive
  obtain ⟨isLift, liftAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind liftAt ?_
  obtain ⟨count, countAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind countAt ?_
  by_cases wrongCount : (d.params.len != count) = true
  · replace run := (body_dite_pos wrongCount).symm.trans run
    obtain ⟨_, _, returned⟩ := bind_eq_ok (body_lift_ok run).1
    cases Result.ok_injective returned
    exact ⟨(fun h => nomatch h), .refl _, packed, .refl _, rfl⟩
  rw [ite_eq_right wrongCount]
  replace run := (body_dite_neg wrongCount).symm.trans run
  obtain ⟨p, param, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind param ?_
  obtain ⟨⟨u, t⟩, _, firstLevel, run⟩ := body_bind_ok run
  have firstAt := term.Terms.level_src packed.terms.phys.levels.mem
    (fun fm hf => (packed.levelMapFlat.flatOK fm hf).1) legal firstLevel
  refine replay_source_accepting_bind firstAt ?_
  simp only [Aeneas.Std.uncurry_apply_pair]
  have legal := quotientSourceRest legal firstLevel
  have paramBound := wf.names.2.1 p (List.mem_of_getElem? (vector_index_at param))
  obtain ⟨firstGrowth, firstPhys, firstBacking⟩ := replayLevelPacked (node := .Param p) packed paramBound firstAt
  obtain ⟨⟨t₁, v⟩, _, secondLevel, run⟩ := body_bind_ok run
  have nextLegal := quotientSourceRest legal secondLevel
  refine quotientBindAcceptingPostFrame (a := (t₁, v)) (P := ArenasExtend s { s with t := t₁ } ∧ RepPacked { s with t := t₁ } rows ∧
    ReplayTermBacking s.t t₁) ?_ ?_
  · exact quotient_second_level_frame (params := d.params) (count := count)
      wf.names.2.1 firstGrowth firstPhys firstBacking legal secondLevel
  · intro ⟨stageGrowth, staged, stageBacking⟩
    simp only [Aeneas.Std.uncurry_apply_pair]
    have legal := nextLegal
    obtain ⟨isMember, classify, run⟩ := body_bind_lift_ok run
    refine replay_source_accepting_bind classify ?_
    obtain ⟨gate, _, familyRun, run⟩ := body_bind_ok run
    have later := quotientSourceRest legal familyRun
    refine quotientBindAcceptingPostFrame (a := gate) (P := ∀ refusal, gate = .inr refusal →
      refusal.1 ≠ .Ok () ∧ refusal.2 = { s with t := t₁ }) ?_ ?_
    · quotient_prerequisite isMember, familyRun,
        (toStr "quotient package requires the primitive Quot type")
    · intro failure
      cases gate with
      | inr refused =>
        obtain ⟨refused, state⟩ := failure _ rfl
        cases Result.ok_injective (body_lift_ok run).1
        cases state
        exact ⟨fun accepted => (refused accepted).elim, stageGrowth, staged, stageBacking, rfl⟩
      | inl proceed =>
        cases proceed
        have legal := later
        obtain ⟨_, liftAgain, run⟩ := body_bind_lift_ok run
        refine replay_source_accepting_bind liftAgain ?_
        obtain ⟨needsCtor, classify, run⟩ := body_bind_lift_ok run
        refine replay_source_accepting_bind classify ?_
        obtain ⟨gate, _, ctorRun, run⟩ := body_bind_ok run
        have later := quotientSourceRest legal ctorRun
        refine quotientBindAcceptingPostFrame (a := gate) (P := ∀ refusal, gate = .inr refusal →
      refusal.1 ≠ .Ok () ∧ refusal.2 = { s with t := t₁ }) ?_ ?_
        · quotient_prerequisite needsCtor, ctorRun,
            (toStr "quotient eliminators require the primitive Quot.mk constructor")
        · intro failure
          cases gate with
          | inr refused =>
            obtain ⟨refused, state⟩ := failure _ rfl
            cases Result.ok_injective (body_lift_ok run).1
            cases state
            exact ⟨fun accepted => (refused accepted).elim, stageGrowth, staged, stageBacking, rfl⟩
          | inl proceed =>
            cases proceed
            have legal := later
            obtain ⟨gate, middle, eqRun, tailRun⟩ := body_bind_ok run
            have later := quotientSourceRest legal eqRun
            refine quotientBindAcceptingPostFrame (a := gate)
              (P := QuotientEqGateFrame s rows eq gate) ?_ ?_
            swap
            · intro post
              clear * - post tailRun packed wf quotBound mkBound eqBound later
              change (quotientAfterEqBody cfg s d kind quot mk u v gate).eval
                (quotientAfterEqBody cfg s d kind quot mk u v gate).entry middle = .ok ((status, out), rest) at tailRun
              change (status = .Ok () → quotientAfterEq cfg s d kind quot mk u v gate = .ok (status, out)) ∧
                ArenasExtend s out ∧ RepPacked out rows ∧ ReplayTermBacking s.t out.t ∧
                out = { s with t := out.t }
              exact quotient_after_eq_frame packed wf quotBound mkBound eqBound post later tailRun
            · clear * - eqRun packed staged stageGrowth stageBacking eqBound legal
              exact choose_quotient_eq_frame (eq := eq) (gate := gate)
                packed staged stageGrowth stageBacking eqBound legal eqRun


end

private theorem replayQuotientPrimitivePacked {cfg : limits.Config} {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {d : env.Decl} {kind : Str} {quot mk : U32} {eq : Option U32} {status : BlockVerdict}
    (hp : RepPacked s rows) (wellFormed : PackedDeclOK s d)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : ∀ key, eq = some key → key.val < arenaLen s.env.names)
    (call : quotient.check_primitive cfg s d kind quot mk eq = .ok (status, s')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ ReplayTermBacking s.t s'.t := by
  unfold quotient.check_primitive at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨count, _, call⟩ := bind_eq_ok call
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨ArenasExtend.refl _, hp, .refl _⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at call
    obtain ⟨p, readP, call⟩ := bind_eq_ok call
    obtain ⟨⟨u, t⟩, levelP, call⟩ := bind_eq_ok call
    obtain ⟨⟨t₁, v⟩, second, call⟩ := bind_eq_ok call
    have paramBound := wellFormed.names.2.1 p (List.mem_of_getElem? (vector_index_at readP))
    obtain ⟨firstGrow, firstPhys, firstBase⟩ := replayLevelPacked (node := .Param p) hp paramBound levelP
    have staged : ArenasExtend s { s with t := t₁ } ∧ RepPacked { s with t := t₁ } rows ∧
        ReplayTermBacking s.t t₁ := by
      rcases levelParamsOK wellFormed.names.2.1 second with ⟨rfl, _⟩ | ⟨p', bound, read⟩
      · exact ⟨firstGrow, firstPhys, firstBase⟩
      · obtain ⟨afterFirst, next, nextBase⟩ := replayLevelPacked (node := .Param p') firstPhys bound read
        exact ⟨firstGrow.trans afterFirst, next, firstBase.trans nextBase⟩
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨family, familyAt, call⟩ := bind_eq_ok call
    cases family with
    | inr refused =>
      cases Result.ok_injective call
      clear * - familyAt staged
      repeat' (first | ite_split familyAt | unwind_step familyAt)
      all_goals first | (cases Result.ok_injective familyAt; exact staged) | cases Result.ok_injective familyAt
    | inl proceed =>
      cases proceed
      iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨ctor, ctorAt, call⟩ := bind_eq_ok call
      cases ctor with
      | inr refused =>
        cases Result.ok_injective call
        clear * - ctorAt staged
        repeat' (first | ite_split ctorAt | unwind_step ctorAt)
        all_goals first | (cases Result.ok_injective ctorAt; exact staged) | cases Result.ok_injective ctorAt
      | inl proceed =>
        cases proceed
        obtain ⟨eqGate, eqAt, following⟩ := bind_eq_ok call
        have checked : ReplayEqGate s rows eq eqGate := by
          clear * - eqAt hp staged eqBound
          cases eq with
          | none =>
            cases Result.ok_injective eqAt
            exact ⟨staged.1, staged.2.1, staged.2.2, rfl⟩
          | some eqKey =>
            have selectedBound := eqBound eqKey rfl
            obtain ⟨familyRead, familyAt, eqAt⟩ := bind_eq_ok eqAt
            cases familyRead with
            | Err err =>
              cases Result.ok_injective eqAt
              exact staged
            | Ok info =>
              cases infoKind : info.kind <;> simp only [infoKind] at eqAt
              all_goals try (obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt; cases Result.ok_injective eqAt; exact staged)
              split at eqAt
              case h_2 =>
                obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                cases Result.ok_injective eqAt
                exact staged
              split at eqAt
              case h_2 =>
                obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                cases Result.ok_injective eqAt
                exact staged
              iterate 2 obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
              iterate 4
                (ite_split eqAt
                 · obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                   cases Result.ok_injective eqAt
                   exact staged)
              obtain ⟨ctorKey, _, eqAt⟩ := bind_eq_ok eqAt
              obtain ⟨ctorRead, ctorAt, eqAt⟩ := bind_eq_ok eqAt
              cases ctorRead with
              | Err err =>
                cases Result.ok_injective eqAt
                exact staged
              | Ok row =>
                obtain ⟨⟨shapeRow, shape⟩, shapeAt, eqAt⟩ := bind_eq_ok eqAt
                cases shape with
                | false =>
                  obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                  cases Result.ok_injective eqAt
                  exact staged
                | true =>
                  clear * - eqAt shapeAt hp staged familyAt ctorAt selectedBound
                  have actual : shapeRow = row := by
                    unwind shapeAt
                    all_goals first | (cases Result.ok_injective shapeAt; rfl) | cases Result.ok_injective shapeAt
                  subst shapeRow
                  change (if info.unsafe_ = true then _ else _) = Result.ok eqGate at eqAt
                  iterate 4
                    (ite_split eqAt
                     · obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                       cases Result.ok_injective eqAt
                       exact staged)
                  obtain ⟨p', paramAt, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨⟨eu, t₂⟩, level, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨live, liveAt, eqAt⟩ := bind_eq_ok eqAt
                  rw [input_live_context] at liveAt
                  cases Result.ok_injective liveAt
                  obtain ⟨⟨_, _⟩, taken, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨store, storeAt, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨params, cloned, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨ck, opened, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨⟨res, checked⟩, eqChecked, eqAt⟩ := bind_eq_ok eqAt
                  obtain ⟨⟨post, _⟩, parts, eqAt⟩ := bind_eq_ok eqAt
                  have found := (env_get_rows hp.envRows _ _).mp familyAt
                  have bounded := (hp.envNames _ _ found).2.1 p'
                    (List.mem_of_getElem? (vector_index_at paramAt))
                  obtain ⟨grown, before, levelBase⟩ := replayLevelPacked (node := .Param p') staged.2.1 bounded level
                  have lv := (terms_level_phys_frame (u := .Param p') staged.2.1.terms.phys staged.2.1.termNames bounded level).2.2.2
                  have exactStart := mem_take_terms taken
                  rw [exactStart] at opened
                  have ⟨eqGrow, eqPhys, eqBase⟩ := replayEqPacked before selectedBound lv familyAt ctorAt
                    storeAt cloned opened eqChecked
                  have composed := (staged.1.trans grown).trans eqGrow
                  have base := (staged.2.2.trans levelBase).trans eqBase
                  cases into_parts_terms parts
                  cases res with
                  | Err err =>
                    cases Result.ok_injective eqAt
                    exact ⟨composed, eqPhys, base⟩
                  | Ok _ =>
                    cases Result.ok_injective eqAt
                    exact ⟨composed, eqPhys, base, rfl⟩
        clear * - following checked hp wellFormed eqBound quotBound mkBound
        cases eqGate with
        | inr refused =>
          cases Result.ok_injective following
          exact checked
        | inl accepted =>
          obtain ⟨terms, chosen⟩ := accepted
          obtain ⟨grow, before, base, chosenAt⟩ := checked
          rw [chosenAt] at following
          obtain ⟨live, liveAt, following⟩ := bind_eq_ok following
          rw [input_live_context] at liveAt
          cases Result.ok_injective liveAt
          obtain ⟨⟨_, _⟩, taken, following⟩ := bind_eq_ok following
          obtain ⟨store, storeAt, following⟩ := bind_eq_ok following
          obtain ⟨params, cloned, following⟩ := bind_eq_ok following
          obtain ⟨ck, opened, following⟩ := bind_eq_ok following
          simp only [lift, bind_ok] at following
          obtain ⟨⟨verdict, checked⟩, typeCall, following⟩ := bind_eq_ok following
          obtain ⟨⟨post, _⟩, parts, following⟩ := bind_eq_ok following
          cases Result.ok_injective following
          rw [mem_take_terms taken] at opened
          have selectedBound : (core.option.Option.unwrap_or eq 0#u32).val < arenaLen s.env.names := by
            cases eq with
            | none => exact hp.keys.keys.tables.1.some_lt hp.keys.keys.tables.2.2.2.2.1
            | some key => exact eqBound key rfl
          obtain ⟨further, after, finalBase⟩ := replayTypePacked before (wellFormed.mono hp before grow)
            quotBound mkBound selectedBound storeAt cloned opened typeCall
          cases into_parts_terms parts
          exact ⟨grow.trans further, after, base.trans finalBase⟩

private theorem replayQuotText {text : String} (short : text.length ≤ 1000)
    (ascii : text.toList.all (fun c => decide (c.toNat < 128)) = true) :
    strToUTF8? (toStr text) = some text := by
  have every : ∀ c ∈ text.toList, c.toNat < 128 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using ascii
  exact strToUTF8_of_bytes ((toStr_ascii (lit_fits text short) every).trans (sbv_ascii every).symm)

private theorem replayQuotMkNamePacked {s : parse.Input} {ev : env.Environment} {key : U32}
    {rows : U32 → Option env.Decl} (hp : RepPacked s rows)
    (call : s.env.name (toStr "Quot.mk") = .ok (key, ev)) :
    ArenasExtend s { s with env := ev } ∧ RepPacked { s with env := ev } rows := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  obtain ⟨hit, _, call⟩ := bind_eq_ok call
  cases hit with
  | some _ =>
    cases Result.ok_injective call
    exact ⟨ArenasExtend.refl _, hp.store_congr rfl rfl rfl rfl⟩
  | none =>
    obtain ⟨bytes, asBytes, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    obtain ⟨pre, middle, quotAt, mkAt⟩ := quotient_mk_name_loop call
    have root : DenotesName s 0#u32 .anonymous := .root hp.keys.keys.tables.2.2.2.1
    obtain ⟨quotGrow, intermediate, quotDen⟩ := tableStrNameDenotes hp
      root (replayQuotText (text := "Quot") (by decide) (by decide)) quotAt
    obtain ⟨mkGrow, post, _⟩ := tableStrNameDenotes intermediate quotDen
      (replayQuotText (text := "mk") (by decide) (by decide)) mkAt
    exact ⟨quotGrow.trans mkGrow, post⟩

private def QuotientNameStage (s : parse.Input) (rows : U32 → Option env.Decl) :
    (env.Environment × U32) ⊕ (BlockVerdict × parse.Input) → Prop
  | .inl (environment, key) =>
      ArenasExtend s { s with env := environment } ∧ RepPacked { s with env := environment } rows ∧
        key.val < arenaLen environment.names
  | .inr (_, output) =>
    ArenasExtend s output ∧ RepPacked output rows ∧ ReplayTermBacking s.t output.t

private theorem replayQuotientPacked {cfg : limits.Config} {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {d : env.Decl} {display : U32} {status : BlockVerdict}
    (hp : RepPacked s rows) (wellFormed : PackedDeclOK s d)
    (primitive : ∀ {a b : parse.Input} {quot mk : U32} {eq : Option U32} {kind : Str} {res : BlockVerdict},
      RepPacked a rows → PackedDeclOK a d →
      quot.val < arenaLen a.env.names → mk.val < arenaLen a.env.names →
      (∀ key, eq = some key → key.val < arenaLen a.env.names) →
      quotient.check_primitive cfg a d kind quot mk eq = .ok (res, b) →
      ArenasExtend a b ∧ RepPacked b rows ∧ ReplayTermBacking a.t b.t)
    (call : quotientReplayedAt cfg s d display = .ok (status, s')) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ ReplayTermBacking s.t s'.t := by
  unfold quotientReplayedAt at call
  cases kind : d.kind <;> simp only [kind] at call
  all_goals (simp at call)
  simp only [lift, bind_ok] at call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨spelling, _, call⟩ := bind_eq_ok call
  cases spelling with
  | Err err =>
    cases Result.ok_injective call
    exact ⟨ArenasExtend.refl _, hp, .refl _⟩
  | Ok primitiveName =>
    obtain ⟨wrong, _, call⟩ := bind_eq_ok call
    ite_split call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨ArenasExtend.refl _, hp, .refl _⟩
    · obtain ⟨family, familyAt, call⟩ := bind_eq_ok call
      obtain ⟨selected, found, call⟩ := bind_eq_ok call
      cases selected with
      | Err err =>
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨ArenasExtend.refl _, hp, .refl _⟩
      | Ok q =>
        have actual : family = some q := by
          unfold core.option.Option.ok_or at found
          cases family <;> cases Result.ok_injective found
          rfl
        have qBound := quotientFamilyPackedBound hp wellFormed.names.1 (actual ▸ familyAt)
        iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨named, namedAt, call⟩ := bind_eq_ok call
        have nameFrame : QuotientNameStage s rows named := by
          clear * - namedAt hp
          ite_split namedAt
          · obtain ⟨⟨mkDisplay, environment⟩, interned, namedAt⟩ := bind_eq_ok namedAt
            obtain ⟨growth, packed⟩ := replayQuotMkNamePacked hp interned
            obtain ⟨member, memberAt, namedAt⟩ := bind_eq_ok namedAt
            obtain ⟨result, selected, namedAt⟩ := bind_eq_ok namedAt
            cases result with
            | Err err =>
              obtain ⟨_, _, namedAt⟩ := bind_eq_ok namedAt
              cases Result.ok_injective namedAt
              exact ⟨growth, packed, .refl _⟩
            | Ok key =>
              cases Result.ok_injective namedAt
              have present : member = some key := by
                unfold core.option.Option.ok_or at selected
                cases member <;> cases Result.ok_injective selected
                rfl
              exact ⟨growth, packed, quotientMemberPackedBound packed (present ▸ memberAt)⟩
          · cases Result.ok_injective namedAt
            exact ⟨ArenasExtend.refl _, hp.store_congr rfl rfl rfl rfl,
              hp.keys.keys.tables.1.some_lt hp.keys.keys.tables.2.2.2.2.1⟩
        clear * - call nameFrame hp wellFormed qBound primitive
        cases named with
        | inr stopped =>
          cases Result.ok_injective call
          exact nameFrame
        | inl named =>
          obtain ⟨environment, mk⟩ := named
          obtain ⟨nameGrow, namePacked, mkBound⟩ := nameFrame
          have names := nameGrow.2.1.1.length_le
          rw [arenaVals_length hp.keys.keys.tables.1, arenaVals_length namePacked.keys.keys.tables.1] at names
          have qBound := qBound.trans_le names
          obtain ⟨isLift, _, call⟩ := bind_eq_ok call
          obtain ⟨eq, eqAt, call⟩ := bind_eq_ok call
          cases eq with
          | inr stopped =>
            cases Result.ok_injective call
            ite_split eqAt
            · obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
              obtain ⟨result, _, eqAt⟩ := bind_eq_ok eqAt
              cases result with
              | Err _ =>
                obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                cases Result.ok_injective eqAt
                exact ⟨nameGrow, namePacked, .refl _⟩
              | Ok _ => cases Result.ok_injective eqAt
            · cases Result.ok_injective eqAt
          | inl eq =>
            have eqBound : ∀ key, eq = some key → key.val < arenaLen environment.names := by
              intro key exactKey
              clear * - eqAt exactKey namePacked
              ite_split eqAt
              · obtain ⟨selected, picked, eqAt⟩ := bind_eq_ok eqAt
                obtain ⟨other, found, eqAt⟩ := bind_eq_ok eqAt
                cases other with
                | Err _ =>
                  obtain ⟨_, _, eqAt⟩ := bind_eq_ok eqAt
                  cases Result.ok_injective eqAt
                | Ok eqKey =>
                  have same := Option.some.inj ((Sum.inl.inj (Result.ok_injective eqAt)).trans exactKey)
                  subst key
                  have actual : selected = some eqKey := by
                    unfold core.option.Option.ok_or at found
                    cases selected <;> cases Result.ok_injective found
                    rfl
                  unfold quotient.single_inductive at picked
                  exact singleConstantPackedBound namePacked (actual ▸ picked)
              · have none := Sum.inl.inj (Result.ok_injective eqAt)
                rw [← none] at exactKey
                cases exactKey
            clear * - call nameGrow namePacked qBound mkBound primitive wellFormed hp eqBound
            obtain ⟨tag, _, call⟩ := bind_eq_ok call
            obtain ⟨⟨verdict, checked⟩, checkedAt, call⟩ := bind_eq_ok call
            obtain ⟨checkedGrow, checkedRep, base⟩ :=
              primitive namePacked (wellFormed.mono hp namePacked nameGrow) qBound mkBound eqBound checkedAt
            have frame : ArenasExtend s checked ∧ RepPacked checked rows ∧
                ReplayTermBacking s.t checked.t :=
              ⟨nameGrow.trans checkedGrow, checkedRep, base⟩
            cases verdict with
            | Err _ =>
              cases Result.ok_injective call
              exact frame
            | Ok _ =>
              unwind call
              all_goals (cases Result.ok_injective call; exact frame)

/-- Reader helper R7 (`readBlockAt cfg BlockReader`, `artifact/decls.rs:640-760`): with in-bounds handle
tables (`hbounds`), consumes `size.val` `ModuleWire.readPayload` records from `rd`, runs
`mutual_definitions` recheck on `Group.Partial` when `has_partial_axioms`,
`validate_inductive_links` on `Group.Inductive`, and `quotient::check_replayed` on `Group.Single`
`.Quot`, installs those `size.val` rows into `rows'` (leaving existing rows unchanged), and
registers them in `s'.views`. -/
theorem import_read_block_sim {cfg : limits.Config} {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {grp : parse.artifact.decls.Group}
    {size start : Usize}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ br.rows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ br.rows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ br.rows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        br.imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hcall : readBlockAt cfg br s rd grp size start =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ ∃ j < size.val, br.rows.declarations.val[start.val + j]? = some h) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany size.val ModuleWire.readPayload (MultiProcess.bytesOfU8List rd.remaining.val) =
            some (pls, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
          (∀ j < size.val, ∃ h d,
            br.rows.declarations.val[start.val + j]? = some h ∧ rows' h = some d) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) br.rows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) br.rows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              br.rows.terms.val decTerms.toList →
            (∀ i h, br.rows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              br.imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (j : Nat) dm pl sr, j < size.val → pls[j]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, br.rows.declarations.val[start.val + j]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps (start.val + j)))) := by
  apply readBlockPackedFromFrames hp hbounds _ hcall
  intro d display status checked wellFormed run
  obtain ⟨grow, phys, _⟩ := replayQuotientPacked hp wellFormed replayQuotientPrimitivePacked run
  exact ⟨grow, phys, fun _ ready => ready.mono hp phys grow⟩

private theorem BlockHandleBounds.mono {s t : parse.Input} {rows₀ rows₁ : U32 → Option env.Decl}
    {arows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    (bounds : BlockHandleBounds s arows imports) (os : RepPacked s rows₀) (ot : RepPacked t rows₁)
    (ext : ArenasExtend s t) : BlockHandleBounds t arows imports := by
  have names := ext.2.1.1.length_le
  rw [arenaVals_length os.keys.keys.tables.1, arenaVals_length ot.keys.keys.tables.1] at names
  have levels := ext.1.levels.length_le
  rw [arenaVals_length os.terms.phys.levels.mem, arenaVals_length ot.terms.phys.levels.mem] at levels
  have terms := termLen_le_of_prefix os.terms.phys.store.terms.store ot.terms.phys.store.terms.store ext.1
  obtain ⟨nm, decl, lv, tm, depD, depN, depL⟩ := bounds
  exact ⟨fun h p => (nm h p).trans_le names, fun h p => (decl h p).trans_le names,
    fun h p => (lv h p).trans_le levels, fun h p => (tm h p).trans_le terms,
    fun slot ir i h p q => (depD slot ir i h p q).trans_le names,
    fun slot ir i h p q => (depN slot ir i h p q).trans_le names,
    fun slot ir i h poly p q => (depL slot ir i h poly p q).trans_le levels⟩

private theorem PayloadDenotation.mono {a b : parse.Input} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {names : Array Model.Name}
    {levels : Array Model.ULevel} {terms : Array Model.STerm}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (ctx : PayloadDenotation a arows imports names levels terms ν deps) (ext : ArenasExtend a b) :
    PayloadDenotation b arows imports names levels terms ν deps :=
  ⟨ctx.nameAt.imp (fun _ _ h => h.mono ext), ctx.levelAt.imp (fun _ _ h => h.mono ext),
    ctx.termAt.imp (fun _ _ h => h.mono ext), fun _ _ h => (ctx.declAt _ _ h).mono ext,
    fun _ _ _ _ h r => (ctx.importAt _ _ _ _ h r).mono ext⟩

private theorem readMany_length {α : Type} {f : ModuleWire.Field α} {n : Nat}
    {bytes tail : ModuleWire.WireBytes} {values : List α}
    (read : ModuleWire.readMany n f bytes = some (values, tail)) : values.length = n := by
  induction n generalizing bytes values tail with
  | zero =>
    simp only [ModuleWire.readMany, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at read
    rw [← read.1]
    rfl
  | succ n ih =>
    simp only [ModuleWire.readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at read
    cases head : f bytes with
    | none => simp [head] at read
    | some first =>
      obtain ⟨value, next⟩ := first
      cases rest : ModuleWire.readMany n f next with
      | none => simp [head, rest] at read
      | some found =>
        obtain ⟨more, last⟩ := found
        simp only [head, rest, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at read
        rw [← read.1, List.length_cons, ih rest]

private theorem readBlocksPacked {cfgAt : Std.Usize → limits.Config} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs}
    (aligned : dir.groups.val.length = dir.sizes.val.length) :
    ∀ (index ordinal : Usize) s rd res s' rd' rows,
      ordinal.val ≤ dir.groups.val.length →
      index.val + ((dir.sizes.val.drop ordinal.val).map (·.val)).sum ≤ arows.declarations.val.length →
      RepPacked s rows → BlockHandleBounds s arows imports →
      readBlocksLoopAt cfgAt imports needs s rd arows dir index ordinal = .ok (res, s', rd') →
      ∃ post,
        ArenasExtend s s' ∧ RepPacked s' post ∧
        (∀ key d, rows key = some d → post key = some d) ∧
        (∀ key d, post key = some d → rows key = some d ∨
          ∃ j < ((dir.sizes.val.drop ordinal.val).map (·.val)).sum,
            arows.declarations.val[index.val + j]? = some key) ∧
        (res = .Ok () →
          ∃ payloads,
            ModuleWire.readMany ((dir.sizes.val.drop ordinal.val).map (·.val)).sum
              ModuleWire.readPayload (MultiProcess.bytesOfU8List rd.remaining.val) =
              some (payloads, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
            (∀ j < ((dir.sizes.val.drop ordinal.val).map (·.val)).sum, ∃ key d,
              arows.declarations.val[index.val + j]? = some key ∧ post key = some d) ∧
            ∀ (names : Array Model.Name) (levels : Array Model.ULevel) (terms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
              PayloadDenotation s arows imports names levels terms ν deps →
              ∀ j dm pl sr, j < ((dir.sizes.val.drop ordinal.val).map (·.val)).sum →
                payloads[j]? = some pl → Model.decodeRow names levels terms dm pl = some sr →
                ∃ key d, arows.declarations.val[index.val + j]? = some key ∧ post key = some d ∧
                  DenotesRow s' d (sr.inst ν deps (index.val + j))) := by
  partial_induct readBlocksLoopAt
  intro loop ih index ordinal s rd res s' rd' rows ordinalFits indexFits hp bounds call
  dsimp only at call
  by_cases more : ordinal.val < dir.groups.val.length
  · have guard : ordinal < alloc.vec.Vec.len dir.groups := more
    simp only [guard, ↓reduceIte, lift, bind_ok] at call
    obtain ⟨group, _, call⟩ := bind_eq_ok call
    obtain ⟨size, sizeAt, call⟩ := bind_eq_ok call
    have sizeAt := vector_index_at sizeAt
    have splitSizes := List.drop_eq_getElem_cons (l := dir.sizes.val)
      (i := ordinal.val) (by rwa [← aligned])
    have hd := (List.getElem?_eq_some_iff.mp sizeAt).2
    rw [hd] at splitSizes
    have remaining :
        ((dir.sizes.val.drop ordinal.val).map (·.val)).sum =
          size.val + ((dir.sizes.val.drop (ordinal.val + 1)).map (·.val)).sum := by
      conv_lhs => rw [splitSizes]
      simp only [List.map_cons, List.sum_cons]
    rw [remaining] at indexFits ⊢
    obtain ⟨number, numbered, call⟩ := bind_eq_ok call
    cases number with
    | Err err =>
      cases Result.ok_injective call
      exact ⟨rows, ArenasExtend.refl _, hp, fun _ _ h => h, fun _ _ h => .inl h, by intro impossible; cases impossible⟩
    | Ok number =>
      obtain ⟨⟨blockStatus, next, middle⟩, blockCall, call⟩ := bind_eq_ok call
      obtain ⟨headRows, firstGrow, firstRep, keepsHead, fromHead, headSound⟩ :=
        import_read_block_sim hp bounds blockCall
      cases blockStatus with
      | Err err =>
        cases Result.ok_injective call
        refine ⟨headRows, firstGrow, firstRep, keepsHead, ?_, by intro impossible; cases impossible⟩
        intro key d atRow
        rcases fromHead key d atRow with old | ⟨j, inBlock, found⟩
        · exact .inl old
        · exact .inr ⟨j, by omega, found⟩
      | Ok done =>
        cases done
        have stepOrd : (ordinal.wrapping_add 1#usize).val = ordinal.val + 1 :=
          usize_wrapping_succ_val ordinal more dir.groups.property
        have stepIndex : (index.wrapping_add size).val = index.val + size.val :=
          usize_wrapping_add_val index size (by have := arows.declarations.property; omega)
        have nextOrd : (ordinal.wrapping_add 1#usize).val ≤ dir.groups.val.length := by omega
        have nextIdx : (index.wrapping_add size).val +
            ((dir.sizes.val.drop (ordinal.wrapping_add 1#usize).val).map (·.val)).sum ≤
            arows.declarations.val.length := by rw [stepOrd, stepIndex]; omega
        obtain ⟨tailRows, tailGrow, tailRep, keepsTail, fromTail, tailSound⟩ :=
          ih _ _ _ _ _ _ _ _ nextOrd nextIdx firstRep (bounds.mono hp firstRep firstGrow) call
        rw [stepOrd, stepIndex] at fromTail tailSound
        refine ⟨tailRows, firstGrow.trans tailGrow, tailRep,
          fun key d atRow => keepsTail key d (keepsHead key d atRow), ?_, ?_⟩
        · intro key d atRow
          rcases fromTail key d atRow with old | ⟨j, inTail, found⟩
          · rcases fromHead key d old with prior | ⟨j, inHead, found⟩
            · exact .inl prior
            · exact .inr ⟨j, by omega, found⟩
          · exact .inr ⟨size.val + j, by omega, by simpa only [Nat.add_assoc] using found⟩
        · intro accepted
          obtain ⟨head, headRead, containsHead, headDenotes⟩ := headSound rfl
          obtain ⟨tail, tailRead, containsTail, tailDenotes⟩ := tailSound accepted
          have headLength := readMany_length headRead
          refine ⟨head ++ tail, readMany_append_of_reads headRead tailRead, ?_, ?_⟩
          · intro j inBounds
            by_cases inHead : j < size.val
            · obtain ⟨key, d, named, installed⟩ := containsHead j inHead
              exact ⟨key, d, named, keepsTail key d installed⟩
            · obtain ⟨key, d, named, installed⟩ := containsTail (j - size.val) (by omega)
              have same : index.val + size.val + (j - size.val) = index.val + j := by omega
              rw [same] at named
              exact ⟨key, d, named, installed⟩
          · intro names levels terms ν deps tables j dm pl sr inBounds payload decoded
            by_cases inHead : j < size.val
            · rw [List.getElem?_append_left (by omega)] at payload
              obtain ⟨key, d, named, installed, denotes⟩ :=
                headDenotes names levels terms ν deps tables.nameAt tables.levelAt tables.termAt
                  tables.declAt tables.importAt j dm pl sr inHead payload decoded
              exact ⟨key, d, named, keepsTail key d installed, denotes.mono tailGrow⟩
            · rw [List.getElem?_append_right (by omega), headLength] at payload
              obtain ⟨key, d, named, installed, denotes⟩ :=
                tailDenotes names levels terms ν deps (tables.mono firstGrow)
                  (j - size.val) dm pl sr (by omega) payload decoded
              have same : index.val + size.val + (j - size.val) = index.val + j := by omega
              rw [same] at named denotes
              exact ⟨key, d, named, installed, denotes⟩
  · have guard : ¬ ordinal < alloc.vec.Vec.len dir.groups := more
    simp only [guard, ↓reduceIte] at call
    cases Result.ok_injective call
    have allRead : dir.sizes.val.drop ordinal.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    simp only [allRead, List.map_nil, List.sum_nil]
    refine ⟨rows, ArenasExtend.refl _, hp, fun _ _ h => h, fun _ _ h => .inl h,
      fun _ => ⟨[], rfl, ?_, ?_⟩⟩
    · intro _ empty
      omega
    · intro _ _ _ _ _ _ _ _ _ _ empty
      omega

private theorem readBlocksPackedAtStart {cfgAt : Std.Usize → limits.Config} {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ arows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ arows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hdirLen : dir.groups.val.length = dir.sizes.val.length ∧
      (dir.sizes.val.map (·.val)).sum = arows.declarations.val.length)
    (hcall : readBlocksAt cfgAt s rd imported arows dir needs =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ h ∈ arows.declarations.val) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany ((dir.sizes.val.map (·.val)).sum) ModuleWire.readPayload
            (MultiProcess.bytesOfU8List rd.remaining.val) =
            some (pls, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
          (∀ h ∈ arows.declarations.val, (rows' h).isSome) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) arows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              arows.terms.val decTerms.toList →
            (∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (i : Nat) dm pl sr, i < arows.declarations.val.length → pls[i]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, arows.declarations.val[i]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps i))) := by
  obtain ⟨post, grows, physical, old, found, complete⟩ :=
    readBlocksPacked hdirLen.1 0#usize 0#usize s rd res s' rd' rows (by scalar_tac)
      (by simpa only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] using hdirLen.2.le)
      hp hbounds hcall
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] at found complete
  refine ⟨post, grows, physical, old, ?_, ?_⟩
  · intro key d read
    rcases found key d read with earlier | ⟨j, _, named⟩
    · exact .inl earlier
    · exact .inr (List.mem_of_getElem? named)
  · intro accepted
    obtain ⟨payloads, bytes, present, semantics⟩ := complete accepted
    refine ⟨payloads, bytes, ?_, ?_⟩
    · intro key mem
      obtain ⟨i, inBounds, found⟩ := List.getElem_of_mem mem
      obtain ⟨other, d, named, read⟩ := present i (by rwa [hdirLen.2])
      have atKey : arows.declarations.val[i]? = some key := List.getElem?_eq_some_iff.mpr ⟨inBounds, found⟩
      cases Option.some.inj (atKey.symm.trans named)
      exact Option.isSome_iff_exists.mpr ⟨d, read⟩
    · intro names levels terms ν deps nms lvs tms decls imports i dm pl sr inBounds payload decoded
      exact semantics _ _ _ _ _ ⟨nms, lvs, tms, decls, imports⟩ i dm pl sr
        (by rwa [hdirLen.2]) payload decoded


/-- Reader helper R8 (`blocks_read`, `decls.read_blocks`, `artifact/decls.rs:610-638`): with
in-bounds handle tables (`hbounds`) and directory group/size alignment (`hdirLen`), chains
`import_read_block_sim` over every block in `dir`, preserving `RepPacked` on both `Ok` and `Err`,
and on `Ok` consuming all `(dir.sizes.val.map (·.val)).sum` `ModuleWire.readPayload` records from
`rd` and installing every declaration of `arows.declarations` with its decoded `DenotesRow`. -/
theorem import_read_blocks_sim {cfgAt : Std.Usize → limits.Config} {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {rd rd' : parse.artifact.wire.Reader} {imported : Slice parse.artifact.InstalledRows}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs}
    {res : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPacked s rows)
    (hbounds : (∀ h ∈ arows.names.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.declarations.val, h.val < arenaLen s.env.names) ∧
      (∀ h ∈ arows.levels.val, h.val < arenaLen s.t.u.levels) ∧
      (∀ h ∈ arows.terms.val, h.val < termLen s.t.scope) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32), imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.name ir i = .ok (some h) →
        h.val < arenaLen s.env.names) ∧
      (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32) (poly : Bool),
        imported.val[slot]? = some ir →
        storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels))
    (hdirLen : dir.groups.val.length = dir.sizes.val.length ∧
      (dir.sizes.val.map (·.val)).sum = arows.declarations.val.length)
    (hcall : readBlocksAt cfgAt s rd imported arows dir needs =
      .ok (res, s', rd')) :
    ∃ rows',
      ArenasExtend s s' ∧ RepPacked s' rows' ∧
      (∀ h raw, rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw →
        rows h = some raw ∨ h ∈ arows.declarations.val) ∧
      (res = .Ok () →
        ∃ pls,
          ModuleWire.readMany ((dir.sizes.val.map (·.val)).sum) ModuleWire.readPayload
            (MultiProcess.bytesOfU8List rd.remaining.val) =
            some (pls, MultiProcess.bytesOfU8List rd'.remaining.val) ∧
          (∀ h ∈ arows.declarations.val, (rows' h).isSome) ∧
          (∀ (decNames : Array Model.Name) (decLevels : Array Model.ULevel) (decTerms : Array Model.STerm)
              (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name),
            List.Forall₂ (DenotesName s) arows.names.val decNames.toList →
            List.Forall₂ (DenotesLevel s) arows.levels.val decLevels.toList →
            List.Forall₂ (fun h st => DenotesTerm s h (st.inst ν deps))
              arows.terms.val decTerms.toList →
            (∀ i h, arows.declarations.val[i]? = some h → DenotesName s h (ν i)) →
            (∀ (slot : Nat) (ir : parse.artifact.InstalledRows) (i : Usize) (h : U32),
              imported.val[slot]? = some ir →
              storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
              DenotesName s h (deps slot i.val)) →
            ∀ (i : Nat) dm pl sr, i < arows.declarations.val.length → pls[i]? = some pl →
              Model.decodeRow decNames decLevels decTerms dm pl = some sr →
              ∃ h d, arows.declarations.val[i]? = some h ∧
                rows' h = some d ∧ DenotesRow s' d (sr.inst ν deps i))) := by
  exact readBlocksPackedAtStart hp hbounds hdirLen hcall

end

/-! ### Top-level artifact import chain (R9, R9a, R9b, R, full `import_module_artifact_sim`) -/

section
open KernelModel
open Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private theorem replayWireSections {prefixBytes bytes : List UInt8}
    {hd : ModuleWire.Manifest} {recs : ModuleWire.SectionRecords}
    (manifest : ModuleWire.readManifestPrefix (prefixBytes ++ bytes) = some (hd, bytes))
    (decoded : ModuleWire.decodeSection (prefixBytes ++ bytes) = some recs) :
    ∃ rRefs rNames rLevels rDirectory rTerms rPayload,
      recs.manifest = { hd with sparse := recs.manifest.sparse } ∧
      ModuleWire.readVec 36 ModuleWire.readDependency bytes = some (recs.manifest.sparse, rRefs) ∧
      ModuleWire.readVec 1 ModuleWire.readName rRefs = some (recs.names, rNames) ∧
      ModuleWire.readVec 1 ModuleWire.readLevel rNames = some (recs.levels, rLevels) ∧
      ModuleWire.readVec 37 (ModuleWire.readDirBlock hd.tag) rLevels = some (recs.directory, rDirectory) ∧
      ModuleWire.readVec 1 ModuleWire.readTerm rDirectory = some (recs.terms, rTerms) ∧
      ModuleWire.readMany ((recs.directory.map (·.members.length)).sum) ModuleWire.readPayload rTerms =
        some (recs.payload, rPayload) ∧ rPayload = [] := by
  unfold ModuleWire.decodeSection at decoded
  simp only [Bind.bind, manifest, Option.bind_some] at decoded
  obtain ⟨⟨sparse, rRefs⟩, refs, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨⟨names, rNames⟩, pn, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨⟨levels, rLevels⟩, pl, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨⟨directory, rDirectory⟩, pd, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨⟨terms, rTerms⟩, pt, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨⟨payload, rPayload⟩, pp, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  cases rPayload with
  | nil =>
    have same := Option.some.inj decoded
    subst recs
    exact ⟨rRefs, rNames, rLevels, rDirectory, rTerms, [], rfl, refs, pn, pl, pd, pt, pp, rfl⟩
  | cons _ _ => cases decoded

private theorem replayModelSections {recs : ModuleWire.SectionRecords} {σ : Model.ASection}
    (decoded : Model.decodeASection recs = some σ) :
    ∃ decNames decLevels decTerms,
      Model.decodeNameTable recs.names = some decNames ∧
      Model.decodeLevelTable decNames recs.levels = some decLevels ∧
      Model.decodeTermTable decLevels recs.terms = some decTerms ∧
      Model.decodeBlocks decNames decLevels decTerms recs.directory recs.payload = some σ.blocks ∧
      σ.name = recs.manifest.name ∧ σ.provenance = Model.decodeProvenance recs.manifest.tag ∧
      σ.direct = recs.manifest.direct ∧ σ.referenced = recs.manifest.sparse := by
  unfold Model.decodeASection at decoded
  obtain ⟨names, hn, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨levels, hl, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨terms, ht, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨blocks, hb, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  cases Option.some.inj decoded
  exact ⟨names, levels, terms, hn, hl, ht, hb, rfl, rfl, rfl, rfl⟩

private theorem replayDecodedBlockRows {names : Array Model.Name} {levels : Array Model.ULevel}
    {terms : Array Model.STerm} :
    ∀ {dir payload blocks}, Model.decodeBlocks names levels terms dir payload = some blocks →
      List.Forall₂ (fun rows (blk : ModuleWire.DirBlock) => rows.length = blk.members.length) blocks dir ∧
      payload.length = (dir.map (·.members.length)).sum ∧
      ∀ b blk rows, dir[b]? = some blk → blocks[b]? = some rows →
        ∀ j row, rows[j]? = some row →
          ∃ dm pl, blk.members[j]? = some dm ∧
            payload[((dir.take b).map (·.members.length)).sum + j]? = some pl ∧
            Model.decodeRow names levels terms dm pl = some row := by
  intro dir
  induction dir with
  | nil =>
    intro payload blocks call
    cases payload with
    | nil =>
      cases Option.some.inj call
      exact ⟨.nil, rfl, by simp⟩
    | cons _ _ => cases call
  | cons blk rest ih =>
    intro payload blocks call
    simp only [Model.decodeBlocks] at call
    split at call
    next => contradiction
    next enoughPayload =>
      obtain ⟨here, callHere, call⟩ := Option.bind_eq_some_iff.mp call
      obtain ⟨there, callThere, call⟩ := Option.bind_eq_some_iff.mp call
      cases Option.some.inj call
      have hlen : blk.members.length ≤ payload.length := by omega
      have reads := List.mapM_eq_some_iff_forall₂.mp callHere
      have zipLen : (blk.members.zip (payload.take blk.members.length)).length = blk.members.length := by
        simp [List.length_take, Nat.min_eq_left hlen]
      have hereLen := reads.length_eq.symm.trans zipLen
      obtain ⟨lengths, payloadLen, namesAt⟩ := ih callThere
      refine ⟨.cons hereLen lengths, ?_, ?_⟩
      · simp only [List.length_drop] at payloadLen
        simp only [List.map_cons, List.sum_cons]
        omega
      · intro b blk' rows hb hr j row hj
        cases b with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hr
          subst blk' rows
          have jlt := (List.getElem?_eq_some_iff.mp hj).1
          have jMember : j < blk.members.length := hereLen ▸ jlt
          have jPayload : j < payload.length := jMember.trans_le hlen
          let dm := blk.members[j]'jMember
          let pl := payload[j]'jPayload
          have atPayload := List.getElem?_eq_getElem jPayload
          have atDm := List.getElem?_eq_getElem jMember
          have atTake : (payload.take blk.members.length)[j]? = some pl := by
            rwa [List.getElem?_take_of_lt jMember]
          have atZip : (blk.members.zip (payload.take blk.members.length))[j]? = some (dm, pl) :=
            List.getElem?_zip_eq_some.mpr ⟨atDm, atTake⟩
          obtain ⟨_, jZip⟩ := List.getElem?_eq_some_iff.mp atZip
          obtain ⟨_, equals⟩ := List.getElem?_eq_some_iff.mp hj
          have decoded := (Model.list_mapM_getElem callHere).2 j (zipLen.symm ▸ jMember) jlt
          rw [jZip, equals] at decoded
          exact ⟨dm, pl, atDm, by simpa only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] using atPayload, decoded⟩
        | succ b =>
          obtain ⟨dm, pl, atDm, atPl, decode⟩ := namesAt b blk' rows hb hr j row hj
          refine ⟨dm, pl, atDm, ?_, decode⟩
          rw [List.getElem?_drop] at atPl
          simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc] using atPl


private theorem replayImportsAt {opened replayed : parse.Input}
    {rd : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance}
    {out : parse.artifact.arena.Rows} {addr : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {rows : U32 → Option env.Decl} {k k₀ : Model.KM} {M : Model.ModuleArg}
    {σ : Model.ASection}
    (call : ReplayBinds opened replayed rd arg tag out addr) (views : RepViews opened k rows)
    (openInv : OpenImportInv k₀ k M)
    (matched : List.Forall₂
      (fun raw wire => ∃ (i : U32) (id : Model.ModIdx) (art : Model.Installed),
        UInt32.ofNat i.val = id ∧ lookupArtifactMap opened.views.artifacts i = .ok (some raw) ∧
        id ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧ k.artifactOf id = some art ∧
        strToUTF8? raw.«name» = some wire.1 ∧ MultiProcess.digestOfArray raw.hash = wire.2 ∧
        art.name = wire.1 ∧ art.hash = wire.2 ∧ art.toolchain = M.toolchain)
      call.refs.val σ.referenced) :
    ∀ (slot : Nat) ir, call.imported.val[slot]? = some ir →
      ∃ (pair : String × Model.Digest) (idx : Model.ModIdx) (art : Model.Installed)
        (raw : alloc.sync.Arc parse.artifact.Installed),
        σ.referenced[slot]? = some pair ∧ k.artifactByName pair.1 = some (idx, art) ∧
        art.hash = pair.2 ∧ idx ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧
        k.artifactOf idx = some art ∧ (alloc.sync.Arc.deref raw).rows = ir ∧
        InstalledArtifactMatches opened (alloc.sync.Arc.deref raw) art := by
  intro slot ir found
  rw [call.importedRows, List.getElem?_map] at found
  cases href : call.refs.val[slot]? with
  | none => simp [href] at found
  | some raw =>
    have rir : (alloc.sync.Arc.deref raw).rows = ir := Option.some.inj (by simpa only [href, Option.map_some] using found)
    have inside := (List.getElem?_eq_some_iff.mp href).1
    have length := matched.length_eq
    have there : slot < σ.referenced.length := by omega
    let pair := σ.referenced[slot]'there
    have wire : σ.referenced[slot]? = some pair := List.getElem?_eq_getElem there
    obtain ⟨index, idx, art, id, actual, closure, declared, _, _, nameEq, hash, _⟩ :=
      (List.forall₂_iff_get.mp matched).2 slot inside there
    have rawEq := Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans href)
    change lookupArtifactMap opened.views.artifacts index =
      .ok (some (call.refs.val[slot]'inside)) at actual
    rw [rawEq] at actual
    obtain ⟨rawOpt, lookup, _, agrees⟩ := views.artifactsMatch index
    have coupling := agrees raw art (Result.ok_injective (lookup.symm.trans actual)) (id.symm ▸ declared)
    have artNodup : (k.artifacts.map fun p => p.2.2.name).Nodup := by
      simpa only [openInv.2.2.2.2.2.2.2, Model.KM.flushed] using openInv.1.artifactsNodup.2.1
    obtain ⟨stamp, entry⟩ := Model.KM.artifactOf_some declared
    exact ⟨pair, idx, art, raw, wire, nameEq ▸ Model.KM.artifactByName_of_mem artNodup entry,
      hash, closure, declared, rir, coupling⟩


private theorem replayNameFresh {s t : parse.Input} {k : Model.KM} {rows after : U32 → Option env.Decl}
    {h : U32} {n : Model.Name} (prior : RepPacked s rows) (views : RepViews s k rows)
    (phys : RepPacked t after) (grow : ArenasExtend s t) (vacant : rows h = none)
    {k₀ : Model.KM} {M : Model.ModuleArg} (openInv : OpenImportInv k₀ k M)
    (named : DenotesName t h n) (nonanon : n ≠ .anonymous) : Model.FreshName k.toK.entries n := by
  have absent : n ∉ (Model.allRows k.toK.entries).map (·.name) := by
    intro already
    obtain ⟨r, mem, nr⟩ := List.mem_map.mp already
    have observed : Model.maskRow k.masked r ∈ k.effectiveRows :=
      List.mem_map_of_mem mem
    have sameName : (Model.maskRow k.masked r).name = n := by
      unfold Model.maskRow
      split <;> exact nr
    obtain ⟨key, old, found, denotes⟩ := views.effectiveForward _ observed
    have oldName : DenotesName s key n := sameName ▸ (prior.envRows.names key old found ▸ denotes.name)
    have same := DenotesName.inj phys.keys.keys (oldName.mono grow) named
    rw [same, vacant] at found
    cases found
  refine ⟨nonanon, absent, ?_⟩
  rintro ⟨former, member, np, ni, ctors, rec, refl, nst, all, res, idx, kind, generated⟩
  have entries : k.toK.entries = k₀.flushed.toK.entries := by
    simp only [openInv.2.2.2.2.2.2.2, Model.KM.toK]
  rw [entries] at member absent
  obtain ⟨entry, present, among⟩ := List.mem_flatMap.mp member
  obtain ⟨i, index⟩ := List.mem_iff_getElem?.mp present
  have inv := Model.KM.inv_flushed openInv.1 openInv.2.2.2.2.2.2.1
  obtain ⟨row, rowAt, eq⟩ := Model.rowsOf_former_recRows (inv.base.rows i entry index) among kind generated
  exact absent (List.mem_map.mpr ⟨row, List.mem_flatMap.mpr ⟨entry, present, rowAt⟩, eq⟩)

/-- The concrete sparse slot inherits its artifact and reader-facing table guarantees from the
registry entry matched by the reference reader. -/
private theorem replayDependencyTables {s s' : parse.Input}
    {rd : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {out : parse.artifact.arena.Rows}
    {addr : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {rows : U32 → Option env.Decl} {k k₀ : Model.KM} {M : Model.ModuleArg}
    {σ : Model.ASection}
    (call : ReplayBinds s s' rd arg tag out addr) (views : RepViews s k rows)
    (openInv : OpenImportInv k₀ k M)
    (matched : List.Forall₂
      (fun raw wire => ∃ (i : U32) (id : Model.ModIdx) (art : Model.Installed),
        UInt32.ofNat i.val = id ∧ lookupArtifactMap s.views.artifacts i = .ok (some raw) ∧
        id ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧ k.artifactOf id = some art ∧
        strToUTF8? raw.«name» = some wire.1 ∧ MultiProcess.digestOfArray raw.hash = wire.2 ∧
        art.name = wire.1 ∧ art.hash = wire.2 ∧ art.toolchain = M.toolchain)
      call.refs.val σ.referenced) :
    (∀ (slot : Nat) ir i h, call.imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
        DenotesName s h (Model.depRowOf k σ slot i.val) ∧ h.val < arenaLen s.env.names) ∧
    (∀ (slot : Nat) ir i h, call.imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.name ir i = .ok (some h) → h.val < arenaLen s.env.names) ∧
    (∀ (slot : Nat) ir i h poly, call.imported.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.level ir i = .ok (some (h, poly)) →
        h.val < arenaLen s.t.u.levels) := by
  have atSlot := replayImportsAt call views openInv matched
  refine ⟨?_, ?_, ?_⟩
  · intro slot ir i h selected read
    obtain ⟨pair, idx, art, raw, ref, byName, _, _, _, same, tables⟩ := atSlot slot ir selected
    rw [← same] at read
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, backward, _, _⟩, _⟩ := tables
    obtain ⟨nm, named, denotes, inside⟩ := backward i h read
    refine ⟨?_, inside⟩
    simpa only [Model.depRowOf, ref, byName, named, Option.getD_some] using denotes
  · intro slot ir i h selected read
    obtain ⟨_, _, _, _, _, _, _, _, _, same, tables⟩ := atSlot slot ir selected
    rw [← same] at read
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, bounded, _⟩, _⟩ := tables
    exact bounded i h read
  · intro slot ir i h poly selected read
    obtain ⟨_, _, _, _, _, _, _, _, _, same, tables⟩ := atSlot slot ir selected
    rw [← same] at read
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, bounded⟩, _⟩ := tables
    exact (bounded i h poly read).1

private theorem replayDefaultRows {rows : parse.artifact.arena.Rows}
    (h : parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = .ok rows) :
    rows.names.val = [] ∧ rows.levels.val = [] ∧ rows.level_parameters.val = [] ∧
      rows.terms.val = [] ∧ rows.declarations.val = [] := by
  unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at h
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem replayReadCountSum {sizes : List Usize} {blks : List ModuleWire.DirBlock}
    (h : List.Forall₂ (fun sz blk => sz.val = blk.members.length) sizes blks) :
    (sizes.map (·.val)).sum = (blks.map (·.members.length)).sum := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, List.sum_cons, h, ih]

private def ReplayRefBound (k : Model.KM) (σ : Model.ASection) : Model.DRef → Prop
  | .self i => i < σ.rowCount
  | .dep slot i => ∃ refName refHash idx art,
      σ.referenced[slot]? = some (refName, refHash) ∧
      k.artifactByName refName = some (idx, art) ∧ i < art.rows.length

private theorem replayDeclRefBounds {s s' : parse.Input}
    {rd : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {out rows : parse.artifact.arena.Rows}
    {addr : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {rowTable : U32 → Option env.Decl} {k k₀ : Model.KM} {M : Model.ModuleArg}
    {σ : Model.ASection}
    (call : ReplayBinds s s' rd arg tag out addr) (views : RepViews s k rowTable)
    (openInv : OpenImportInv k₀ k M)
    (matched : List.Forall₂
      (fun raw wire => ∃ (i : U32) (id : Model.ModIdx) (art : Model.Installed),
        UInt32.ofNat i.val = id ∧ lookupArtifactMap s.views.artifacts i = .ok (some raw) ∧
        id ∈ Model.closureOf' k (M.imports.map Prod.fst) ∧ k.artifactOf id = some art ∧
        strToUTF8? raw.«name» = some wire.1 ∧ MultiProcess.digestOfArray raw.hash = wire.2 ∧
        art.name = wire.1 ∧ art.hash = wire.2 ∧ art.toolchain = M.toolchain)
      call.refs.val σ.referenced)
    (len : rows.declarations.val.length = σ.rowCount)
    {wire : ModuleWire.WireRow} {key : U32}
    (read : WireRefResolves rows call.imported.deref .Declarations wire key) :
    ReplayRefBound k σ (Model.decodeDRef wire) := by
  obtain ⟨ref, rfl, read⟩ := read
  have wireSlot : (wireRow ref).slot.toNat = ref.slot.val := by
    change (UInt32.ofNat ref.slot.val).toNat = ref.slot.val
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have wireIndex : (wireRow ref).index.toNat = ref.index.val := by
    change (UInt32.ofNat ref.index.val).toNat = ref.index.val
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have sentinel : parse.artifact.wire.SELF_SLOT.val = Model.selfSlot.toNat := by
    simp [parse.artifact.wire.SELF_SLOT, core.num.U32.MAX, U32.rMax, Model.selfSlot]
  rcases resolve_fields read with ⟨self, column, selected, h⟩ | ⟨dep, ir, selected, h⟩
  · have check : (wireRow ref).slot = Model.selfSlot := by
      apply UInt32.toNat_inj.mp
      rw [wireSlot, self, sentinel]
    simp only [Model.decodeDRef, check, beq_self_eq_true, ↓reduceIte, ReplayRefBound, wireIndex]
    cases Result.ok_injective selected
    have bound := (List.getElem?_eq_some_iff.mp h).1
    rwa [vec_deref_val, len] at bound
  · have check : (wireRow ref).slot ≠ Model.selfSlot := by
      intro eq
      apply dep
      apply UScalar.eq_of_val_eq
      rw [← wireSlot, eq, sentinel]
    simp only [Model.decodeDRef, beq_eq_false_iff_ne.mpr check, Bool.false_eq_true, ↓reduceIte,
      ReplayRefBound, wireSlot, wireIndex]
    have atSlot := replayImportsAt call views openInv matched ref.slot.val ir
      (by simpa only [vec_deref_val] using selected)
    obtain ⟨pair, idx, art, raw, found, byName, _, _, _, same, ties⟩ := atSlot
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, backward, _, _⟩, _⟩ := ties
    rw [← same] at h
    have lookup : storage.packed.MappedArtifactRows.declaration (alloc.sync.Arc.deref raw).rows
        (UScalar.cast .Usize ref.index) = .ok (some key) := h
    obtain ⟨nm, named, _, _⟩ := backward _ _ lookup
    have atIndex : (UScalar.cast .Usize ref.index).val = ref.index.val := by scalar_tac
    have inside := (List.getElem?_eq_some_iff.mp named).1
    rw [atIndex] at inside
    exact ⟨pair.1, pair.2, idx, art, found, byName, inside⟩

private def WireTermRefs (P : Model.DRef → Prop) : ModuleWire.TermRec → Prop
  | .const n _ | .proj n _ _ => P (Model.decodeDRef n)
  | _ => True

private theorem wireTermRefs_of_node {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {record : ModuleWire.TermRec} {node : expr_ast.Node}
    {P : Model.DRef → Prop}
    (accept : ∀ w key, WireRefResolves rows imports .Declarations w key → P (Model.decodeDRef w))
    (trace : TermNodeAt rows imports record node) : WireTermRefs P record := by
  cases record <;> try exact True.intro
  all_goals
    cases node <;> try exact trace.elim
    obtain ⟨⟨ref, eq, resolved⟩, _⟩ := trace
    exact accept _ _ ⟨ref, eq.symm, resolved⟩

private theorem termRowsAdmittedRefs {imports : Slice parse.artifact.InstalledRows}
    {s rd rows needs literals records s' rd' rows' needs' literals'} {P : Model.DRef → Prop}
    (trace : TermRowsRead imports s rd rows needs literals records s' rd' rows' needs' literals')
    (accept : ∀ rows₀, rows₀.declarations = rows.declarations → ∀ w key,
      WireRefResolves rows₀ imports .Declarations w key → P (Model.decodeDRef w)) :
    ∀ record ∈ records.map Prod.fst, WireTermRefs P record := by
  induction trace with
  | nil => simp
  | cons _ ops _ _ _ _ _ ih =>
    intro record member
    rw [List.map_cons, List.mem_cons] at member
    rcases member with rfl | other
    · exact wireTermRefs_of_node (accept _ rfl) ops
    · exact ih (fun r keep => accept r keep) record other

private theorem lookupSelf_mem {α : Type} {a : _root_.Array α} {w : ModuleWire.WireRow} {v : α}
    (h : Model.lookupSelf a w = some v) : v ∈ a.toList := by
  unfold Model.lookupSelf at h
  split at h
  · exact List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using h)
  · cases h

private theorem decodeTermRecord_refs {P : Model.DRef → Prop} {levels : _root_.Array Model.ULevel}
    {terms : _root_.Array Model.STerm} {rec : ModuleWire.TermRec} {term : Model.STerm}
    (all : ∀ t ∈ terms.toList, ∀ r ∈ t.refs, P r) (first : WireTermRefs P rec)
    (decoded : decodeTermRecord levels terms rec = some term) : ∀ r ∈ term.refs, P r := by
  have child {w : ModuleWire.WireRow} {t : Model.STerm} (atChild : Model.lookupSelf terms w = some t) :
      ∀ ref ∈ t.refs, P ref := all _ (lookupSelf_mem atChild)
  cases rec with
  | bound | natLit | strLit =>
    cases Option.some.inj decoded
    simp [Model.STerm.refs]
  | sort =>
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    simp [Model.STerm.refs]
  | const =>
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    intro r present
    have same := List.mem_singleton.mp present
    exact same.symm ▸ first
  | app | lam | pi =>
    obtain ⟨_, left, after⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨_, right, eq⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj eq
    intro r present
    rcases List.mem_append.mp present with sl | sr
    · exact child left r sl
    · exact child right r sr
  | letE =>
    obtain ⟨_, ty, after⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨_, val, after⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨_, body, eq⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj eq
    intro r present
    rcases List.mem_append.mp present with earlier | fromBody
    · rcases List.mem_append.mp earlier with fromTy | fromVal
      · exact child ty r fromTy
      · exact child val r fromVal
    · exact child body r fromBody
  | proj =>
    obtain ⟨_, subject, eq⟩ := Option.bind_eq_some_iff.mp decoded
    cases Option.some.inj eq
    intro r present
    rcases List.mem_cons.mp present with rfl | below
    · exact first
    · exact child subject r below

private theorem decodeTermsFrom_all {P : Model.STerm → Prop} {levels : _root_.Array Model.ULevel}
    {recs : List ModuleWire.TermRec} {start done : _root_.Array Model.STerm}
    (prior : ∀ t ∈ start.toList, P t)
    (step : ∀ {terms rec tm}, (∀ t ∈ terms.toList, P t) → rec ∈ recs →
      decodeTermRecord levels terms rec = some tm → P tm)
    (h : decodeTermsFrom levels start recs = some done) :
    ∀ t ∈ done.toList, P t := by
  induction recs generalizing start with
  | nil => cases Option.some.inj h; exact prior
  | cons rec tail ih =>
    simp only [decodeTermsFrom, List.foldlM_cons, Bind.bind, Option.bind_assoc] at h
    obtain ⟨new, read, h⟩ := Option.bind_eq_some_iff.mp h
    refine ih ?_ (fun prev mem read => step prev (List.mem_cons_of_mem _ mem) read) h
    intro t mem
    rw [Array.toList_push, List.mem_append] at mem
    rcases mem with old | added
    · exact prior t old
    · cases List.mem_singleton.mp added
      exact step prior List.mem_cons_self read

private abbrev ReplayTermLiterals (lits : parse.artifact.arena.Needs) (ν : Nat → Model.Name)
    (deps : Nat → Nat → Model.Name) (t : Model.STerm) : Prop :=
  (Model.TermHasNatTree (t.inst ν deps) → lits.nat = true) ∧
  (Model.TermHasStrTree (t.inst ν deps) → lits.string = true)

private theorem decodeTermRecord_literals
    {lits : parse.artifact.arena.Needs} {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {levels : _root_.Array Model.ULevel} {terms : _root_.Array Model.STerm}
    {rec : ModuleWire.TermRec} {tm : Model.STerm}
    (prior : ∀ t ∈ terms.toList, ReplayTermLiterals lits ν deps t)
    (nat : ∀ words, rec = .natLit words → lits.nat = true)
    (str : ∀ text, rec = .strLit text → lits.string = true)
    (decode : decodeTermRecord levels terms rec = some tm) :
    ReplayTermLiterals lits ν deps tm := by
  unfold ReplayTermLiterals
  have child {w : ModuleWire.WireRow} {t : Model.STerm} (atChild : Model.lookupSelf terms w = some t) :=
    prior t (lookupSelf_mem atChild)
  cases rec
  case bound =>
    cases Option.some.inj decode
    simp [Model.STerm.inst, Model.TermHasNatTree, Model.TermHasStrTree]
  case sort | const =>
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj eq
    simp [Model.STerm.inst, Model.TermHasNatTree, Model.TermHasStrTree]
  case app | lam | pi =>
    obtain ⟨_, left, after⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨_, right, eq⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj eq
    have l := child left
    have r := child right
    simp only [Model.STerm.inst, Model.TermHasNatTree, Model.TermHasStrTree]
    exact ⟨fun has => has.elim l.1 r.1, fun has => has.elim l.2 r.2⟩
  case letE =>
    obtain ⟨_, ty, after⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨_, val, after⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨_, body, eq⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj eq
    have t := child ty
    have v := child val
    have b := child body
    simp only [Model.STerm.inst, Model.TermHasNatTree, Model.TermHasStrTree]
    exact ⟨fun has => has.elim t.1 (fun rest => rest.elim v.1 b.1),
      fun has => has.elim t.2 (fun rest => rest.elim v.2 b.2)⟩
  case proj =>
    obtain ⟨_, subject, eq⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj eq
    simpa only [ReplayTermLiterals, Model.STerm.inst, Model.TermHasNatTree, Model.TermHasStrTree]
      using child subject
  case natLit =>
    cases Option.some.inj decode
    exact ⟨fun _ => nat _ rfl, False.elim⟩
  case strLit =>
    cases Option.some.inj decode
    exact ⟨False.elim, fun _ => str _ rfl⟩

private theorem decodeRow_literals
    {names : _root_.Array Model.Name} {levels : _root_.Array Model.ULevel}
    {terms : _root_.Array Model.STerm} {dm : ModuleWire.DirMember} {pl : ModuleWire.PayloadRec}
    {row : Model.SRow} {i : Nat} {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {lits : parse.artifact.arena.Needs}
    (termsLit : ∀ t ∈ terms.toList, ReplayTermLiterals lits ν deps t)
    (decode : Model.decodeRow names levels terms dm pl = some row) :
    (Model.RowHasNatTree (row.inst ν deps i) → lits.nat = true) ∧
    (Model.RowHasStrTree (row.inst ν deps i) → lits.string = true) := by
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, ty, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, kd, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, _, equal⟩ := Option.bind_eq_some_iff.mp decode
  cases Option.some.inj equal
  have tyLit := termsLit _ (lookupSelf_mem ty)
  cases wire : pl.kind <;> rw [wire] at kd
  case definition =>
    obtain ⟨_, value, same⟩ := Option.bind_eq_some_iff.mp kd
    cases Option.some.inj same
    have valueLit := termsLit _ (lookupSelf_mem value)
    simp only [Model.SRow.inst, Model.SKind.inst, Model.RowHasNatTree, Model.RowHasStrTree]
    tauto
  case recursor =>
    obtain ⟨rules, decoded, same⟩ := Option.bind_eq_some_iff.mp kd
    cases Option.some.inj same
    have ruleLit : ∀ rl ∈ rules, ReplayTermLiterals lits ν deps rl.rhs := by
      intro rl member
      obtain ⟨_, _, read⟩ := List.Forall₂.mem_right (List.mapM_eq_some_iff_forall₂.mp decoded) _ member
      obtain ⟨_, rhs, result⟩ := Option.bind_eq_some_iff.mp read
      cases Option.some.inj result
      exact termsLit _ (lookupSelf_mem rhs)
    constructor
    · rintro (type | ⟨rl, ruleMem, rhs⟩)
      · exact tyLit.1 type
      · obtain ⟨raw, member, rfl⟩ := List.mem_map.mp ruleMem
        exact (ruleLit raw member).1 rhs
    · rintro (type | ⟨rl, ruleMem, rhs⟩)
      · exact tyLit.2 type
      · obtain ⟨raw, member, rfl⟩ := List.mem_map.mp ruleMem
        exact (ruleLit raw member).2 rhs
  case «inductive» =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp kd
    obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj same
    simpa only [ReplayTermLiterals, Model.SRow.inst, Model.SKind.inst, Model.RowHasNatTree, Model.RowHasStrTree,
      or_false] using tyLit
  all_goals
    cases Option.some.inj kd
    simpa only [ReplayTermLiterals, Model.SRow.inst, Model.SKind.inst, Model.RowHasNatTree, Model.RowHasStrTree,
      or_false] using tyLit

private theorem payloadKindRefsBound {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {levels : _root_.Array Model.ULevel}
    {terms : _root_.Array Model.STerm} {wire : ModuleWire.KindRec} {raw : env.Kind}
    {kind : Model.SKind} {P : Model.DRef → Prop}
    (declRef : ∀ wire key, WireRefResolves rows imports .Declarations wire key → P (Model.decodeDRef wire))
    (termsRefs : ∀ t ∈ terms.toList, ∀ r ∈ t.refs, P r)
    (read : PayloadKindRead rows imports wire raw)
    (decode : Model.decodeKind levels terms wire = some kind) :
    ∀ r ∈ kind.refs, P r := by
  have termRef {w : ModuleWire.WireRow} {t : Model.STerm} (atTerm : Model.lookupSelf terms w = some t) :
      ∀ ref ∈ t.refs, P ref := termsRefs _ (lookupSelf_mem atTerm)
  have refs {w : List ModuleWire.WireRow} {keys : List U32}
      (direct : List.Forall₂ (WireRefResolves rows imports .Declarations) w keys) :
      ∀ r ∈ w.map Model.decodeDRef, P r := by
    induction direct with
    | nil => simp
    | cons h _ ih =>
      intro r mem
      simp only [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | earlier
      · exact declRef _ _ h
      · exact ih r earlier
  cases wire <;> cases raw <;> try contradiction
  case axiom.Axiom | opaque.Opaque | quotient.Quot =>
    cases Option.some.inj decode
    simp [Model.SKind.refs]
  case definition.Definition =>
    obtain ⟨_, value, eq⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj eq
    exact termRef value
  case inductive.Inductive =>
    obtain ⟨_, _, after⟩ := Option.bind_eq_some_iff.mp decode
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp after
    cases Option.some.inj eq
    obtain ⟨_, _, _, _, _, ctors, all, _, _⟩ := read
    intro r mem
    rcases List.mem_append.mp mem with left | right
    · exact refs ctors r left
    · exact refs all r right
  case ctor.Constructor =>
    cases Option.some.inj decode
    intro r mem
    have same := List.mem_singleton.mp mem
    exact same.symm ▸ declRef _ _ read.1
  case recursor.Recursor =>
    obtain ⟨rules, decoded, eq⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj eq
    obtain ⟨_, _, _, _, _, owner, parsed⟩ := read
    intro r mem
    rcases List.mem_cons.mp mem with rfl | inRule
    · exact declRef _ _ owner
    · obtain ⟨rule, present, found⟩ := List.mem_flatMap.mp inRule
      obtain ⟨i, idx⟩ := List.mem_iff_getElem?.mp present
      obtain ⟨ruleLt, ruleEq⟩ := List.getElem?_eq_some_iff.mp idx
      have candidates := List.mapM_eq_some_iff_forall₂.mp decoded
      have wireLt := candidates.length_eq.symm ▸ ruleLt
      have rawLt := parsed.length_eq ▸ wireLt
      have field := (List.forall₂_iff_get.mp parsed).2 i wireLt rawLt
      have model := (List.forall₂_iff_get.mp candidates).2 i wireLt ruleLt
      change _ = some (rules[i]'ruleLt) at model
      rw [ruleEq] at model
      obtain ⟨rhs, rhsAt, same⟩ := Option.bind_eq_some_iff.mp model
      cases Option.some.inj same
      rcases List.mem_cons.mp found with rfl | below
      · exact declRef _ _ field.1
      · exact termRef rhsAt r below

private theorem payloadIdentityRefsBound {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {terms : _root_.Array Model.STerm}
    {wire : ModuleWire.IdentityRec} {raw : Option (alloc.sync.Arc env.Identity)}
    {identity : Model.SIdentity} {P : Model.DRef → Prop}
    (declRef : ∀ wire key, WireRefResolves rows imports .Declarations wire key → P (Model.decodeDRef wire))
    (termsRefs : ∀ t ∈ terms.toList, ∀ r ∈ t.refs, P r)
    (read : PayloadIdentityRead rows imports wire raw)
    (decode : Model.decodeIdentity terms wire = some identity) :
    ∀ r ∈ identity.refs, P r := by
  have refs {w : List ModuleWire.WireRow} {keys : List U32}
      (known : List.Forall₂ (WireRefResolves rows imports .Declarations) w keys) :
      ∀ r ∈ w.map Model.decodeDRef, P r := by
    induction known with
    | nil => simp
    | cons h _ ih =>
      intro r mem
      simp only [List.map_cons, List.mem_cons] at mem
      rcases mem with rfl | earlier
      · exact declRef _ _ h
      · exact ih r earlier
  cases wire <;> cases raw <;> try contradiction
  case absent.none | theoremFingerprint.some =>
    cases Option.some.inj decode
    simp [Model.SIdentity.refs]
  case opaqueBody.some =>
    obtain ⟨value, atTerm, eq⟩ := Option.bind_eq_some_iff.mp decode
    cases Option.some.inj eq
    exact termsRefs _ (lookupSelf_mem atTerm)
  case former.some =>
    cases Option.some.inj decode
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ctors, all⟩ := read
    intro r mem
    rcases List.mem_append.mp mem with left | right
    · exact refs ctors r left
    · exact refs all r right
  case ctor.some =>
    cases Option.some.inj decode
    obtain ⟨_, _, _, _, _, resolved, _⟩ := read
    intro r mem
    have same := List.mem_singleton.mp mem
    exact same.symm ▸ declRef _ _ resolved

private theorem payloadRowRefsBound {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {names : _root_.Array Model.Name}
    {levels : _root_.Array Model.ULevel} {terms : _root_.Array Model.STerm}
    {dm : ModuleWire.DirMember} {pl : ModuleWire.PayloadRec} {raw : env.Decl}
    {row : Model.SRow} {P : Model.DRef → Prop}
    (declRef : ∀ wire key, WireRefResolves rows imports .Declarations wire key → P (Model.decodeDRef wire))
    (termsRefs : ∀ t ∈ terms.toList, ∀ r ∈ t.refs, P r)
    (read : PayloadFieldsRead rows imports pl raw)
    (decode : Model.decodeRow names levels terms dm pl = some row) :
    ∀ r ∈ row.refs, P r := by
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, type, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, kind, decode⟩ := Option.bind_eq_some_iff.mp decode
  obtain ⟨_, identity, done⟩ := Option.bind_eq_some_iff.mp decode
  cases Option.some.inj done
  intro r mem
  rcases List.mem_append.mp mem with bodyRefs | identityRefs
  · rcases List.mem_append.mp bodyRefs with typeRefs | kindRefs
    · exact termsRefs _ (lookupSelf_mem type) _ typeRefs
    · exact payloadKindRefsBound declRef termsRefs read.2.2.2.2.1 kind _ kindRefs
  · exact payloadIdentityRefsBound declRef termsRefs read.2.2.2.2.2 identity _ identityRefs

private theorem replayPayloadFields {cfgAt : Std.Usize → limits.Config} {imports : Slice parse.artifact.InstalledRows}
    {needs : Slice parse.artifact.arena.Needs} {rows : parse.artifact.arena.Rows}
    {directory : parse.artifact.decls.Directory} {index block input reader decoded output tail}
    (trace : PayloadBlocksRead cfgAt imports needs rows directory index block input reader decoded output tail)
    (sizeCount : directory.sizes.val.length = directory.groups.val.length)
    (len : decoded.length = directory.groups.val.length - block.val) :
    ∃ payload,
      ModuleWire.readMany ((directory.sizes.val.drop block.val).map (·.val)).sum ModuleWire.readPayload
        (MultiProcess.bytesOfU8List reader.remaining.val) = some (payload, MultiProcess.bytesOfU8List tail.remaining.val) ∧
      List.Forall₂ (PayloadFieldsRead rows imports) payload decoded.flatten := by
  induction trace with
  | @nil index block input reader =>
    have past : directory.sizes.val.length ≤ block.val := by simp only [List.length_nil] at len; omega
    rw [List.drop_eq_nil_of_le past]
    exact ⟨[], rfl, .nil⟩
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      _ sizeAt _ count read _ publication _ _ ih =>
    have hit := vector_index_at sizeAt
    obtain ⟨inBounds, entry⟩ := List.getElem?_eq_some_iff.mp hit
    have advance := Leap.Refinement.Models.usize_wrapping_succ_val block inBounds directory.sizes.slice.property
    have restLen : rest.length = directory.groups.val.length - (block.wrapping_add 1#usize).val := by
      simp only [List.length_cons] at len
      omega
    obtain ⟨tailRecs, tailRead, tailFields⟩ := ih restLen
    obtain ⟨records, _, headRead, headFields⟩ := read.decoded
    obtain ⟨atCursor, _⟩ := block_publication_calls publication
    rw [atCursor, advance] at tailRead
    rw [count] at headRead
    rw [List.drop_eq_getElem_cons inBounds, entry, List.map_cons, List.sum_cons]
    exact ⟨records.map Prod.fst ++ tailRecs, readMany_append_of_reads headRead tailRead,
      Layered.Check.forall₂_append' headFields tailFields⟩

private theorem replayDecodeRowDirectory {names : _root_.Array Model.Name}
    {levels : _root_.Array Model.ULevel} {terms : _root_.Array Model.STerm}
    {dm : ModuleWire.DirMember} {pl : ModuleWire.PayloadRec} {row : Model.SRow}
    (decoded : Model.decodeRow names levels terms dm pl = some row) :
    Model.lookupSelf names dm.display = some row.display ∧ dm.parent = row.parent := by
  obtain ⟨nm, named, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  iterate 4 obtain ⟨_, _, decoded⟩ := Option.bind_eq_some_iff.mp decoded
  cases Option.some.inj decoded
  exact ⟨named, rfl⟩

private theorem replayPairedBlock {dir : List ModuleWire.DirBlock}
    {blocks : List (List Model.SRow)}
    (pairs : List.Forall₂ (fun rs (blk : ModuleWire.DirBlock) => rs.length = blk.members.length) blocks dir)
    {b : Nat} {rs : List Model.SRow} (found : blocks[b]? = some rs) :
    ∃ blk, dir[b]? = some blk ∧ rs.length = blk.members.length := by
  obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp found
  have inside : b < dir.length := pairs.length_eq ▸ bound
  have pair := (List.forall₂_iff_get.mp pairs).2 b bound inside
  change (blocks[b]'bound).length = (dir[b]'inside).members.length at pair
  rw [read] at pair
  exact ⟨dir[b], List.getElem?_eq_getElem inside, pair⟩

private theorem replayPairedRows {dir : List ModuleWire.DirBlock}
    {blocks : List (List Model.SRow)}
    (pairs : List.Forall₂ (fun rs (blk : ModuleWire.DirBlock) => rs.length = blk.members.length) blocks dir) :
    ∀ b, ((blocks.take b).map List.length).sum = ((dir.take b).map (·.members.length)).sum := by
  induction pairs with
  | nil => simp
  | cons al _ ih =>
    intro b
    cases b with
    | zero => rfl
    | succ b => simp only [List.take_succ_cons, List.map_cons, List.sum_cons, al, ih b]

private theorem replayAllDisplays {names : _root_.Array Model.Name} {levels : _root_.Array Model.ULevel}
    {terms : _root_.Array Model.STerm} {dir : List ModuleWire.DirBlock}
    {payload : List ModuleWire.PayloadRec} {blocks : List (List Model.SRow)}
    (decoded : Model.decodeBlocks names levels terms dir payload = some blocks) :
    ∀ blk ∈ dir, ∀ dm ∈ blk.members, (Model.lookupSelf names dm.display).isSome := by
  obtain ⟨pairs, _, read⟩ := replayDecodedBlockRows decoded
  intro blk present dm member
  obtain ⟨b, found⟩ := List.mem_iff_getElem?.mp present
  obtain ⟨j, atDm⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨bLt, bEq⟩ := List.getElem?_eq_some_iff.mp found
  have inside : b < blocks.length := pairs.length_eq.symm ▸ bLt
  have len := (List.forall₂_iff_get.mp pairs).2 b inside bLt
  change (blocks[b]'inside).length = (dir[b]'bLt).members.length at len
  rw [bEq] at len
  have jLt : j < (blocks[b]'inside).length := len.symm ▸ (List.getElem?_eq_some_iff.mp atDm).1
  obtain ⟨dm', pl, named, _, decode⟩ := read b blk (blocks[b]'inside) found
    (List.getElem?_eq_getElem inside) j ((blocks[b]'inside)[j]'jLt) (List.getElem?_eq_getElem jLt)
  cases Option.some.inj (atDm.symm.trans named)
  rw [(replayDecodeRowDirectory decode).1]
  rfl

private theorem replayKernelRelocation {names : _root_.Array Model.Name} {levels : _root_.Array Model.ULevel}
    {terms : _root_.Array Model.STerm} {dir : List ModuleWire.DirBlock}
    {payload : List ModuleWire.PayloadRec} {σ : Model.ASection} {ν : Nat → Model.Name}
    (decoded : Model.decodeBlocks names levels terms dir payload = some σ.blocks)
    (relocated : ∀ (b : Nat) (blk : ModuleWire.DirBlock), dir[b]? = some blk →
        let off := ((dir.take b).map (·.members.length)).sum
        ∀ (j : Nat) (dm : ModuleWire.DirMember) (disp : Model.Name),
          blk.members[j]? = some dm → Model.lookupSelf names dm.display = some disp →
          ((disp ∈ Model.fixedNames → ν (off + j) = disp) ∧
            (disp ∉ Model.fixedNames → ν (off + j) ∉ Model.fixedNames)) ∧
          ∀ p, dm.parent = some p → p < j ∧
            ∃ (pm : ModuleWire.DirMember) (pdisp : Model.Name) (suffix : String),
              blk.members[p]? = some pm ∧ Model.lookupSelf names pm.display = some pdisp ∧
              disp = .str pdisp suffix ∧ ν (off + j) = .str (ν (off + p)) suffix) :
    Model.FixedPreserving σ ν ∧ Model.RecSuffixPreserving σ ν := by
  obtain ⟨pairs, _, read⟩ := replayDecodedBlockRows decoded
  have offset : ∀ b, σ.blockOffset b = ((dir.take b).map (·.members.length)).sum :=
    replayPairedRows pairs
  constructor
  · intro i inside
    obtain ⟨b, block, j, atBlock, atRow, split⟩ := Model.flatten_getElem_split σ.blocks i inside
    obtain ⟨wireBlock, atWire, _⟩ := replayPairedBlock pairs atBlock
    obtain ⟨dm, pl, atDm, _, hRow⟩ := read b wireBlock block atWire atBlock j _ atRow
    have fixed := (relocated b wireBlock atWire j dm _ atDm (replayDecodeRowDirectory hRow).1).1
    have atOffset : ((dir.take b).map (·.members.length)).sum + j = i := by
      rw [← offset]
      exact split
    rw [atOffset] at fixed
    exact fixed
  · intro b block atBlock off j r atRow p parent
    obtain ⟨wireBlock, atWire, _⟩ := replayPairedBlock pairs atBlock
    obtain ⟨dm, pl, atDm, _, hRow⟩ := read b wireBlock block atWire atBlock j r atRow
    obtain ⟨nameAt, parentAt⟩ := replayDecodeRowDirectory hRow
    obtain ⟨earlier, pm, pd, suffix, atParent, pdAt, chain, nameEq⟩ :=
      (relocated b wireBlock atWire j dm r.display atDm nameAt).2 p (parentAt.trans parent)
    have pLt : p < block.length := earlier.trans (List.getElem?_eq_some_iff.mp atRow).1
    let pr := block[p]'pLt
    have prAt : block[p]? = some pr := List.getElem?_eq_getElem pLt
    obtain ⟨pm', pl', atParent', _, hParent⟩ := read b wireBlock block atWire atBlock p pr prAt
    cases Option.some.inj (atParent.symm.trans atParent')
    have displayEq := Option.some.inj (pdAt.symm.trans (replayDecodeRowDirectory hParent).1)
    exact ⟨earlier, pr, suffix, prAt, by simpa only [displayEq] using chain,
      by simpa only [← offset, off] using nameEq⟩
/-- Instantiate the wire groups in row-offset order. -/
private def replayRowGroups (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name) :
    List (List Model.SRow) → Nat → List (List Model.Row)
  | [], _ => []
  | first :: rest, off =>
    ((first.zipIdx off).map fun (r, i) => r.inst ν deps i) ::
      replayRowGroups ν deps rest (off + first.length)

private theorem replayRowGroups_flatten (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name) :
    ∀ blocks off, (replayRowGroups ν deps blocks off).flatten =
      (blocks.flatten.zipIdx off).map fun (r, i) => r.inst ν deps i := by
  intro blocks
  induction blocks with
  | nil => intro off; rfl
  | cons first rest ih =>
    intro off
    simp only [replayRowGroups, List.flatten_cons, ih, List.zipIdx_append, List.map_append]

private theorem replayRowGroups_lengths (ν : Nat → Model.Name) (deps : Nat → Nat → Model.Name) :
    ∀ blocks off, (replayRowGroups ν deps blocks off).map List.length = blocks.map List.length := by
  intro blocks
  induction blocks with
  | nil => intro off; rfl
  | cons first rest ih =>
    intro off
    simp only [replayRowGroups, List.map_cons, List.length_map, List.length_zipIdx, ih]

private theorem replayRowGroups_inst (σ : Model.ASection) (ν : Nat → Model.Name)
    (deps : Nat → Nat → Model.Name) :
    (replayRowGroups ν deps σ.blocks 0).flatten = σ.inst ν deps := by
  rw [replayRowGroups_flatten]
  unfold Model.ASection.inst Model.ASection.rowCount Model.ASection.flatRows
  apply List.ext_getElem
  · simp
  · intro i lhs rhs
    simp

private theorem declarationReadQuotientGroup {block input group start index reader declarations tail}
    (trace : DeclarationReads block input group start index reader declarations tail)
    {row : env.Decl} (member : row ∈ declarations) {tag : String} (kind : row.kind = .Quot tag) :
    group = .Single := by
  induction trace with
  | nil => simp at member
  | cons read _ ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact (replayed_quotient_row_shape read kind).1
    · exact ih earlier

private theorem replaySingletonQuotient {cfg : limits.Config} {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {arows : parse.artifact.arena.Rows} {directory : parse.artifact.decls.Directory}
    {ordinal : U32} {index size : Usize} {input endInput : parse.Input}
    {reader after endReader : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {decoded : List env.Decl}
    (groups : ∀ (b : Usize) (sz : Usize), directory.groups.val[b.val]? = some .Single →
      directory.sizes.val[b.val]? = some sz → sz.val = 1)
    {b : Usize}
    (groupAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice parse.artifact.decls.Group)
      directory.groups b = .ok group)
    (sizeAt : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize)
      directory.sizes b = .ok size)
    (count : decoded.length = size.val)
    (read : DeclarationReads ⟨imports, arows, needs, directory, ordinal⟩
      input group index 0#usize reader decoded after)
    (call : readBlockAt cfg ⟨imports, arows, needs, directory, ordinal⟩
      input reader group size index = .ok (.Ok (), endInput, endReader))
    {row : env.Decl} {tag : String} (member : row ∈ decoded) (kind : row.kind = .Quot tag) :
    ∃ display checked,
      decoded = [row] ∧ directory.display.val[index.val]? = some display ∧
      quotientReplayedAt cfg input row display = .ok (.Ok (), checked) := by
  have singleGroup := declarationReadQuotientGroup read member kind
  subst group
  have singleSize : size = 1#usize := UScalar.eq_of_val_eq
    (groups b size (vector_index_at groupAt) (vector_index_at sizeAt))
  subst size
  obtain ⟨sole, singleton⟩ := List.length_eq_one_iff.mp count
  have found : row = sole := by simpa only [singleton, List.mem_singleton] using member
  rw [← found] at singleton
  rw [singleton] at read
  obtain ⟨actual, checked, _, _, display, actualRead, displayAt, checkedAt, _, _⟩ := single_block_calls call
  cases read with
  | cons read rest =>
    rw [usize_wrapping_add_zero] at read
    have same := congrArg Prod.fst (Result.ok_injective (actualRead.symm.trans read))
    have named := core.result.Result.Ok.inj same
    subst actual
    exact ⟨display, checked, singleton, vector_index_at displayAt, (checkedAt tag kind).2.2.2⟩

/-- At the opening checkpoint, the imported module owns no existing row. -/
theorem OpenImportInv.owner_ne {k₀ k : Model.KM} {M : Model.ModuleArg}
    (inv : OpenImportInv k₀ k M) (n : Model.Name) : k.ownerOf n ≠ some M.index := by
  obtain ⟨prior, _, view, _, _, notInstalled, _, rfl⟩ := inv
  unfold Model.KM.ownerOf
  intro found
  obtain ⟨e, read, owner⟩ := Option.bind_eq_some_iff.mp found
  have present := List.mem_of_find?_eq_some read
  obtain ⟨before, mem, rfl⟩ := List.mem_map.mp present
  change before.owner = some M.index at owner
  rcases prior.ownersClosed before mem M.index owner with artifact | active
  · rw [notInstalled] at artifact
    cases artifact
  · rw [view] at active
    cases active

/-- The selected module's ordinal cannot already own an installed row at replay entry. -/
private theorem replayOldOwnerDifferent {s : parse.Input} {k₀ k : Model.KM} {M : Model.ModuleArg}
    {rows : U32 → Option env.Decl} {key : U32} {d : env.Decl}
    (inv : OpenImportInv k₀ k M) (views : RepViews s k rows) (old : rows key = some d) :
    storage.packed.OwnerMap.owner s.views.owners key ≠ .ok s.views.current := by
  intro eq
  obtain ⟨r, _, denoted⟩ := views.effectiveBackward key d old
  obtain ⟨owner, read, _, model⟩ := views.ownersMatch.2 key d r old denoted
  have view : k.view = some ⟨M.index, Model.closureOf k₀ M, false⟩ := by
    rw [inv.2.2.2.2.2.2.2]
  obtain ⟨ordinal, idx, active, sameId, indexAt, _⟩ := views.viewMatch.2.2.1 _ view
  have ownerEq := Result.ok_injective (read.symm.trans (eq.trans (congrArg Result.ok active)))
  obtain ⟨oldIdx, oldAt, modelOwner⟩ := model ordinal ownerEq
  have idxEq := ((views.registryMatch.2.2.2.2.2.2.1 oldIdx idx ordinal ordinal oldAt indexAt).1.mp rfl)
  exact inv.owner_ne r.name (by simpa only [idxEq, sameId] using modelOwner)

private theorem register_owner_entry_outside {views next : parse.views.ModuleViews}
    {key display n : U32} {ev : env.Environment} {flag : Bool}
    (other : key ≠ n) (run : views.register n display ev = .ok (flag, next)) :
    storage.packed.OwnerMap.lookup_entry next.owners key = storage.packed.OwnerMap.lookup_entry views.owners key := by
  unfold parse.views.ModuleViews.register at run
  cases current : views.current with
  | none =>
    simp only [current] at run
    cases Result.ok_injective run
    rfl
  | some _ =>
    simp only [current, lift, bind_ok] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
    obtain ⟨owners, inserted, run⟩ := bind_eq_ok run
    have read := owner_entry_insert inserted key
    rw [ite_eq_right other] at read
    unwind run
    all_goals
      cases Result.ok_injective run
      rw [read]

/-- A registration leaves owner entries at all other keys intact. -/
theorem registration_owner_entry_outside {before after : parse.views.ModuleViews} {keys : List U32}
    (register : OwnerRegistrations keys before after) {key : U32} (old : key ∉ keys) :
    storage.packed.OwnerMap.lookup_entry after.owners key = storage.packed.OwnerMap.lookup_entry before.owners key := by
  induction register with
  | nil => rfl
  | cons added _ ih =>
    simp only [List.mem_cons, not_or] at old
    exact (ih old.2).trans (register_owner_entry_outside old.1 added)

private theorem replayOwnerUnchanged {before after : parse.views.ModuleViews} {keys : List U32}
    (register : OwnerRegistrations keys before after) {key : U32} (old : key ∉ keys) :
    storage.packed.OwnerMap.owner after.owners key = storage.packed.OwnerMap.owner before.owners key := by
  unfold storage.packed.OwnerMap.owner
  rw [registration_owner_entry_outside register old]

private def replayExportQuotKind : Model.QuotKind → Metalean.Export.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

private theorem checkedReplayQuotientTag {tag : String} {kind spelling : Str} {q : Model.QuotKind}
    (encoded : StdModel.strOfString tag = .ok kind) (parsed : quotKindOfStr? tag = some q)
    (accepted : quotient.primitive_name kind = .ok (.Ok spelling)) :
    spelling = toStr (quotientDisplayText (replayExportQuotKind q)) ∧ (q ≠ .type → kind ≠ toStr "type") := by
  have tagOf : ∀ {txt : String}, txt.length ≤ 1000 → kind = toStr txt → tag = txt := by
    intro txt short textEq
    exact strOfString_inj (lit_fits txt short) (textEq ▸ encoded) (strOfString_toStr (lit_fits txt short))
  rcases primitive_name_text accepted with ⟨onType, display⟩ | ⟨onCtor, display⟩ |
      ⟨onLift, display⟩ | ⟨onInd, display⟩
  · have parsed' : some .type = some q := by
      rw [tagOf (by decide) onType] at parsed
      exact parsed
    have same := (Option.some.inj parsed').symm
    subst q
    exact ⟨display, fun falseTag => (falseTag rfl).elim⟩
  · have parsed' : some .ctor = some q := by
      rw [tagOf (by decide) onCtor] at parsed
      exact parsed
    have same := (Option.some.inj parsed').symm
    subst q
    refine ⟨display, fun _ same => ?_⟩
    have bad := congrArg strToUTF8? (onCtor.symm.trans same)
    rw [quotient_wire_strings.1, quotient_wire_strings.2.1] at bad
    exact (show ("type" : String) ≠ "ctor" by decide) (Option.some.inj bad.symm)
  · have parsed' : some .lift = some q := by
      rw [tagOf (by decide) onLift] at parsed
      exact parsed
    have same := (Option.some.inj parsed').symm
    subst q
    refine ⟨display, fun _ same => ?_⟩
    have bad := congrArg strToUTF8? (onLift.symm.trans same)
    rw [quotient_wire_strings.1, quotient_wire_strings.2.2.1] at bad
    exact (show ("type" : String) ≠ "lift" by decide) (Option.some.inj bad.symm)
  · have parsed' : some .ind = some q := by
      rw [tagOf (by decide) onInd] at parsed
      exact parsed
    have same := (Option.some.inj parsed').symm
    subst q
    refine ⟨display, fun _ same => ?_⟩
    have bad := congrArg strToUTF8? (onInd.symm.trans same)
    rw [quotient_wire_strings.1, quotient_wire_strings.2.2.2] at bad
    exact (show ("type" : String) ≠ "ind" by decide) (Option.some.inj bad.symm)

private theorem checkedReplayQuotient {cfg : limits.Config} {s checked : parse.Input} {rows : U32 → Option env.Decl}
    {d : env.Decl} {display : U32} {tag : String} {q : Model.QuotKind}
    (hp : RepPacked s rows) (rawKind : d.kind = .Quot tag) (code : quotKindOfStr? tag = some q)
    (addName : ∀ ev key, s.env.name (toStr "Quot.mk") = .ok (key, ev) → EnvRows ev rows)
    (call : quotientReplayedAt cfg s d display = .ok (.Ok (), checked)) :
    DenotesName s display (Model.quotName q) ∧
    (q ≠ .type → ∃ key row, rows key = some row ∧ row.kind = .Quot "type" ∧
      storage.packed.OwnerMap.owner s.views.owners key = .ok s.views.current) := by
  obtain ⟨actual, kind, spelling, quot, ev, mk, eq, tagEq, encoded, accepted, read,
    _, atMk, _, primitive, member⟩ := quotient_replayed_calls call
  have actualTag := env.Kind.Quot.inj (tagEq.symm.trans rawKind)
  subst actual
  obtain ⟨spelled, notType⟩ := checkedReplayQuotientTag encoded code accepted
  have dispCell := arenaCell_of_index read
  have idx : (UScalar.cast .Usize display).val = display.val := by scalar_tac
  rw [idx, spelled] at dispCell
  have named := quotient_display_denotes hp.keys.keys.tables (replayExportQuotKind q) dispCell
  refine ⟨?_, ?_⟩
  · cases q <;> exact named
  · intro memberKind
    have table : EnvRows ev rows := by
      rcases atMk with ⟨_, pre, named, _⟩ | ⟨_, _, rfl, _⟩
      · exact addName ev pre named
      · exact hp.envRows
    obtain ⟨raw, atRow, qtype, _, _⟩ := (quotient_primitive_prerequisites table primitive).1 (notType memberKind)
    have keep : checked.views = s.views := congrArg (·.views) (quotient_primitive_frame primitive)
    have own := (check_quotient_member_ok (member (notType memberKind))).1
    rw [keep] at own
    exact ⟨quot, raw, atRow, qtype, own⟩

private theorem recheckedInsertViews {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter input result, parse.Input.mutual_definitions_loop0_loop0 iter input names scope = .ok result →
      match result with
      | .inl out => out.views = input.views
      | .inr (_, out) => out.views = input.views := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter input result call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; rfl
  | some member =>
    obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
    have keeps : next.views = input.views := congrArg (·.views) (insert_decl_frame inserted).1
    cases status with
    | Err _ => cases Result.ok_injective call; exact keeps
    | Ok done =>
      cases done
      simp only [lift, bind_ok] at call
      have tail := ih _ _ _ call
      cases result <;> exact tail.trans keeps

private theorem recheckValidationViews {defs : alloc.vec.Vec (env.Decl × U32)} {names : alloc.vec.Vec U32}
    {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ input iter result, parse.Input.mutual_definitions_loop0 input defs names scope iter = .ok result →
      match result with
      | .inr out => out.views = input.views
      | .inl (status, out) => status = .Ok () → out.views = input.views := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih input iter result call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨step, checked, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨iter, _, checked⟩ := bind_eq_ok checked
    obtain ⟨inserted, write, checked⟩ := bind_eq_ok checked
    have view := recheckedInsertViews iter input inserted write
    cases inserted with
    | inr stopped =>
      obtain ⟨_, _⟩ := stopped
      cases Result.ok_injective checked
      cases Result.ok_injective call
      exact fun _ => view
    | inl out =>
      cases Result.ok_injective checked
      cases Result.ok_injective call
      exact view
  | some member =>
    rcases member with ⟨row, term⟩
    cases step with
    | inl rejected =>
      obtain ⟨status, out⟩ := rejected
      simp only at call
      cases Result.ok_injective call
      intro success
      rw [success] at checked
      unwind checked using [check_uninterpreted_expr_install_core]
      all_goals cases Result.ok_injective checked
    | inr selected =>
      cases selected with
      | inr _ =>
        unwind checked
        all_goals cases Result.ok_injective checked
      | inl next =>
        obtain ⟨state, ds, ns, sc, it⟩ := next
        have same : state.views = input.views ∧ ds = defs ∧ ns = names ∧ sc = scope ∧ it = rest := by
          unwind checked using [check_uninterpreted_expr_install_core]
          all_goals (cases Result.ok_injective checked)
          have frame : InputInstallCoreEq _ input := InputInstallCoreEq.trans ‹_› ‹_›
          exact ⟨frame.2.2.2.2.2.2.2.1, rfl, rfl, rfl, rfl⟩
        obtain ⟨view, defsEq, namesEq, scopeEq, iterEq⟩ := same
        simp only [defsEq, namesEq, scopeEq, iterEq] at call
        have after := ih state rest result call
        cases result with
        | inl pair => exact fun valid => (after valid).trans view
        | inr _ => exact after.trans view

private theorem recheckViews {s s' : parse.Input} {defs : alloc.vec.Vec (env.Decl × U32)}
    (call : s.mutual_definitions defs = .ok (.Ok (), s')) : s'.views = s.views := by
  unfold parse.Input.mutual_definitions at call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
  · iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨it, _, call⟩ := bind_eq_ok call
    obtain ⟨returned, validated, call⟩ := bind_eq_ok call
    have view := recheckValidationViews s it returned validated
    cases returned with
    | inr out => cases Result.ok_injective call; exact view
    | inl stopped => rcases stopped with ⟨_, _⟩; cases Result.ok_injective call; exact view rfl

private theorem replayPublicationOwners {s s' : parse.Input} {group : parse.artifact.decls.Group}
    {raw : alloc.vec.Vec env.Decl} {rd rd' : parse.artifact.wire.Reader} {start : Usize}
    (trace : BlockPublication s s' group raw rd rd' start) :
    OwnerRegistrations (raw.val.map env.Decl.name) s.views s'.views := by
  cases trace with
  | rechecked _ _ _ check _ _ regs _ _ =>
    rw [recheckViews check] at regs
    exact regs
  | inserted _ _ kept _ _ _ regs _ =>
    rw [kept] at regs
    exact regs
private def ReplayQuotientEvidence (s : parse.Input) (rows : U32 → Option env.Decl)
    (arows : parse.artifact.arena.Rows) (dir : parse.artifact.decls.Directory) (raw : env.Decl) : Prop :=
  ∀ tag q, raw.kind = .Quot tag → quotKindOfStr? tag = some q →
    ∃ (i : Nat) (display : U32),
      arows.declarations.val[i]? = some raw.name ∧ dir.display.val[i]? = some display ∧
      DenotesName s display (Model.quotName q) ∧
      (q ≠ .type → ∃ key former, key ∈ arows.declarations.val ∧ rows key = some former ∧
        former.kind = .Quot "type")

private theorem replayBlockPublicationPacked {cfg : limits.Config} {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {arows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {needs : Slice parse.artifact.arena.Needs} {dir : parse.artifact.decls.Directory}
    (hp : RepPacked s rows) (bounds : BlockHandleBounds s arows imports)
    {reader after tail : parse.artifact.wire.Reader} {ord : U32} {size index : Usize}
    {group : parse.artifact.decls.Group} {raw : List env.Decl} {complete : alloc.vec.Vec env.Decl}
    (trace : DeclarationReads ⟨imports, arows, needs, dir, ord⟩ s group index 0#usize reader raw after)
    (members : complete.val = raw)
    (call : readBlockLoop0At cfg ⟨imports, arows, needs, dir, ord⟩ ord
        s after group size index complete size = .ok (.Ok (), s', tail)) :
    BlockFinishFrame s rows raw (.Ok ()) s' := by
  have wellFormed := packedDecodedBlock hp.terms.phys bounds trace
  have ready : ∀ d ∈ complete.val, PackedDeclOK s d := by rwa [members]
  have frame := finishBlockPacked hp ready
    (fun row _ _ _ mem checked => by
      obtain ⟨grow, phys, _⟩ := replayQuotientPacked hp (ready row mem) replayQuotientPrimitivePacked checked
      exact ⟨grow, phys, fun d mem => (ready d mem).mono hp phys grow⟩) call
  rwa [members] at frame

private theorem auditReplayQuotients {cfgAt : Std.Usize → limits.Config} {arows : parse.artifact.arena.Rows}
    {dir : parse.artifact.decls.Directory} {imports : Slice parse.artifact.InstalledRows}
    {needs : Slice parse.artifact.arena.Needs} {original : U32 → Option env.Decl}
    (groups : ∀ (b sz : Usize), dir.groups.val[b.val]? = some .Single →
      dir.sizes.val[b.val]? = some sz → sz.val = 1)
    (vacant : ∀ key ∈ arows.declarations.val, original key = none) :
    ∀ {index block input reader decoded output tail},
      PayloadBlocksRead cfgAt imports needs arows dir index block input reader decoded output tail →
      index.val + ((dir.sizes.val.drop block.val).map (·.val)).sum ≤ arows.declarations.val.length →
      ∀ {rows : U32 → Option env.Decl}, RepPacked input rows → BlockHandleBounds input arows imports →
      (∀ key raw, rows key = some raw → original key = some raw ∨ key ∈ arows.declarations.val) →
      (∀ key raw, original key = some raw →
        storage.packed.OwnerMap.owner input.views.owners key ≠ .ok input.views.current) →
      ∃ post, ArenasExtend input output ∧ RepPacked output post ∧
        (∀ key raw, rows key = some raw → post key = some raw) ∧
        (∀ raw ∈ decoded.flatten, post raw.name = some raw) ∧
        (∀ raw ∈ decoded.flatten, ReplayQuotientEvidence output post arows dir raw) := by
  intro index block input reader decoded output tail trace
  induction trace with
  | nil =>
    intro _ rows hp _ _ _
    exact ⟨rows, ArenasExtend.refl _, hp, fun _ _ h => h, by simp, by simp⟩
  | @cons index block input reader group size ordinal decoded after complete next middle rest out tail
      groupAt sizeAt _ count read completeAt publication call following ih =>
    intro fits rows hp bounds origins oldOwners
    have selected := vector_index_at sizeAt
    obtain ⟨inside, hit⟩ := List.getElem?_eq_some_iff.mp selected
    have stepIndex : (index.wrapping_add size).val = index.val + size.val := by
      apply Leap.Refinement.Models.usize_wrapping_add_val
      rw [List.drop_eq_getElem_cons inside, hit, List.map_cons, List.sum_cons] at fits
      have capacity : arows.declarations.val.length ≤ Usize.max := arows.declarations.property
      omega
    have stepBlock := Leap.Refinement.Models.usize_wrapping_succ_val block inside dir.sizes.slice.property
    rw [List.drop_eq_getElem_cons inside, hit, List.map_cons, List.sum_cons] at fits
    have fitsTail : (index.wrapping_add size).val +
        ((dir.sizes.val.drop (block.wrapping_add 1#usize).val).map (·.val)).sum ≤ arows.declarations.val.length := by
      rw [stepIndex, stepBlock]; omega
    have named {raw : env.Decl} (present : raw ∈ decoded) :
        ∃ j, j < size.val ∧ arows.declarations.val[index.val + j]? = some raw.name := by
      obtain ⟨j, atRow⟩ := List.mem_iff_getElem?.mp present
      have jLt := (List.getElem?_eq_some_iff.mp atRow).1
      have inBounds : index.val + (0#usize).val + j < Usize.max := by
        have capacity : arows.declarations.val.length ≤ Usize.max := arows.declarations.property
        simp only [count] at jLt
        have zero : (0#usize).val = 0 := rfl
        omega
      have located := DeclarationReads.key_at read atRow inBounds
      refine ⟨j, count ▸ jLt, ?_⟩
      simpa only [show (0#usize).val = 0 from rfl, Nat.add_zero] using located
    obtain ⟨headRows, firstGrow, firstRep, keepsHead, fromHead, installed⟩ :=
      (replayBlockPublicationPacked hp bounds read completeAt publication).rows
    have newOrigins : ∀ key raw, headRows key = some raw → original key = some raw ∨ key ∈ arows.declarations.val := by
      intro key raw h
      rcases fromHead key raw h with old | ⟨mem, rfl⟩
      · exact origins key raw old
      · obtain ⟨_, _, atKey⟩ := named mem
        exact .inr (List.mem_of_getElem? atKey)
    obtain ⟨_, published⟩ := block_publication_calls publication
    have registration := replayPublicationOwners published
    rw [completeAt] at registration
    have current : next.views.current = input.views.current :=
      congrArg (fun p => p.2.1) registration.viewFields.1
    have keptOwners : ∀ key raw, original key = some raw →
        storage.packed.OwnerMap.owner next.views.owners key ≠ .ok next.views.current := by
      intro key raw old
      have different : key ∉ decoded.map env.Decl.name := by
        intro mem
        obtain ⟨d, row, rfl⟩ := List.mem_map.mp mem
        obtain ⟨_, _, atKey⟩ := named row
        have absent := vacant _ (List.mem_of_getElem? atKey)
        rw [old] at absent
        cases absent
      rw [replayOwnerUnchanged registration different, current]
      exact oldOwners key raw old
    obtain ⟨post, tailGrow, tailRep, keepsTail, installedTail, auditsTail⟩ :=
      ih fitsTail firstRep (bounds.mono hp firstRep firstGrow) newOrigins keptOwners
    refine ⟨post, firstGrow.trans tailGrow, tailRep,
      fun key d found => keepsTail key d (keepsHead key d found), ?_, ?_⟩
    · intro raw mem
      rcases List.mem_append.mp mem with head | later
      · exact keepsTail _ raw (installed rfl raw head)
      · exact installedTail raw later
    · intro raw mem
      rcases List.mem_append.mp mem with head | later
      · intro tag q kind code
        obtain ⟨display, checked, solo, shown, checkedCall⟩ :=
          replaySingletonQuotient groups groupAt sizeAt count read call head kind
        obtain ⟨j, jLt, found⟩ := named head
        have j0 : j = 0 := by rw [← count, solo, List.length_singleton] at jLt; omega
        subst j
        have ⟨den, family⟩ := checkedReplayQuotient hp kind code (fun ev key h => (replayQuotMkNamePacked hp h).2.envRows) checkedCall
        refine ⟨index.val, display, by simpa only [Nat.add_zero] using found,
          shown, den.mono (firstGrow.trans tailGrow), ?_⟩
        intro member
        obtain ⟨key, former, actual, label, owner⟩ := family member
        rcases origins key former actual with old | added
        · exact (oldOwners key former old owner).elim
        · exact ⟨key, former, added, keepsTail key former (keepsHead key former actual), label⟩
      · exact auditsTail raw later


/-- The reader witness retains each block's wire rows in order. Writer certification supplies
its source declaration when transferring `Realized` to the installed entries. -/
private def replayWireEntries (owner : Model.ModIdx) (groups : List (List Model.Row)) : List Model.MEntry :=
  groups.map fun rows => ⟨⟨.mutualDefs [] .safe, rows, true, []⟩, some owner, true⟩

private theorem replayWireEntries_groups (owner : Model.ModIdx) (groups : List (List Model.Row)) :
    (replayWireEntries owner groups).map (·.wireRows) = groups := by
  induction groups with
  | nil => rfl
  | cons _ _ ih =>
    simp only [replayWireEntries, List.map_cons, Model.MEntry.wireRows, Model.wireRows, List.cons.injEq, true_and] at *
    exact ih

private theorem replayWireEntries_flags {owner : Model.ModIdx} {groups : List (List Model.Row)}
    {entry : Model.MEntry} (found : entry ∈ replayWireEntries owner groups) :
    entry.checked = true ∧ entry.owner = some owner ∧ entry.imported = true := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp found
  exact ⟨rfl, rfl, rfl⟩

private theorem replayInstRow {σ : Model.ASection} {ν : Nat → Model.Name}
    {deps : Nat → Nat → Model.Name} {row : Model.Row} (mem : row ∈ σ.inst ν deps) :
    ∃ (i : Nat) (inside : i < σ.rowCount), row = (σ.flatRows[i]'inside).inst ν deps i := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨i.val, i.isLt, rfl⟩

private theorem replayInstName {σ : Model.ASection} {ν : Nat → Model.Name}
    {deps : Nat → Nat → Model.Name} {row : Model.Row} (mem : row ∈ σ.inst ν deps)
    (valid : ∀ i, i < σ.rowCount → ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn (ν i)) :
    ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn row.name := by
  obtain ⟨i, inside, rfl⟩ := replayInstRow mem
  exact valid _ inside
private theorem replayInstNamesNodup {σ : Model.ASection} {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    (inj : ∀ i j, i < σ.rowCount → j < σ.rowCount → ν i = ν j → i = j) :
    ((σ.inst ν deps).map (·.name)).Nodup := by
  have function : Function.Injective (fun i : Fin σ.rowCount => ν i.val) :=
    fun i j same => Fin.ext (inj i.val j.val i.isLt j.isLt same)
  simpa only [Model.ASection.inst, List.map_map, Function.comp_def, Model.SRow.inst] using
    (List.nodup_finRange σ.rowCount).map function

private theorem replayQuotientsUnique {k₀ k : Model.KM} {M : Model.ModuleArg}
    {σ : Model.ASection} {ν : Nat → Model.Name} {new : List Model.MEntry}
    (inv : OpenImportInv k₀ k M)
    (layout : new.flatMap (·.wireRows) = σ.inst ν (Model.depRowOf k σ))
    (layoutRows : new.map (·.rows) = new.map (·.wireRows))
    (names : ((σ.inst ν (Model.depRowOf k σ)).map (·.name)).Nodup)
    (fresh : ∀ i, i < σ.rowCount → Model.FreshName k.toK.entries (ν i))
    (canonical : ∀ r ∈ σ.inst ν (Model.depRowOf k σ), ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → r.name = Model.quotName qk ∧ fam = `Quot)
    (family : ∀ r ∈ σ.inst ν (Model.depRowOf k σ), ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → qk ≠ .type → ∃ j < σ.rowCount, ν j = `Quot) :
    ∀ i e, new[i]? = some e → ∀ r ∈ e.rows, ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → qk ≠ .type →
        ¬ ∃ old ∈ Model.logical (k.toK.entries ++ (new.take i).map (·.toEntry)),
          ∃ eq', old.kind = .quotient qk fam eq' := by
  have rows : new.flatMap (·.rows) = σ.inst ν (Model.depRowOf k σ) := by
    rw [List.flatMap_def, layoutRows, ← List.flatMap_def, layout]
  have allNames : ((new.flatMap (·.rows)).map (·.name)).Nodup := by rw [rows]; exact names
  intro i e found r member qk fam eqName kind memberKind
  have inWire : r ∈ σ.inst ν (Model.depRowOf k σ) := by
    rw [← rows]
    exact List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? found, member⟩
  obtain ⟨named, rfl⟩ := canonical r inWire qk fam eqName kind
  rintro ⟨old, earlier, anotherEq, oldKind⟩
  rw [Model.logical_append, List.mem_append] at earlier
  rcases earlier with previous | sameSection
  · obtain ⟨j, inRange, root⟩ := family r inWire qk `Quot eqName kind memberKind
    have known : k.toK.entries = k₀.flushed.toK.entries := by
      simp only [inv.2.2.2.2.2.2.2, Model.KM.toK]
    have used := (List.mem_filter.mp previous).1
    change old ∈ Model.allRows k.toK.entries at used
    rw [known, Model.allRows_toK] at used
    obtain ⟨before, mem, row⟩ := List.mem_flatMap.mp used
    obtain ⟨j₀, atOld⟩ := List.mem_iff_getElem?.mp mem
    have invariant := Model.KM.inv_flushed inv.1 inv.2.2.2.2.2.2.1
    obtain ⟨⟨owner, ownerAt, raw, rawAt, rawName, _, _⟩, _⟩ :=
      invariant.quotUnique j₀ before atOld old row qk `Quot anotherEq oldKind memberKind
    have incl : raw ∈ Model.allRows k.toK.entries := by
      rw [known, Model.allRows_toK]
      exact List.mem_flatMap.mpr ⟨owner, ownerAt, rawAt⟩
    exact (fresh j inRange).2.1 (List.mem_map.mpr ⟨raw, incl, rawName.trans root.symm⟩)
  · have used := (List.mem_filter.mp sameSection).1
    obtain ⟨entry, present, key⟩ := List.mem_flatMap.mp used
    obtain ⟨pre, before, rfl⟩ := List.mem_map.mp present
    have oldWire : old ∈ σ.inst ν (Model.depRowOf k σ) := by
      rw [← rows]
      exact List.mem_flatMap.mpr ⟨pre, (List.take_prefix i new).sublist.subset before, key⟩
    have oldName := (canonical old oldWire qk `Quot anotherEq oldKind).1
    have earlierRows := (List.take_prefix (i + 1) new).sublist
    have specific := allNames.sublist (earlierRows.flatMap (·.rows) |>.map (·.name))
    rw [List.take_add_one, found, Option.toList_some, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append] at specific
    exact (List.nodup_append.mp specific).2.2 old.name
      (List.mem_map.mpr ⟨old, List.mem_flatMap.mpr ⟨pre, before, key⟩, rfl⟩) r.name
      (List.mem_map.mpr ⟨r, member, rfl⟩) (oldName.trans named.symm)


private theorem replayInstQuotKind {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name}
    {i : Nat} {row : Model.SRow} {q : Model.QuotKind} {fam eqName : Model.Name}
    (h : (row.inst ν deps i).kind = .quotient q fam eqName) :
    row.kind = .quotient q ∧ fam = `Quot ∧ eqName = `Eq := by
  cases kind : row.kind <;> simp [Model.SRow.inst, Model.SKind.inst, kind] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl⟩

private theorem denotedReplayQuotKind {s : parse.Input} {raw : env.Decl} {row : Model.Row}
    {q : Model.QuotKind} {fam eqName : Model.Name}
    (denoted : DenotesRow s raw row) (h : row.kind = .quotient q fam eqName) :
    ∃ tag, raw.kind = .Quot tag ∧ quotKindOfStr? tag = some q := by
  have kind := denoted.kind
  rw [h] at kind
  cases rawKind : raw.kind <;> simp [DenotesKind, rawKind] at kind
  exact ⟨_, rfl, kind⟩

private theorem replayDenotedQuotType {s : parse.Input} {raw : env.Decl} {row : Model.SRow}
    {ν : Nat → Model.Name} {deps : Nat → Nat → Model.Name} {i : Nat}
    (denoted : DenotesRow s raw (row.inst ν deps i)) (h : raw.kind = .Quot "type") :
    row.kind = .quotient .type := by
  have kind := denoted.kind
  rw [h] at kind
  cases rowKind : row.kind <;> simp [Model.SRow.inst, Model.SKind.inst, rowKind, DenotesKind, quotKindOfStr?] at kind
  simp only [kind]

private theorem replayQuotNameFixed (q : Model.QuotKind) : Model.quotName q ∈ Model.fixedNames := by
  cases q <;> decide

/-- Successful replay supplies the installed wire rows and the evidence used to pack their
artifact tables at publication. -/
theorem import_replay_sim_with_tables {cfgAt : Std.Usize → limits.Config} {s s' : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {arows : parse.artifact.arena.Rows}
    {addrs : alloc.vec.Vec (Array Std.U8 32#usize × U32)}
    {σ : Model.ASection} {manifestPrefix : List UInt8}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hidx : UInt32.ofNat rawMod.index.val = M.index)
    (htool : MultiProcess.digestOfArray rawMod.toolchain = M.toolchain)
    (henc : Model.Encodes σ (manifestPrefix ++ MultiProcess.bytesOfU8List rd.remaining.val))
    (hpre : ∃ hd,
      ModuleWire.readManifestPrefix (manifestPrefix ++ MultiProcess.bytesOfU8List rd.remaining.val) =
        some (hd, MultiProcess.bytesOfU8List rd.remaining.val) ∧
      hd.name = M.name ∧ hd.toolchain = M.toolchain ∧
      List.Forall₂
        (fun imp pair =>
          ∃ art, k.artifactOf imp.1 = some art ∧
            art.name = pair.1 ∧ art.hash = pair.2 ∧ art.hash = imp.2 ∧
            art.toolchain = M.toolchain)
        M.imports hd.direct)
    (hprov : MultiProcess.provenanceOfRaw prov = σ.provenance)
    (hcall : replayAt cfgAt s rd rawMod prov = .ok (.Ok (arows, addrs), s')) :
    ArenasExtend s s' ∧
    ∃ (ν : Nat → Model.Name) (new : List Model.MEntry) (rows' : U32 → Option env.Decl),
      RepPacked s' rows' ∧
      (∀ h raw, g.rows h = some raw → rows' h = some raw) ∧
      (∀ h raw, rows' h = some raw → g.rows h = some raw ∨ h ∈ arows.declarations.val) ∧
      Model.RefsInstalled k M σ ∧ Model.Realized k M σ ν new ∧
      (∀ e ∈ new, ∀ r ∈ e.rows, ∀ fn ∈ Model.fixedNames, ¬ Model.IsCopyOf fn r.name) ∧
      (∀ e ∈ new, ∀ r ∈ e.rows,
        ∃ h d, DenotesName s' h r.name ∧ rows' h = some d ∧ DenotesRow s' d r) ∧
      arows.declarations.val.length = (new.flatMap (·.wireRows)).length ∧
      (∃ recs, ModuleWire.decodeSection (manifestPrefix ++ MultiProcess.bytesOfU8List rd.remaining.val) = some recs ∧
        ∀ b blk, recs.directory[b]? = some blk →
          BlockAddressesAt addrs.val ((recs.directory.take b).map (·.members.length)).sum blk) ∧
      addrs.val.length = arows.declarations.val.length ∧
      (∀ i h, arows.declarations.val[i]? = some h →
        DenotesName s' h (ν i) ∧ (rows' h).isSome) ∧
      ReplayIdentityMatches s' rows' arows.declarations.val σ ν (Model.depRowOf k σ) ∧
      (∀ h ∈ arows.names.val, h.val < arenaLen s'.env.names) ∧
      (∀ h ∈ arows.declarations.val, h.val < arenaLen s'.env.names) ∧
      LocalUniversesOK s'.t.u.levels arows ∧
      (∀ r ∈ new.flatMap (·.wireRows), ∀ q fam eq, r.kind = .quotient q fam eq → r.name = Model.quotName q) ∧
      ∃ (observed : ReplayBinds s s' rd rawMod prov arows addrs),
        DirectoryDisplays s' observed.directory arows ∧
        ∀ r ∈ new.flatMap (·.wireRows),
          (Model.RowHasNatTree r → ∀ nm ∈ natLitNames, Spelled s'.env nm) ∧
          (Model.RowHasStrTree r → ∀ nm ∈ strLitNames, Spelled s'.env nm) := by
  obtain ⟨call⟩ := replay_binds hcall
  obtain ⟨manifest, parsedManifest, sameName, _, direct⟩ := hpre
  obtain ⟨records, decodedRecords, decodedSection⟩ := Option.bind_eq_some_iff.mp henc
  obtain ⟨nms, lvs, tms, decodedNames, decodedLevels, decodedTerms, decodedBlocks,
    readName, readTag, readDirect, readSparse⟩ := replayModelSections decodedSection
  obtain ⟨refsBytes, namesBytes, levelsBytes, dirBytes, termsBytes, endBytes,
    manifestFields, wireRefs, wireNames, wireLevels, wireDirectory, wireTerms, wirePayload,
    finalEmpty⟩ := replayWireSections parsedManifest decodedRecords
  obtain ⟨sparse, refsRead, sparseNodup, matched⟩ :=
    import_manifest_references_sim hrep hinv hidx htool call.readRefs
  obtain ⟨rfl, refsSuffix⟩ := Prod.mk.inj (Option.some.inj (refsRead.symm.trans wireRefs))
  rw [← readSparse] at matched sparseNodup
  have ⟨deps, importedNames, importedLevels⟩ := replayDependencyTables call hrep.views hinv matched
  have installed : Model.RefsInstalled k M σ := by
    have native : k.nativeNameOf M.index = some M.name := by
      rw [hinv.2.2.2.2.2.2.2]
      exact hinv.2.2.2.2.1
    have absent : k.artifactOf M.index = none := by
      rw [hinv.2.2.2.2.2.2.2]
      exact hinv.2.2.2.2.2.1
    refine ⟨by rw [readName, manifestFields]; exact sameName, native, absent, ?_, sparseNodup, ?_⟩
    · rw [readDirect, manifestFields]
      exact direct.imp (fun _ _ ⟨art, found, nm, hash, digest, tool⟩ =>
        ⟨art, found, nm, digest, digest.symm.trans hash, tool⟩)
    · intro pair mem
      obtain ⟨i, atPair⟩ := List.mem_iff_getElem?.mp mem
      have ⟨there, same⟩ := List.getElem?_eq_some_iff.mp atPair
      have inside : i < call.refs.val.length := by rw [matched.length_eq]; exact there
      obtain ⟨_, idx, art, _, _, closure, found, _, _, nm, hash, tool⟩ :=
        (List.forall₂_iff_get.mp matched).2 i inside there
      have sameGet : σ.referenced.get ⟨i, there⟩ = pair := same
      rw [sameGet] at nm hash
      exact ⟨idx, art, closure, found, nm, hash, tool⟩
  have tag : wireProvenanceOfRaw prov = manifest.tag := by
    have injective : Function.Injective Model.decodeProvenance := by
      intro a b eq
      cases a <;> cases b <;> simp [Model.decodeProvenance] at eq ⊢
    apply injective
    have physicalTag : Model.decodeProvenance (wireProvenanceOfRaw prov) = MultiProcess.provenanceOfRaw prov := by
      cases prov <;> rfl
    rw [physicalTag, hprov, readTag, manifestFields]
  have ⟨emptyNames, emptyLevels, emptyParams, emptyTerms, emptyDecls⟩ := replayDefaultRows call.init
  have tablesWire : (do
      let (ns, rest₁) ← ModuleWire.readVec 1 ModuleWire.readName (MultiProcess.bytesOfU8List call.refsTail.remaining.val)
      let (ls, rest₂) ← ModuleWire.readVec 1 ModuleWire.readLevel rest₁
      pure ((ns, ls), rest₂)) = some ((records.names, records.levels), levelsBytes) := by
    rw [refsSuffix]
    simp [wireNames, wireLevels]
  obtain ⟨growTables, hpTables, keepViews, viewsKept, declsKept, termsKept, tableTail, denNames, denLevels,
    nameBounds, levelBounds, localU⟩ :=
    import_read_tables_sim hrep.packed ⟨emptyNames, emptyLevels, emptyParams⟩ tablesWire
      decodedNames decodedLevels call.readTables
  obtain ⟨directoryBlocks, _, _, _, columns, _, _, directoryFrame⟩ := directory_placement call.readDirectory
  obtain ⟨growDir, hpDir, namesDir, levelsDir, flagsDir, termsDir, dirBlocks, dirWire,
    addrLayout, displaysLen, generatedLen, blocksLen, aritiesLen, groupsLen, sizesLen, sizes,
    addrLen, declsLen, declsNodup, declBounds, ν, denDecls, injective, noCopy, nonanon, relocate, directoryFixed⟩ :=
      readDirectoryWithNames hpTables (keepViews k hrep.views)
        (by rwa [declsKept]) denNames call.readDirectory
  rw [tag, tableTail] at dirWire
  obtain ⟨rfl, dirTail⟩ := Prod.mk.inj (Option.some.inj (dirWire.symm.trans wireDirectory))
  have denDirNames : List.Forall₂ (DenotesName call.afterDir) call.dirRows.names.val nms.toList := by
    rw [namesDir]
    exact denNames.imp (fun _ _ h => h.mono growDir)
  have denDirLevels : List.Forall₂ (DenotesLevel call.afterDir) call.dirRows.levels.val lvs.toList := by
    rw [levelsDir]
    exact denLevels.imp (fun _ _ h => h.mono growDir)
  have localDirU : LocalUniversesOK call.afterDir.t.u.levels call.dirRows := by
    rcases localU with ⟨len, rows⟩
    refine ⟨by rw [levelsDir, flagsDir]; exact len, ?_⟩
    intro i key flag found flagged
    rw [levelsDir] at found
    rw [flagsDir] at flagged
    exact (rows i key flag found flagged).mono growDir.2.2.2.1
      hpTables.terms.phys.levels hpDir.terms.phys.levels
  have priorGrowth := growTables.trans growDir
  have depNames : ∀ slot ir i h, call.imported.deref.val[slot]? = some ir →
      storage.packed.MappedArtifactRows.declaration ir i = .ok (some h) →
      DenotesName call.afterDir h (Model.depRowOf k σ slot i.val) :=
    fun slot ir i h found read => (deps slot ir i h
      (by simpa only [vec_deref_val] using found) read).1.mono priorGrowth
  have termWire : ModuleWire.readVec 1 ModuleWire.readTerm
      (MultiProcess.bytesOfU8List call.dirTail.remaining.val) = some (records.terms, termsBytes) := by
    rwa [dirTail]
  have noTerms : call.dirRows.terms.val = [] := by rwa [termsDir, termsKept]
  obtain ⟨growTerms, hpTerms, namesTerms, levelsTerms, flagsTerms, declsTerms, termTail,
    denTerms, termBounds⟩ := import_read_terms_sim (imported := call.imported.deref) (declBlocks := call.directory.blocks.deref)
      (declArities := call.directory.arities.deref) (s' := call.afterTerms) (arows' := arows)
      hpDir noTerms denDirLevels localDirU denDecls depNames termWire decodedTerms call.readTerms
  have growToTerms := priorGrowth.trans growTerms
  have growFromTables := growDir.trans growTerms
  have namesFromStart := arenaLen_le_of_extends hrep.packed.keys.keys.tables.1 hpTerms.keys.keys.tables.1
    growToTerms.2.2.2.2.1
  have namesFromTables := arenaLen_le_of_extends hpTables.keys.keys.tables.1 hpTerms.keys.keys.tables.1
    growFromTables.2.2.2.2.1
  have namesFromDir := arenaLen_le_of_extends hpDir.keys.keys.tables.1 hpTerms.keys.keys.tables.1
    growTerms.2.2.2.2.1
  have levelsFromStart := arenaLen_le_of_extends hrep.packed.terms.phys.levels.mem hpTerms.terms.phys.levels.mem
    growToTerms.2.2.2.1
  have levelsFromTables := arenaLen_le_of_extends hpTables.terms.phys.levels.mem hpTerms.terms.phys.levels.mem
    growFromTables.2.2.2.1
  have nameHandles : ∀ h ∈ arows.names.val, h.val < arenaLen call.afterTerms.env.names := by
    rw [namesTerms, namesDir]
    exact fun h mem => (nameBounds h mem).trans_le namesFromTables
  have declHandles : ∀ h ∈ arows.declarations.val, h.val < arenaLen call.afterTerms.env.names := by
    rw [declsTerms]
    exact fun h mem => (declBounds h mem).1.trans_le namesFromDir
  have levelHandles : ∀ h ∈ arows.levels.val, h.val < arenaLen call.afterTerms.t.u.levels := by
    rw [levelsTerms, levelsDir]
    exact fun h mem => (levelBounds h mem).trans_le levelsFromTables
  have hdirLen : call.directory.groups.val.length = call.directory.sizes.val.length ∧
      (call.directory.sizes.val.map (·.val)).sum = arows.declarations.val.length := by
    exact ⟨groupsLen.trans sizesLen.symm, by rw [replayReadCountSum sizes, declsTerms, declsLen]⟩
  have blockBounds : BlockHandleBounds call.afterTerms arows call.imported.deref :=
    ⟨nameHandles, declHandles, levelHandles, termBounds,
      fun slot ir i h hit read =>
        (deps slot ir i h (by simpa only [vec_deref_val] using hit) read).2.trans_le namesFromStart,
      fun slot ir i h hit read =>
        (importedNames slot ir i h (by simpa only [vec_deref_val] using hit) read).trans_le namesFromStart,
      fun slot ir i h poly hit read =>
        (importedLevels slot ir i h poly (by simpa only [vec_deref_val] using hit) read).trans_le levelsFromStart⟩
  obtain ⟨post, finishGrow, hpFinish, oldRows, freshRows, finished⟩ :=
    import_read_blocks_sim hpTerms blockBounds hdirLen call.readBlocks
  obtain ⟨payload, payloadWire, keysInstalled, rowsDenote⟩ := finished rfl
  have decodedPayload := wirePayload
  rw [← replayReadCountSum sizes, ← termTail] at decodedPayload
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (payloadWire.symm.trans decodedPayload))
  have namesDenote : List.Forall₂ (DenotesName call.afterTerms) arows.names.val nms.toList := by
    rw [namesTerms]
    exact denDirNames.imp (fun _ _ h => h.mono growTerms)
  have levelsDenote : List.Forall₂ (DenotesLevel call.afterTerms) arows.levels.val lvs.toList := by
    rw [levelsTerms]
    exact denDirLevels.imp (fun _ _ h => h.mono growTerms)
  have declsDenote : ∀ i h, arows.declarations.val[i]? = some h → DenotesName call.afterTerms h (ν i) := by
    rw [declsTerms]
    exact fun i h found => (denDecls i h found).mono growTerms
  have denotes := rowsDenote nms lvs tms ν (Model.depRowOf k σ) namesDenote levelsDenote denTerms
    declsDenote (fun slot ir i h found read => (depNames slot ir i h found read).mono growTerms)
  obtain ⟨paired, _, decodedAt⟩ := replayDecodedBlockRows decodedBlocks
  have offset (b : Nat) := replayPairedRows paired b
  have flatLength : (records.directory.map (·.members.length)).sum = σ.rowCount := by
    have bound := offset records.directory.length
    rw [← paired.length_eq, List.take_length] at bound
    rw [paired.length_eq, List.take_length] at bound
    simpa only [Model.ASection.rowCount, Model.ASection.flatRows, List.length_flatten] using bound.symm
  have rowsLength : arows.declarations.val.length = σ.rowCount := by
    rw [declsTerms, declsLen, flatLength]
  have handlesRef : ∀ a : parse.artifact.arena.Rows, a.declarations = arows.declarations → ∀ w key,
      WireRefResolves a call.imported.deref .Declarations w key → ReplayRefBound k σ (Model.decodeDRef w) := by
    intro a same wire key h
    exact replayDeclRefBounds call hrep.views hinv matched (by rw [same, rowsLength]) h
  obtain ⟨termRecords, _, _, readTerms, _, termTrace⟩ := read_terms_decoded call.readTerms
  change ModuleWire.readVec 1 ModuleWire.readTerm (MultiProcess.bytesOfU8List call.dirTail.remaining.val) =
    some (termRecords.map Prod.fst, MultiProcess.bytesOfU8List call.termsTail.remaining.val) at readTerms
  have recEq := (Prod.mk.inj (Option.some.inj (readTerms.symm.trans termWire))).1
  have termDecode : decodeTermsFrom lvs #[] (termRecords.map Prod.fst) = some tms := by
    rwa [decodeTermsFrom_empty, recEq]
  have termRef : ∀ tm ∈ tms.toList, ∀ r ∈ tm.refs, ReplayRefBound k σ r := by
    refine decodeTermsFrom_all (start := #[]) (P := fun t => ∀ r ∈ t.refs, ReplayRefBound k σ r)
      (by simp) ?_ termDecode
    intro terms rec tm prior mem read
    exact decodeTermRecord_refs prior
      (termRowsAdmittedRefs termTrace
        (fun a same wire key h => handlesRef a (same.trans declsTerms.symm) wire key h) _ mem) read
  have termLiterals : ∀ tm ∈ tms.toList, ReplayTermLiterals call.literals ν (Model.depRowOf k σ) tm := by
    refine decodeTermsFrom_all (start := #[]) (by simp) ?_ termDecode
    intro terms rec tm prior mem read
    exact decodeTermRecord_literals prior
      (fun words same => termTrace.literal_records.1 words (same ▸ mem))
      (fun text same => termTrace.literal_records.2 text (same ▸ mem)) read
  obtain ⟨rawBlocks, rawBlockCount, payloadTrace⟩ := read_blocks_payloads call.readBlocks
  obtain ⟨rawPayloads, foundPayloads, payloadFields⟩ := replayPayloadFields payloadTrace hdirLen.1.symm
    (by simpa only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] using rawBlockCount)
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at foundPayloads
  obtain ⟨rawPayloadEq, _⟩ := Prod.mk.inj (Option.some.inj (foundPayloads.symm.trans decodedPayload))
  rw [rawPayloadEq] at payloadFields
  have rowBound : ∀ row ∈ σ.flatRows, ∀ r ∈ row.refs, ReplayRefBound k σ r := by
    intro row mem
    change row ∈ σ.blocks.flatten at mem
    obtain ⟨i, inside, atRow⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨b, rows, j, atBlock, readRow, _⟩ := Model.flatten_getElem_split σ.blocks i inside
    rw [atRow] at readRow
    obtain ⟨wireBlock, found, _⟩ := replayPairedBlock paired atBlock
    obtain ⟨dm, pl, _, plAt, decode⟩ := decodedAt b wireBlock rows found atBlock j row readRow
    let index := ((records.directory.take b).map (·.members.length)).sum + j
    have ⟨inBounds, eq⟩ : ∃ inBounds : index < records.payload.length, records.payload[index]'inBounds = pl :=
      List.getElem?_eq_some_iff.mp plAt
    have rawInside : index < rawBlocks.flatten.length := payloadFields.length_eq ▸ inBounds
    have read := (List.forall₂_iff_get.mp payloadFields).2 index inBounds rawInside
    change PayloadFieldsRead arows call.imported.deref
      (records.payload[index]'inBounds) (rawBlocks.flatten[index]'rawInside) at read
    rw [eq] at read
    exact payloadRowRefsBound (handlesRef arows rfl) termRef read decode
  have refBounds : Model.RefsInBounds k σ := by
    constructor <;> intro i
    · intro present
      obtain ⟨row, mem, used⟩ := List.mem_flatMap.mp present
      exact rowBound row mem _ used
    · intro j present
      obtain ⟨row, mem, used⟩ := List.mem_flatMap.mp present
      exact rowBound row mem _ used
  obtain ⟨fixed, suffix⟩ := replayKernelRelocation decodedBlocks
    (relocate (replayAllDisplays decodedBlocks))
  have exactRows : arows.declarations.val.Nodup := by rw [declsTerms]; exact declsNodup
  have atSlot {i j : Nat} {h : U32}
      (a : arows.declarations.val[i]? = some h) (b : arows.declarations.val[j]? = some h) : i = j := by
    obtain ⟨il, eqi⟩ := List.getElem?_eq_some_iff.mp a
    obtain ⟨jl, eqj⟩ := List.getElem?_eq_some_iff.mp b
    exact List.nodup_iff_eq_of_getElem_eq.mp exactRows i j il jl (eqi.trans eqj.symm)
  have fresh : ∀ i, i < σ.rowCount → Model.FreshName k.toK.entries (ν i) := by
    intro i inside
    have bound : i < call.dirRows.declarations.val.length := by rwa [← declsTerms, rowsLength]
    let h := call.dirRows.declarations.val[i]'bound
    have read : call.dirRows.declarations.val[i]? = some h := List.getElem?_eq_getElem bound
    have absent := (declBounds h (List.mem_of_getElem? read)).2
    exact replayNameFresh hrep.packed hrep.views hpDir priorGrowth absent hinv (denDecls i h read)
      (nonanon i bound)
  have decodeAtIndex : ∀ i (inside : i < σ.rowCount),
      ∃ (b j : Nat) (blk : ModuleWire.DirBlock) (dm : ModuleWire.DirMember) (pl : ModuleWire.PayloadRec),
        records.directory[b]? = some blk ∧ blk.members[j]? = some dm ∧
        ((records.directory.take b).map (·.members.length)).sum + j = i ∧ records.payload[i]? = some pl ∧
        Model.decodeRow nms lvs tms dm pl = some (σ.flatRows[i]'inside) := by
    intro i inside
    obtain ⟨b, rows, j, atBlock, readRow, index⟩ := Model.flatten_getElem_split σ.blocks i inside
    obtain ⟨wireBlock, found, _⟩ := replayPairedBlock paired atBlock
    obtain ⟨dm, pl, dmAt, plAt, decode⟩ := decodedAt b wireBlock rows found atBlock j _ readRow
    rw [offset b] at index
    exact ⟨b, j, wireBlock, dm, pl, found, dmAt, index, by rwa [index] at plAt, decode⟩
  have rowAtIndex : ∀ i (inside : i < σ.rowCount),
      ∃ h d, arows.declarations.val[i]? = some h ∧ post h = some d ∧
        DenotesRow s' d ((σ.flatRows[i]'inside).inst ν (Model.depRowOf k σ) i) := by
    intro i inside
    obtain ⟨_, _, _, dm, pl, _, _, _, plAt, read⟩ := decodeAtIndex i inside
    exact denotes i dm pl _ (by rwa [rowsLength]) plAt read
  have singleSizes : ∀ (b sz : Usize), call.directory.groups.val[b.val]? = some .Single →
      call.directory.sizes.val[b.val]? = some sz → sz.val = 1 := by
    intro b sz groupAt sizeAt
    have groupColumn : call.directory.groups.val = directoryBlocks.map (·.group) := columns.1
    have sizeColumn : call.directory.sizes.val = directoryBlocks.map (·.size) := columns.2.1
    rw [sizeColumn, List.getElem?_map] at sizeAt
    obtain ⟨block, found, rfl⟩ := Option.map_eq_some_iff.mp sizeAt
    rw [groupColumn, List.getElem?_map, found] at groupAt
    exact block.single (Option.some.inj groupAt)
  have inputFrame := directoryFrame.1.1.trans termTrace.decl_frame.1
  have ownersOld : call.afterTerms.views.owners = call.afterTables.views.owners :=
    congrArg (fun fields => fields.2.2.1) inputFrame.owners
  have currentOld : call.afterTerms.views.current = call.afterTables.views.current :=
    congrArg (fun fields => fields.2.1) inputFrame.views
  have vacant : ∀ key ∈ arows.declarations.val, g.rows key = none := by
    rw [declsTerms]
    exact fun key member => (declBounds key member).2
  obtain ⟨audited, _, hpAudit, _, keptPayload, quotients⟩ :=
    auditReplayQuotients singleSizes vacant
      payloadTrace (by simpa only [show (0#usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] using hdirLen.2.le)
      hpTerms blockBounds (fun _ _ read => .inl read)
      (fun key raw old => by rw [ownersOld, currentOld, viewsKept]; exact replayOldOwnerDifferent hinv hrep.views old)
  have auditEq : audited = post := by
    funext key
    exact Result.ok_injective ((hpAudit.envRows.map key).symm.trans (hpFinish.envRows.map key))
  subst audited
  have installedWireRow : ∀ i (inside : i < σ.rowCount),
      ∃ (h : U32) (rawInside : i < rawBlocks.flatten.length),
        arows.declarations.val[i]? = some h ∧ post h = some (rawBlocks.flatten[i]'rawInside) ∧
        DenotesRow s' (rawBlocks.flatten[i]'rawInside)
          ((σ.flatRows[i]'inside).inst ν (Model.depRowOf k σ) i) := by
    intro i inside
    obtain ⟨h, d, named, read, denoted⟩ := rowAtIndex i inside
    have hphys : i < arows.declarations.val.length := by rwa [rowsLength]
    have rawInside : i < rawBlocks.flatten.length := by
      have length := payloadFields.length_eq
      rw [readMany_length decodedPayload, replayReadCountSum sizes, flatLength] at length
      rwa [← length]
    let raw := rawBlocks.flatten[i]'rawInside
    have rawAt : rawBlocks.flatten[i]? = some raw := List.getElem?_eq_getElem rawInside
    have rawName := payloadTrace.key_at rawAt (by
      have limit : arows.declarations.val.length ≤ Usize.max := arows.declarations.property
      simp only [show (0#usize).val = 0 from rfl, Nat.zero_add]
      omega)
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add] at rawName
    have sameKey := Option.some.inj (named.symm.trans rawName)
    have rawInstalled := keptPayload raw (List.mem_of_getElem? rawAt)
    rw [← sameKey] at rawInstalled
    have rawEq := Option.some.inj (read.symm.trans rawInstalled)
    subst d
    exact ⟨h, rawInside, named, read, denoted⟩
  have quad : ∀ (i : Nat) (inside : i < σ.rowCount) (q : Model.QuotKind),
      (σ.flatRows[i]'inside).kind = .quotient q → ν i = Model.quotName q ∧
      (q ≠ .type → ∃ (j : Nat) (bound : j < σ.rowCount), (σ.flatRows[j]'bound).kind = .quotient .type) := by
    intro i inside q quotientKind
    obtain ⟨h, rawInside, named, read, denoted⟩ := installedWireRow i inside
    let raw := rawBlocks.flatten[i]'rawInside
    have rawAt : rawBlocks.flatten[i]? = some raw := List.getElem?_eq_getElem rawInside
    have sameKey : h = raw.name := (hpFinish.envRows.names h raw read).symm
    obtain ⟨tag, tagEq, qcode⟩ := denotedReplayQuotKind denoted (show ((σ.flatRows[i]'inside).inst ν (Model.depRowOf k σ) i).kind =
        .quotient q `Quot `Eq by simp [Model.SRow.inst, quotientKind, Model.SKind.inst])
    obtain ⟨slot, shown, slotAt, displayAt, displayName, owns⟩ :=
      quotients raw (List.mem_of_getElem? rawAt) tag q tagEq qcode
    have actualIndex : slot = i := atSlot (sameKey ▸ slotAt) named
    subst slot
    obtain ⟨b, j, blk, dm, pl, blkAt, dmAt, off, _, decode⟩ := decodeAtIndex i inside
    obtain ⟨w, key, bb, arity, slotEq, indexEq, resolved, placed, _, _, _⟩ :=
      (addrLayout b blk blkAt).2.2 j dm dmAt
    rw [off] at placed
    have sameDisplay := Option.some.inj (placed.symm.trans displayAt)
    have denNamesFinish := denNames.imp (fun _ _ h => h.mono (growFromTables.trans finishGrow))
    have refEq : wireRow w = dm.display := by
      have ⟨left, right⟩ := wireRow_slots w
      have slot := UInt32.toNat_inj.mp (left.trans slotEq)
      have index := UInt32.toNat_inj.mp (right.trans indexEq)
      cases w
      rcases dm with ⟨⟨_, _⟩, _, _⟩
      simp only [wireRow, ModuleWire.WireRow.mk.injEq]
      exact ⟨slot, index⟩
    have fixedDisplay := (replayDecodeRowDirectory decode).1
    rw [← refEq] at fixedDisplay
    have nameAt : DenotesName s' key (σ.flatRows[i]'inside).display :=
      localNameDenotes denNamesFinish resolved fixedDisplay
    have canonical := DenotesName.functional nameAt (sameDisplay.symm ▸ displayName)
    have fixed' := (fixed i inside).1 (canonical.symm ▸ replayQuotNameFixed q)
    refine ⟨fixed'.trans canonical, ?_⟩
    intro member
    obtain ⟨key, former, present, formerAt, familyKind⟩ := owns member
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp present
    have jLt : j < σ.rowCount := rowsLength ▸ (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨key', d', located, actual, denoted⟩ := rowAtIndex j jLt
    cases Option.some.inj (found.symm.trans located)
    cases Option.some.inj (formerAt.symm.trans actual)
    exact ⟨j, jLt, replayDenotedQuotType denoted familyKind⟩
  let groups := replayRowGroups ν (Model.depRowOf k σ) σ.blocks 0
  let new := replayWireEntries M.index groups
  have groupLayout := replayWireEntries_groups M.index groups
  have layout : new.flatMap (·.wireRows) = σ.inst ν (Model.depRowOf k σ) := by
    rw [List.flatMap_def, groupLayout, replayRowGroups_inst]
  have layoutRows : new.map (·.rows) = new.map (·.wireRows) := by
    simp [new, replayWireEntries, Model.MEntry.wireRows, Model.wireRows, List.map_map, Function.comp_def]
  have uniqueNames := replayInstNamesNodup (σ := σ) (ν := ν) (deps := Model.depRowOf k σ)
    (fun i j a b same => injective i j (by rwa [← rowsLength, declsTerms] at a) (by rwa [← rowsLength, declsTerms] at b) same)
  have canonical : ∀ r ∈ σ.inst ν (Model.depRowOf k σ), ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → r.name = Model.quotName qk ∧ fam = `Quot := by
    intro r mem qk fam eqName kind
    obtain ⟨i, inside, rfl⟩ := replayInstRow mem
    obtain ⟨modelKind, rfl, _⟩ := replayInstQuotKind kind
    exact ⟨(quad i inside qk modelKind).1, rfl⟩
  have owned : ∀ r ∈ σ.inst ν (Model.depRowOf k σ), ∀ qk fam eqName,
      r.kind = .quotient qk fam eqName → qk ≠ .type → ∃ j < σ.rowCount, ν j = `Quot := by
    intro r mem qk fam eqName kind nonType
    obtain ⟨i, inside, rfl⟩ := replayInstRow mem
    obtain ⟨modelKind, _, _⟩ := replayInstQuotKind kind
    obtain ⟨j, bound, isType⟩ := (quad i inside qk modelKind).2 nonType
    exact ⟨j, bound, (quad j bound .type isType).1⟩
  refine ⟨growToTerms.trans finishGrow, ν, new, post, hpFinish, oldRows, freshRows, installed,
    ⟨refBounds, ?_, fresh, fixed, suffix, layout, ?_, fun _ h => replayWireEntries_flags h,
      replayQuotientsUnique hinv layout layoutRows uniqueNames fresh canonical owned⟩,
    ?_, ?_, by rw [layout, rowsLength]; simp [Model.ASection.inst], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j ib jb same
    exact injective i j (by rwa [← rowsLength, declsTerms] at ib) (by rwa [← rowsLength, declsTerms] at jb) same
  · have eq := congrArg (List.map List.length) groupLayout
    simpa only [List.map_map, Function.comp_def, Model.MEntry.wireRows_length,
      groups, replayRowGroups_lengths] using eq.symm
  · intro e he r hr
    have mem : r ∈ σ.inst ν (Model.depRowOf k σ) := by
      rw [← layout]
      exact List.mem_flatMap.mpr ⟨e, he, (e.wireRows_mem_iff r).mpr hr⟩
    exact replayInstName mem (fun i inside => noCopy i (by rwa [← rowsLength, declsTerms] at inside))
  · intro e he r hr
    have mem : r ∈ σ.inst ν (Model.depRowOf k σ) := by
      rw [← layout]
      exact List.mem_flatMap.mpr ⟨e, he, (e.wireRows_mem_iff r).mpr hr⟩
    obtain ⟨i, inside, rfl⟩ := replayInstRow mem
    obtain ⟨h, d, found, actual, den⟩ := rowAtIndex i inside
    exact ⟨h, d, (declsDenote i h found).mono finishGrow, actual, den⟩
  · refine ⟨records, decodedRecords, ?_⟩
    intro b blk found
    rw [call.memberAddresses]
    exact (addrLayout b blk found).2.1
  · rwa [call.memberAddresses, declsTerms]
  · intro i h key
    exact ⟨(declsDenote i h key).mono finishGrow, keysInstalled h (List.mem_of_getElem? key)⟩
  · intro i inside
    obtain ⟨h, rawInside, named, read, row⟩ := installedWireRow i inside
    obtain ⟨_, _, _, dm, pl, _, _, _, plAt, decoded⟩ := decodeAtIndex i inside
    have payloadInside := (List.getElem?_eq_some_iff.mp plAt).1
    have fields := (List.forall₂_iff_get.mp payloadFields).2 i payloadInside rawInside
    change PayloadFieldsRead arows call.imported.deref
      (records.payload[i]'payloadInside) (rawBlocks.flatten[i]'rawInside) at fields
    rw [(List.getElem?_eq_some_iff.mp plAt).2] at fields
    have ctx : PayloadDenotation call.afterTerms arows call.imported.deref nms lvs tms ν (Model.depRowOf k σ) :=
      ⟨namesDenote, levelsDenote, denTerms, declsDenote,
        fun slot ir i h found read => (depNames slot ir i h found read).mono growTerms⟩
    exact ⟨h, _, named, read, row, (ctx.mono finishGrow).rowIdentity fields decoded⟩

  · have length := arenaLen_le_of_extends hpTerms.keys.keys.tables.1 hpFinish.keys.keys.tables.1
      finishGrow.2.2.2.2.1
    exact fun h mem => (nameHandles h mem).trans_le length
  · have length := arenaLen_le_of_extends hpTerms.keys.keys.tables.1 hpFinish.keys.keys.tables.1
      finishGrow.2.2.2.2.1
    exact fun h mem => (declHandles h mem).trans_le length
  · rcases localDirU with ⟨len, keys⟩
    refine ⟨by rw [levelsTerms, flagsTerms]; exact len, ?_⟩
    intro i key flag found flagged
    rw [levelsTerms] at found
    rw [flagsTerms] at flagged
    exact (keys i key flag found flagged).mono (growTerms.trans finishGrow).2.2.2.1
      hpDir.terms.phys.levels hpFinish.terms.phys.levels
  · rw [layout]
    exact fun r member q fam eq kind => (canonical r member q fam eq kind).1
  · refine ⟨call, ?_, ?_⟩
    · intro i key display atKey atDisplay
      rw [declsTerms] at atKey
      obtain ⟨actualNm, displayNm, namedActual, namedDisplay, placement, nonanon, same⟩ :=
        directoryFixed i key display atKey atDisplay
      exact ⟨actualNm, displayNm, namedActual.mono (growTerms.trans finishGrow),
        namedDisplay.mono (growTerms.trans finishGrow), placement, nonanon, same⟩
    · intro r member
      rw [layout] at member
      obtain ⟨i, inside, rfl⟩ := replayInstRow member
      obtain ⟨_, _, _, _, _, _, _, _, _, decode⟩ := decodeAtIndex i inside
      have flags := decodeRow_literals (i := i) termLiterals decode
      constructor
      · intro uses nm member
        cases string : call.literals.string
        · exact nat_dependencies_spelled hpFinish.keys.keys.tables
            (call.natSupport string (flags.1 uses)) nm member
        · exact string_dependencies_spelled hpFinish.keys.keys.tables
            (call.stringSupport string) nm (List.mem_append_right _ member)
      · intro uses
        exact string_dependencies_spelled hpFinish.keys.keys.tables (call.stringSupport (flags.2 uses))
end


section
open KernelModel
open Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private theorem decoderNamesJournal {before after : env.Environment} {snaps : List env.Environment}
    (steps : DecoderNameSteps before after) (keys : NameKeysOK before)
    (compact : before.compact_name_intern = none)
    (journal : EnvJournaled before snaps) :
    EnvJournaled after snaps ∧ after.written = before.written ∧ ReplayEnvBacking before after := by
  induction steps with
  | refl => exact ⟨journal, rfl, .refl _⟩
  | num call =>
    obtain ⟨_, _, _, _, _, _, _, shape, _⟩ := num_name_frame compact call
    exact ⟨num_name_journaled journal keys.tables.1 keys.tables.2.1 call, congrArg (·.written) shape, .of_num compact call⟩
  | trans first second ih₁ ih₂ =>
    obtain ⟨midKeys, midCompact, _⟩ := first.name_keys keys compact
    obtain ⟨midJournal, firstWritten, firstBacking⟩ := ih₁ keys compact journal
    obtain ⟨newJournal, secondWritten, secondBacking⟩ := ih₂ midKeys midCompact midJournal
    exact ⟨newJournal, secondWritten.trans firstWritten, firstBacking.trans secondBacking⟩
  | str previous _ call ih =>
    obtain ⟨midKeys, midCompact, _⟩ := previous.name_keys keys compact
    obtain ⟨midJournal, written, backing⟩ := ih keys compact journal
    obtain ⟨_, _, _, _, _, _, _, shape, _⟩ := str_name_frame midCompact call
    exact ⟨str_name_journaled midJournal midKeys.tables.1 midKeys.tables.2.1 call,
      (congrArg (·.written) shape).trans written, backing.trans (.of_str midCompact call)⟩


private theorem extendCheckpointChain {α : Type} {R : α → α → Prop} {saved : List α}
    {before after : α} (prior : (saved ++ [before]).Pairwise R)
    (step : ∀ a, R a before → R a after) : (saved ++ [after]).Pairwise R := by
  obtain ⟨priorSaved, _, frames⟩ := List.pairwise_append.mp prior
  refine List.pairwise_append.mpr ⟨priorSaved, List.pairwise_singleton _ _, ?_⟩
  intro a present b equal
  obtain rfl := List.mem_singleton.mp equal
  exact step a (frames a present before (List.mem_singleton_self _))

private theorem replayMarks_store {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (prior : RepMarksM s k g ctr) (grow : ArenasExtend s s')
    (shape : s' = { s with env := s'.env, t := s'.t })
    (termBacking : ReplayTermBacking s.t s'.t) (envBacking : ReplayEnvBacking s.env s'.env)
    (journal : EnvJournaled s'.env (g.marks.reverse.map (·.e0))) :
    RepMarksM s' k g ctr := by
  have views : s'.views = s.views := congrArg (·.views) shape
  have transaction : s'.transaction = s.transaction := congrArg (·.transaction) shape
  have names : s'.names = s.names := congrArg (·.names) shape
  have levels : s'.levels = s.levels := congrArg (·.levels) shape
  have exprs : s'.exprs = s.exprs := congrArg (·.exprs) shape
  have dependencies : s'.dependencies = s.dependencies := congrArg (·.dependencies) shape
  have undo : s'.dependency_undo = s.dependency_undo := congrArg (·.dependency_undo) shape
  have base : s'.base_verdicts = s.base_verdicts := congrArg (·.base_verdicts) shape
  have root : s'.root = s.root := congrArg (·.root) shape
  have rootView : s'.root_view = s.root_view := congrArg (·.root_view) shape
  have threads : s'.threads = s.threads := congrArg (·.threads) shape
  refine { prior with
    rootView := fun i m mk hm hmk hv => rootView.trans (prior.rootView i m mk hm hmk hv)
    readers := by rw [names, levels, exprs]; exact prior.readers
    transaction := transaction.trans prior.transaction
    journaled := journal
    modules := views ▸ prior.modules
    ordinals := views ▸ prior.ordinals
    artifacts := views ▸ prior.artifacts
    copies := views ▸ prior.copies
    copyOf := views ▸ prior.copyOf
    ownerUndo := by rw [views]; exact prior.ownerUndo
    repeatedWF := by rw [views]; exact prior.repeatedWF
    parentsIdentitiesWF := by rw [views]; exact prior.parentsIdentitiesWF
    natives := by rw [views]; exact prior.natives
    savedBaseLen := fun m hm => termBacking.baseLen.trans (prior.savedBaseLen m hm)
    savedPackedHints := fun m hm => termBacking.hints.trans (prior.savedPackedHints m hm)
    savedBaseImage := fun m hm img himg => replay_base_image (s := s) (s' := s') termBacking envBacking
      (prior.savedBaseImage m hm img himg)
    viewChain := by rw [views]; exact prior.viewChain
    chain := extendCheckpointChain prior.chain (fun _ frame => frame.trans grow.1)
    nameChain := extendCheckpointChain prior.nameChain (fun _ frame => ⟨frame.1.trans grow.2.1.1, frame.2.trans grow.2.1.2⟩)
    depUndo := by simpa only [DepUndoAt, dependencies, undo] using prior.depUndo
    outermost := by rw [undo]; exact prior.outermost
    constant := by simpa only [base, root, threads] using prior.constant }

private theorem replayCaches_store {s s' : parse.Input}
    (prior : RepCachesFailed s) (grow : ArenasExtend s s')
    (shape : s' = { s with env := s'.env, t := s'.t })
    (kept : RowsKept s.env s'.env) (written : s'.env.written = s.env.written) :
    RepCachesFailed s' := by
  have base : s'.base_verdicts = s.base_verdicts := congrArg (·.base_verdicts) shape
  have recording : s'.recording_deps = s.recording_deps := congrArg (·.recording_deps) shape
  refine ⟨?_, ⟨recording.trans prior.constant.1, written.trans prior.constant.2⟩⟩
  rw [base]
  obtain ⟨_, _, nodes, levels, names, keys⟩ := grow
  exact prior.baseHolder.grow nodes levels (.of_extends keys) (.of_extends names) kept


private theorem replayDirectoryNamePacked {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    {displays keys : List U32} {start : Usize} {position : Nat}
    {display key : U32} {parent : Option Nat}
    (call : DirectoryNameRead s displays keys start position display key parent s')
    (packed : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (journal : EnvJournaled s.env snaps)
    (displayBound : display.val < arenaLen s.env.names)
    (keysBound : ∀ h ∈ keys, h.val < arenaLen s.env.names) :
    ArenasExtend s s' ∧ RepPacked s' rows ∧ LocalNameRoute s' ∧ MintedNameRoute s' ∧
      ReplayNameState s s' ∧ EnvJournaled s'.env snaps ∧ s'.env.written = s.env.written ∧
      key.val < arenaLen s'.env.names ∧ ReplayEnvBacking s.env s'.env := by
  obtain ⟨nm, denoted⟩ := denotesName_total_of_wf packed.keys.keys
    (by rw [← packed.keys.keys.tables.2.2.1]; exact displayBound)
  cases call with
  | replay run =>
    have viewCall := run
    unfold parse.views.Input.replay_declaration_name at viewCall
    obtain ⟨frame, _⟩ := view_declaration_name_frame viewCall
    obtain ⟨nextJournal, written, backing⟩ :=
      decoderNamesJournal frame.2.2.2.2 packed.keys.keys packed.compactNone journal
    obtain ⟨grow, phys, local', minted', shape, actual, den, _⟩ :=
      replayNamePlacement packed localRoute mintedRoute denoted run
    exact ⟨grow, phys, local', minted', shape, nextJournal, written, denotedNameIn phys.keys.keys den, backing⟩
  | generated _ _ parentAt nameRead run =>
    obtain ⟨_, suffix, utf8, _, _⟩ := DenotesName.of_str_key denoted nameRead
    have parentBound := keysBound _ (List.mem_of_getElem? parentAt)
    obtain ⟨p, denotesParent⟩ := denotesName_total_of_wf packed.keys.keys
      (by rw [← packed.keys.keys.tables.2.2.1]; exact parentBound)
    obtain ⟨grow, phys, den⟩ := tableStrNameDenotes packed denotesParent utf8 run
    have length := nameArena_le packed phys grow
    have nextJournal := str_name_journaled journal packed.keys.keys.tables.1 packed.keys.keys.tables.2.1 run
    obtain ⟨_, _, _, _, _, _, _, shape, _⟩ := str_name_frame packed.compactNone run
    exact ⟨grow, phys, localRoute.transport packed.keys.keys grow length rfl,
      mintedRoute.transport grow length rfl, ReplayNameState.of_env rfl, nextJournal,
      congrArg (·.written) shape, denotedNameIn phys.keys.keys den, .of_str packed.compactNone run⟩

private theorem DirectoryDisplayRead.bound {s : parse.Input} {names : alloc.vec.Vec U32}
    {imports : Slice parse.artifact.InstalledRows} {display : U32}
    (call : DirectoryDisplayRead names imports display)
    (localBound : ∀ h ∈ names.val, h.val < arenaLen s.env.names)
    (imported : ImportedNameBounds s imports) : display.val < arenaLen s.env.names := by
  obtain ⟨ref, rows, namesEq, selected⟩ := call
  exact resolvedReplayNameBound (by simpa only [LocalNameBounds, namesEq] using localBound) imported selected

private theorem DirectoryNameEffects.packed {s out : parse.Input} {initialDisplays initialKeys : List U32}
    {position : Nat} {start : Usize} {names : alloc.vec.Vec U32} {imports : Slice parse.artifact.InstalledRows}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (effects : DirectoryNameEffects imports names start s initialDisplays initialKeys position out)
    (packed : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (journal : EnvJournaled s.env snaps)
    (namesBound : ∀ h ∈ names.val, h.val < arenaLen s.env.names)
    (keysBound : ∀ h ∈ initialKeys, h.val < arenaLen s.env.names)
    (imported : ImportedNameBounds s imports) :
    ArenasExtend s out ∧ RepPacked out rows ∧ ReplayNameState s out ∧
      EnvJournaled out.env snaps ∧ out.env.written = s.env.written ∧ ReplayEnvBacking s.env out.env := by
  induction effects with
  | nil => exact ⟨.refl _, packed, .refl _, journal, rfl, .refl _⟩
  | last display nameAt =>
    obtain ⟨grow, phys, _, _, shape, nextJournal, written, _, backing⟩ :=
      replayDirectoryNamePacked nameAt packed localRoute mintedRoute journal (DirectoryDisplayRead.bound display namesBound imported) keysBound
    exact ⟨grow, phys, shape, nextJournal, written, backing⟩
  | cons display nameAt _ ih =>
    obtain ⟨grow, phys, local', minted', shape, nextJournal, written, keyBound, backing⟩ :=
      replayDirectoryNamePacked nameAt packed localRoute mintedRoute journal (DirectoryDisplayRead.bound display namesBound imported) keysBound
    have length := nameArena_le packed phys grow
    obtain ⟨later, final, finalShape, finalJournal, finalWritten, finalBacking⟩ :=
      ih phys local' minted' nextJournal (fun k present => (namesBound k present).trans_le length)
        (by
          intro k present
          rcases List.mem_append.mp present with old | new
          · exact (keysBound k old).trans_le length
          · obtain rfl := List.mem_singleton.mp new
            exact keyBound)
        (fun slot layout index k atSlot found => (imported slot layout index k atSlot found).trans_le length)
    exact ⟨grow.trans later, final, shape.trans finalShape, finalJournal, finalWritten.trans written, backing.trans finalBacking⟩


private theorem DirectoryPlacementSteps.replayPacked {s out : parse.Input} {displays keys : List U32}
    {start : Usize} {position : Nat} {placed : List DirectoryMemberRead}
    {arows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (steps : DirectoryPlacementSteps start s displays keys position placed out)
    (fields : ∀ member ∈ placed, DirectoryMemberFields arows imports member)
    (packed : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (journal : EnvJournaled s.env snaps)
    (names : LocalNameBounds s arows) (keysBound : ∀ h ∈ keys, h.val < arenaLen s.env.names)
    (imported : ImportedNameBounds s imports) :
    ArenasExtend s out ∧ RepPacked out rows ∧ LocalNameRoute out ∧ MintedNameRoute out ∧
      ReplayNameState s out ∧ EnvJournaled out.env snaps ∧ out.env.written = s.env.written ∧
      ReplayEnvBacking s.env out.env ∧ ∀ h ∈ keys ++ placed.map (·.key), h.val < arenaLen out.env.names := by
  induction steps with
  | nil => exact ⟨.refl _, packed, localRoute, mintedRoute, .refl _, journal, rfl, .refl _, by simpa using keysBound⟩
  | @cons s mid out displays keys position member tail _ _ nameAt _ _ ih =>
    obtain ⟨_, _, ref, _, selected⟩ := fields member List.mem_cons_self
    obtain ⟨grow, phys, local', minted', shape, nextJournal, written, newKey, backing⟩ :=
      replayDirectoryNamePacked nameAt packed localRoute mintedRoute journal
        (resolvedReplayNameBound names imported selected) keysBound
    have length := nameArena_le packed phys grow
    have both : ∀ h ∈ keys ++ [member.key], h.val < arenaLen mid.env.names := by
      intro h present
      rcases List.mem_append.mp present with old | new
      · exact (keysBound h old).trans_le length
      · obtain rfl := List.mem_singleton.mp new
        exact newKey
    obtain ⟨later, final, finalLocal, finalMinted, finalShape, finalJournal, finalWritten, finalBacking, finalKeys⟩ :=
      ih (fun m mem => fields m (List.mem_cons_of_mem _ mem)) phys local' minted' nextJournal
        (fun h present => (names h present).trans_le length) both
        (fun slot layout i h atSlot read => (imported slot layout i h atSlot read).trans_le length)
    exact ⟨grow.trans later, final, finalLocal, finalMinted, shape.trans finalShape, finalJournal,
      finalWritten.trans written, backing.trans finalBacking, by simpa only [List.append_assoc, List.singleton_append, List.map_cons] using finalKeys⟩

private theorem DirectoryReadEffects.replayPacked {s out : parse.Input}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {imports : Slice parse.artifact.InstalledRows} {rows : U32 → Option env.Decl} {snaps : List env.Environment}
    (effects : DirectoryReadEffects imports s dir arows out)
    (packed : RepPacked s rows) (localRoute : LocalNameRoute s) (mintedRoute : MintedNameRoute s)
    (journal : EnvJournaled s.env snaps)
    (names : LocalNameBounds s arows) (keys : LocalDeclBounds s arows)
    (imported : ImportedNameBounds s imports) :
    ArenasExtend s out ∧ RepPacked out rows ∧ ReplayNameState s out ∧ EnvJournaled out.env snaps ∧
      out.env.written = s.env.written ∧ ReplayEnvBacking s.env out.env := by
  induction effects with
  | nil => exact ⟨.refl _, packed, .refl _, journal, rfl, .refl _⟩
  | rejected edits => exact DirectoryNameEffects.packed edits packed localRoute mintedRoute journal names keys imported
  | @accepted s mid out prior nextDir arows nextRows placed steps decls fields nameCol next ih =>
    obtain ⟨grow, phys, local', minted', shape, newJournal, written, backing, bounded⟩ :=
      DirectoryPlacementSteps.replayPacked steps fields packed localRoute mintedRoute journal names keys imported
    have length := nameArena_le packed phys grow
    have names' : LocalNameBounds mid nextRows := by
      intro h mem
      rw [nameCol] at mem
      exact (names h mem).trans_le length
    have keys' : LocalDeclBounds mid nextRows := by
      intro h mem
      rw [decls] at mem
      exact bounded h mem
    obtain ⟨later, final, finalShape, finalJournal, finalWritten, finalBacking⟩ :=
      ih phys local' minted' newJournal names' keys'
        (fun slot layout i h atSlot call => (imported slot layout i h atSlot call).trans_le length)
    exact ⟨grow.trans later, final, shape.trans finalShape, finalJournal, finalWritten.trans written, backing.trans finalBacking⟩


private theorem ReplayNameState.viewPrefixes {s s' : parse.Input} {saved : parse.views.ModuleViews}
    (shape : ReplayNameState s s') (prior : ViewPrefixes saved s.views) :
    ViewPrefixes saved s'.views := by
  rw [shape.shape]
  exact ⟨prior.lengths, prior.closures, prior.names, prior.parents, prior.identities,
    prior.repeated, prior.blocks, prior.active⟩

private theorem replayMarks_names {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (prior : RepMarksM s k g ctr) (grow : ArenasExtend s s') (shape : ReplayNameState s s')
    (envBacking : ReplayEnvBacking s.env s'.env)
    (journal : EnvJournaled s'.env (g.marks.reverse.map (·.e0))) :
    RepMarksM s' k g ctr := by
  have preserve := shape.shape
  have names : s'.names = s.names := congrArg (·.names) preserve
  have levels : s'.levels = s.levels := congrArg (·.levels) preserve
  have exprs : s'.exprs = s.exprs := congrArg (·.exprs) preserve
  have deps : s'.dependencies = s.dependencies := congrArg (·.dependencies) preserve
  have undo : s'.dependency_undo = s.dependency_undo := congrArg (·.dependency_undo) preserve
  have base : s'.base_verdicts = s.base_verdicts := congrArg (·.base_verdicts) preserve
  have root : s'.root = s.root := congrArg (·.root) preserve
  have rootView : s'.root_view = s.root_view := congrArg (·.root_view) preserve
  have threads : s'.threads = s.threads := congrArg (·.threads) preserve
  have modules : s'.views.modules = s.views.modules := congrArg (·.views.modules) preserve
  have ordinals : s'.views.ordinals_by_name = s.views.ordinals_by_name := congrArg (·.views.ordinals_by_name) preserve
  have artifacts : s'.views.artifacts = s.views.artifacts := congrArg (·.views.artifacts) preserve
  have copies : s'.views.copies = s.views.copies := congrArg (·.views.copies) preserve
  have copyOf : s'.views.copy_of = s.views.copy_of := congrArg (·.views.copy_of) preserve
  have owners : s'.views.owners = s.views.owners := congrArg (·.views.owners) preserve
  have transaction : s'.transaction = s.transaction := congrArg (·.transaction) preserve
  have termBacking := ReplayTermBacking.of_eq (congrArg (·.t) preserve)
  refine { prior with
    rootView := fun i m mk hm hmk hv => rootView.trans (prior.rootView i m mk hm hmk hv)
    readers := by rw [names, levels, exprs]; exact prior.readers
    transaction := transaction.trans prior.transaction
    journaled := journal
    modules := by simpa only [ViewMapJournaled, modules] using prior.modules
    ordinals := by simpa only [ViewMapJournaled, ordinals] using prior.ordinals
    artifacts := by simpa only [ViewMapJournaled, artifacts] using prior.artifacts
    copies := by simpa only [ViewMapJournaled, copies] using prior.copies
    copyOf := by simpa only [ViewMapJournaled, copyOf] using prior.copyOf
    ownerUndo := by rw [owners]; exact prior.ownerUndo
    repeatedWF := by rw [congrArg (·.views.repeated) preserve]; exact prior.repeatedWF
    parentsIdentitiesWF := by
      rw [congrArg (·.views.parents) preserve, congrArg (·.views.identities) preserve]
      exact prior.parentsIdentitiesWF
    natives := by
      rw [congrArg (·.views.native_modules) preserve, congrArg (·.views.native_indices) preserve]
      exact prior.natives
    savedBaseLen := by
      rw [congrArg (·.t.scope.base_len) preserve]
      exact prior.savedBaseLen
    savedPackedHints := fun m hm => termBacking.hints.trans (prior.savedPackedHints m hm)
    savedBaseImage := fun m hm img himg => replay_base_image (s := s) (s' := s') termBacking envBacking
      (prior.savedBaseImage m hm img himg)
    viewChain := extendCheckpointChain prior.viewChain (fun _ savedPrefix => shape.viewPrefixes savedPrefix)
    chain := extendCheckpointChain prior.chain (fun _ frame => frame.trans grow.1)
    nameChain := extendCheckpointChain prior.nameChain (fun _ frame => ⟨frame.1.trans grow.2.1.1, frame.2.trans grow.2.1.2⟩)
    depUndo := by simpa only [DepUndoAt, deps, undo] using prior.depUndo
    outermost := by rw [undo]; exact prior.outermost
    constant := by simpa only [base, root, threads] using prior.constant }


private theorem replayStorageFailure {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (packed : RepPacked s g.rows) (marks : RepMarksM s k g ctr) (caches : RepCachesFailed s)
    (grow : ArenasExtend s s') (packed' : RepPacked s' g.rows)
    (shape : s' = { s with env := s'.env, t := s'.t })
    (termBacking : ReplayTermBacking s.t s'.t) (envBacking : ReplayEnvBacking s.env s'.env)
    (journal : EnvJournaled s'.env (g.marks.reverse.map (·.e0)))
    (written : s'.env.written = s.env.written) :
    ArenasExtend s s' ∧ s'.transaction = s.transaction ∧
      s'.views.native_modules = s.views.native_modules ∧ s'.views.native_indices = s.views.native_indices ∧
      RepPacked s' g.rows ∧ RepMarksM s' k g ctr ∧ RepCachesFailed s' := by
  have kept : RowsKept s.env s'.env := by
    intro n raw found
    have row : g.rows n = some raw := Result.ok_injective ((packed.envRows.map n).symm.trans found)
    exact ⟨raw, (packed'.envRows.map n).trans (congrArg Result.ok row), RowKept.refl raw⟩
  exact ⟨grow, congrArg (·.transaction) shape, congrArg (·.views.native_modules) shape,
    congrArg (·.views.native_indices) shape, packed', replayMarks_store marks grow shape termBacking envBacking journal,
    replayCaches_store caches grow shape kept written⟩
end

section
open KernelModel
open Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Terms Layered.Check.ModuleCodec

private theorem replayDirectorySuccessFacts {input output : parse.Input}
    {rows : U32 → Option env.Decl} {rd tail : parse.artifact.wire.Reader}
    {arows result : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {imports : Slice parse.artifact.InstalledRows} {prov : parse.artifact.manifest.Provenance}
    (packed : RepPacked input rows) (localRoute : LocalNameRoute input) (mintedRoute : MintedNameRoute input)
    (empty : arows.declarations.val = [])
    (call : parse.artifact.decls.read_directory input rd imports arows prov = .ok (.Ok dir, output, tail, result)) :
    result.names = arows.names ∧ result.levels = arows.levels ∧ result.level_parameters = arows.level_parameters ∧
      result.terms = arows.terms ∧ LocalDeclBounds output result ∧
      dir.groups.val.length = dir.sizes.val.length ∧ (dir.sizes.val.map (·.val)).sum = result.declarations.val.length := by
  obtain ⟨blocks, _, _, aligned, columns, _, _, frame, trace⟩ := directory_placement_steps call
  obtain ⟨groups, sizes, decls, _, _, _, _, _⟩ := columns
  have decls' : result.declarations.val = declarationKeys blocks := by
    simpa only [declarationKeys, empty, List.nil_append] using decls
  have alignedStart : emptyDirectory.display.val.length = arows.declarations.val.length := by
    rw [empty]
    rfl
  have inBounds : (arows.declarations.val ++ declarationKeys blocks).length ≤ Usize.max := by
    rw [empty, List.nil_append, ← decls']
    exact result.declarations.property
  obtain ⟨_, physical, _, _, placed⟩ := DirectoryBlockSteps.sound trace packed localRoute mintedRoute alignedStart inBounds
  refine ⟨frame.2.2.2.2.1, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2.2, ?_, ?_, ?_⟩
  · intro key member
    rw [decls', declarationKeys] at member
    obtain ⟨block, hasBlock, member⟩ := List.mem_flatMap.mp member
    obtain ⟨item, hasItem, rfl⟩ := List.mem_map.mp member
    obtain ⟨b, bAt⟩ := List.mem_iff_getElem?.mp hasBlock
    obtain ⟨j, jAt⟩ := List.mem_iff_getElem?.mp hasItem
    obtain ⟨_, _, _, denoted, _⟩ := placed b block j item bAt jAt
    exact denotedNameIn physical.keys.keys denoted
  · simp [groups, sizes, emptyDirectory, alloc.vec.Vec.new, alloc.vec.Vec.from_val]
  · rw [sizes, decls', declarationKeys_length]
    simp only [emptyDirectory, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro block mem
    have length := congrArg List.length (aligned block mem).2.1
    simpa only [Function.comp_apply, List.length_map, List.length_range'] using length.symm

private theorem localUniverseBounds {levels : verified_arena.Arena level_ast.Univ}
    {rows : parse.artifact.arena.Rows} (columns : LocalUniversesOK levels rows) :
    ∀ h ∈ rows.levels.val, h.val < arenaLen levels := by
  intro h present
  obtain ⟨i, atLevel⟩ := List.mem_iff_getElem?.mp present
  have flagIndex : i < rows.level_parameters.val.length :=
    columns.1 ▸ (List.getElem?_eq_some_iff.mp atLevel).1
  exact (columns.2 i h _ atLevel (List.getElem?_eq_getElem flagIndex)).1

/-- Replay retains cache storage and the NDJSON index tables and plain dependency memo. -/
abbrev replayCacheData (input : parse.Input) :=
  (input.package_verdicts, input.stores, input.fingerprints,
    input.names, input.levels, input.exprs, input.dependencies)

private def ReplayCacheFrame (before after : parse.Input) : Prop :=
  replayCacheData after = replayCacheData before ∧ ReplayContextProgress after before

private theorem ReplayCacheFrame.refl (s : parse.Input) : ReplayCacheFrame s s :=
  ⟨rfl, .refl _⟩

private theorem ReplayCacheFrame.trans {before mid after : parse.Input}
    (first : ReplayCacheFrame before mid) (last : ReplayCacheFrame mid after) : ReplayCacheFrame before after :=
  ⟨last.1.trans first.1, last.2.trans first.2⟩

private def ReplayRollbackFrame (before after : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop :=
  ArenasExtend before after ∧ after.transaction = before.transaction ∧
    after.views.native_modules = before.views.native_modules ∧ after.views.native_indices = before.views.native_indices ∧
    ∃ rows, RepPacked after rows ∧ RepMarksM after k { g with rows } ctr ∧ RepCachesFailed after ∧
      ReplayCacheFrame before after

private theorem ReplayRollbackFrame.prepend {before mid after : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (grow : ArenasExtend before mid) (transaction : mid.transaction = before.transaction)
    (modules : mid.views.native_modules = before.views.native_modules)
    (indices : mid.views.native_indices = before.views.native_indices)
    (data : ReplayCacheFrame before mid)
    (frame : ReplayRollbackFrame mid after k g ctr) : ReplayRollbackFrame before after k g ctr := by
  obtain ⟨ext, tx, mn, ni, rows, packed, marks, caches, kept⟩ := frame
  exact ⟨grow.trans ext, tx.trans transaction, mn.trans modules, ni.trans indices, rows, packed,
    marks, caches, data.trans kept⟩

private theorem ReplayRollbackFrame.refl {s : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rows : U32 → Option env.Decl} (packed : RepPacked s rows) (marks : RepMarksM s k g ctr)
    (caches : RepCachesFailed s) : ReplayRollbackFrame s s k g ctr :=
  ⟨ArenasExtend.refl _, rfl, rfl, rfl, rows, packed, { marks with model := { marks.model with } }, caches, .refl _⟩

private theorem replayRegisterEffects {before after : parse.views.ModuleViews}
    {key display : U32} {ev : env.Environment} {changed : Bool}
    (call : before.register key display ev = .ok (changed, after)) :
    after = { before with
      owners := after.owners
      next_row := after.next_row
      copies := after.copies
      copy_of := after.copy_of
      repeated := after.repeated
      «local» := after.«local»
      generation := after.generation } ∧
    (∀ snaps, Journaled before.copies snaps → Journaled after.copies snaps ∧ after.copies.flat = before.copies.flat) ∧
    (∀ snaps, Journaled before.copy_of snaps → Journaled after.copy_of snaps ∧ after.copy_of.flat = before.copy_of.flat) ∧
    (∀ snaps, ModuleCodec.OwnerJournaled before.owners snaps →
      ModuleCodec.OwnerJournaled after.owners snaps ∧ after.owners.base = before.owners.base) ∧
    (BaseLenWF before.repeated → BaseExtends before.repeated after.repeated) := by
  have registration : OwnerRegistrations [key] before after := .cons call .nil
  have ownerFrame : ∀ stamps, ModuleCodec.OwnerJournaled before.owners stamps →
      ModuleCodec.OwnerJournaled after.owners stamps ∧ after.owners.base = before.owners.base :=
    fun _ journal => registration.journal journal
  unfold parse.views.ModuleViews.register at call
  cases current : before.current with
  | none =>
    rw [current] at call
    cases Result.ok_injective call
    exact ⟨by rw [← current], fun stamps journal => ⟨journal, rfl⟩,
      fun stamps journal => ⟨journal, rfl⟩, ownerFrame, BaseExtends.refl⟩
  | some view =>
    rw [current] at call
    simp only [lift, bind_ok] at call
    iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨nextRow, row⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨owners, _, call⟩ := bind_eq_ok call
    split at call
    · obtain ⟨found, _, call⟩ := bind_eq_ok call
      cases found with
      | none =>
        cases Result.ok_injective call
        exact ⟨rfl, fun stamps journal => ⟨journal, rfl⟩,
          fun stamps journal => ⟨journal, rfl⟩, ownerFrame, BaseExtends.refl⟩
      | some copies =>
        iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · cases Result.ok_injective call
          exact ⟨rfl, fun stamps journal => ⟨journal, rfl⟩,
            fun stamps journal => ⟨journal, rfl⟩, ownerFrame, BaseExtends.refl⟩
        · obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨_, wrote, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact ⟨rfl, fun stamps journal => journaled_insert _ _ _ _ lawfulKey_u32 journal wrote,
            fun stamps journal => ⟨journal, rfl⟩, ownerFrame, BaseExtends.refl⟩
    · obtain ⟨found, _, call⟩ := bind_eq_ok call
      obtain ⟨⟨repeated, copies⟩, prepared, call⟩ := bind_eq_ok call
      have grows (valid : BaseLenWF before.repeated) : BaseExtends before.repeated repeated := by
        cases found with
        | some stored =>
          obtain ⟨_, _, prepared⟩ := bind_eq_ok prepared
          cases Result.ok_injective prepared
          exact BaseExtends.refl valid
        | none =>
          obtain ⟨_, pushed, prepared⟩ := bind_eq_ok prepared
          iterate 3 obtain ⟨_, _, prepared⟩ := bind_eq_ok prepared
          cases Result.ok_injective prepared
          exact (base_push_extends_and_index (r := U32.Insts.Leap_kernelStoragePageRecord) valid pushed).1
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨_, copiesAt, call⟩ := bind_eq_ok call
      obtain ⟨_, copyOfAt, call⟩ := bind_eq_ok call
      iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨rfl, fun stamps journal => journaled_insert _ _ _ _ lawfulKey_u32 journal copiesAt,
          fun stamps journal => journaled_insert _ _ _ _ lawfulKey_u32 journal copyOfAt, ownerFrame, grows⟩
      · cases Result.ok_injective call
        exact ⟨rfl, fun stamps journal => journaled_insert _ _ _ _ lawfulKey_u32 journal copiesAt,
          fun stamps journal => journaled_insert _ _ _ _ lawfulKey_u32 journal copyOfAt, ownerFrame, grows⟩

private theorem replayQuotientState {cfg : limits.Config} {s s' : parse.Input} {row : env.Decl} {display : U32}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : quotientReplayedAt cfg s row display = .ok (status, s')) :
    s' = { s with t := s'.t, env := s'.env } ∧
      (s'.env = s.env ∨ ∃ h, s.env.name (toStr "Quot.mk") = .ok (h, s'.env)) := by
  unfold quotientReplayedAt at call
  split at call
  · simp only [lift, bind_ok] at call
    iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨read, _, call⟩ := bind_eq_ok call
    cases read with
    | Err err => cases Result.ok_injective call; exact ⟨rfl, .inl rfl⟩
    | Ok nm =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨rfl, .inl rfl⟩
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨family, _, call⟩ := bind_eq_ok call
        cases family with
        | Err err =>
          obtain ⟨_, _, call⟩ := bind_eq_ok call
          cases Result.ok_injective call
          exact ⟨rfl, .inl rfl⟩
        | Ok former =>
          iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨mk, lookedUp, call⟩ := bind_eq_ok call
          have envAt : match mk with
            | .inl (env, mk) => env = s.env ∨ ∃ h, s.env.name (toStr "Quot.mk") = .ok (h, env)
            | .inr (_, out) => out = { s with env := out.env } ∧
                ∃ h, s.env.name (toStr "Quot.mk") = .ok (h, out.env) := by
            split at lookedUp
            · obtain ⟨⟨key, env⟩, named, lookedUp⟩ := bind_eq_ok lookedUp
              obtain ⟨_, _, lookedUp⟩ := bind_eq_ok lookedUp
              obtain ⟨ctor, _, lookedUp⟩ := bind_eq_ok lookedUp
              cases ctor with
              | Ok key' =>
                cases Result.ok_injective lookedUp
                exact .inr ⟨key, named⟩
              | Err err =>
                obtain ⟨_, _, lookedUp⟩ := bind_eq_ok lookedUp
                cases Result.ok_injective lookedUp
                exact ⟨rfl, key, named⟩
            · cases Result.ok_injective lookedUp
              exact .inl rfl
          cases mk with
          | inr stopped =>
            cases Result.ok_injective call
            have terms := congrArg (·.t) envAt.1
            exact ⟨envAt.1.trans (by rw [terms]), .inr envAt.2⟩
          | inl pair =>
            obtain ⟨env, mk⟩ := pair
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            obtain ⟨expected, found, call⟩ := bind_eq_ok call
            cases expected with
            | inr stopped =>
              obtain ⟨failure, state⟩ := stopped
              have same : state = { s with env } := by
                split at found
                · obtain ⟨_, _, found⟩ := bind_eq_ok found
                  obtain ⟨eq, _, found⟩ := bind_eq_ok found
                  cases eq with
                  | Ok key => cases Result.ok_injective found
                  | Err err =>
                    obtain ⟨_, _, found⟩ := bind_eq_ok found
                    cases Result.ok_injective found
                    rfl
                · cases Result.ok_injective found
              have returned := (Prod.mk.inj (Result.ok_injective call)).2
              rw [← returned, same]
              exact ⟨rfl, envAt⟩
            | inl eq =>
              obtain ⟨_, _, call⟩ := bind_eq_ok call
              obtain ⟨⟨_, checked⟩, run, call⟩ := bind_eq_ok call
              have returned : s' = checked := by
                unwind call
                all_goals (cases Result.ok_injective call; rfl)
              subst s'
              have frame : checked = { s with t := checked.t, env } := quotient_primitive_frame run
              have kept : checked.env = env := congrArg (·.env) frame
              exact ⟨kept.symm ▸ frame, kept.symm ▸ envAt⟩
  · exact (fail_not_ok call).elim

private theorem replayRegistration_marks {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {key display : U32}
    (prior : RepMarksM s k g ctr) (caches : RepCachesFailed s) (active : g.marks ≠ [])
    (call : parse.views.Input.register_artifact_declaration s key display = .ok s') :
    s'.transaction = s.transaction ∧
      s'.views.native_modules = s.views.native_modules ∧ s'.views.native_indices = s.views.native_indices ∧
      RepMarksM s' k g ctr ∧ RepCachesFailed s' ∧ ReplayCacheFrame s s' := by
  unfold parse.views.Input.register_artifact_declaration at call
  obtain ⟨⟨flag, views⟩, registered, call⟩ := bind_eq_ok call
  have ⟨shape, progress⟩ :
      s' = { s with views, context := s'.context, generations := s'.generations } ∧ ReplayContextProgress s' s := by
    cases flag
    · cases Result.ok_injective call
      exact ⟨rfl, .refl _⟩
    · obtain ⟨returned, _, progress⟩ := refresh_context_progress call
      exact ⟨returned, progress, fun prior => ContextWellFormed.refresh (before := { s with views })
        (prior.of_context rfl (le_refl _)) call⟩
  obtain ⟨viewShape, copyJournal, copyOfJournal, ownerJournal, repeats⟩ := replayRegisterEffects registered
  have repeated := repeats prior.repeatedWF
  obtain ⟨copies, flatCopies⟩ := copyJournal _ prior.copies.1
  obtain ⟨routes, flatRoutes⟩ := copyOfJournal _ prior.copyOf.1
  obtain ⟨owners, ownerBase⟩ := ownerJournal _ prior.ownerUndo.1
  have savedPrefix (saved : parse.views.ModuleViews) (old : ViewPrefixes saved s.views) :
      ViewPrefixes saved views := by
    have read := old.repeated.trans repeated
    rw [viewShape] at read ⊢
    exact ⟨old.lengths, old.closures, old.names, old.parents, old.identities,
      read, old.blocks, old.active⟩
  have chain := extendCheckpointChain prior.viewChain savedPrefix
  have data : ReplayCacheFrame s s' :=
    ⟨by rw [shape], progress⟩
  rw [shape] at data ⊢
  refine ⟨rfl, ?_, ?_, ?_, ⟨caches.baseHolder, caches.constant⟩, data⟩
  · rw [viewShape]
  · rw [viewShape]
  · refine { prior with
      modules := ?_
      ordinals := ?_
      artifacts := ?_
      copies := ⟨copies, fun m mem => flatCopies.trans (prior.copies.2 m mem)⟩
      copyOf := ⟨routes, fun m mem => flatRoutes.trans (prior.copyOf.2 m mem)⟩
      ownerUndo := ⟨owners, fun m mem => ownerBase.trans (prior.ownerUndo.2.1 m mem),
        fun closed => (active closed).elim⟩
      repeatedWF := repeated.2.1
      parentsIdentitiesWF := by
        change BaseLenWF views.parents ∧ BaseLenWF views.identities
        rw [viewShape]
        exact prior.parentsIdentitiesWF
      natives := by
        rw [congrArg (·.native_modules) viewShape, congrArg (·.native_indices) viewShape]
        exact prior.natives
      savedBaseLen := prior.savedBaseLen
      savedPackedHints := prior.savedPackedHints
      savedBaseImage := prior.savedBaseImage
      viewChain := chain }
    · change ViewMapJournaled (·.modules) views g.marks
      have same := congrArg (·.modules) viewShape
      simpa only [ViewMapJournaled, same] using prior.modules
    · change ViewMapJournaled (·.ordinals_by_name) views g.marks
      have same := congrArg (·.ordinals_by_name) viewShape
      simpa only [ViewMapJournaled, same] using prior.ordinals
    · change ViewMapJournaled (·.artifacts) views g.marks
      have same := congrArg (·.artifacts) viewShape
      simpa only [ViewMapJournaled, same] using prior.artifacts


private theorem replayPutWritten {before after : env.Environment} {d : alloc.sync.Arc env.Decl}
    (call : before.put d = .ok after) :
    (after.written = none ↔ before.written = none) ∧ after.compact_name_intern = before.compact_name_intern := by
  unfold env.Environment.put at call
  simp only [lift, bind_ok] at call
  split at call
  · obtain ⟨⟨map, back⟩, mutRun, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨by rw [(decls_mut_back_fields mutRun _).2.2.2.2], (decls_mut_back_fields mutRun _).2.2.2.1⟩
  · rename_i old prior
    obtain ⟨written, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨map, back⟩, mutRun, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨by simp [(decls_mut_back_fields mutRun _).2.2.2.2, prior], (decls_mut_back_fields mutRun _).2.2.2.1⟩

private theorem replayInsertWritten {before after : env.Environment} {d : env.Decl}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (call : env.Environment.insert before d = .ok (status, after)) :
    (after.written = none ↔ before.written = none) ∧ after.compact_name_intern = before.compact_name_intern := by
  unfold env.Environment.insert env.Environment.insert_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  unwind call using [replayPutWritten]
  all_goals
    cases Result.ok_injective call
    first | exact ⟨Iff.rfl, rfl⟩ | assumption


private theorem ReplayEnvBacking.of_insert {ev ev' : env.Environment} {d : env.Decl} {status : BlockVerdict}
    (call : ev.insert d = .ok (status, ev')) : ReplayEnvBacking ev ev' := by
  obtain ⟨names, display, keys, intern⟩ := env_insert_name_tables call
  refine ⟨congrArg (·.base) names, congrArg (·.base) keys, congrArg (·.flat) display,
    congrArg (·.flat) intern, ?_⟩
  unfold env.Environment.insert env.Environment.insert_arc at call
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  obtain ⟨held, _, call⟩ := bind_eq_ok call
  obtain ⟨step, choose, call⟩ := bind_eq_ok call
  have kept : (match step with | .inl out => out | .inr out => out.2).decls.flat = ev.decls.flat := by
    split at choose
    · cases Result.ok_injective choose
      rfl
    · obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have mapKept : (match path with | .inl map => map | .inr out => out.2.decls).flat = ev.decls.flat := by
        split at select
        · obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective select
            rw [restore]
          · obtain ⟨⟨added, written⟩, insert, select⟩ := bind_eq_ok select
            unwind select
            all_goals
              cases Result.ok_injective select
              change (back (some written)).flat = ev.decls.flat
              rw [restore]
              exact map_insert_if_absent_flat insert
        · cases Result.ok_injective select
          rfl
      cases path <;> cases Result.ok_injective choose <;> exact mapKept
  cases step with
  | inl out =>
    obtain ⟨present, _, call⟩ := bind_eq_ok call
    split at call
    · unwind call
      cases Result.ok_injective call
      exact kept
    · obtain ⟨_, inserted, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact (env_put_decls_flat inserted).trans kept
  | inr out =>
    cases Result.ok_injective call
    exact kept

private theorem string_literal_support_rootView {s s' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.string_literal_support s = .ok (r, s')) :
    s'.root_view = s.root_view := by
  unfold parse.Input.string_literal_support at hcall
  unwind hcall
  all_goals cases Result.ok_injective hcall; rfl

private def rootViewOut (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)) : Option U32 :=
  match res with | .inl out => out.root_view | .inr (_, out) => out.root_view

private abbrev UninterpretedExprSeen :=
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev UninterpretedExprNext := parse.Input × UninterpretedExprSeen × alloc.vec.Vec U32

private noncomputable def readUninterpretedConstUniverses (params : Slice U32) (self : parse.Input)
    (root expr headKey : U32) (rejectsUnsafe empty : Bool) (m : scope_backend.Meta)
    (storage : scope_backend.Storage)
    (header : UninterpretedExprSeen × alloc.vec.Vec U32 × Usize) :
    Result ((BlockVerdict × term.Terms) ⊕ UninterpretedExprNext) := do
  let (seen, todo, arity) := header
  let levels ← if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
    else do
      let terms ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t
      scope_backend.Storage.const_universe_args terms expr
  let levelCount ← smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U32) levels
  let checked : (error_ast.Error error.Diagnostic × term.Terms) ⊕ UninterpretedExprNext ←
    if arity != levelCount then do
      let errorCount ← smallvec.SmallVec.len (ArrayT4.Insts.SmallvecArray U32) levels
      let err ← error.universe_arity self.env headKey arity errorCount
      Result.ok (.inl (err, self.t))
    else do
      let args ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT4.Insts.SmallvecArray U32) levels
      let iter ← core.slice.Slice.iter args
      let walked ← parse.Input.check_uninterpreted_expr_loop0_loop0 params iter self root rejectsUnsafe
        m seen todo expr expr headKey empty storage headKey empty arity levels args
      match walked with
      | .inl out => Result.ok (.inr (out, seen, todo))
      | .inr stopped =>
        let (err, out) := stopped
        Result.ok (.inl (err, out.t))
  match checked with
  | .inl stopped =>
    let (err, terms) := stopped
    Result.ok (.inl (.Err err, terms))
  | .inr next => Result.ok (.inr next)

private theorem uninterpreted_const_rootView {params : Slice U32} {self : parse.Input}
    {root expr headKey : U32} {rejectsUnsafe empty : Bool} {m : scope_backend.Meta}
    {storage : scope_backend.Storage} {next : UninterpretedExprNext}
    {header : UninterpretedExprSeen × alloc.vec.Vec U32 × Usize}
    (read : readUninterpretedConstUniverses params self root expr headKey rejectsUnsafe empty m storage header =
      .ok (.inr next)) : next.1.root_view = self.root_view := by
  obtain ⟨seen, todo, arity⟩ := header
  unfold readUninterpretedConstUniverses at read
  iterate 2 obtain ⟨value, readAt, read⟩ := bind_eq_ok read
  obtain ⟨checked, visited, read⟩ := bind_eq_ok read
  cases checked with
  | inl stopped => cases Result.ok_injective read
  | inr ready =>
    cases Result.ok_injective read
    split at visited
    · iterate 2 obtain ⟨value, readAt, visited⟩ := bind_eq_ok visited
      cases Result.ok_injective visited
    · iterate 2 obtain ⟨value, readAt, visited⟩ := bind_eq_ok visited
      obtain ⟨walked, walk, visited⟩ := bind_eq_ok visited
      cases walked with
      | inr stopped =>
        obtain ⟨err, out⟩ := stopped
        cases Result.ok_injective visited
      | inl out =>
        cases Result.ok_injective visited
        exact congrArg (·.root_view) (check_uninterpreted_expr_loop0_loop0_eq' walk)

private abbrev UninterpretedExprChildren := UninterpretedExprSeen × alloc.vec.Vec U32 × U32 × U32

private abbrev UninterpretedExprExit := UninterpretedExprNext ⊕ (BlockVerdict × parse.Input)

private abbrev UninterpretedExprVisit := UninterpretedExprChildren ⊕ UninterpretedExprExit

private def uninterpretedExitRootView (self : parse.Input) (exit : UninterpretedExprExit) : Prop :=
  match exit with
  | .inl next => next.1.root_view = self.root_view
  | .inr stopped => stopped.2.root_view = self.root_view

private def uninterpretedVisitRootView (self : parse.Input) (step : UninterpretedExprVisit) : Prop :=
  match step with
  | .inl _ => True
  | .inr exit => uninterpretedExitRootView self exit

private theorem uninterpreted_visit_return {self : parse.Input}
    {actual step : UninterpretedExprVisit}
    (returned : Result.ok actual = .ok step) (kept : uninterpretedVisitRootView self actual) :
    uninterpretedVisitRootView self step :=
  Result.ok_injective returned ▸ kept

private theorem uninterpreted_finish_visit_rootView {self : parse.Input}
    {step : UninterpretedExprVisit} {next : UninterpretedExprExit}
    (kept : uninterpretedVisitRootView self step)
    (read : (match step with
      | .inl children => do
        let (seen, todo, a, b) := children
        let todo ← alloc.vec.Vec.push todo a
        let todo ← alloc.vec.Vec.push todo b
        Result.ok (Sum.inl (self, seen, todo) : UninterpretedExprExit)
      | .inr exit => Result.ok exit) = .ok next) :
    uninterpretedExitRootView self next := by
  cases step with
  | inl children =>
    obtain ⟨seen, todo, a, b⟩ := children
    obtain ⟨todo, pushedA, read⟩ := bind_eq_ok read
    obtain ⟨todo, pushedB, read⟩ := bind_eq_ok read
    exact Result.ok_injective read ▸ rfl
  | inr exit =>
    exact Result.ok_injective read ▸ kept

private theorem check_uninterpreted_expr_loop0_rootView (params : Slice U32)
    (scope : Slice (U32 × Usize)) (root : U32) (rejects_unsafe : Bool) (m : scope_backend.Meta) :
    ∀ (todo : alloc.vec.Vec U32) (self : parse.Input)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.check_uninterpreted_expr_loop0 params scope todo self root rejects_unsafe m seen = .ok res →
      rootViewOut res = self.root_view := by
  partial_induct parse.Input.check_uninterpreted_expr_loop0
  intro loop ih todo self seen res h
  obtain ⟨⟨found, tail⟩, _, h⟩ := bind_eq_ok h
  cases found with
  | none => cases Result.ok_injective h; rfl
  | some expr =>
    obtain ⟨⟨fresh, seen'⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨view, _, h⟩ := bind_eq_ok h
      obtain ⟨step, visited, h⟩ := bind_eq_ok h
      have preserved : uninterpretedVisitRootView self step := by
        clear * - view visited
        cases view
        case Str =>
          obtain ⟨⟨status, next⟩, support, visited⟩ := bind_eq_ok visited
          cases status <;> exact uninterpreted_visit_return visited (string_literal_support_rootView support)
        case Const =>
          iterate 3 obtain ⟨_, _, visited⟩ := bind_eq_ok visited
          split at visited
          · obtain ⟨_, _, visited⟩ := bind_eq_ok visited
            exact uninterpreted_visit_return visited rfl
          · iterate 2 obtain ⟨_, _, visited⟩ := bind_eq_ok visited
            obtain ⟨choice, _, visited⟩ := bind_eq_ok visited
            obtain ⟨decoded, decodedAt, visited⟩ := bind_eq_ok visited
            cases decoded with
            | inl stopped =>
              exact uninterpreted_visit_return visited rfl
            | inr next =>
              apply uninterpreted_visit_return visited
              cases choice with
              | inr rejected => cases Result.ok_injective decodedAt
              | inl header => exact uninterpreted_const_rootView (header := header) decodedAt
        case Proj =>
          iterate 3 obtain ⟨_, _, visited⟩ := bind_eq_ok visited
          split at visited
          · obtain ⟨_, _, visited⟩ := bind_eq_ok visited
            exact uninterpreted_visit_return visited rfl
          · obtain ⟨decl, _, visited⟩ := bind_eq_ok visited
            obtain ⟨phase, picked, visited⟩ := bind_eq_ok visited
            cases phase with
            | inl refused =>
              exact uninterpreted_visit_return visited rfl
            | inr next =>
              apply uninterpreted_visit_return visited
              cases decl with
              | Err err => cases Result.ok_injective picked
              | Ok row =>
                obtain ⟨checked, _, picked⟩ := bind_eq_ok picked
                cases checked with
                | inr refused => cases Result.ok_injective picked
                | inl ready =>
                  obtain ⟨_, _⟩ := ready
                  obtain ⟨_, _, picked⟩ := bind_eq_ok picked
                  cases Result.ok_injective picked
                  rfl
        case Let =>
          iterate 3 obtain ⟨_, _, visited⟩ := bind_eq_ok visited
          exact uninterpreted_visit_return visited rfl
        case Nat =>
          iterate 2 obtain ⟨_, _, visited⟩ := bind_eq_ok visited
          split at visited <;> exact uninterpreted_visit_return visited rfl
        case «Sort» =>
          obtain ⟨_, _, visited⟩ := bind_eq_ok visited
          split at visited
          · exact uninterpreted_visit_return visited rfl
          · obtain ⟨_, _, visited⟩ := bind_eq_ok visited
            exact uninterpreted_visit_return visited rfl
        all_goals exact uninterpreted_visit_return visited (by first | rfl | exact True.intro)
      obtain ⟨next, nextAt, h⟩ := bind_eq_ok h
      have rootView := uninterpreted_finish_visit_rootView preserved nextAt
      obtain ⟨selected, selectedAt, h⟩ := bind_eq_ok h
      cases next with
      | inl next =>
        obtain ⟨after, seen', todo'⟩ := next
        cases Result.ok_injective selectedAt
        exact (ih _ _ _ _ h).trans rootView
      | inr stopped =>
        cases Result.ok_injective selectedAt
        cases Result.ok_injective h
        exact rootView
    · exact ih _ _ _ _ h

private theorem check_uninterpreted_expr_rootView {s s' : parse.Input}
    {root : U32} {params : Slice U32} {scope : Slice (U32 × Usize)} {rejects_unsafe : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcall : parse.Input.check_uninterpreted_expr s root params scope rejects_unsafe = .ok (r, s')) :
    s'.root_view = s.root_view := by
  unfold parse.Input.check_uninterpreted_expr at hcall
  unwind hcall
  all_goals first
    | (cases Result.ok_injective hcall; rfl)
    | (cases Result.ok_injective hcall
       exact check_uninterpreted_expr_loop0_rootView params scope root rejects_unsafe _ _ _ _ _ ‹_›)

private theorem replayMarks_fields {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (prior : RepMarksM s k g ctr) (kept : RepFieldsEq s s') (hrootView : s'.root_view = s.root_view) :
    RepMarksM s' k g ctr := by
  refine { prior with
    rootView := fun i m mk hm hmk hv => hrootView.trans (prior.rootView i m mk hm hmk hv)
    readers := by rw [kept.names, kept.levels, kept.exprs]; exact prior.readers
    transaction := kept.transaction.trans prior.transaction
    journaled := kept.env.symm ▸ prior.journaled
    modules := kept.views.symm ▸ prior.modules
    ordinals := kept.views.symm ▸ prior.ordinals
    artifacts := kept.views.symm ▸ prior.artifacts
    copies := kept.views.symm ▸ prior.copies
    copyOf := kept.views.symm ▸ prior.copyOf
    ownerUndo := by rw [kept.views]; exact prior.ownerUndo
    repeatedWF := by rw [kept.views]; exact prior.repeatedWF
    parentsIdentitiesWF := by rw [kept.views]; exact prior.parentsIdentitiesWF
    natives := by rw [kept.views]; exact prior.natives
    savedBaseLen := by rw [kept.t]; exact prior.savedBaseLen
    savedPackedHints := by rw [kept.t]; exact prior.savedPackedHints
    savedBaseImage := fun m hm img himg => replay_base_image (.of_eq kept.t)
      (kept.env ▸ ReplayEnvBacking.refl s.env) (prior.savedBaseImage m hm img himg)
    viewChain := by rw [kept.views]; exact prior.viewChain
    chain := by rw [kept.t]; exact prior.chain
    nameChain := by rw [kept.env]; exact prior.nameChain
    depUndo := by simpa only [DepUndoAt, kept.dependencies, kept.dependency_undo] using prior.depUndo
    outermost := by rw [kept.dependency_undo]; exact prior.outermost
    constant := by simpa only [kept.base_verdicts, kept.root, kept.threads] using prior.constant }

private theorem replayCaches_fields {s s' : parse.Input} (prior : RepCachesFailed s) (kept : RepFieldsEq s s') :
    RepCachesFailed s' := by
  refine ⟨?_, ?_⟩
  · rw [kept.t, kept.env, kept.base_verdicts]
    exact prior.baseHolder
  · simpa only [kept.recording_deps, kept.env] using prior.constant


private theorem replayCaches_kept {s s' : parse.Input}
    (prior : RepCachesFailed s) (grow : ArenasExtend s s')
    (base : s'.base_verdicts = s.base_verdicts) (recording : s'.recording_deps = s.recording_deps)
    (kept : RowsKept s.env s'.env) (written : s'.env.written = none) :
    RepCachesFailed s' := by
  refine ⟨?_, recording.trans prior.constant.1, written⟩
  rw [base]
  obtain ⟨_, _, nodes, levels, names, keys⟩ := grow
  exact prior.baseHolder.grow nodes levels (.of_extends keys) (.of_extends names) kept

private theorem replayRowsKept {s s' : parse.Input} {before after : U32 → Option env.Decl}
    (hp : RepPacked s before) (hp' : RepPacked s' after)
    (old : ∀ n d, before n = some d → after n = some d) : RowsKept s.env s'.env := by
  intro n d found
  have row := Result.ok_injective ((hp.envRows.map n).symm.trans found)
  exact ⟨d, (hp'.envRows.map n).trans (congrArg Result.ok (old n d row)), RowKept.refl d⟩

private theorem replayInsert_marks {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {d : env.Decl} {status : BlockVerdict} {before after : U32 → Option env.Decl}
    (prior : RepMarksM s k g ctr) (caches : RepCachesFailed s)
    (pre : RepPacked s before) (post : RepPacked s' after)
    (grow : ArenasExtend s s') (rows : ∀ n raw, before n = some raw → after n = some raw)
    (core : s' = { s with env := s'.env, context := s'.context, generations := s'.generations })
    (progress : ReplayContextProgress s' s) (call : s.insert_decl d = .ok (status, s')) :
    s'.transaction = s.transaction ∧
      s'.views.native_modules = s.views.native_modules ∧ s'.views.native_indices = s.views.native_indices ∧
      RepMarksM s' k g ctr ∧ RepCachesFailed s' := by
  have shape := ReplayNameState.of_core core progress
  have inserted : s.env.insert d = .ok (status, s'.env) := by
    cases status with
    | Err _ => exact insert_decl_env_err call
    | Ok done => cases done; exact insert_decl_env call
  exact ⟨congrArg (·.transaction) core, congrArg (·.views.native_modules) core,
    congrArg (·.views.native_indices) core,
    replayMarks_names prior grow shape (.of_insert inserted) (env_insert_journaled prior.journaled inserted),
    replayCaches_kept caches grow (congrArg (·.base_verdicts) core) (congrArg (·.recording_deps) core)
      (replayRowsKept pre post rows) ((replayInsertWritten inserted).1.mpr caches.constant.2)⟩


private def ReplayMutualInvariant (start live : parse.Input) (k : Model.KM) (g : RepGhost) (ctr : Nat) : Prop :=
  RepMarksM live k g ctr ∧ NameTablesOK live.env ∧ live.env.written = none ∧
    live.views = start.views ∧ live.recording_deps = start.recording_deps ∧ live.base_verdicts = start.base_verdicts ∧
    ReplayCacheFrame start live

private theorem ReplayMutualInvariant.of_fields {start input output : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (prior : ReplayMutualInvariant start input k g ctr) (fields : RepFieldsEq input output)
    (hrootView : output.root_view = input.root_view) :
    ReplayMutualInvariant start output k g ctr := by
  obtain ⟨marks, tables, written, views, rec, verdicts, data⟩ := prior
  exact ⟨replayMarks_fields marks fields hrootView, fields.env.symm ▸ tables, (congrArg (·.written) fields.env).trans written,
    fields.views.trans views, fields.recording_deps.trans rec, fields.base_verdicts.trans verdicts,
    data.trans ⟨by simp only [replayCacheData, fields.package_verdicts, fields.stores, fields.fingerprints,
      fields.names, fields.levels, fields.exprs, fields.dependencies], .of_eq fields.context fields.generations⟩⟩

private theorem ReplayMutualInvariant.insert {start input output : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {d : env.Decl} {status : BlockVerdict}
    (prior : ReplayMutualInvariant start input k g ctr)
    (call : input.insert_decl d = .ok (status, output)) :
    ReplayMutualInvariant start output k g ctr := by
  obtain ⟨marks, tables, written, views, rec, verdicts, data⟩ := prior
  have inserted : input.env.insert d = .ok (status, output.env) := by
    cases status with
    | Err _ => exact insert_decl_env_err call
    | Ok done => cases done; exact insert_decl_env call
  obtain ⟨names, named, keys, intern⟩ := env_insert_name_tables inserted
  change output.env.names = input.env.names at names
  change output.env.name_keys = input.env.name_keys at keys
  obtain ⟨shape, progress⟩ := replay_insert_decl_context call
  have terms := congrArg (·.t) shape
  have grow : ArenasExtend input output := by
    simpa only [ArenasExtend, NamesPrefix, terms, names, keys] using ArenasExtend.refl input
  exact ⟨replayMarks_names marks grow (.of_core shape progress) (.of_insert inserted)
      (env_insert_journaled marks.journaled inserted),
    tables.congr names named keys intern, (replayInsertWritten inserted).1.mpr written,
    (congrArg (·.views) shape).trans views, (congrArg (·.recording_deps) shape).trans rec,
    (congrArg (·.base_verdicts) shape).trans verdicts,
    data.trans ⟨by rw [shape], progress⟩⟩

private theorem replayMutualInsert {start : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ iter input result,
      ReplayMutualInvariant start input k g ctr →
      parse.Input.mutual_definitions_loop0_loop0 iter input names scope = .ok result →
      ReplayMutualInvariant start (match result with | .inl out => out | .inr (_, out) => out) k g ctr := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter input result prior call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none => cases Result.ok_injective call; exact prior
  | some entry =>
    rcases entry with ⟨_, _⟩
    obtain ⟨⟨status, next⟩, inserted, call⟩ := bind_eq_ok call
    have kept := prior.insert inserted
    cases status with
    | Err _ => cases Result.ok_injective call; exact kept
    | Ok done =>
      cases done
      simp only [lift, bind_ok] at call
      exact ih rest _ result (kept.of_fields (.of_count (next.count.wrapping_add 1#usize)) rfl) call

private theorem ReplayMutualInvariant.checkExpr {start input output : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {root : U32}
    {params : Slice U32} {scope : Slice (U32 × Usize)} {rejectsUnsafe : Bool} {status : BlockVerdict}
    (prior : ReplayMutualInvariant start input k g ctr)
    (call : input.check_uninterpreted_expr root params scope rejectsUnsafe = .ok (status, output)) :
    ReplayMutualInvariant start output k g ctr := by
  have step := check_uninterpreted_expr_repStep prior.2.1 call
  exact prior.of_fields step.fields (check_uninterpreted_expr_rootView call)

private theorem replayMutualCheck {start : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : alloc.vec.Vec (env.Decl × U32)} {names : alloc.vec.Vec U32} {scope : alloc.vec.Vec (U32 × Usize)} :
    ∀ input iter result,
      ReplayMutualInvariant start input k g ctr →
      (∀ pair ∈ sliceRest iter, ∃ hints, pair.1.kind = .Definition pair.2 hints) →
      parse.Input.mutual_definitions_loop0 input defs names scope iter = .ok result →
      ReplayMutualInvariant start (match result with | .inr out => out | .inl (_, out) => out) k g ctr := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih input iter result prior definitions call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨step, checked, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    obtain ⟨iter, _, checked⟩ := bind_eq_ok checked
    obtain ⟨inserted, write, checked⟩ := bind_eq_ok checked
    have frame := replayMutualInsert iter input inserted prior write
    cases inserted with
    | inr stopped =>
      obtain ⟨status, out⟩ := stopped
      cases Result.ok_injective checked
      cases Result.ok_injective call
      exact frame
    | inl out =>
      cases Result.ok_injective checked
      cases Result.ok_injective call
      exact frame
  | some member =>
    obtain ⟨head, remainder⟩ := slice_next_rest popped
    have present : member ∈ sliceRest iter := List.mem_of_head? head.symm
    obtain ⟨hints, defKind⟩ := definitions member present
    have restDefs : ∀ pair ∈ sliceRest rest, ∃ hints, pair.1.kind = .Definition pair.2 hints := by
      intro entry mem
      rw [remainder] at mem
      exact definitions entry (List.mem_of_mem_tail mem)
    obtain ⟨row, term⟩ := member
    cases step with
    | inl rejected =>
      simp only at call
      cases Result.ok_injective call
      unwind checked
      all_goals (cases Result.ok_injective checked)
      all_goals first
        | exact prior
        | exact prior.checkExpr (by assumption)
        | exact (prior.checkExpr (by assumption)).checkExpr (by assumption)
        | (have next := (prior.checkExpr (by assumption)).checkExpr (by assumption)
           have kept := Layered.Check.validate_definition_terms defKind (by assumption)
           simpa only [kept] using next)
    | inr success =>
      cases success with
      | inr _ =>
        unwind checked
        all_goals cases Result.ok_injective checked
      | inl state =>
        obtain ⟨next, nextDecls, nextNames, nextScope, nextIter⟩ := state
        have kept : ReplayMutualInvariant start next k g ctr ∧
            nextDecls = defs ∧ nextNames = names ∧ nextScope = scope ∧ nextIter = rest := by
          unwind checked
          all_goals (cases Result.ok_injective checked)
          have next := (prior.checkExpr (by assumption)).checkExpr (by assumption)
          have kept := Layered.Check.validate_definition_terms defKind (by assumption)
          exact ⟨by simpa only [kept] using next, rfl, rfl, rfl, rfl⟩
        obtain ⟨frame, defsEq, namesEq, scopeEq, iterEq⟩ := kept
        simp only [defsEq, namesEq, scopeEq, iterEq] at call
        exact ih next rest result frame restDefs call

private theorem replayRecheckMarks {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : alloc.vec.Vec (env.Decl × U32)} {status : BlockVerdict}
    (marks : RepMarksM s k g ctr) (tables : NameTablesOK s.env)
    (written : s.env.written = none)
    (definitions : ∀ pair ∈ defs.val, ∃ hints, pair.1.kind = .Definition pair.2 hints)
    (call : s.mutual_definitions defs = .ok (status, s')) :
    ReplayMutualInvariant s s' k g ctr := by
  let prior : ReplayMutualInvariant s s k g ctr := ⟨marks, tables, written, rfl, rfl, rfl, .refl _⟩
  unfold parse.Input.mutual_definitions at call
  iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact prior
  · iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨it, started, call⟩ := bind_eq_ok call
    obtain ⟨returned, validated, call⟩ := bind_eq_ok call
    have contents : sliceRest it = defs.val := by
      unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
        core.slice.Slice.iter at started
      cases Result.ok_injective started
      simp [sliceRest, alloc.vec.Vec.val]
    have frame := replayMutualCheck s it returned prior (fun p mem => definitions p (contents ▸ mem)) validated
    cases returned with
    | inr out =>
      cases Result.ok_injective call
      exact frame
    | inl stopped =>
      obtain ⟨_, _⟩ := stopped
      cases Result.ok_injective call
      exact frame


private theorem replayQuotNameSteps {before after : env.Environment} {key : U32}
    (call : before.name (toStr "Quot.mk") = .ok (key, after)) :
    DecoderNameSteps before after := by
  unfold env.Environment.name at call
  simp only [lift, bind_ok] at call
  obtain ⟨hit, _, call⟩ := bind_eq_ok call
  cases hit with
  | some _ =>
    cases Result.ok_injective call
    exact .refl _
  | none =>
    obtain ⟨bytes, asBytes, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    obtain ⟨_, _, quot, mk⟩ := quotient_mk_name_loop call
    exact .str (.str (.refl _) (.decoded (replayQuotText (text := "Quot") (by decide) (by decide))) quot)
      (.decoded (replayQuotText (text := "mk") (by decide) (by decide))) mk

private structure ReplayQuotientFrame (before after : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  shape : after = { before with t := after.t, env := after.env }
  nameRoute : after.env = before.env ∨ ∃ h, before.env.name (toStr "Quot.mk") = .ok (h, after.env)
  growth : ArenasExtend before after
  packed : RepPacked after rows
  terms : ReplayTermBacking before.t after.t

private theorem ReplayQuotientFrame.refl {s : parse.Input} {rows : U32 → Option env.Decl}
    (packed : RepPacked s rows) : ReplayQuotientFrame s s rows :=
  ⟨rfl, .inl rfl, .refl _, packed, .refl _⟩

private theorem ReplayQuotientFrame.afterName {s : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl} (packed : RepPacked { s with env := ev } rows)
    (growth : ArenasExtend s { s with env := ev })
    (nameRoute : ev = s.env ∨ ∃ h, s.env.name (toStr "Quot.mk") = .ok (h, ev)) :
    ReplayQuotientFrame s { s with env := ev } rows :=
  ⟨rfl, nameRoute, growth, packed, .refl _⟩

private theorem ReplayQuotientFrame.afterTerms {s out : parse.Input} {ev : env.Environment}
    {rows : U32 → Option env.Decl}
    (nameRoute : ev = s.env ∨ ∃ h, s.env.name (toStr "Quot.mk") = .ok (h, ev))
    (initial : ArenasExtend s { s with env := ev })
    (growth : ArenasExtend { s with env := ev } out) (packed : RepPacked out rows)
    (backing : ReplayTermBacking s.t out.t)
    (shape : out = { { s with env := ev } with t := out.t }) :
    ReplayQuotientFrame s out rows := by
  have envEq : out.env = ev := congrArg (·.env) shape
  exact ⟨shape.trans (by rw [envEq]), envEq.symm ▸ nameRoute, initial.trans growth, packed, backing⟩

private theorem ReplayQuotientFrame.rollback {s s' : parse.Input} {k : Model.KM}
    {g : RepGhost} {ctr : Nat} {rows : U32 → Option env.Decl}
    (frame : ReplayQuotientFrame s s' rows) (packed : RepPacked s rows)
    (marks : RepMarksM s k g ctr) (caches : RepCachesFailed s) :
    ReplayRollbackFrame s s' k g ctr := by
  have journals : EnvJournaled s'.env (g.marks.reverse.map (·.e0)) ∧ s'.env.written = s.env.written ∧
      ReplayEnvBacking s.env s'.env := by
    rcases frame.nameRoute with same | ⟨_, interned⟩
    · exact ⟨same.symm ▸ marks.journaled, congrArg (·.written) same, same.symm ▸ .refl _⟩
    · exact decoderNamesJournal (replayQuotNameSteps interned) packed.keys.keys packed.compactNone marks.journaled
  have marked := replayMarks_store marks frame.growth frame.shape frame.terms journals.2.2 journals.1
  have cached := replayCaches_store caches frame.growth frame.shape (replayRowsKept packed frame.packed fun _ _ h => h) journals.2.1
  exact ⟨frame.growth, congrArg (·.transaction) frame.shape, congrArg (·.views.native_modules) frame.shape,
    congrArg (·.views.native_indices) frame.shape, rows, frame.packed, { marked with model := { marked.model with } }, cached,
    ⟨by rw [frame.shape],
      .of_eq (congrArg (·.context) frame.shape) (congrArg (·.generations) frame.shape)⟩⟩

private theorem replayQuotientMarks {cfg : limits.Config} {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : env.Decl} {display : U32} {status : BlockVerdict} {rows : U32 → Option env.Decl}
    (packed : RepPacked s rows) (row : PackedDeclOK s raw)
    (marks : RepMarksM s k g ctr) (caches : RepCachesFailed s)
    (call : quotientReplayedAt cfg s raw display = .ok (status, s')) :
    ReplayRollbackFrame s s' k g ctr := by
  obtain ⟨shape, route⟩ := replayQuotientState call
  obtain ⟨grow, phys, backing⟩ := replayQuotientPacked packed row replayQuotientPrimitivePacked call
  exact ReplayQuotientFrame.rollback ⟨shape, route, grow, phys, backing⟩ packed marks caches


private theorem replayInsertBlock {directory : parse.artifact.decls.Directory}
    {reader : parse.artifact.wire.Reader} {start : Usize} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (active : g.marks ≠ []) :
    ∀ declarations input index returned prior,
      RepPacked input prior → RepMarksM input k g ctr → RepCachesFailed input →
      (∀ d ∈ declarations.val, PackedDeclOK input d) →
      parse.artifact.decls.BlockReader.read_block_loop0_loop1 directory declarations input reader start index =
        .ok returned →
      ReplayRollbackFrame input (match returned with | .inl (out, _) => out | .inr (_, out, _) => out) k g ctr := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop1
  intro loop ih declarations input index returned prior before marks caches rowOK call
  dsimp only at call
  obtain ⟨⟨item, rest⟩, popped, call⟩ := bind_eq_ok call
  obtain ⟨restEq, itemEq⟩ := vec_pop_last popped
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨.refl _, rfl, rfl, rfl, prior, before, { marks with model := { marks.model with } }, caches, .refl _⟩
  | some row =>
    obtain ⟨preceding, order⟩ := List.getLast?_eq_some_iff.mp itemEq.symm
    have restList : rest.val = preceding := by simp [restEq, order]
    have added : row ∈ declarations.val := by simp [order]
    have fromRest {d : env.Decl} (mem : d ∈ rest.val) : d ∈ declarations.val := by
      rw [order, ← restList]
      exact List.mem_append_left _ mem
    obtain ⟨⟨status, ins⟩, inserted, call⟩ := bind_eq_ok call
    obtain ⟨unchanged, insertProgress⟩ := replay_insert_decl_context inserted
    have terms : ins.t = input.t := congrArg (·.t) unchanged
    have owners : ins.views.owners = input.views.owners := congrArg (·.views.owners) unchanged
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      have env := env_insert_err (insert_decl_env_err inserted)
      have grow : ArenasExtend input ins := by
        simpa only [ArenasExtend, env, terms] using ArenasExtend.refl input
      have packed := before.store_congr env terms owners (congrArg (·.dependencies) unchanged)
      obtain ⟨tx, mn, ni, latter, check⟩ :=
        replayInsert_marks marks caches before packed grow (fun _ _ h => h) unchanged insertProgress inserted
      exact ⟨grow, tx, mn, ni, prior, packed, { latter with model := { latter.model with } }, check, ⟨by rw [unchanged], insertProgress⟩⟩
    | Ok admitted =>
      cases admitted
      simp only [lift, bind_ok] at call
      obtain ⟨display, _, call⟩ := bind_eq_ok call
      obtain ⟨next, registered, call⟩ := bind_eq_ok call
      obtain ⟨absent, put⟩ := insertDeclPacked before (rowOK row added) inserted
      have old (key) (d) (read : prior key = some d) :
          Function.update prior row.name (some row) key = some d := by
        by_cases hit : key = row.name
        · rw [hit, absent] at read
          cases read
        · rwa [Function.update_of_ne hit]
      obtain ⟨names, _, keys, _⟩ := env_insert_name_tables (insert_decl_env inserted)
      change ins.env.names = input.env.names at names
      change ins.env.name_keys = input.env.name_keys at keys
      have grow : ArenasExtend input ins := by
        simpa only [ArenasExtend, NamesPrefix, terms, names, keys] using ArenasExtend.refl input
      obtain ⟨tx, mn, ni, insertedMarks, insertedCaches⟩ :=
        replayInsert_marks marks caches before put grow old unchanged insertProgress inserted
      obtain ⟨termsKept, envKept, packed⟩ := register_artifact_declaration_sim put registered
      obtain ⟨tx', mn', ni', nextMarks, nextCaches, data⟩ :=
        replayRegistration_marks insertedMarks insertedCaches active registered
      have grow' : ArenasExtend ins next := by
        simpa only [ArenasExtend, termsKept, envKept] using ArenasExtend.refl ins
      have tail := ih rest next _ returned _ packed nextMarks nextCaches (fun d mem =>
        packedDeclOfUnchanged ((congrArg (·.names) envKept).trans names) (termsKept.trans terms)
          (rowOK d (fromRest mem))) call
      exact tail.prepend (grow.trans grow') (tx'.trans tx) (mn'.trans mn) (ni'.trans ni)
        (ReplayCacheFrame.trans ⟨by rw [unchanged], insertProgress⟩ data)

private theorem replayRegisterRechecked {br : parse.artifact.decls.BlockReader}
    {number : U32} {group : parse.artifact.decls.Group} {size start index : Usize}
    {reader : parse.artifact.wire.Reader} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (active : g.marks ≠ []) :
    ∀ iter input output tail rows,
      RepPacked input rows → RepMarksM input k g ctr → RepCachesFailed input →
      br.read_block_loop0_loop0 iter number input reader group size start index .Partial = .ok (output, tail) →
      ReplayRollbackFrame input output k g ctr := by
  partial_induct parse.artifact.decls.BlockReader.read_block_loop0_loop0
  intro loop ih iter input output tail rows packed marks caches call
  obtain ⟨⟨item, rest⟩, _, call⟩ := bind_eq_ok call
  cases item with
  | none =>
    cases Result.ok_injective call
    exact ⟨.refl _, rfl, rfl, rfl, rows, packed, { marks with model := { marks.model with } }, caches, .refl _⟩
  | some entry =>
    rcases entry with ⟨_, _⟩
    simp only [lift, bind_ok] at call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨next, registered, call⟩ := bind_eq_ok call
    obtain ⟨terms, env, phys⟩ := register_artifact_declaration_sim packed registered
    have grow : ArenasExtend input next := by
      simpa only [ArenasExtend, terms, env] using ArenasExtend.refl input
    obtain ⟨tx, mn, ni, marked, cached, data⟩ := replayRegistration_marks marks caches active registered
    exact (ih rest next output tail rows phys marked cached call).prepend grow tx mn ni data

private theorem replayMutualRollback {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : alloc.vec.Vec (env.Decl × U32)} {status : BlockVerdict} {rows : U32 → Option env.Decl}
    (packed : RepPacked s rows) (marks : RepMarksM s k g ctr) (caches : RepCachesFailed s)
    (wellFormed : ∀ pair ∈ defs.val, PackedDeclOK s pair.1)
    (definitions : ∀ pair ∈ defs.val, ∃ hints, pair.1.kind = .Definition pair.2 hints)
    (call : s.mutual_definitions defs = .ok (status, s')) :
    ReplayRollbackFrame s s' k g ctr := by
  have checked := recheckRowsPacked packed wellFormed definitions call
  obtain ⟨rows', phys, keep, _, _⟩ := checked.packed
  obtain ⟨marks', _, written, view, recording, verdicts, data⟩ :=
    replayRecheckMarks marks packed.keys.keys.tables caches.constant.2 definitions call
  exact ⟨checked.grows, marks'.transaction.trans marks.transaction.symm,
    congrArg (·.native_modules) view, congrArg (·.native_indices) view,
    rows', phys, { marks' with model := { marks'.model with } }, replayCaches_kept caches checked.grows verdicts recording
      (replayRowsKept packed phys keep) written, data⟩


private theorem poisonAfterDeclaration {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {rows : U32 → Option env.Decl}
    (rep : RepM s k g ctr) (grow : ArenasExtend s s') (packed : RepPacked s' rows)
    (keep : ∀ key row, g.rows key = some row → rows key = some row)
    (views : s'.views = s.views) (marks : RepMarksM s' k g ctr) (caches : RepCachesFailed s') :
    RepMFailed { s' with transaction_failed := true } { k with failed := true } { g with rows } ctr := by
  have names := grow.2.1.1.length_le
  rw [arenaVals_length rep.packed.keys.keys.tables.1, arenaVals_length packed.keys.keys.tables.1] at names
  refine ⟨⟨rfl, rfl⟩, packed.store_congr rfl rfl rfl rfl, ?_, ?_, ?_, ⟨caches.baseHolder, caches.constant⟩,
    ?_, ?_⟩
  · intro r hr
    obtain ⟨key, row, found, denoted⟩ := rep.views.effectiveForward r hr
    exact ⟨key, row, keep key row found,
      denoted.mono (show ArenasExtend s { s' with transaction_failed := true } from grow)⟩
  · change (∀ n h, lookupModU32 s'.views.local n = .ok (some h) → h.val < arenaLen s'.env.names) ∧ _
    rw [views]
    exact ⟨fun n h read => (rep.views.displayRouting.2.1 n h read).1.trans_le names,
      fun d cs read h mem => (rep.views.displayRouting.2.2.2 d cs read h mem).1.trans_le names,
      fun n d read => (rep.views.displayRouting.1 n d read).2.1.trans_le names,
      fun n d read => (rep.views.displayRouting.2.2.1 n d read).2.1.trans_le names⟩
  · refine { marks with model := { marks.model with }, markViews := ?_ }
    intro i m mk hi hm
    obtain ⟨active, saved⟩ := marks.markViews i m mk hi hm
    exact ⟨active, { saved with }⟩
  · simpa only [views] using rep.views.localFlatNone
  · simpa only [views] using rep.views.viewsBases.2

open Leap.Host Leap.Host.PureRun Leap.Statement in
/-- A generated quotient checker run that grew a packed input preserves the representation used on refusal. -/
theorem quotient_primitive_poisoned_repM {cfg : limits.Config} {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : env.Decl} {kind : Str} {quot mk eq : U32}
    {status : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (rep : RepM s k g ctr) (wellFormed : PackedDeclOK s raw)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : eq.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_primitive cfg s raw kind quot mk (some eq)).eval
      (Twin.Body.Kernel.quotient.check_primitive cfg s raw kind quot mk (some eq)).entry q = .ok ((status, s'), rest)) :
    ArenasExtend s s' ∧ RepMFailed { s' with transaction_failed := true } { k with failed := true } g ctr := by
  obtain ⟨-, grow, packed, backing, shape⟩ :=
    replayQuotientPrimitiveRunPacked rep.packed wellFormed quotBound mkBound (by rintro _ ⟨⟩; exact eqBound) legal run
  have sameEnv : s'.env = s.env := congrArg (·.env) shape
  have views : s'.views = s.views := congrArg (·.views) shape
  have marks := replayMarks_store rep.marks grow
    (by simpa only [sameEnv] using shape) backing (sameEnv.symm ▸ .refl _)
    (sameEnv.symm ▸ rep.marks.journaled)
  have caches := replayCaches_store ⟨rep.caches.baseHolder, rep.caches.constant⟩ grow
    (by simpa only [sameEnv] using shape) (replayRowsKept rep.packed packed fun _ _ h => h)
    (congrArg (·.written) sameEnv)
  have rewrap : { g with rows := g.rows } = g := by cases g; rfl
  exact ⟨grow, rewrap ▸ poisonAfterDeclaration rep grow packed (fun _ _ h => h) views marks caches⟩

theorem quotient_primitive_live_repM {cfg : limits.Config} {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {raw : env.Decl} {kind : Str} {quot mk eq : U32}
    (rep : RepM s k g ctr) (wellFormed : PackedDeclOK s raw)
    (quotBound : quot.val < arenaLen s.env.names) (mkBound : mk.val < arenaLen s.env.names)
    (eqBound : eq.val < arenaLen s.env.names)
    (call : quotient.check_primitive cfg s raw kind quot mk (some eq) = .ok (.Ok (), s')) :
    ArenasExtend s s' ∧ RepM s' k g ctr := by
  obtain ⟨grow, packed, backing⟩ :=
    replayQuotientPrimitivePacked rep.packed wellFormed quotBound mkBound
      (by rintro _ ⟨⟩; exact eqBound) call
  have shape := quotient_primitive_frame call
  rw [shape] at grow packed backing ⊢
  let checked : parse.Input := { s with t := s'.t }
  change ArenasExtend s checked at grow
  change RepPacked checked g.rows at packed
  have marks :=
    replayMarks_store rep.marks grow rfl backing (ReplayEnvBacking.refl _)
      rep.marks.journaled
  have ⟨caches, jobs⟩ :=
    term_growth_caches_jobs rep.live rep.packed.terms.phys packed.terms.phys rep.caches rep.jobs grow
  have oldLevels := rep.packed.terms.phys.store.terms.levelsWF
  have newLevels := packed.terms.phys.store.terms.levelsWF
  have levels := arenaLen_le_of_extends oldLevels newLevels grow.2.2.2.1
  refine ⟨grow, rep.notFailed, packed, rep.partialShape,
    rep.live.grow grow.2.2.1 oldLevels newLevels grow.2.2.2.1, ?_, marks, caches, jobs, ?_, rep.prefixSafeRowRefs⟩
  · exact rep.views.tables_grow grow rfl rfl rfl rfl (fun _ _ h => h) rep.packed.envRows.names le_rfl levels
  · exact DeclIdentityOK.of_arenasExtend grow rep.identityOK

/-- A refused mutual definition can leave an installed prefix. Its rows remain available to rollback. -/
theorem mutual_definitions_refused_repM {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {defs : alloc.vec.Vec (env.Decl × U32)} {err : error_ast.Error error.Diagnostic}
    (rep : RepM s k g ctr)
    (wellFormed : ∀ pair ∈ defs.val, PackedDeclOK s pair.1)
    (definitions : ∀ pair ∈ defs.val, ∃ hints, pair.1.kind = .Definition pair.2 hints)
    (call : s.mutual_definitions defs = .ok (.Err err, s')) :
    ∃ g', g'.marks = g.marks ∧ ArenasExtend s s' ∧ RepMFailed { s' with transaction_failed := true }
      { k with failed := true } g' ctr := by
  have checked := recheckRowsPacked rep.packed wellFormed definitions call
  obtain ⟨rows, packed, keep, _, _⟩ := checked.packed
  obtain ⟨marks, _, written, views, recording, verdicts, _⟩ :=
    replayRecheckMarks rep.marks rep.packed.keys.keys.tables rep.caches.constant.2 definitions call
  have caches := replayCaches_kept ⟨rep.caches.baseHolder, rep.caches.constant⟩ checked.grows verdicts recording
    (replayRowsKept rep.packed packed keep) written
  exact ⟨{ g with rows }, rfl, checked.grows, poisonAfterDeclaration rep checked.grows packed keep views marks caches⟩

/-- Appended entries leave the model prefixes saved by existing marks unchanged. -/
theorem RepMarksM.append_entries {s : parse.Input} {k : Model.KM} {g : RepGhost}
    {ctr : Nat} {rows : U32 → Option env.Decl} (entries : List Model.MEntry)
    (prior : RepMarksM s k g ctr) :
    RepMarksM s { k with entries := k.entries ++ entries } { g with rows } ctr := by
  let k' : Model.KM := { k with entries := k.entries ++ entries }
  have model : RepMarksModelM k' { g with rows } := {
    lenEq := prior.model.lenEq
    markBounds := fun mk mem => (prior.model.markBounds mk mem).trans (by simp [k'])
    markDesc := prior.model.markDesc
    markArtBounds := prior.model.markArtBounds
    markArtDesc := prior.model.markArtDesc
    markChecked := fun i hi => by
      have hi' : i < k.marks.length := prior.model.lenEq ▸ hi
      have bound := prior.model.markBounds (k.marks[i]'hi') (List.getElem_mem hi')
      simpa only [k', List.take_append_of_le_length bound] using prior.model.markChecked i hi
    markIdentity := fun i hi => by
      have hi' : i < k.marks.length := prior.model.lenEq ▸ hi
      have bound := prior.model.markBounds (k.marks[i]'hi') (List.getElem_mem hi')
      have takes : k'.toK.entries.take (k.marks[i]'hi').len = k.toK.entries.take (k.marks[i]'hi').len := by
        simp only [k', Model.KM.toK, List.map_append]
        exact List.take_append_of_le_length (by simpa [Model.KM.toK] using bound)
      simpa only [k', takes] using prior.model.markIdentity i hi }
  refine { prior with model := model, markViews := ?_ }
  intro i m mk atMark saved
  have bound := prior.model.markBounds mk (List.mem_of_getElem? saved)
  simpa only [k', Model.KM.artifactsAt, List.take_append_of_le_length bound] using prior.markViews i m mk atMark saved

theorem mutual_definitions_packed_frame {s s' : parse.Input}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {defs : alloc.vec.Vec (env.Decl × U32)}
    (entry : Model.MEntry) (rep : RepM s k g ctr)
    (wellFormed : ∀ q ∈ defs.val, PackedDeclOK s q.1)
    (definitions : ∀ q ∈ defs.val, ∃ hints, q.1.kind = .Definition q.2 hints)
    (newId : ∀ q ∈ defs.val, q.1.identity = none)
    (call : s.mutual_definitions defs = .ok (.Ok (), s')) :
    let k' : Model.KM := { k with entries := k.entries ++ [entry] }
    let rows := defs.val.foldl (fun (rows : U32 → Option env.Decl) q => Function.update rows q.1.name (some q.1)) g.rows
    let g' : RepGhost := { g with rows }
    ArenasExtend s s' ∧ s'.transaction_failed = false ∧ s'.views = s.views ∧ s'.root = s.root ∧ s'.t = s.t ∧
    s'.env.names = s.env.names ∧ s'.env.name_keys = s.env.name_keys ∧
    RepPacked s' g'.rows ∧ EnvOK s'.t s'.env synthetic.Context.LIVE g'.rows ∧ RepMarksM s' k' g' ctr ∧
    DeclIdentityOK s' k'.toK.entries g'.rows ∧
    (∀ key d, g'.rows key = some d ↔ g.rows key = some d ∨ (∃ q ∈ defs.val, q.1 = d ∧ d.name = key)) := by
  intro k' rows g'
  have checked := recheckRowsPacked rep.packed wellFormed definitions call
  obtain ⟨after, packed, keep, origin, present⟩ := RecheckedRows.packed checked
  have grow := RecheckedRows.grows checked
  have sameT := RecheckedRows.terms checked
  obtain ⟨middle, capture, shape, live, _, names, _, keys, _, _⟩ :=
    mutual_definitions_ok rep.packed.terms.phys.store rep.live
      (fun q mem => ⟨definitions q mem, (wellFormed q mem).names.1⟩) call
  have rowsEq : after = rows := by
    funext h
    exact Result.ok_injective ((packed.envRows.map h).symm.trans (live.table.map h))
  subst after
  obtain ⟨priorMarks, _, _, views, _, _, _⟩ := replayRecheckMarks
    rep.marks rep.packed.keys.keys.tables rep.caches.constant.2 definitions call
  have healthy : s'.transaction_failed = false := by
    obtain ⟨sp, cx, gen, captured⟩ := capture
    rw [shape, captured]
    exact rep.notFailed.1
  have root : s'.root = s.root := by
    obtain ⟨sp, cx, gen, captured⟩ := capture
    rw [shape, captured]
  refine ⟨grow, healthy, views, root, sameT, names, keys, packed,
    sameT.symm ▸ live, priorMarks.append_entries [entry], ?_, ?_⟩
  swap
  · intro key d
    refine ⟨origin key d, ?_⟩
    rintro (old | ⟨q, mem, isRow, nameEq⟩)
    · exact keep key d old
    · rw [← nameEq, ← isRow]
      exact present rfl q mem
  have toK : k'.toK.entries = k.toK.entries ++ [entry.toEntry] := by simp [k', Model.KM.toK]
  rw [toK]
  have old := rep.identityOK.of_arenasExtend grow
  intro h raw hit
  change rows h = some raw at hit
  rcases origin h raw hit with before | ⟨q, mem, isRow, _⟩
  · have identity := old h raw before
    revert identity
    cases raw.identity with
    | none => intro; trivial
    | some ident =>
      cases ident
      case' Body _ theoremFlag => cases theoremFlag
      all_goals
        intro read
        first
        | exact read
        | obtain ⟨e, inModel, rest⟩ := read
          exact ⟨e, List.mem_append_left _ inModel, rest⟩
  · rw [← isRow, newId q mem]
    trivial

private theorem finishBlockRollback {cfg : limits.Config} {br : parse.artifact.decls.BlockReader}
    {input output : parse.Input} {before : U32 → Option env.Decl} {grp : parse.artifact.decls.Group}
    {reader tail : parse.artifact.wire.Reader} {size start : Usize}
    {declarations : alloc.vec.Vec env.Decl} {res : BlockVerdict}
    {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (hp : RepPacked input before) (marks : RepMarksM input k g ctr) (caches : RepCachesFailed input)
    (active : g.marks ≠ []) (wellFormed : ∀ d ∈ declarations.val, PackedDeclOK input d)
    (call : readBlockLoop0At cfg br br.block input reader grp size start declarations size =
      .ok (res, output, tail)) : ReplayRollbackFrame input output k g ctr := by
  rw [readBlockLoop0At.eq_def] at call
  simp only [lt_irrefl, ↓reduceIte] at call
  obtain ⟨isPartial, _, call⟩ := bind_eq_ok call
  obtain ⟨partialStep, partialAt, call⟩ := bind_eq_ok call
  cases partialStep with
  | inr rejected =>
    cases Result.ok_injective call
    split at partialAt
    · obtain ⟨enabled, _, partialAt⟩ := bind_eq_ok partialAt
      split at partialAt
      · iterate 3 obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨native, started, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨mapped, mappedAt, partialAt⟩ := bind_eq_ok partialAt
        obtain ⟨definitions, collected, partialAt⟩ := bind_eq_ok partialAt
        have readAt : mapped.iter = declarations := by
          cases Result.ok_injective mappedAt
          exact (Result.ok_injective started).symm
        have operands := partial_definitions_in_order readAt collected
        obtain ⟨_, members⟩ := recheckedColumns wellFormed operands
        obtain ⟨⟨status, checked⟩, rechecked, partialAt⟩ := bind_eq_ok partialAt
        have after := replayMutualRollback hp marks caches (fun _ h => (members _ h).1) (fun _ h => (members _ h).2) rechecked
        cases status with
        | Err error =>
          cases Result.ok_injective partialAt
          exact after
        | Ok admitted =>
          open_block_finish partialAt
          iterate 2 obtain ⟨_, _, partialAt⟩ := bind_eq_ok partialAt
          obtain ⟨⟨_, _⟩, registered, partialAt⟩ := bind_eq_ok partialAt
          cases Result.ok_injective partialAt
          cases admitted
          obtain ⟨grow, tx, mn, ni, _, physical, marks', caches', data⟩ := after
          exact (replayRegisterRechecked active _ _ _ _ _ physical
            { marks' with model := { marks'.model with } } caches' registered).prepend grow tx mn ni data
      · cases Result.ok_injective partialAt
    · cases Result.ok_injective partialAt
  | inl proceed =>
    cases proceed
    open_block_finish call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨links, linksAt, call⟩ := bind_eq_ok call
    cases links with
    | inr rejected =>
      cases Result.ok_injective call
      unwind linksAt
      all_goals first | (cases Result.ok_injective linksAt; exact ReplayRollbackFrame.refl hp marks caches) | cases Result.ok_injective linksAt
    | inl proceed =>
      cases proceed
      open_block_finish call
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨bootstrap, bootstrapAt, call⟩ := bind_eq_ok call
      cases bootstrap with
      | inr rejected =>
        cases Result.ok_injective call
        unwind bootstrapAt
        all_goals first | (cases Result.ok_injective bootstrapAt; exact ReplayRollbackFrame.refl hp marks caches) | cases Result.ok_injective bootstrapAt
      | inl proceed =>
        cases proceed
        open_block_finish call
        obtain ⟨_, _, call⟩ := bind_eq_ok call
        obtain ⟨quotientStep, quotientAt, call⟩ := bind_eq_ok call
        have checkedFrame : match quotientStep with
          | .inl (_, checked) => ReplayRollbackFrame input checked k g ctr
          | .inr (_, checked, _) => ReplayRollbackFrame input checked k g ctr := by
          split at quotientAt
          · iterate 2 obtain ⟨_, _, quotientAt⟩ := bind_eq_ok quotientAt
            obtain ⟨selected, selectedAt, quotientAt⟩ := bind_eq_ok quotientAt
            have stepEq : selected = quotientStep := by
              cases selected <;> exact Result.ok_injective quotientAt
            subst quotientStep
            split at selectedAt
            · obtain ⟨row, rowAt, selectedAt⟩ := bind_eq_ok selectedAt
              obtain ⟨display, _, selectedAt⟩ := bind_eq_ok selectedAt
              obtain ⟨⟨status, checked⟩, check, selectedAt⟩ := bind_eq_ok selectedAt
              have post := replayQuotientMarks hp (wellFormed row (List.mem_of_getElem? (vector_index_at rowAt)))
                marks caches check
              cases status with
              | Err err =>
                cases Result.ok_injective selectedAt
                exact post
              | Ok _ =>
                cases Result.ok_injective selectedAt
                exact post
            · cases Result.ok_injective selectedAt
              exact ReplayRollbackFrame.refl hp marks caches
          · cases Result.ok_injective quotientAt
            exact ReplayRollbackFrame.refl hp marks caches
        cases quotientStep with
        | inr stopped =>
          obtain ⟨status, checked, _⟩ := stopped
          cases Result.ok_injective call
          exact checkedFrame
        | inl selected =>
          obtain ⟨directory, checked⟩ := selected
          have next := checkedFrame
          obtain ⟨grows, tx, mn, ni, rows, physical, checkedMarks, checkedCaches, data⟩ := next
          have rowOK := fun d mem => (wellFormed d mem).mono hp physical grows
          open_block_finish call
          iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
          obtain ⟨status, _, call⟩ := bind_eq_ok call
          cases status with
          | Err _ =>
            obtain ⟨_, _, call⟩ := bind_eq_ok call
            cases Result.ok_injective call
            exact checkedFrame
          | Ok count =>
            open_block_finish call
            obtain ⟨installed, registered, call⟩ := bind_eq_ok call
            have order :
                ((alloc.vec.Vec.deref_mut declarations).2
                  (core.slice.Slice.reverse (alloc.vec.Vec.deref_mut declarations).1)).val =
                  declarations.val.reverse := by
              simp [alloc.vec.Vec.deref_mut, alloc.vec.Vec.val, core.slice.Slice.reverse, Slice.from_val]
            have physicalCount : RepPacked { checked with count } rows := physical.store_congr rfl rfl rfl rfl
            have countFrame : RepFieldsEq checked { checked with count } := .of_count count
            have marked := replayMarks_fields (g := g) { checkedMarks with model := { checkedMarks.model with } } countFrame rfl
            have cached := replayCaches_fields checkedCaches countFrame
            have installedRows := replayInsertBlock active _ { checked with count } 0#usize installed
              _ physicalCount marked cached
              (fun d mem => packedDeclOfUnchanged (a := checked) (b := { checked with count })
                rfl rfl (rowOK d (by simpa only [order, List.mem_reverse] using mem))) registered
            have countGrow : ArenasExtend checked { checked with count } := ArenasExtend.refl _
            cases installed with
            | inl returned =>
              obtain ⟨_, _⟩ := returned
              cases Result.ok_injective call
              exact installedRows.prepend (grows.trans countGrow) tx mn ni data
            | inr stopped =>
              obtain ⟨_, _, _⟩ := stopped
              cases Result.ok_injective call
              exact installedRows.prepend (grows.trans countGrow) tx mn ni data



private theorem replayReadBlocksFromBlock {cfgAt : Std.Usize → limits.Config} {arows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    (aligned : dir.groups.val.length = dir.sizes.val.length)
    (block : ∀ {cfg : limits.Config} {s s' : parse.Input} {group : parse.artifact.decls.Group} {size index : Usize} {ord : U32}
        {r r' : parse.artifact.wire.Reader} {res : BlockVerdict} {rows},
      RepPacked s rows → RepMarksM s k g ctr → RepCachesFailed s → BlockHandleBounds s arows imports →
      readBlockAt cfg ⟨imports, arows, needs, dir, ord⟩ s r group size index =
        .ok (res, s', r') → ReplayRollbackFrame s s' k g ctr) :
    ∀ (index ordinal : Usize) s rd res s' rd' rows,
      ordinal.val ≤ dir.groups.val.length →
      index.val + ((dir.sizes.val.drop ordinal.val).map (·.val)).sum ≤ arows.declarations.val.length →
      RepPacked s rows → RepMarksM s k g ctr → RepCachesFailed s → BlockHandleBounds s arows imports →
      readBlocksLoopAt cfgAt imports needs s rd arows dir index ordinal = .ok (res, s', rd') →
      ReplayRollbackFrame s s' k g ctr := by
  partial_induct readBlocksLoopAt
  intro loop ih index ordinal s rd res s' rd' rows ordinalFits indexFits hp marks caches bounds call
  dsimp only at call
  by_cases more : ordinal.val < dir.groups.val.length
  · have guard : ordinal < alloc.vec.Vec.len dir.groups := more
    simp only [guard, ↓reduceIte, lift, bind_ok] at call
    obtain ⟨group, _, call⟩ := bind_eq_ok call
    obtain ⟨size, sizeAt, call⟩ := bind_eq_ok call
    have sizeAt := vector_index_at sizeAt
    have splitSizes := List.drop_eq_getElem_cons (l := dir.sizes.val)
      (i := ordinal.val) (by rwa [← aligned])
    rw [(List.getElem?_eq_some_iff.mp sizeAt).2] at splitSizes
    have remaining :
        ((dir.sizes.val.drop ordinal.val).map (·.val)).sum =
          size.val + ((dir.sizes.val.drop (ordinal.val + 1)).map (·.val)).sum := by
      conv_lhs => rw [splitSizes]
      simp only [List.map_cons, List.sum_cons]
    rw [remaining] at indexFits
    obtain ⟨number, _, call⟩ := bind_eq_ok call
    cases number with
    | Err _ =>
      cases Result.ok_injective call
      exact ⟨.refl _, rfl, rfl, rfl, rows, hp, { marks with model := { marks.model with } }, caches, .refl _⟩
    | Ok number =>
      obtain ⟨⟨blockStatus, next, middle⟩, blockCall, call⟩ := bind_eq_ok call
      have head := block hp marks caches bounds blockCall
      cases blockStatus with
      | Err _ =>
        cases Result.ok_injective call
        exact head
      | Ok done =>
        cases done
        obtain ⟨grow, transaction, nativeModules, nativeIndices, nextRows, packed, nextMarks, nextCaches, data⟩ := head
        have stepOrd : (ordinal.wrapping_add 1#usize).val = ordinal.val + 1 :=
          Leap.Refinement.Models.usize_wrapping_succ_val ordinal more dir.groups.property
        have stepIndex : (index.wrapping_add size).val = index.val + size.val :=
          Leap.Refinement.Models.usize_wrapping_add_val index size (by have := arows.declarations.property; omega)
        have nextOrd : (ordinal.wrapping_add 1#usize).val ≤ dir.groups.val.length := by omega
        have nextIdx : (index.wrapping_add size).val +
            ((dir.sizes.val.drop (ordinal.wrapping_add 1#usize).val).map (·.val)).sum ≤
            arows.declarations.val.length := by rw [stepOrd, stepIndex]; omega
        have tail := ih _ _ _ _ _ _ _ _ nextOrd nextIdx packed { nextMarks with model := { nextMarks.model with } } nextCaches
          (bounds.mono hp packed grow) call
        exact tail.prepend grow transaction nativeModules nativeIndices data
  · simp only [show ¬ ordinal < alloc.vec.Vec.len dir.groups from more, ↓reduceIte] at call
    cases Result.ok_injective call
    exact ⟨.refl _, rfl, rfl, rfl, rows, hp, { marks with model := { marks.model with } }, caches, .refl _⟩


private theorem replayOneBlockRollback {cfg : limits.Config} {br : parse.artifact.decls.BlockReader}
    {s s' : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd tail : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group} {size index : Usize}
    {status : BlockVerdict} {rows : U32 → Option env.Decl}
    (packed : RepPacked s rows) (marks : RepMarksM s k g ctr) (caches : RepCachesFailed s)
    (bounds : BlockHandleBounds s br.rows br.imported) (active : g.marks ≠ [])
    (call : readBlockAt cfg br s rd group size index = .ok (status, s', tail)) :
    ReplayRollbackFrame s s' k g ctr := by
  rcases splitBlockDecoding 0#usize rd (alloc.vec.Vec.new env.Decl) (by scalar_tac) call with
    ⟨rfl, _⟩ | ⟨decoded, _, complete, _, trace, members, finalize⟩
  · exact .refl packed marks caches
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at members
  have wellFormed := packedDecodedBlock packed.terms.phys bounds trace
  exact finishBlockRollback packed marks caches active (by rwa [members]) finalize

private theorem replayBlocksRollback {cfgAt : Std.Usize → limits.Config} {imports : Slice parse.artifact.InstalledRows}
    {arows : parse.artifact.arena.Rows} {dir : parse.artifact.decls.Directory}
    {needs : Slice parse.artifact.arena.Needs} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {input output : parse.Input} {rd tail : parse.artifact.wire.Reader} {status : BlockVerdict}
    (packed : RepPacked input g.rows) (marks : RepMarksM input k g ctr) (caches : RepCachesFailed input)
    (bounds : BlockHandleBounds input arows imports) (active : g.marks ≠ [])
    (sizes : dir.groups.val.length = dir.sizes.val.length ∧
      (dir.sizes.val.map (·.val)).sum = arows.declarations.val.length)
    (call : readBlocksAt cfgAt input rd imports arows dir needs = .ok (status, output, tail)) :
    ReplayRollbackFrame input output k g ctr := by
  unfold readBlocksAt at call
  exact replayReadBlocksFromBlock (g := g) (dir := dir) (arows := arows) (imports := imports) (needs := needs)
    sizes.1
    (fun {_ _ _ _ _ _ ord _ _ _ _} hp hm hc hb row =>
      replayOneBlockRollback (br := ⟨imports, arows, needs, dir, ord⟩) hp hm hc hb active row)
    0#usize 0#usize input rd status output tail g.rows
    (by simp)
    (by simpa only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.zero_add] using Nat.le_of_eq sizes.2)
    packed marks caches bounds call

private theorem replayImportedMatches {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {rd tail : parse.artifact.wire.Reader}
    {rawMod : parse.artifact.Module} {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    {imported : alloc.vec.Vec parse.artifact.InstalledRows}
    (views : RepViews s k rows)
    (read : parse.artifact.manifest.read_references rd s rawMod = .ok (.Ok refs, tail))
    (columns : imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows))
    {slot : Nat} {layout : parse.artifact.InstalledRows}
    (selected : imported.val[slot]? = some layout) :
    ∃ idx raw art, (alloc.sync.Arc.deref raw).rows = layout ∧
      k.artifactOf idx = some art ∧ InstalledArtifactMatches s raw art := by
  obtain ⟨observed, _, refsAt, _, properties⟩ := read_references_fields read
  rw [columns, refsAt, List.map_map, List.getElem?_map] at selected
  cases h : observed[slot]? with
  | none => simp [h] at selected
  | some entry =>
    have equal : (alloc.sync.Arc.deref entry.2.2).rows = layout := by
      exact Option.some.inj (by simpa only [h, Option.map_some, Function.comp_apply] using selected)
    obtain ⟨_, _, _, _, loaded, _, _⟩ := properties entry (List.mem_of_getElem? h)
    have actual : lookupArtifactMap s.views.artifacts entry.2.1 = .ok (some entry.2.2) := loaded
    obtain ⟨found, lookup, present, coupled⟩ := views.artifactsMatch entry.2.1
    have same := Result.ok_injective (lookup.symm.trans actual)
    have modelPresent : (k.artifactOf (UInt32.ofNat entry.2.1.val)).isSome :=
      present.mp (by simp [same])
    obtain ⟨art, artAt⟩ := Option.isSome_iff_exists.mp modelPresent
    exact ⟨_, entry.2.2, art, equal, artAt, coupled _ _ same artAt⟩

private theorem replayImportedBounds {s : parse.Input} {k : Model.KM}
    {rows : U32 → Option env.Decl} {rd tail : parse.artifact.wire.Reader}
    {rawMod : parse.artifact.Module} {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    {imported : alloc.vec.Vec parse.artifact.InstalledRows}
    (views : RepViews s k rows)
    (read : parse.artifact.manifest.read_references rd s rawMod = .ok (.Ok refs, tail))
    (columns : imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows)) :
    ImportedNameBounds s imported.deref ∧ ImportedDeclBounds s imported.deref ∧
      ImportedUniversesOK s.t.u.levels imported.deref := by
  have coupled : ∀ (slot : Nat) (layout : parse.artifact.InstalledRows), imported.deref.val[slot]? = some layout →
      ∃ raw art, (alloc.sync.Arc.deref raw).rows = layout ∧ InstalledArtifactMatches s raw art := by
    intro slot layout atSlot
    obtain ⟨_, raw, art, rowsEq, _, linked⟩ := replayImportedMatches views read columns
      (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using atSlot)
    exact ⟨raw, art, rowsEq, linked⟩
  refine ⟨?_, ?_, ?_⟩
  · intro slot layout index key atSlot observed
    obtain ⟨raw, art, rfl, _, _, _, _, _, ⟨_, _, _, _, _, bound, _⟩, _⟩ := coupled slot layout atSlot
    exact bound index key observed
  · intro slot layout index key atSlot observed
    obtain ⟨raw, art, rfl, _, _, _, _, _, ⟨_, _, _, _, bound, _, _⟩, _⟩ := coupled slot layout atSlot
    obtain ⟨_, _, _, inside⟩ := bound index key observed
    exact inside
  · intro slot layout index key flag atSlot observed
    obtain ⟨raw, art, rfl, _, _, _, _, _, ⟨_, _, _, _, _, _, bound⟩, _⟩ := coupled slot layout atSlot
    exact bound index key flag observed

private theorem replay_imported_decl
    {s : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat} {M : Model.ModuleArg}
    {rd tail : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
    {imported : alloc.vec.Vec parse.artifact.InstalledRows}
    (inv : OpenImportInv k₀ k M) (rep : RepM s k g ctr)
    (read : parse.artifact.manifest.read_references rd s arg = .ok (.Ok refs, tail))
    (columns : imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows))
    {slot : Nat} {layout : parse.artifact.InstalledRows} {i : Usize} {key : U32}
    (selected : imported.deref.val[slot]? = some layout)
    (atKey : storage.packed.MappedArtifactRows.declaration layout i = .ok (some key)) :
    ∃ d, g.rows key = some d := by
  obtain ⟨idx, raw, art, rfl, registered, linked⟩ := replayImportedMatches rep.views read columns
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using selected)
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, readDecl, _, _⟩, _⟩ := linked
  obtain ⟨nm, nameAt, denotes, _⟩ := readDecl i key atKey
  obtain ⟨stamp, inRegistry⟩ := Model.KM.artifactOf_some registered
  have beforeRegistry : k.artifacts = k₀.flushed.artifacts := by rw [inv.2.2.2.2.2.2.2]
  have beforeEntries : k.toK.entries = k₀.flushed.toK.entries := by
    simp only [inv.2.2.2.2.2.2.2, Model.KM.toK]
  rw [beforeRegistry] at inRegistry
  have member := Model.KM.artifact_rows_mem (Model.KM.inv_flushed inv.1 inv.2.2.2.2.2.2.1)
    inRegistry nm (List.mem_of_getElem? nameAt)
  rw [← beforeEntries] at member
  obtain ⟨row, present, named⟩ := List.mem_map.mp member
  obtain ⟨h, d, found, denotesRow⟩ :=
    rep.views.effectiveForward (Model.maskRow k.masked row) (List.mem_map_of_mem present)
  have nameEq : (Model.maskRow k.masked row).name = nm := by
    unfold Model.maskRow
    split <;> exact named
  have hDenotes : DenotesName s h nm := nameEq ▸ (rep.packed.envRows.names h d found ▸ denotesRow.name)
  exact ⟨d, DenotesName.inj rep.packed.keys.keys hDenotes denotes ▸ found⟩

private theorem replay_payload_meta
    {arows : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {d : env.Decl} {record : ModuleWire.PayloadRec} {P : U32 → Prop}
    (fields : PayloadFieldsRead arows imports record d)
    (resolve : ∀ {w h}, WireRefResolves arows imports .Declarations w h → P h) :
    ∀ h ∈ declMeta d, P h := by
  have kindRead := fields.2.2.2.2.1
  cases kind : d.kind <;> simp only [declMeta, kind, List.not_mem_nil, false_implies] at kindRead ⊢
  all_goals try exact fun _ => True.intro
  all_goals cases wire : record.kind <;> simp only [wire, PayloadKindRead] at kindRead
  · intro h mem
    rcases List.mem_append.mp mem with left | right
    · exact payloadForall₂_right kindRead.2.2.2.2.2.1 (fun _ _ read => resolve read) h left
    · exact payloadForall₂_right kindRead.2.2.2.2.2.2.1 (fun _ _ read => resolve read) h right
  · intro h mem
    cases List.mem_singleton.mp mem
    exact resolve kindRead.1
  · intro h mem
    rcases List.mem_cons.mp mem with rfl | ruleMem
    · exact resolve kindRead.2.2.2.2.2.1
    · obtain ⟨rule, member, rfl⟩ := List.mem_map.mp ruleMem
      exact payloadForall₂_right kindRead.2.2.2.2.2.2
        (fun _ r read => show P r.ctor from resolve read.1) rule member

private theorem reserved_display_name {text : Str} (member : text ∈ reservedTexts) :
    ∃ nm : Model.Name, nm ∈ fixedSpellings ∧ Model.isReservedName nm = true ∧ bv text = joinBytes nm := by
  simp only [reservedTexts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h <;> subst text
  · exact ⟨`Nat, by decide, by decide, bv_lit (by decide) (ascii_of (by decide)) (by decide)⟩
  · exact ⟨`Nat.zero, by decide, by decide, bv_lit (by decide) (ascii_of (by decide)) (by decide)⟩
  · exact ⟨`Nat.succ, by decide, by decide, bv_lit (by decide) (ascii_of (by decide)) (by decide)⟩
  · exact ⟨`Bool.true, by decide, by decide, bv_lit (by decide) (ascii_of (by decide)) (by decide)⟩
  · exact ⟨`Bool.false, by decide, by decide, bv_lit (by decide) (ascii_of (by decide)) (by decide)⟩

private theorem import_replay_reserved_safe
    {opened replayed : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {keys : List U32} {installed : List Model.MEntry} {after : U32 → Option env.Decl}
    (rep : RepM opened k g ctr) (growth : ArenasExtend opened replayed)
    (packed : RepPacked replayed after)
    (coverage : List.Forall₂ (fun h (row : Model.Row) => DenotesName replayed h row.name ∧
      ∃ d, after h = some d ∧ DenotesRow replayed d row)
      keys (installed.flatMap (·.wireRows)))
    (origins : ∀ h d, after h = some d → g.rows h = some d ∨ h ∈ keys)
    (safe : ∀ e ∈ installed, ∀ r ∈ e.rows, Model.isReservedName r.name = true →
      r.unsafeFlag = false ∧ r.partialFlag = false) :
    ∀ h d text, after h = some d → arenaCell replayed.env.names h.val = some text → text ∈ reservedTexts →
      d.unsafe_ = false ∧ d.«partial» = false := by
  intro h d text row cells reserved
  rcases origins h d row with old | new
  · obtain ⟨prev, oldAt⟩ := arenaCell_of_lt rep.live.namesWF (rep.live.rowsNamed h d old)
    have same := Option.some.inj ((growth.2.2.2.2.1 _ _ oldAt).symm.trans cells)
    subst prev
    exact rep.live.reservedSafe h d text old oldAt reserved
  · obtain ⟨model, atRow, named, raw, found, denotes⟩ := List.Forall₂.mem_left coverage new
    cases Option.some.inj (found.symm.trans row)
    obtain ⟨nm, fixed, isReserved, display⟩ := reserved_display_name reserved
    obtain ⟨plain, notAnonymous⟩ := fixed_plain nm fixed
    have nameAt : DenotesName replayed h nm :=
      display_denotes packed.keys.keys.tables plain notAnonymous cells display
    have modelReserved : Model.isReservedName model.name = true :=
      (DenotesName.functional nameAt named) ▸ isReserved
    have member := (Model.flatMap_wireRows_perm installed).mem_iff.mp atRow
    obtain ⟨entry, present, inside⟩ := List.mem_flatMap.mp member
    obtain ⟨unsafeCleared, partialCleared⟩ := safe entry present model inside modelReserved
    exact ⟨denotes.unsafeEq.trans unsafeCleared, denotes.partialEq.trans partialCleared⟩


/-- Accepted replay preserves the live environment invariant at the actual installed rows. -/
theorem import_replay_env_invariants
    {opened replayed : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {rows : parse.artifact.arena.Rows} {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} {after : U32 → Option env.Decl}
    {installed : List Model.MEntry}
    (call : ReplayBinds opened replayed reader arg tag rows addresses)
    {k₀ : Model.KM} {M : Model.ModuleArg}
    (inv : OpenImportInv k₀ k M)
    (rep : RepM opened k g ctr) (growth : ArenasExtend opened replayed)
    (packed : RepPacked replayed after)
    (kept : ∀ h d, g.rows h = some d → after h = some d)
    (coverage : List.Forall₂ (fun h (row : Model.Row) => DenotesName replayed h row.name ∧
      ∃ d, after h = some d ∧ DenotesRow replayed d row)
      rows.declarations.val (installed.flatMap (·.wireRows)))
    (origins : ∀ h d, after h = some d → g.rows h = some d ∨ h ∈ rows.declarations.val)
    (safe : ∀ e ∈ installed, ∀ r ∈ e.rows, Model.isReservedName r.name = true →
      r.unsafeFlag = false ∧ r.partialFlag = false) :
    PartialShape replayed.env ∧ EnvOK replayed.t replayed.env synthetic.Context.LIVE after ∧
      (∀ h d, lookupDeclInMap replayed.env.decls h = .ok (some d) → ∀ n ∈ declMeta d,
        ∃ d', lookupDeclInMap replayed.env.decls n = .ok (some d')) := by
  obtain ⟨_, _, imported⟩ := replayImportedBounds rep.views call.readRefs call.importedRows
  obtain ⟨store, levels, inst, _, decodedGrowth, _⟩ := call.syntax_store rep.packed.terms.phys.store
    rep.packed.terms.phys.levels rep.packed.terms.phys.inst imported
  obtain ⟨decls, trace, keyOrder, installedRows, _, _, _, _⟩ := call.registration_frame rep.packed.envRows
  obtain ⟨prepared, distinct⟩ := call.payload_prefix_fresh
  have preparatoryTypes h d (read : g.rows h = some d) : TermClosed call.afterTerms.t d.ty :=
    closed_at_growing_nodes (rep.live.tyClosed h d read) decodedGrowth.cells
  obtain ⟨_, _, _, types, decodedRows⟩ :=
    trace.preserves_store (rep.packed.envRows.kept prepared.1.1) ⟨store, levels, inst⟩
      preparatoryTypes (keyOrder.symm ▸ distinct)
  have byKey h : after h = installedByKey decls.flatten g.rows h :=
    Result.ok_injective ((packed.envRows.map h).symm.trans (installedRows.map h))
  have fromInput h d (read : after h = some d) : g.rows h = some d ∨ d ∈ decls.flatten := by
    rw [byKey h, installedByKey] at read
    cases selected : decls.flatten.find? (fun row => row.name == h) with
    | none => exact .inl (by simpa only [selected, Option.orElse_none] using read)
    | some row =>
      have equal : row = d := Option.some.inj (by simpa only [selected, Option.orElse_some] using read)
      exact .inr (equal ▸ List.mem_of_find?_eq_some selected)
  have partialShape : PartialShape replayed.env := by
    intro h d lookup flag
    have read := Result.ok_injective ((packed.envRows.map h).symm.trans lookup)
    rcases fromInput h d read with old | new
    · exact rep.partialShape h d ((rep.packed.envRows.map h).trans (congrArg Result.ok old)) flag
    · obtain ⟨value, hints, kind⟩ := trace.partial_definitions d new flag
      rw [kind]
      trivial
  refine ⟨partialShape, {
    table := packed.envRows
    tyClosed := fun h d read => types h d ((byKey h).symm ▸ read)
    valueClosed := fun h d val hints read kind => ?_
    rhsClosed := fun h d np ni nm nmin rules kindFlag ind rule read kind mem => ?_
    resLevel := fun h d np ni ctors rec refl nst all res idx read kind => ?_
    ctorFields := fun h d parent params fields read kind => ?_
    reservedSafe := import_replay_reserved_safe rep growth packed coverage origins safe
    reservedNamed := fun text h _ read => ?_
    rowsNamed := fun h d read => packed.envRows.names h d read ▸ (packed.envNames h d read).1
    namesWF := packed.keys.keys.tables.1
    declsFlat := fun fm read => (packed.declsFlat.flatOK fm read).1
    nameMapFlat := fun fm read => (packed.nameMapFlat.flatOK fm read).1
    quotKind := fun h d q read kind => ?_
  }, ?_⟩
  · rcases fromInput h d read with old | new
    · exact (rep.live.valueClosed h d val hints old kind).mono growth.2.2.1.cells
    · exact (decodedRows d new).value val hints kind
  · rcases fromInput h d read with old | new
    · exact closed_at_growing_nodes
        (rep.live.rhsClosed h d np ni nm nmin rules kindFlag ind rule old kind mem) growth.2.2.1.cells
    · exact (decodedRows d new).rhs np ni nm nmin rules kindFlag ind rule kind mem
  · have handles := (packed.envHandles h d read).2
    rw [kind] at handles
    exact handles.1
  · rcases fromInput h d read with old | new
    · exact rep.live.ctorFields h d parent params fields old kind
    · exact (decodedRows d new).ctorFields parent params fields kind
  · rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at read
    obtain ⟨_, lookup, same⟩ := bind_eq_ok read
    cases Result.ok_injective same
    exact (packed.keys.nameMapOK lookup).2
  · obtain ⟨tag, valid⟩ := Option.isSome_iff_exists.mp (packed.quotValid h d q read kind)
    unfold quotKindOfStr? at valid
    split at valid <;> try contradiction
    all_goals exact ⟨_, strOfString_toStr (lit_fits _ (by decide))⟩

  · intro h d lookup n member
    have read := Result.ok_injective ((packed.envRows.map h).symm.trans lookup)
    have preserve {key : U32} (found : ∃ raw, g.rows key = some raw) :
        ∃ raw, lookupDeclInMap replayed.env.decls key = .ok (some raw) := by
      obtain ⟨raw, row⟩ := found
      exact ⟨raw, (packed.envRows.map key).trans (congrArg Result.ok (kept key raw row))⟩
    rcases fromInput h d read with old | new
    · have oldLookup := (rep.packed.envRows.map h).trans (congrArg Result.ok old)
      obtain ⟨raw, found⟩ := rep.caches.declsClosed.blockMeta h d oldLookup n member
      exact preserve ⟨raw, Result.ok_injective ((rep.packed.envRows.map n).symm.trans found)⟩
    · obtain ⟨_, _, _, decoded⟩ := trace.decoded
      let Present (key : U32) := ∃ raw, lookupDeclInMap replayed.env.decls key = .ok (some raw)
      have resolved {wire key} (ref : WireRefResolves rows call.imported.deref .Declarations wire key) :
          Present key := by
        refine resolvedDeclOperand (P := Present) ?_ ?_ ref
        · intro key localMember
          obtain ⟨_, _, _, raw, found, _⟩ := List.Forall₂.mem_left coverage localMember
          exact ⟨raw, (packed.envRows.map key).trans (congrArg Result.ok found)⟩
        · intro slot layout i key selected atKey
          exact preserve (replay_imported_decl inv rep call.readRefs call.importedRows selected atKey)
      exact payloadForall₂_right (P := fun row => ∀ key ∈ declMeta row, Present key) decoded
        (fun _ _ fields => replay_payload_meta fields resolved) d new n member

private theorem replay_physical_frame {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {reader : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module}
    {prov : parse.artifact.manifest.Provenance}
    (rep : RepM s k g ctr)
    (coupled : ∀ {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
        {imports : alloc.vec.Vec parse.artifact.InstalledRows} {tail : parse.artifact.wire.Reader},
      parse.artifact.manifest.read_references reader s rawMod = .ok (.Ok refs, tail) →
        imports.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows) →
          ImportedNameBounds s imports.deref ∧ ImportedDeclBounds s imports.deref ∧
            ImportedUniversesOK s.t.u.levels imports.deref)
    (blocks : ∀ {cfgAt : Std.Usize → limits.Config} {input output : parse.Input}
        {imports : Slice parse.artifact.InstalledRows} {r tail : parse.artifact.wire.Reader} {arows : parse.artifact.arena.Rows}
        {dir : parse.artifact.decls.Directory} {needs : Slice parse.artifact.arena.Needs}
        {status : BlockVerdict},
      RepPacked input g.rows → RepMarksM input k g ctr → RepCachesFailed input →
      BlockHandleBounds input arows imports →
      dir.groups.val.length = dir.sizes.val.length ∧ (dir.sizes.val.map (·.val)).sum = arows.declarations.val.length →
      readBlocksAt cfgAt input r imports arows dir needs = .ok (status, output, tail) →
      ReplayRollbackFrame input output k g ctr)
    (stages : out = s ∨
      ∃ (refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed))
        (imported : alloc.vec.Vec parse.artifact.InstalledRows)
        (initialRows : parse.artifact.arena.Rows) (refsTail : parse.artifact.wire.Reader),
        parse.artifact.manifest.read_references reader s rawMod = .ok (.Ok refs, refsTail) ∧
        imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows) ∧
        parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default = .ok initialRows ∧
        ReplayTablePrefix imported.deref prov s out refsTail initialRows) :
    ReplayRollbackFrame s out k g ctr := by
  let caches : RepCachesFailed s := ⟨rep.caches.baseHolder, rep.caches.constant⟩
  rcases stages with rfl | ⟨refs, imports, initial, refTail, readRefs, mapped, default, tables⟩
  · exact ⟨.refl _, rfl, rfl, rfl, g.rows, rep.packed, rep.marks, caches, .refl _⟩
  obtain ⟨depNames, depDecls, depLevels⟩ := coupled readRefs mapped
  obtain ⟨initialNames, initialLevels, initialFlags, initialTerms, initialDecls⟩ := replayDefaultRows default
  have emptyNames : LocalNameBounds s initial := by simp [LocalNameBounds, initialNames]
  have emptyLevels : LocalUniversesOK s.t.u.levels initial := by simp [LocalUniversesOK, initialLevels, initialFlags]
  obtain ⟨tableVerdict, afterTables, tableTail, tablesOut, readTables, tables⟩ := tables
  obtain ⟨growTables, packedTables, journalTables, namesTables, depNameTables, levelsTables, depLevelTables,
    tablesShape, declsTables, termsTables, written, tableTermBacking, tableEnvBacking⟩ :=
    replayTablesPacked rep.packed rep.marks.journaled emptyNames depNames emptyLevels depLevels readTables
  obtain ⟨_, txTables, modulesTables, indicesTables, _, marksTables, cachesTables⟩ :=
    replayStorageFailure rep.packed rep.marks caches growTables packedTables tablesShape tableTermBacking tableEnvBacking journalTables written
  have tableProgress := ReplayContextProgress.of_eq (congrArg (·.context) tablesShape) (congrArg (·.generations) tablesShape)
  cases tableVerdict with
  | Err err =>
    change out = afterTables at tables
    subst out
    exact ⟨growTables, txTables, modulesTables, indicesTables, g.rows, packedTables, marksTables,
      cachesTables, ⟨by rw [tablesShape], tableProgress⟩⟩
  | Ok done =>
    cases done
    obtain ⟨directoryVerdict, afterDirectory, dirTail, dirRows, readDirectory, directory⟩ := tables
    have viewTables : afterTables.views = s.views := congrArg (·.views) tablesShape
    have lengthTables := nameArena_le rep.packed packedTables growTables
    have localRoute := rep.views.localNameRoute.transport rep.packed.keys.keys growTables lengthTables
      (congrArg (·.«local») viewTables)
    have mintedRoute := MintedNameRoute.transport rep.views.displayRouting.2.2.1 growTables lengthTables
      (congrArg (·.minted) viewTables)
    have declsEmpty : tablesOut.declarations.val = [] := by rw [declsTables, initialDecls]
    have keysEmpty : LocalDeclBounds afterTables tablesOut := by simp [LocalDeclBounds, declsEmpty]
    obtain ⟨growDirectory, packedDirectory, directoryShape, directoryJournal, directoryWritten, directoryBacking⟩ :=
      DirectoryReadEffects.replayPacked (read_directory_effects readDirectory) packedTables
        localRoute mintedRoute journalTables namesTables keysEmpty depNameTables
    have marksDirectory := replayMarks_names marksTables growDirectory directoryShape directoryBacking directoryJournal
    have kept : RowsKept afterTables.env afterDirectory.env := by
      intro h d found
      have row := Result.ok_injective ((packedTables.envRows.map h).symm.trans found)
      exact ⟨d, (packedDirectory.envRows.map h).trans (congrArg Result.ok row), RowKept.refl d⟩
    have coreDirectory := directoryShape.shape
    have txDirectory := congrArg (·.transaction) coreDirectory
    have modulesDirectory := congrArg (·.views.native_modules) coreDirectory
    have indicesDirectory := congrArg (·.views.native_indices) coreDirectory
    have termsDirectory := congrArg (·.t) coreDirectory
    have base := congrArg (·.base_verdicts) coreDirectory
    have recording := congrArg (·.recording_deps) coreDirectory
    have cachesDirectory : RepCachesFailed afterDirectory := by
      refine ⟨?_, recording.trans cachesTables.constant.1, directoryWritten.trans cachesTables.constant.2⟩
      rw [base]
      exact cachesTables.baseHolder.grow growDirectory.2.2.1 growDirectory.2.2.2.1
        (.of_extends growDirectory.2.2.2.2.2) (.of_extends growDirectory.2.2.2.2.1) kept
    have grow := growTables.trans growDirectory
    have tx := txDirectory.trans txTables
    have modules := modulesDirectory.trans modulesTables
    have indices := indicesDirectory.trans indicesTables
    have data : ReplayCacheFrame s afterDirectory :=
      ⟨by rw [coreDirectory, tablesShape], directoryShape.context.trans tableProgress⟩
    cases directoryVerdict with
    | Err err =>
      change out = afterDirectory at directory
      subst out
      exact ⟨grow, tx, modules, indices, g.rows, packedDirectory, marksDirectory, cachesDirectory, data⟩
    | Ok dir =>
      obtain ⟨nameCol, levelCol, flagCol, termCol, localKeys, directorySizes⟩ :=
        replayDirectorySuccessFacts packedTables localRoute mintedRoute declsEmpty readDirectory
      obtain ⟨termVerdict, afterTerms, termTail, termRows, readTerms, terms⟩ := directory
      have lengthDir := nameArena_le packedTables packedDirectory growDirectory
      have localLevelDir : LocalUniversesOK afterDirectory.t.u.levels dirRows := by
        simpa only [LocalUniversesOK, termsDirectory, levelCol, flagCol] using levelsTables
      have importedLevelDir : ImportedUniversesOK afterDirectory.t.u.levels imports.deref := by
        simpa only [termsDirectory] using depLevelTables
      have depDeclDir : ImportedDeclBounds afterDirectory imports.deref := by
        intro slot layout i h atSlot read
        exact (depDecls slot layout i h atSlot read).trans_le (lengthTables.trans lengthDir)
      have termsEmpty : ∀ h ∈ dirRows.terms.val, h.val < termLen afterDirectory.t.scope := by
        simp [termCol, termsTables, initialTerms]
      obtain ⟨growTerms, packedTerms, termShape, termsNames, termsLevels, _, termsDecls, termBound, termBacking⟩ :=
        replayTermsPrefixPacked packedDirectory (.of_columns localLevelDir importedLevelDir) localKeys depDeclDir termsEmpty readTerms
      have envTerms : afterTerms.env = afterDirectory.env := congrArg (·.env) termShape
      obtain ⟨_, txTerms, modulesTerms, indicesTerms, _, marksTerms, cachesTerms⟩ :=
        replayStorageFailure packedDirectory marksDirectory cachesDirectory growTerms packedTerms (termShape.trans (by rw [envTerms]))
          termBacking (envTerms.symm ▸ ReplayEnvBacking.refl _)
          (envTerms.symm ▸ directoryJournal) (congrArg (·.written) envTerms)
      have grow := grow.trans growTerms
      have tx := txTerms.trans tx
      have modules := modulesTerms.trans modules
      have indices := indicesTerms.trans indices
      have data := data.trans (show ReplayCacheFrame afterDirectory afterTerms from
        ⟨by rw [termShape], .of_eq (congrArg (·.context) termShape) (congrArg (·.generations) termShape)⟩)
      cases termVerdict with
      | Err err =>
        change out = afterTerms at terms
        subst out
        exact ⟨grow, tx, modules, indices, g.rows, packedTerms, marksTerms, cachesTerms, data⟩
      | Ok payload =>
        obtain ⟨needs, literals⟩ := payload
        obtain ⟨_, status, endReader, readBlocks⟩ := terms
        have levelLength := arenaLen_le_of_extends packedDirectory.terms.phys.levels.mem
          packedTerms.terms.phys.levels.mem growTerms.2.2.2.1
        have blockBounds : BlockHandleBounds afterTerms termRows imports.deref := by
          refine ⟨?_, ?_, ?_, termBound, ?_, ?_, ?_⟩
          · intro h mem
            rw [termsNames, nameCol] at mem
            rw [envTerms]
            exact (namesTables h mem).trans_le lengthDir
          · simpa only [LocalDeclBounds, envTerms, termsDecls] using localKeys
          · intro h mem
            rw [termsLevels] at mem
            exact (localUniverseBounds localLevelDir h mem).trans_le levelLength
          · simpa only [ImportedDeclBounds, envTerms] using depDeclDir
          · intro slot layout i h atSlot read
            rw [envTerms]
            exact (depNameTables slot layout i h atSlot read).trans_le lengthDir
          · intro slot layout i h flag atSlot read
            exact (importedLevelDir slot layout i h flag atSlot read).1.trans_le levelLength
        have sizes := directorySizes
        rw [← termsDecls] at sizes
        exact (blocks packedTerms marksTerms cachesTerms blockBounds sizes readBlocks).prepend grow tx modules indices data


/-- Preparing the replay payload can mint names and refresh the view generation. -/
theorem import_replay_prefix_view_frame
    {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {arg : parse.artifact.Module}
    {tag : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (rep : RepM s k g ctr) (call : ReplayBinds s out rd arg tag rows addresses) :
    call.afterTerms.views = { s.views with
      «local» := call.afterTerms.views.«local»
      minted := call.afterTerms.views.minted
      generation := call.afterTerms.views.generation } := by
  obtain ⟨nameBounds, declBounds, levelBounds⟩ := replayImportedBounds rep.views call.readRefs call.importedRows
  obtain ⟨initialNames, initialLevels, initialFlags, initialTerms, initialDecls⟩ := replayDefaultRows call.init
  have emptyNames : LocalNameBounds s call.initialRows := by simp [LocalNameBounds, initialNames]
  have emptyLevels : LocalUniversesOK s.t.u.levels call.initialRows := by
    simp [LocalUniversesOK, initialLevels, initialFlags]
  obtain ⟨growTables, packedTables, journal, tableNames, importedTableNames, tableLevels, importedTableLevels,
    tableShape, tableDecls, tableTerms, _, _, _⟩ :=
    replayTablesPacked rep.packed rep.marks.journaled emptyNames nameBounds emptyLevels levelBounds call.readTables
  have tableViews : call.afterTables.views = s.views := congrArg (·.views) tableShape
  have tableLength := nameArena_le rep.packed packedTables growTables
  have localRoute := rep.views.localNameRoute.transport rep.packed.keys.keys growTables tableLength
    (congrArg (·.«local») tableViews)
  have mintedRoute := MintedNameRoute.transport rep.views.displayRouting.2.2.1 growTables tableLength
    (congrArg (·.minted) tableViews)
  have emptyDecls : call.tables.declarations.val = [] := by rw [tableDecls, initialDecls]
  have noKeys : LocalDeclBounds call.afterTables call.tables := by simp [LocalDeclBounds, emptyDecls]
  obtain ⟨growDir, packedDir, dirShape, _, _, _⟩ :=
    DirectoryReadEffects.replayPacked (read_directory_effects call.readDirectory) packedTables
      localRoute mintedRoute journal tableNames noKeys importedTableNames
  obtain ⟨_, levelColumn, flagColumn, termColumn, localKeys, _⟩ :=
    replayDirectorySuccessFacts packedTables localRoute mintedRoute emptyDecls call.readDirectory
  have dirTerms := congrArg (·.t) dirShape.shape
  have dirLength := nameArena_le packedTables packedDir growDir
  have localLevels : LocalUniversesOK call.afterDir.t.u.levels call.dirRows := by
    simpa only [LocalUniversesOK, dirTerms, levelColumn, flagColumn] using tableLevels
  have importedLevels : ImportedUniversesOK call.afterDir.t.u.levels call.imported.deref := by
    simpa only [dirTerms] using importedTableLevels
  have importedDecls : ImportedDeclBounds call.afterDir call.imported.deref := by
    intro slot layout i key atSlot read
    exact (declBounds slot layout i key atSlot read).trans_le (tableLength.trans dirLength)
  have emptyTerms : ∀ h ∈ call.dirRows.terms.val, h.val < termLen call.afterDir.t.scope := by
    simp [termColumn, tableTerms, initialTerms]
  obtain ⟨_, _, termShape, _, _, _, _, _, _⟩ :=
    replayTermsPrefixPacked packedDir (.of_columns localLevels importedLevels) localKeys importedDecls
      emptyTerms call.readTerms
  have views := congrArg (·.views) termShape
  have directoryViews := congrArg (·.views) dirShape.shape
  rw [views, directoryViews, tableViews]


private theorem replay_success_physical_frame {cfgAt : Std.Usize → limits.Config} {s out : parse.Input} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {reader : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module}
    {prov : parse.artifact.manifest.Provenance} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (rep : RepM s k g ctr)
    (coupled : ∀ {refs : alloc.vec.Vec (alloc.sync.Arc parse.artifact.Installed)}
        {imports : alloc.vec.Vec parse.artifact.InstalledRows} {tail : parse.artifact.wire.Reader},
      parse.artifact.manifest.read_references reader s rawMod = .ok (.Ok refs, tail) →
        imports.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows) →
          ImportedNameBounds s imports.deref ∧ ImportedDeclBounds s imports.deref ∧
            ImportedUniversesOK s.t.u.levels imports.deref)
    (blocks : ∀ {cfgAt : Std.Usize → limits.Config} {input output : parse.Input}
        {imports : Slice parse.artifact.InstalledRows} {r tail : parse.artifact.wire.Reader} {arows : parse.artifact.arena.Rows}
        {dir : parse.artifact.decls.Directory} {needs : Slice parse.artifact.arena.Needs}
        {status : BlockVerdict},
      RepPacked input g.rows → RepMarksM input k g ctr → RepCachesFailed input →
      BlockHandleBounds input arows imports →
      dir.groups.val.length = dir.sizes.val.length ∧ (dir.sizes.val.map (·.val)).sum = arows.declarations.val.length →
      readBlocksAt cfgAt input r imports arows dir needs = .ok (status, output, tail) →
      ReplayRollbackFrame input output k g ctr)
    (call : replayAt cfgAt s reader rawMod prov = .ok (.Ok (rows, addresses), out)) :
    ReplayRollbackFrame s out k g ctr := by
  obtain ⟨run⟩ := replay_binds call
  exact replay_physical_frame rep coupled blocks (.inr ⟨run.refs, run.imported, run.initialRows,
    run.refsTail, run.readRefs, run.importedRows, run.init,
    .Ok (), run.afterTables, run.tablesTail, run.tables, run.readTables,
    .Ok run.directory, run.afterDir, run.dirTail, run.dirRows, run.readDirectory,
    .Ok (run.needs, run.literals), run.afterTerms, run.termsTail, rows, run.readTerms,
    run.cfgAt, .Ok (), run.finalTail, run.readBlocks⟩)

end

/-- Wire-independent failure frame for `replayAt` (arbitrary bytes, no `Encodes`
premise): on `.Err`, preserves `ArenasExtend`, the open checkpoint transaction, the untouched
native-module registry (`native_modules`, `native_indices`), physical `RepPacked`, saved
checkpoint marks (`RepMarksM`), and `RepCachesFailed`, without requiring full `RepM` on
uncertified partially installed rows. -/
theorem import_replay_err_frame {cfgAt : Std.Usize → limits.Config} {s s' : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance}
    {err : error_ast.Error error.Diagnostic}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hcall : replayAt cfgAt s rd rawMod prov = .ok (.Err err, s')) :
    ArenasExtend s s' ∧
    s'.transaction = s.transaction ∧
    s'.views.native_modules = s.views.native_modules ∧
    s'.views.native_indices = s.views.native_indices ∧
    ∃ rows',
      RepPacked s' rows' ∧
      RepMarksM s' k { g with rows := rows' } ctr ∧
      RepCachesFailed s' := by
  have active : g.marks ≠ [] := by
    intro empty
    have length := hrep.marks.model.lenEq
    rw [empty, hinv.2.2.2.2.2.2.2] at length
    simp at length
  obtain ⟨grow, tx, modules, indices, rows, packed, marks, caches, _⟩ :=
    replay_physical_frame hrep (fun read mapped => replayImportedBounds hrep.views read mapped)
      (fun packed marks caches bounds sizes call => replayBlocksRollback packed marks caches bounds active sizes call)
      (Layered.Check.ModuleCodec.replay_error_binds hcall)
  exact ⟨grow, tx, modules, indices, rows, packed, marks, caches⟩

/-- An accepting replay leaves the owned checkpoints available for rollback,
including when closing the inner checkpoint refuses after replay. -/
theorem import_replay_success_frame {cfgAt : Std.Usize → limits.Config} {s s' : parse.Input} {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rd : parse.artifact.wire.Reader} {rawMod : parse.artifact.Module} {M : Model.ModuleArg}
    {prov : parse.artifact.manifest.Provenance} {arows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)}
    (hrep : RepM s k g ctr) (hinv : OpenImportInv k₀ k M)
    (hcall : replayAt cfgAt s rd rawMod prov = .ok (.Ok (arows, addresses), s')) :
    ArenasExtend s s' ∧
    s'.transaction = s.transaction ∧
    s'.views.native_modules = s.views.native_modules ∧
    s'.views.native_indices = s.views.native_indices ∧
    ∃ rows', RepPacked s' rows' ∧ RepMarksM s' k { g with rows := rows' } ctr ∧ RepCachesFailed s' ∧
      replayCacheData s' = replayCacheData s ∧ ContextProgress s' s ∧ ContextWellFormed s' := by
  have active : g.marks ≠ [] := by
    intro empty
    have length := hrep.marks.model.lenEq
    rw [empty, hinv.2.2.2.2.2.2.2] at length
    simp at length
  obtain ⟨grow, tx, mn, ni, rows, packed, marks, caches, data⟩ :=
    replay_success_physical_frame hrep (fun read mapped => replayImportedBounds hrep.views read mapped)
      (fun packed marks caches bounds sizes call => replayBlocksRollback packed marks caches bounds active sizes call)
      hcall
  exact ⟨grow, tx, mn, ni, rows, packed, marks, caches, data.1, data.2.1,
    data.2.2 (.of_cached hrep.caches.cached)⟩

section
open Leap.Host Leap.Host.PureRun Leap.Refinement.Fixpoint
open Leap.Host.Occurrence (Body)
open Leap.Statement (pureClosures)
open Leap.Host.Accessors (GetKind)
open Layered.Check.ModuleCodec

private theorem replay_prefix_bind {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {b : β} {P Q : Prop} (read : x = .ok a) (rest : (f a = .ok b ∧ Q) ∨ P) :
    (Aeneas.Std.bind x f = .ok b ∧ Q) ∨ P := by
  rwa [read, bind_ok]

private theorem replay_source_replies {owner : Option InputId} {α : Type}
    {body : Body pureSignature α} {q rest : Cursor pureSignature} {out : α}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : body.eval body.entry q = .ok (out, rest)) :
    AllReplies (LegalReply pureClosures owner) rest := by
  obtain ⟨_, split⟩ := body_prefix _ _ run
  exact allReplies_suffix (split ▸ legal)

private abbrev ArtifactReplayResult :=
  core.result.Result (parse.artifact.arena.Rows × alloc.vec.Vec (Array U8 32#usize × U32))
    (error_ast.Error error.Diagnostic) × parse.Input

private noncomputable def replayPostBlockBody (status : BlockVerdict) (after : parse.Input)
    (tail : parse.artifact.wire.Reader) (rows : parse.artifact.arena.Rows)
    (addresses : alloc.vec.Vec (Array U8 32#usize × U32)) (literals : parse.artifact.arena.Needs) :
    Body pureSignature ArtifactReplayResult :=
  core.result.Result.casesOn status
    (fun _ =>
      (Body.lift (parse.artifact.wire.Reader.end tail)).bind fun finished =>
        core.result.Result.casesOn finished
          (fun _ =>
            if _ : literals.string = true then
              (Body.lift (lift (Array.to_slice term.STRING_LITERAL_NAMES))).bind fun names =>
                (Twin.Body.Kernel.parse.Input.literal_dependencies after names).bind fun checked =>
                  Body.lift (match checked with
                    | .Ok _ => .ok (.Ok (rows, addresses), after)
                    | .Err err => .ok (.Err err, after))
            else if _ : literals.nat = true then
              (Body.lift (lift (Array.to_slice term.NAT_LITERAL_NAMES))).bind fun names =>
                (Twin.Body.Kernel.parse.Input.literal_dependencies after names).bind fun checked =>
                  Body.lift (match checked with
                    | .Ok _ => .ok (.Ok (rows, addresses), after)
                    | .Err err => .ok (.Err err, after))
            else Body.lift (.ok (.Ok (rows, addresses), after)))
          (fun err => Body.lift (.ok (.Err err, after))))
    (fun err => Body.lift (.ok (.Err err, after)))

private theorem replay_post_block_input
    {status : BlockVerdict} {after : parse.Input}
    {tail : parse.artifact.wire.Reader} {rows : parse.artifact.arena.Rows}
    {addresses : alloc.vec.Vec (Array U8 32#usize × U32)} {literals : parse.artifact.arena.Needs}
    {q rest : Cursor pureSignature} {out : ArtifactReplayResult}
    (run : (replayPostBlockBody status after tail rows addresses literals).eval
      (replayPostBlockBody status after tail rows addresses literals).entry q = .ok (out, rest)) :
    out.2 = after := by
  unfold replayPostBlockBody at run
  cases status with
  | Err err => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
  | Ok _ =>
    obtain ⟨finished, _, run⟩ := body_bind_lift_ok run
    cases finished with
    | Err err => exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
    | Ok _ =>
      by_cases string : literals.string = true
      · replace run := (body_dite_pos string).symm.trans run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨checked, _, _, run⟩ := body_bind_ok run
        cases checked <;> exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
      · replace run := (body_dite_neg string).symm.trans run
        by_cases nat : literals.nat = true
        · replace run := (body_dite_pos nat).symm.trans run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨checked, _, _, run⟩ := body_bind_ok run
          cases checked <;> exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm
        · replace run := (body_dite_neg nat).symm.trans run
          exact (Prod.mk.inj (Result.ok_injective (body_lift_ok run).1)).2.symm

private theorem replay_prefix_refusal_or_block_continuation {cfgAt : Std.Usize → limits.Config} {owner : Option InputId}
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {arg : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} (rep : RepM input k g ctr)
    {q rest : Cursor pureSignature}
    {out : core.result.Result (parse.artifact.arena.Rows × alloc.vec.Vec (Array U8 32#usize × U32))
      (error_ast.Error error.Diagnostic) × parse.Input}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.artifact.replay input reader arg prov).eval
      (Twin.Body.Kernel.parse.artifact.replay input reader arg prov).entry q = .ok (out, rest)) :
    (replayAt cfgAt input reader arg prov = .ok out ∧ out.2.views.«local».flat = none) ∨
      ∃ (s after : parse.Input) (r tail : parse.artifact.wire.Reader)
        (imported : Slice parse.artifact.InstalledRows) (rows : parse.artifact.arena.Rows)
        (dir : parse.artifact.decls.Directory) (needs : Slice parse.artifact.arena.Needs)
        (literals : parse.artifact.arena.Needs)
        (bq bEnd : Cursor pureSignature) (status : BlockVerdict),
        RepPacked s g.rows ∧ ReplayRollbackFrame input s k g ctr ∧ ImportAccess.ReplayViewBacking s ∧ BlockHandleBounds s rows imported ∧
        AllReplies (LegalReply pureClosures owner) bq ∧
        (Twin.Body.Kernel.parse.artifact.decls.read_blocks s r imported rows dir needs).eval
          (Twin.Body.Kernel.parse.artifact.decls.read_blocks s r imported rows dir needs).entry bq =
            .ok ((status, after, tail), bEnd) ∧
        (replayPostBlockBody status after tail rows dir.addresses literals).eval
          (replayPostBlockBody status after tail rows dir.addresses literals).entry bEnd = .ok (out, rest) := by
  rw [Twin.Body.Kernel.parse.artifact.replay.eq_body] at run
  rw [replayAt.eq_1]
  obtain ⟨⟨read, afterRefs⟩, _, refsRun, run⟩ := body_bind_ok run
  have refsAt := Leap.Host.Transfer.parse.artifact.manifest.read_references_src
    (fun fm impossible => by rw [rep.views.nativeIndicesFlatNone] at impossible; cases impossible) legal refsRun
  have legal := replay_source_replies legal refsRun
  refine replay_prefix_bind refsAt ?_
  cases read with
  | Err _ =>
    have returned := (body_lift_ok run).1
    exact .inl ⟨returned, congrArg (·.2.views.«local».flat) (Result.ok_injective returned) ▸ rep.views.localFlatNone⟩
  | Ok refs =>
    obtain ⟨imported, importedAt, run⟩ := body_bind_lift_ok run
    obtain ⟨initial, init, run⟩ := body_bind_lift_ok run
    refine replay_prefix_bind importedAt (replay_prefix_bind init ?_)
    have mapped : imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows) := by
      simpa [alloc.vec.Vec.with_capacity] using
        replay_loop_spec refs (alloc.vec.Vec.with_capacity _ _) 0#usize imported importedAt
    obtain ⟨depNames, depDecls, depLevels⟩ := replayImportedBounds rep.views refsAt mapped
    obtain ⟨initialNames, initialLevels, initialFlags, initialTerms, initialDecls⟩ := replayDefaultRows init
    have emptyNames : LocalNameBounds input initial := by simp [LocalNameBounds, initialNames]
    have emptyLevels : LocalUniversesOK input.t.u.levels initial := by
      simp [LocalUniversesOK, initialLevels, initialFlags]
    obtain ⟨⟨read, afterTables, tableTail, tableRows⟩, _, tablesRun, run⟩ := body_bind_ok run
    have tablesAt := Leap.Host.Transfer.parse.artifact.arena.read_tables_src
      rep.packed.namesBase rep.packed.nameKeysBase
      (fun fm hf => (rep.packed.nameInternFlat.flatOK fm hf).1)
      (fun fm hf => (rep.packed.nameMapFlat.flatOK fm hf).1)
      rep.packed.terms.phys.levels.mem
      (fun fm hf => (rep.packed.levelMapFlat.flatOK fm hf).1)
      legal tablesRun
    have legal := replay_source_replies legal tablesRun
    refine replay_prefix_bind tablesAt ?_
    obtain ⟨growTables, packedTables, journalTables, namesTables, depNameTables, levelsTables, depLevelTables,
      tablesShape, declsTables, termsTables, written, tableTermBacking, tableEnvBacking⟩ :=
      replayTablesPacked rep.packed rep.marks.journaled emptyNames depNames emptyLevels depLevels tablesAt
    obtain ⟨_, txTables, modulesTables, indicesTables, _, marksTables, cachesTables⟩ :=
      replayStorageFailure rep.packed rep.marks ⟨rep.caches.baseHolder, rep.caches.constant⟩
        growTables packedTables tablesShape tableTermBacking tableEnvBacking journalTables written
    have viewTables : afterTables.views = input.views := congrArg (·.views) tablesShape
    have ⟨loc, closures⟩ : afterTables.views.«local».flat = none ∧
        FlatBaseOK GetKind.VecU64.kind.record afterTables.views.closures := by
      rw [viewTables]
      exact ⟨rep.views.localFlatNone, rep.views.viewsBases.2⟩
    cases read with
    | Err _ =>
      have returned := (body_lift_ok run).1
      exact .inl ⟨returned, congrArg (·.2.views.«local».flat) (Result.ok_injective returned) ▸ loc⟩
    | Ok done =>
      obtain ⟨⟨read, afterDir, dirTail, dirRows⟩, _, dirRun, run⟩ := body_bind_ok run
      have dirAt := Leap.Host.Transfer.parse.artifact.decls.read_directory_src
        (fun fm hf => (packedTables.declsFlat.flatOK fm hf).1)
        (fun _ _ => closures)
        packedTables.keys.keys.tables.1.base
        packedTables.keys.keys.tables.2.1.base
        (fun fm hf => (packedTables.nameInternFlat.flatOK fm hf).1)
        (fun fm hf => (packedTables.nameMapFlat.flatOK fm hf).1)
        legal dirRun
      obtain ⟨localDir, closureDir⟩ := ImportAccess.read_directory_view_backing loc closures dirAt
      have legal := replay_source_replies legal dirRun
      refine replay_prefix_bind dirAt ?_
      cases read with
      | Err _ =>
        have returned := (body_lift_ok run).1
        exact .inl ⟨returned, congrArg (·.2.views.«local».flat) (Result.ok_injective returned) ▸ localDir⟩
      | Ok d =>
        have lengthTables := nameArena_le rep.packed packedTables growTables
        have localRoute := rep.views.localNameRoute.transport rep.packed.keys.keys growTables lengthTables
          (congrArg (·.«local») viewTables)
        have mintedRoute := MintedNameRoute.transport rep.views.displayRouting.2.2.1 growTables lengthTables
          (congrArg (·.minted) viewTables)
        have declsEmpty : tableRows.declarations.val = [] := by rw [declsTables, initialDecls]
        have keysEmpty : LocalDeclBounds afterTables tableRows := by simp [LocalDeclBounds, declsEmpty]
        obtain ⟨growDir, packedDir, dirShape, directoryJournal, directoryWritten, directoryBacking⟩ :=
          DirectoryReadEffects.replayPacked (read_directory_effects dirAt) packedTables
            localRoute mintedRoute journalTables namesTables keysEmpty depNameTables
        have marksDirectory := replayMarks_names marksTables growDir dirShape directoryBacking directoryJournal
        have kept : RowsKept afterTables.env afterDir.env := by
          intro h d found
          have row := Result.ok_injective ((packedTables.envRows.map h).symm.trans found)
          exact ⟨d, (packedDir.envRows.map h).trans (congrArg Result.ok row), RowKept.refl d⟩
        have cachesDirectory : RepCachesFailed afterDir := by
          refine ⟨?_, (congrArg (·.recording_deps) dirShape.shape).trans cachesTables.constant.1,
            directoryWritten.trans cachesTables.constant.2⟩
          rw [congrArg (·.base_verdicts) dirShape.shape]
          exact cachesTables.baseHolder.grow growDir.2.2.1 growDir.2.2.2.1
            (.of_extends growDir.2.2.2.2.2) (.of_extends growDir.2.2.2.2.1) kept
        have dirTerms : afterDir.t = afterTables.t := congrArg (·.t) dirShape.shape
        obtain ⟨nameCol, levelCol, flagCol, termCol, localKeys, _⟩ :=
          replayDirectorySuccessFacts packedTables localRoute mintedRoute declsEmpty dirAt
        have lengthDir := nameArena_le packedTables packedDir growDir
        have localLevelDir : LocalUniversesOK afterDir.t.u.levels dirRows := by
          simpa only [LocalUniversesOK, dirTerms, levelCol, flagCol] using levelsTables
        have importedLevelDir : ImportedUniversesOK afterDir.t.u.levels imported.deref := by
          simpa only [dirTerms] using depLevelTables
        have depDeclDir : ImportedDeclBounds afterDir imported.deref := by
          intro slot layout i h atSlot read
          exact (depDecls slot layout i h atSlot read).trans_le (lengthTables.trans lengthDir)
        have termsEmpty : ∀ h ∈ dirRows.terms.val, h.val < termLen afterDir.t.scope := by
          simp [termCol, termsTables, initialTerms]
        obtain ⟨⟨read, afterTerms, termTail, termRows⟩, _, termsRun, run⟩ := body_bind_ok run
        have termsAt := Leap.Host.Transfer.parse.artifact.arena.read_terms_src
          packedDir.terms.phys.store.terms.store
          packedDir.keys.keys.tables.1
          (fun fm hf => (packedDir.declsFlat.flatOK fm hf).1)
          legal termsRun
        have legal := replay_source_replies legal termsRun
        refine replay_prefix_bind termsAt ?_
        obtain ⟨growTerms, packedTerms, termShape, termsNames, termsLevels, _, termsDecls, termBound, termBacking⟩ :=
          replayTermsPrefixPacked packedDir (.of_columns localLevelDir importedLevelDir) localKeys depDeclDir
            termsEmpty termsAt
        have viewTerms : afterTerms.views = afterDir.views := congrArg (·.views) termShape
        cases read with
        | Err _ =>
          have returned := (body_lift_ok run).1
          have localTerms := viewTerms ▸ localDir
          exact .inl ⟨returned, congrArg (·.2.views.«local».flat) (Result.ok_injective returned) ▸ localTerms⟩
        | Ok found =>
          obtain ⟨needs, required⟩ := found
          have envTerms : afterTerms.env = afterDir.env := congrArg (·.env) termShape
          have levelLength := arenaLen_le_of_extends packedDir.terms.phys.levels.mem
            packedTerms.terms.phys.levels.mem growTerms.2.2.2.1
          have blockBounds : BlockHandleBounds afterTerms termRows imported.deref := by
            refine ⟨?_, ?_, ?_, termBound, ?_, ?_, ?_⟩
            · intro h mem
              rw [termsNames, nameCol] at mem
              rw [envTerms]
              exact (namesTables h mem).trans_le lengthDir
            · simpa only [LocalDeclBounds, envTerms, termsDecls] using localKeys
            · intro h mem
              rw [termsLevels] at mem
              exact (localUniverseBounds localLevelDir h mem).trans_le levelLength
            · simpa only [ImportedDeclBounds, envTerms] using depDeclDir
            · intro slot layout i h atSlot read
              rw [envTerms]
              exact (depNameTables slot layout i h atSlot read).trans_le lengthDir
            · intro slot layout i h flag atSlot read
              exact (importedLevelDir slot layout i h flag atSlot read).1.trans_le levelLength
          obtain ⟨_, txTerms, modulesTerms, indicesTerms, _, marksTerms, cachesTerms⟩ :=
            replayStorageFailure packedDir marksDirectory cachesDirectory growTerms packedTerms
              (termShape.trans (by rw [envTerms])) termBacking (envTerms.symm ▸ ReplayEnvBacking.refl _)
              (envTerms.symm ▸ directoryJournal) (congrArg (·.written) envTerms)
          have initial : ReplayRollbackFrame input afterTerms k g ctr :=
            ⟨(growTables.trans growDir).trans growTerms,
              txTerms.trans ((congrArg (·.transaction) dirShape.shape).trans txTables),
              modulesTerms.trans ((congrArg (·.views.native_modules) dirShape.shape).trans modulesTables),
              indicesTerms.trans ((congrArg (·.views.native_indices) dirShape.shape).trans indicesTables),
              g.rows, packedTerms, marksTerms, cachesTerms,
              ⟨by rw [termShape, dirShape.shape, tablesShape],
                (ReplayContextProgress.of_eq (congrArg (·.context) termShape)
                  (congrArg (·.generations) termShape)).trans
                  (dirShape.context.trans (.of_eq (congrArg (·.context) tablesShape)
                    (congrArg (·.generations) tablesShape)))⟩⟩
          have dirIdentities : afterDir.views.identities = afterTables.views.identities :=
            congrArg (·.views.identities) dirShape.shape
          have identities : FlatBaseOK GetKind.OptionArcStr.kind.record afterTerms.views.identities := by
            rw [viewTerms, dirIdentities, viewTables]
            exact rep.views.identitiesFlatOK
          have backing : ImportAccess.ReplayViewBacking afterTerms :=
            ⟨identities, viewTerms ▸ closureDir, viewTerms ▸ localDir⟩
          obtain ⟨⟨read, afterBlocks, blockTail⟩, _, blocksRun, run⟩ := body_bind_ok run
          exact .inr ⟨afterTerms, afterBlocks, termTail, blockTail, imported.deref, termRows, d,
            needs.deref, required, _, _, read, packedTerms, initial, backing, blockBounds, legal, blocksRun,
            run⟩



end

section
open Leap.Host Leap.Host.PureRun Leap.Refinement.Fixpoint
open Leap.Host.Occurrence (Body)
open Leap.Statement (pureClosures)
open Leap.Host.Accessors (GetKind)
open Layered.Check.ModuleCodec

open Leap.Host.Occurrence (MBody)
open Leap.Host.Transfer

private abbrev ReplayBlockResult :=
  BlockVerdict × parse.Input × parse.artifact.wire.Reader

private def ReplayBlockViews (out : ReplayBlockResult) : Prop :=
  ImportAccess.ReplayViewBacking out.2.1

private theorem replay_block_split_bind {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {b : β} {P R : Prop} (head : x = .ok a) (tail : (f a = .ok b ∧ P) ∨ R) :
    (Aeneas.Std.bind x f = .ok b ∧ P) ∨ R :=
  tail.imp (fun ⟨source, post⟩ => ⟨Layered.Check.bind_ok_of head source, post⟩) id

private theorem replay_block_split_step {α β : Type} {x : Result α} {f : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q R : Prop}
    (head : (x = .ok a ∧ P a) ∨ R) (tail : P a → (f a = .ok b ∧ Q) ∨ R) :
    (Aeneas.Std.bind x f = .ok b ∧ Q) ∨ R := by
  rcases head with ⟨source, post⟩ | refusal
  · exact replay_block_split_bind source (tail post)
  · exact .inr refusal

private theorem replay_block_split_bind_ex {γ α β : Type} {x : Result α} {f : γ → α → Result β}
    {a : α} {b : β} {P R : Prop} (head : x = .ok a) (tail : (∃ c, f c a = .ok b ∧ P) ∨ R) :
    (∃ c, Aeneas.Std.bind x (f c) = .ok b ∧ P) ∨ R :=
  tail.imp (fun ⟨c, source, post⟩ => ⟨c, Layered.Check.bind_ok_of head source, post⟩) id

private theorem replay_block_split_step_ex {γ α β : Type} {x : Result α} {f : γ → α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q R : Prop}
    (head : (x = .ok a ∧ P a) ∨ R) (tail : P a → (∃ c, f c a = .ok b ∧ Q) ∨ R) :
    (∃ c, Aeneas.Std.bind x (f c) = .ok b ∧ Q) ∨ R := by
  rcases head with ⟨source, post⟩ | refusal
  · exact replay_block_split_bind_ex source (tail post)
  · exact .inr refusal

/-- A split whose head is the only step that reads the configuration. -/
private theorem replay_block_split_step_head {γ α β : Type} {x : γ → Result α} {f : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q R : Prop}
    (head : (∃ c, x c = .ok a ∧ P a) ∨ R) (tail : P a → (f a = .ok b ∧ Q) ∨ R) :
    (∃ c, Aeneas.Std.bind (x c) f = .ok b ∧ Q) ∨ R := by
  rcases head with ⟨c, source, post⟩ | refusal
  · rcases tail post with ⟨run, q⟩ | refusal
    · exact .inl ⟨c, Layered.Check.bind_ok_of source run, q⟩
    · exact .inr refusal
  · exact .inr refusal

private theorem replay_block_unfold_ex {γ β : Type} {L B : γ → Result β} {b : β} {P R : Prop}
    (unfold : ∀ c, L c = B c) (tail : (∃ c, B c = .ok b ∧ P) ∨ R) : (∃ c, L c = .ok b ∧ P) ∨ R :=
  tail.imp (fun ⟨c, run, post⟩ => ⟨c, (unfold c).trans run, post⟩) id

open Leap.Host.Accessors

private theorem replay_panic_refuses {α : Type} {q rest : Cursor pureSignature} {out : α}
    (call : (Body.lift (σ := pureSignature) (Result.fail Error.panic : Result α)).eval () q =
      .ok (out, rest)) : False := by
  have observed : Result.fail Error.panic = Result.ok out :=
    (body_lift_ok (v := Result.fail Error.panic) call).1
  exact vis_not_ok observed

private noncomputable def replayedMemberTail (kind : String) (changed : parse.Input)
    (family display : U32) : Result (BlockVerdict × parse.Input) := do
  let notType ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne kind (toStr "type")
  if notType then
    let rule ← quotient.member_rule
    if rule then
      let tag ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref kind
      let verdict ← parse.views.Input.check_quotient_member changed family tag display
      match verdict with
      | .Ok _ => .ok (.Ok (), changed)
      | .Err _ => .ok (verdict, changed)
    else .ok (.Ok (), changed)
  else .ok (.Ok (), changed)

private noncomputable def replayedMemberTailBody (kind : String) (changed : parse.Input)
    (family display : U32) : Body pureSignature (BlockVerdict × parse.Input) :=
  (Body.lift (alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne kind (toStr "type"))).bind fun notType =>
    if notType = true then
      (Body.lift quotient.member_rule).bind fun rule =>
        if rule = true then
          (Body.lift (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref kind)).bind fun tag =>
            (Twin.Body.Kernel.parse.views.Input.check_quotient_member changed family tag display).bind fun verdict =>
              Body.lift (match verdict with
                | .Ok _ => .ok (.Ok (), changed)
                | .Err _ => .ok (verdict, changed))
        else Body.lift (.ok (.Ok (), changed))
    else Body.lift (.ok (.Ok (), changed))

private theorem replayed_member_tail_frame {owner : Option InputId}
    {s changed after : parse.Input} {rows : U32 → Option env.Decl} {kind : String}
    {family display : U32} {q rest : Cursor pureSignature} {status : BlockVerdict}
    (post : RepPacked changed rows) (frame : ReplayQuotientFrame s changed rows)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (replayedMemberTailBody kind changed family display).eval
      (replayedMemberTailBody kind changed family display).entry q = .ok ((status, after), rest)) :
    (status = .Ok () → replayedMemberTail kind changed family display = .ok (status, after)) ∧
      ReplayQuotientFrame s after rows := by
  unfold replayedMemberTailBody at run
  unfold replayedMemberTail
  obtain ⟨test, testAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind testAt ?_
  by_cases notType : test = true
  · rw [ite_eq_left notType]
    replace run := (body_dite_pos notType).symm.trans run
    obtain ⟨guarded, guardAt, run⟩ := body_bind_lift_ok run
    refine replay_source_accepting_bind guardAt ?_
    by_cases rule : guarded = true
    · rw [ite_eq_left rule]
      replace run := (body_dite_pos rule).symm.trans run
      obtain ⟨tag, textAt, run⟩ := body_bind_lift_ok run
      obtain ⟨ownerVerdict, mid, checkOwner, run⟩ := body_bind_ok run
      have memberAt := ImportAccess.replay_check_member_src post.terms.phys.store.terms.store
        (fun fm hf => (post.declsFlat.flatOK fm hf).1) _ _ _ legal checkOwner
      have returned := (body_lift_ok run).1
      have final : changed = after := by
        cases ownerVerdict <;> exact (Prod.mk.inj (Result.ok_injective returned)).2
      exact ⟨fun accepted => Layered.Check.bind_ok_of textAt (Layered.Check.bind_ok_of memberAt returned),
        final ▸ frame⟩
    · rw [ite_eq_right rule]
      have returned := (body_lift_ok ((body_dite_neg rule).symm.trans run)).1
      have final := (Prod.mk.inj (Result.ok_injective returned)).2
      exact ⟨fun accepted => returned, final ▸ frame⟩
  · rw [ite_eq_right notType]
    have returned := (body_lift_ok ((body_dite_neg notType).symm.trans run)).1
    have final := (Prod.mk.inj (Result.ok_injective returned)).2
    exact ⟨fun accepted => returned, final ▸ frame⟩

private abbrev ReplayedEqChoice := Option U32 ⊕ (BlockVerdict × parse.Input)

private noncomputable def finishReplayedEqChoice (s : parse.Input) (picked : Option U32) :
    Result ReplayedEqChoice := do
  let chosen ← core.option.Option.ok_or picked (toStr "kernel artifact Quot.lift names no single Eq")
  match chosen with
  | .Ok key => .ok (.inl (some key))
  | .Err err =>
    let diagnostic ← error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from» err
    .ok (.inr (.Err diagnostic, s))

private noncomputable def replayedAfterName (cfg : limits.Config) (s : parse.Input) (d : env.Decl) (kind : String)
    (family mk display : U32) : Result (BlockVerdict × parse.Input) := do
  let b3 ←
    alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq kind
      (toStr "lift")
  let s4 : ReplayedEqChoice ←
    if b3
    then
      do
      let o1 ← quotient.single_inductive s d.ty
      let r2 ←
        core.option.Option.ok_or o1 (toStr
          "kernel artifact Quot.lift names no single Eq")
      match r2 with
      | core.result.Result.Ok val2 => Result.ok (Sum.inl (some val2))
      | core.result.Result.Err e1 =>
        let e2 ←
          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from»
            e1
        Result.ok (Sum.inr (core.result.Result.Err e2,
          s))
    else Result.ok (Sum.inl none)
  match s4 with
  | Sum.inl eq =>
    let s5 ←
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref kind
    let (r2, input1) ←
      quotient.check_primitive cfg s d s5 family mk
        eq
    match r2 with
    | core.result.Result.Ok _ =>
      let b4 ←
        alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne kind
          (toStr "type")
      if b4
      then
        let b5 ← quotient.member_rule
        if b5
        then
          let s6 ←
            alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
              kind
          let r3 ←
            parse.views.Input.check_quotient_member input1 family s6
              display
          match r3 with
          | core.result.Result.Ok _ =>
            Result.ok (core.result.Result.Ok (), input1)
          | core.result.Result.Err _ => Result.ok (r3, input1)
        else Result.ok (core.result.Result.Ok (), input1)
      else Result.ok (core.result.Result.Ok (), input1)
    | core.result.Result.Err _ => Result.ok (r2, input1)
  | Sum.inr p1 => Result.ok p1

private noncomputable def replayedAfterNameBody (s : parse.Input) (d : env.Decl) (kind : String)
    (family mk display : U32) : Body pureSignature (BlockVerdict × parse.Input) :=
  (Body.lift (alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq kind (toStr "lift"))).bind fun liftKind =>
    (if liftKind = true then
      (Twin.Body.Kernel.quotient.single_inductive s d.ty).bind fun picked =>
        Body.lift (finishReplayedEqChoice s picked)
    else Body.lift (.ok (Sum.inl none : ReplayedEqChoice))).bind fun eqChoice =>
      Sum.casesOn eqChoice
        (fun eq =>
          (Body.read (σ := pureSignature) .limitsDeclaring ()).bind fun l =>
          (Body.lift (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref kind)).bind fun tag =>
            (Twin.Body.Kernel.quotient.check_primitive l.config s d tag family mk eq).bind fun checked =>
              core.result.Result.casesOn checked.1
                (Function.const _ (replayedMemberTailBody kind checked.2 family display))
                (fun err => Body.lift (.ok (.Err err, checked.2))))
        (fun stopped => Body.lift (.ok stopped))

private theorem replayed_after_name_frame {owner : Option InputId}
    {s after : parse.Input} {ev : env.Environment} {rows : U32 → Option env.Decl} {d : env.Decl}
    {kind : String} {family mk display : U32} {q rest : Cursor pureSignature} {status : BlockVerdict}
    (phys : RepPacked { s with env := ev } rows) (wellFormed : PackedDeclOK { s with env := ev } d)
    (growth : ArenasExtend s { s with env := ev })
    (nameRoute : ev = s.env ∨ ∃ h, s.env.name (toStr "Quot.mk") = .ok (h, ev))
    (familyBound : family.val < arenaLen ev.names) (mkBound : mk.val < arenaLen ev.names)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (replayedAfterNameBody { s with env := ev } d kind family mk display).eval
      (replayedAfterNameBody { s with env := ev } d kind family mk display).entry q = .ok ((status, after), rest)) :
    (status = .Ok () → ∃ cfg, replayedAfterName cfg { s with env := ev } d kind family mk display = .ok (status, after)) ∧
      ReplayQuotientFrame s after rows := by
  unfold replayedAfterNameBody at run
  unfold replayedAfterName
  obtain ⟨liftKind, classify, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex classify ?_
  obtain ⟨eqChoice, _, eqRun, run⟩ := body_bind_ok run
  have legalEq := replay_source_replies legal eqRun
  refine quotientBindAcceptingPostFrame_ex (a := eqChoice) (P := match eqChoice with
    | .inr stopped => stopped.1 ≠ .Ok () ∧ stopped.2 = { s with env := ev }
    | .inl option => ∀ key, option = some key → key.val < arenaLen ev.names) ?_ ?_
  · by_cases needsEq : liftKind = true
    · rw [ite_eq_left needsEq]
      replace eqRun := (body_dite_pos needsEq).symm.trans eqRun
      obtain ⟨picked, _, selected, eqRun⟩ := body_bind_ok eqRun
      have chosen := Leap.Host.Transfer.quotient.single_inductive_src
        phys.terms.phys.store.terms.store.packed phys.terms.phys.store.terms.store.extra
        (fun fm hf => (phys.declsFlat.flatOK fm hf).1) legal selected
      have returned := (body_lift_ok eqRun).1
      refine ⟨Layered.Check.bind_ok_of chosen returned, ?_⟩
      unfold finishReplayedEqChoice at returned
      obtain ⟨found, chosenAt, returned⟩ := bind_eq_ok returned
      cases found with
      | Err _ =>
        obtain ⟨_, _, returned⟩ := bind_eq_ok returned
        cases Result.ok_injective returned
        exact ⟨(fun bad => nomatch bad), rfl⟩
      | Ok selected =>
        cases Result.ok_injective returned
        have available : picked = some selected := by
          unfold core.option.Option.ok_or at chosenAt
          cases picked <;> cases Result.ok_injective chosenAt
          rfl
        intro key same
        have sameKey := Option.some.inj same
        subst key
        have source := available ▸ chosen
        unfold quotient.single_inductive at source
        exact singleConstantPackedBound phys source
    · rw [ite_eq_right needsEq]
      have returned := (body_lift_ok ((body_dite_neg needsEq).symm.trans eqRun)).1
      cases Result.ok_injective returned
      exact ⟨rfl, fun _ impossible => nomatch impossible⟩
  · intro eqBacking
    cases eqChoice with
    | inr stopped =>
      cases Result.ok_injective (body_lift_ok run).1
      obtain ⟨refused, state⟩ := eqBacking
      change after = { s with env := ev } at state
      rw [state]
      exact ⟨fun accepted => (refused accepted).elim, .afterName phys growth nameRoute⟩
    | inl eq =>
      obtain ⟨lim, limCursor, limRun, runL⟩ := body_bind_ok run
      obtain ⟨_, rfl⟩ := body_read_ok limRun
      replace legalEq := allReplies_suffix (u := [_]) legalEq
      refine replay_accepting_pick lim.config ?_
      obtain ⟨_, kindAt, run⟩ := body_bind_lift_ok runL
      refine replay_source_accepting_bind kindAt ?_
      obtain ⟨⟨verdict, changed⟩, _, check, run⟩ := body_bind_ok run
      have legalCheck := replay_source_replies legalEq check
      obtain ⟨checked, more, post, backing, shape⟩ :=
        replayQuotientPrimitiveRunPacked phys wellFormed familyBound mkBound eqBacking legalEq check
      have frame : ReplayQuotientFrame s changed rows :=
        .afterTerms nameRoute growth more post backing shape
      cases verdict with
      | Err _ =>
        cases Result.ok_injective (body_lift_ok run).1
        exact ⟨(fun h => nomatch h), frame⟩
      | Ok accepted =>
        cases accepted
        refine replay_source_accepting_bind (checked rfl) ?_
        change (status = .Ok () → replayedMemberTail kind changed family display = .ok (status, after)) ∧
          ReplayQuotientFrame s after rows
        exact replayed_member_tail_frame post frame legalCheck run

private theorem replay_quotient_run_frame {owner : Option InputId}
    {s after : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl} {display : U32}
    {q rest : Cursor pureSignature} {status : BlockVerdict} (packed : RepPacked s rows) (wellFormed : PackedDeclOK s d)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.quotient.check_replayed s d display).eval
      (Twin.Body.Kernel.quotient.check_replayed s d display).entry q = .ok ((status, after), rest)) :
    (status = .Ok () → ∃ cfg, quotientReplayedAt cfg s d display = .ok (status, after)) ∧
      ReplayQuotientFrame s after rows := by
  rw [Twin.Body.Kernel.quotient.check_replayed.eq_body] at run
  unfold quotientReplayedAt
  cases kind : d.kind <;> rw [kind] at run
  all_goals dsimp only at run
  all_goals try exact (replay_panic_refuses run).elim
  obtain ⟨_, cloned, run⟩ := body_bind_lift_ok run
  obtain ⟨names, namesAt, run⟩ := body_bind_lift_ok run
  obtain ⟨_, indexAt, run⟩ := body_bind_lift_ok run
  have namesEq : names = s.env.names := (Result.ok_injective namesAt).symm
  subst names
  obtain ⟨text, _, lookup, run⟩ := body_bind_ok run
  have spelling : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names _ = .ok text :=
    arena_index_transfer .ArcStr packed.keys.keys.tables.1.base legal lookup
  have legal := replay_source_replies legal lookup
  refine replay_source_accepting_bind_ex cloned (replay_source_accepting_bind_ex namesAt
    (replay_source_accepting_bind_ex indexAt (replay_source_accepting_bind_ex spelling ?_)))
  iterate 2
    obtain ⟨_, read, run⟩ := body_bind_lift_ok run
    refine replay_source_accepting_bind_ex read ?_
  obtain ⟨tag, tagAt, run⟩ := body_bind_lift_ok run
  refine replay_source_accepting_bind_ex tagAt ?_
  cases tag with
  | Err err =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨(fun h => nomatch h), .refl packed⟩
  | Ok target =>
    obtain ⟨different, compareAt, run⟩ := body_bind_lift_ok run
    refine replay_source_accepting_bind_ex compareAt ?_
    by_cases wrong : different = true
    · replace run := (body_dite_pos wrong).symm.trans run
      obtain ⟨_, _, returned⟩ := bind_eq_ok (body_lift_ok run).1
      cases Result.ok_injective returned
      exact ⟨(fun h => nomatch h), .refl packed⟩
    simp only [ite_eq_right wrong]
    replace run := (body_dite_neg wrong).symm.trans run
    obtain ⟨selectedFamily, _, family, run⟩ := body_bind_ok run
    have familyAt := Leap.Host.Transfer.quotient.family_src
      packed.terms.phys.store.terms.store.packed packed.terms.phys.store.terms.store.extra
      (fun fm hf => (packed.declsFlat.flatOK fm hf).1) legal family
    have legal := replay_source_replies legal family
    refine replay_source_accepting_bind_ex familyAt ?_
    obtain ⟨found, foundAt, run⟩ := body_bind_lift_ok run
    refine replay_source_accepting_bind_ex foundAt ?_
    cases found with
    | Err _ =>
      obtain ⟨_, _, returned⟩ := bind_eq_ok (body_lift_ok run).1
      cases Result.ok_injective returned
      exact ⟨(fun h => nomatch h), .refl packed⟩
    | Ok family =>
      have familyKey : selectedFamily = some family := by
        unfold core.option.Option.ok_or at foundAt
        cases selectedFamily <;> cases Result.ok_injective foundAt
        rfl
      have familyBound := quotientFamilyPackedBound packed wellFormed.names.1
        (familyKey ▸ familyAt)
      iterate 2
        obtain ⟨_, read, run⟩ := body_bind_lift_ok run
        refine replay_source_accepting_bind_ex read ?_
      obtain ⟨eliminator, isEliminator, run⟩ := body_bind_lift_ok run
      refine replay_source_accepting_bind_ex isEliminator ?_
      obtain ⟨member, _, memberRun, run⟩ := body_bind_ok run
      have legalLater := replay_source_replies legal memberRun
      refine quotientBindAcceptingPostFrame_ex (a := member) (P := match member with
        | .inr (status, output) => status ≠ .Ok () ∧ ReplayQuotientFrame s output rows
        | .inl (ev, key) => RepPacked { s with env := ev } rows ∧ ArenasExtend s { s with env := ev } ∧
            key.val < arenaLen ev.names ∧ (ev = s.env ∨ ∃ h, s.env.name (toStr "Quot.mk") = .ok (h, ev))) ?_ ?_
      · by_cases required : eliminator = true
        · rw [ite_eq_left required]
          replace memberRun := (body_dite_pos required).symm.trans memberRun
          obtain ⟨⟨key, ev⟩, _, nameRun, memberRun⟩ := body_bind_ok memberRun
          have nameAt := (Leap.Host.Transfer.env.Environment.name_src packed.keys.keys.tables.1.base
            packed.keys.keys.tables.2.1.base (fun fm hf => (packed.nameInternFlat.flatOK fm hf).1)
            (fun fm hf => (packed.nameMapFlat.flatOK fm hf).1) legal nameRun).1
          have legalName := replay_source_replies legal nameRun
          obtain ⟨grow, phys⟩ := replayQuotMkNamePacked packed nameAt
          obtain ⟨selectedMember, _, read, memberRun⟩ := body_bind_ok memberRun
          have readAt := ImportAccess.replay_quotient_member_src phys.terms.phys.store.terms.store
            (fun fm hf => (phys.declsFlat.flatOK fm hf).1) _ _ _ legalName read
          have returned := (body_lift_ok memberRun).1
          refine ⟨Layered.Check.bind_ok_of nameAt (Layered.Check.bind_ok_of readAt returned), ?_⟩
          obtain ⟨found, selected, returned⟩ := bind_eq_ok returned
          cases found with
          | Ok mk =>
            cases Result.ok_injective returned
            have present : selectedMember = some mk := by
              unfold core.option.Option.ok_or at selected
              cases selectedMember <;> cases Result.ok_injective selected
              rfl
            exact ⟨phys, grow, quotientMemberPackedBound phys (present ▸ readAt), .inr ⟨key, nameAt⟩⟩
          | Err _ =>
            obtain ⟨_, _, returned⟩ := bind_eq_ok returned
            cases Result.ok_injective returned
            exact ⟨(fun bad => nomatch bad), .afterName phys grow (.inr ⟨key, nameAt⟩)⟩
        · rw [ite_eq_right required]
          have returned := (body_lift_ok ((body_dite_neg required).symm.trans memberRun)).1
          cases Result.ok_injective returned
          exact ⟨rfl, packed, .refl _, packed.keys.keys.tables.1.some_lt packed.keys.keys.tables.2.2.2.2.1, .inl rfl⟩
      · intro readBacking
        cases member with
        | inr stopped =>
          cases Result.ok_injective (body_lift_ok run).1
          exact ⟨fun accepted => (readBacking.1 accepted).elim, readBacking.2⟩
        | inl ready =>
          obtain ⟨ev, mk⟩ := ready
          obtain ⟨phys, growth, mkBound, nameRoute⟩ := readBacking
          have nameLength := growth.2.1.1.length_le
          rw [arenaVals_length packed.keys.keys.tables.1, arenaVals_length phys.keys.keys.tables.1] at nameLength
          have familyBound := familyBound.trans_le nameLength
          have tail := replayed_after_name_frame phys (PackedDeclOK.mono wellFormed packed phys growth)
            growth nameRoute familyBound mkBound legalLater run
          exact tail


private def ReplayBlockQuotientRefusal (input : parse.Input) (out : ReplayBlockResult)
    (group : parse.artifact.decls.Group) (rows : U32 → Option env.Decl) : Prop :=
  group = .Single ∧ out.1 ≠ .Ok () ∧ ReplayQuotientFrame input out.2.1 rows

private theorem replay_block_loop_run {owner : Option InputId}
    {br : parse.artifact.decls.BlockReader} {number : U32} {input : parse.Input}
    {reader : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group} {size start index : Usize}
    {decls : alloc.vec.Vec env.Decl} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature} {out : ReplayBlockResult}
    (packed : RepPacked input rows) (views : ImportAccess.ReplayViewBacking input)
    (bounds : BlockHandleBounds input br.rows br.imported)
    (wellFormed : ∀ row ∈ decls.val, PackedDeclOK input row)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0 br number input reader
      group size start decls index).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0 br number input reader
        group size start decls index).entry q = .ok (out, rest)) :
    (∃ cfg, readBlockLoop0At cfg br number input reader group size start decls index = .ok out ∧
      ReplayBlockViews out) ∨
      ReplayBlockQuotientRefusal input out group rows := by
  rw [Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block_loop0.eq_body] at run
  let spec (_ : Unit) (p : parse.artifact.decls.BlockReader × U32 × parse.Input ×
      parse.artifact.wire.Reader × parse.artifact.decls.Group × Usize × Usize × alloc.vec.Vec env.Decl × Usize)
      q (out : ReplayBlockResult) (rest : Cursor pureSignature) : Prop :=
    let (br, number, s, reader, group, size, start, decls, index) := p
    (∃ front, q = front ++ rest) ∧
      (RepPacked s rows → ImportAccess.ReplayViewBacking s → BlockHandleBounds s br.rows br.imported →
        (∀ row ∈ decls.val, PackedDeclOK s row) → AllReplies (LegalReply pureClosures owner) q →
        (∃ cfg, readBlockLoop0At cfg br number s reader group size start decls index = .ok out ∧
          ReplayBlockViews out) ∨
          ReplayBlockQuotientRefusal s out group rows)
  refine (Body.mutual_spec (spec := spec) _ ?_ () (br, number, input, reader, group, size, start, decls, index)
    q out rest run).2 packed views bounds wellFormed legal
  intro _ ⟨br, number, s, reader, group, size, start, decls, index⟩ calls ih q out rest run
  have prefixOf := fun c a q r rest run => (ih c a q r rest run).1
  refine ⟨member_prefix prefixOf _ _ run, ?_⟩
  intro packed views bounds wellFormed legal
  refine replay_block_unfold_ex (fun c => readBlockLoop0At.eq_def c _ _ _ _ _ _ _ _ _) ?_
  dsimp only at run ⊢
  by_cases more : index < size
  · replace run := (evalWith_dite_pos more).symm.trans run
    simp only [ite_eq_left more]
    obtain ⟨_, offset, run⟩ := bind_lift_ok run
    refine replay_block_split_bind_ex offset ?_
    obtain ⟨⟨decoded, tail⟩, _, decode, run⟩ := bind_body_ok run
    have read := Leap.Host.Transfer.parse.artifact.decls.BlockReader.declaration_src
      (fun fm hf => (packed.nameMapFlat.flatOK fm hf).1)
      (fun fm hf => (packed.declsFlat.flatOK fm hf).1)
      (fun _ _ => views.closures)
      packed.keys.keys.tables.1.base
      packed.terms.phys.store.terms.store.packed.base
      packed.terms.phys.store.terms.store.free_bounds.base
      packed.terms.phys.store.terms.store.wide_masks.base
      packed.terms.phys.store.terms.store.extra.base
      packed.terms.phys.store.terms.store.level_args.base
      packed.terms.phys.levels.mem.base
      legal decode
    have nextLegal := replay_source_replies legal decode
    refine replay_block_split_bind_ex read ?_
    cases decoded with
    | Err error =>
      have returned := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective returned
      exact .inl ⟨(⟨0#u64, ()⟩ : limits.Config), rfl, views⟩
    | Ok row =>
      obtain ⟨nextDecls, pushed, run⟩ := bind_lift_ok run
      obtain ⟨_, advance, run⟩ := bind_lift_ok run
      have wellFormedRow := readPackedDecl packed.terms.phys (by exact bounds) read
      have nextRows : ∀ next ∈ nextDecls.val, PackedDeclOK s next := by
        intro next mem
        rw [Leap.Refinement.Models.vec_push_val pushed] at mem
        rcases List.mem_append.mp mem with old | added
        · exact wellFormed next old
        · cases List.mem_singleton.mp added
          exact wellFormedRow
      exact replay_block_split_bind_ex pushed (replay_block_split_bind_ex advance
        ((ih () _ _ _ _ (MBody.evalWith_call_ok run)).2 packed views bounds nextRows nextLegal))
  · replace run := (evalWith_dite_neg more).symm.trans run
    simp only [ite_eq_right more]
    obtain ⟨isPartialGroup, selectPartial, run⟩ := bind_lift_ok run
    refine replay_block_split_bind_ex selectPartial ?_
    obtain ⟨partialStep, afterPartial, partialRun, run⟩ := MBody.evalWith_bind_ok run
    refine replay_block_split_step_ex (a := partialStep) (P := fun step =>
      ∀ output, step = Sum.inr output → ReplayBlockViews output) ?_ ?_
    · apply Or.inl
      by_cases isPartial : isPartialGroup = true
      · rw [ite_eq_left isPartial]
        replace partialRun := (evalWith_dite_pos isPartial).symm.trans partialRun
        obtain ⟨enabled, enabledAt, partialRun⟩ := bind_lift_ok partialRun
        apply And.imp (fun h => Layered.Check.bind_ok_of enabledAt h) id
        by_cases doRecheck : enabled = true
        · rw [ite_eq_left doRecheck]
          replace partialRun := (evalWith_dite_pos doRecheck).symm.trans partialRun
          iterate 3
            obtain ⟨_, read, partialRun⟩ := bind_lift_ok partialRun
            apply And.imp (fun h => Layered.Check.bind_ok_of read h) id
          obtain ⟨_, started, partialRun⟩ := bind_lift_ok partialRun
          obtain ⟨mapped, mappedAt, partialRun⟩ := bind_lift_ok partialRun
          obtain ⟨defs, collected, partialRun⟩ := bind_lift_ok partialRun
          apply And.imp (fun h => Layered.Check.bind_ok_of started (Layered.Check.bind_ok_of mappedAt
            (Layered.Check.bind_ok_of collected h))) id
          have readAt : mapped.iter = decls := by
            cases Result.ok_injective mappedAt
            exact (Result.ok_injective started).symm
          have members := (recheckedColumns wellFormed (partial_definitions_in_order readAt collected)).2
          obtain ⟨⟨status, checked⟩, _, recheck, partialRun⟩ := bind_body_ok partialRun
          have defsAt := mutual_definitions_packed_src packed.keys.keys.tables.1 packed.keys.keys.tables.2.1
            packed.terms.phys.store.terms.store packed.terms.phys.levels.mem
            (fun fm hf => (packed.nameMapFlat.flatOK fm hf).1)
            (fun fm hf => (packed.declsFlat.flatOK fm hf).1)
            (fun _ _ => views.closures)
            (fun d mem => ⟨d.2, (members d mem).2⟩) legal recheck
          apply And.imp (fun h => Layered.Check.bind_ok_of defsAt h) id
          have frame := recheckRowsPacked packed (fun d h => (members d h).1)
            (fun d h => (members d h).2) defsAt
          cases status with
          | Err _ =>
            have returned := (MBody.evalWith_lift_ok partialRun).1
            cases Result.ok_injective returned
            exact ⟨rfl, fun _ returned => by cases returned; exact views.congr frame.views⟩
          | Ok accepted =>
            cases accepted
            obtain ⟨_, ready, _⟩ := frame.packed
            obtain ⟨_, iterator, partialRun⟩ := bind_lift_ok partialRun
            obtain ⟨_, enumerate, partialRun⟩ := bind_lift_ok partialRun
            obtain ⟨⟨_, _⟩, _, publish, partialRun⟩ := bind_body_ok partialRun
            have viewsReady := views.congr frame.views
            have registered := parse.artifact.decls.BlockReader.read_block_loop0_loop0_src
              (fun fm hf => (ready.nameMapFlat.flatOK fm hf).1)
              (fun fm hf => (ready.declsFlat.flatOK fm hf).1)
              viewsReady.identities
              (fun _ _ => viewsReady.closures)
              (replay_source_replies legal recheck) publish
            have kept := ImportAccess.read_block_loop0_loop0_backing viewsReady registered
            have returned := (MBody.evalWith_lift_ok partialRun).1
            cases Result.ok_injective returned
            exact ⟨Layered.Check.bind_ok_of iterator (Layered.Check.bind_ok_of enumerate (Layered.Check.bind_ok_of registered rfl)),
              fun _ equal => by cases equal; exact kept⟩
        · rw [ite_eq_right doRecheck]
          have returned := (MBody.evalWith_lift_ok ((evalWith_dite_neg doRecheck).symm.trans partialRun)).1
          cases Result.ok_injective returned
          exact ⟨rfl, fun _ impossible => nomatch impossible⟩
      · rw [ite_eq_right isPartial]
        have returned := (MBody.evalWith_lift_ok ((evalWith_dite_neg isPartial).symm.trans partialRun)).1
        cases Result.ok_injective returned
        exact ⟨rfl, fun _ impossible => nomatch impossible⟩
    · intro partialViews
      cases partialStep with
      | inr stopped =>
        have returned := (MBody.evalWith_lift_ok run).1
        cases Result.ok_injective returned
        exact .inl ⟨(⟨0#u64, ()⟩ : limits.Config), rfl, partialViews _ rfl⟩
      | inl proceed =>
        cases proceed
        obtain ⟨_, pre⟩ := member_prefix prefixOf _ _ partialRun
        have legal := allReplies_suffix (pre ▸ legal)
        obtain ⟨isInductiveGroup, selectInductive, run⟩ := bind_lift_ok run
        refine replay_block_split_bind_ex selectInductive ?_
        obtain ⟨linkStep, afterLinks, linkRun, run⟩ := MBody.evalWith_bind_ok run
        refine replay_block_split_step_ex (a := linkStep) (P := fun step =>
          ∀ output, step = Sum.inr output → ReplayBlockViews output) ?_ ?_
        · apply Or.inl
          by_cases isInductive : isInductiveGroup = true
          · rw [ite_eq_left isInductive]
            replace linkRun := (evalWith_dite_pos isInductive).symm.trans linkRun
            obtain ⟨_, first, linkRun⟩ := bind_lift_ok linkRun
            obtain ⟨former, tag, linkRun⟩ := bind_lift_ok linkRun
            apply And.imp (fun h => Layered.Check.bind_ok_of first (Layered.Check.bind_ok_of tag h)) id
            by_cases isFormer : former = true
            · rw [ite_eq_left isFormer]
              replace linkRun := (evalWith_dite_pos isFormer).symm.trans linkRun
              obtain ⟨validated, _, checkLinks, linkRun⟩ := bind_body_ok linkRun
              have linked := Leap.Host.Transfer.parse.artifact.decls.validate_inductive_links_src
                (fun fm hf => (packed.declsFlat.flatOK fm hf).1)
                (fun _ _ => views.closures)
                packed.keys.keys.tables.1
                legal checkLinks
              apply And.imp (fun h => Layered.Check.bind_ok_of linked h) id
              cases validated with
              | Ok _ =>
                cases Result.ok_injective (MBody.evalWith_lift_ok linkRun).1
                exact ⟨rfl, fun _ impossible => nomatch impossible⟩
              | Err err =>
                cases Result.ok_injective (MBody.evalWith_lift_ok linkRun).1
                exact ⟨rfl, fun _ h => by cases h; exact views⟩
            · rw [ite_eq_right isFormer]
              replace linkRun := (evalWith_dite_neg isFormer).symm.trans linkRun
              have returned := (MBody.evalWith_lift_ok linkRun).1
              obtain ⟨_, _, diagnostic⟩ := bind_eq_ok returned
              cases Result.ok_injective diagnostic
              exact ⟨returned, fun _ h => by cases h; exact views⟩
          · rw [ite_eq_right isInductive]
            cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isInductive).symm.trans linkRun)).1
            exact ⟨rfl, fun _ impossible => nomatch impossible⟩
        · intro linkedViews
          cases linkStep with
          | inr stopped =>
            cases Result.ok_injective (MBody.evalWith_lift_ok run).1
            exact .inl ⟨(⟨0#u64, ()⟩ : limits.Config), rfl, linkedViews _ rfl⟩
          | inl proceed =>
            cases proceed
            obtain ⟨_, split⟩ := member_prefix prefixOf _ _ linkRun
            have legal := allReplies_suffix (split ▸ legal)
            obtain ⟨bootstrap, selectBootstrap, run⟩ := bind_lift_ok run
            refine replay_block_split_bind_ex selectBootstrap ?_
            obtain ⟨bootstrapStep, bootstrapAt, run⟩ := bind_lift_ok run
            refine replay_block_split_bind_ex bootstrapAt ?_
            cases bootstrapStep with
            | inr stopped =>
              cases Result.ok_injective (MBody.evalWith_lift_ok run).1
              -- The bootstrap probe returns the original input on a decoding refusal.
              by_cases isBootstrap : bootstrap = true
              · rw [ite_eq_left isBootstrap] at bootstrapAt
                iterate 3 obtain ⟨_, _, bootstrapAt⟩ := bind_eq_ok bootstrapAt
                split at bootstrapAt
                · cases Result.ok_injective bootstrapAt
                · obtain ⟨_, _, bootstrapAt⟩ := bind_eq_ok bootstrapAt
                  cases Result.ok_injective bootstrapAt
                  exact .inl ⟨(⟨0#u64, ()⟩ : limits.Config), rfl, views⟩
              · rw [ite_eq_right isBootstrap] at bootstrapAt
                cases Result.ok_injective bootstrapAt
            | inl proceed =>
              cases proceed
              obtain ⟨single, selectSingle, run⟩ := bind_lift_ok run
              refine replay_block_split_bind_ex selectSingle ?_
              obtain ⟨checked, afterQuot, checkedRun, run⟩ := MBody.evalWith_bind_ok run
              refine replay_block_split_step_head (a := checked) (P := fun step => match step with
                | .inr stopped => ReplayBlockViews stopped
                | .inl (_, next) => RepPacked next rows ∧ ImportAccess.ReplayViewBacking next ∧
                    ∀ row ∈ decls.val, PackedDeclOK next row) ?_ ?_
              · by_cases isSingle : single = true
                · have groupSingle := group_eq_single (isSingle ▸ selectSingle)
                  simp only [ite_eq_left isSingle]
                  replace checkedRun := (evalWith_dite_pos isSingle).symm.trans checkedRun
                  obtain ⟨_, first, checkedRun⟩ := bind_lift_ok checkedRun
                  obtain ⟨isQuotient, tag, checkedRun⟩ := bind_lift_ok checkedRun
                  refine replay_block_split_bind_ex first (replay_block_split_bind_ex tag ?_)
                  obtain ⟨item, _, memberRun, checkedRun⟩ := MBody.evalWith_bind_ok checkedRun
                  have returned := (MBody.evalWith_lift_ok checkedRun).1
                  by_cases isQuot : isQuotient = true
                  · simp only [ite_eq_left isQuot]
                    replace memberRun := (evalWith_dite_pos isQuot).symm.trans memberRun
                    obtain ⟨row, rowAt, memberRun⟩ := bind_lift_ok memberRun
                    obtain ⟨_, displayAt, memberRun⟩ := bind_lift_ok memberRun
                    obtain ⟨⟨verdict, next⟩, _, quotRun, memberRun⟩ := bind_body_ok memberRun
                    have rowOK := wellFormed row (List.mem_of_getElem? (vector_index_at rowAt))
                    obtain ⟨accepted, frame⟩ := replay_quotient_run_frame packed rowOK legal quotRun
                    cases verdict with
                    | Err error =>
                      cases Result.ok_injective (MBody.evalWith_lift_ok memberRun).1
                      cases Result.ok_injective returned
                      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                      exact .inr ⟨groupSingle, (fun impossible => nomatch impossible), frame⟩
                    | Ok result =>
                      cases result
                      obtain ⟨cfgQ, source⟩ := accepted rfl
                      have nextViews : next.views = s.views := congrArg (·.views) frame.shape
                      cases Result.ok_injective (MBody.evalWith_lift_ok memberRun).1
                      cases Result.ok_injective returned
                      refine Or.inl ⟨cfgQ, ?_, frame.packed, views.congr nextViews, fun row mem =>
                        (wellFormed row mem).mono packed frame.packed frame.growth⟩
                      rw [rowAt, bind_ok, displayAt, bind_ok, source, bind_ok]
                      simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
                  · simp only [ite_eq_right isQuot]
                    cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isQuot).symm.trans memberRun)).1
                    cases Result.ok_injective returned
                    exact .inl ⟨(⟨0#u64, ()⟩ : limits.Config), by simp only [bind_ok], packed, views, wellFormed⟩
                · simp only [ite_eq_right isSingle]
                  cases Result.ok_injective (MBody.evalWith_lift_ok ((evalWith_dite_neg isSingle).symm.trans checkedRun)).1
                  exact .inl ⟨(⟨0#u64, ()⟩ : limits.Config), rfl, packed, views, wellFormed⟩
              · intro final
                obtain ⟨_, split⟩ := member_prefix prefixOf _ _ checkedRun
                have legal := allReplies_suffix (split ▸ legal)
                cases checked with
                | inr stopped =>
                  cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                  exact .inl ⟨rfl, final⟩
                | inl continued =>
                  obtain ⟨directory, ready⟩ := continued
                  obtain ⟨phys, readyViews, _⟩ := final
                  iterate 3
                    obtain ⟨_, countAt, run⟩ := bind_lift_ok run
                    refine replay_block_split_bind countAt ?_
                  obtain ⟨count, overflowAt, run⟩ := bind_lift_ok run
                  refine replay_block_split_bind overflowAt ?_
                  cases count with
                  | Err _ =>
                    have returned := (MBody.evalWith_lift_ok run).1
                    obtain ⟨_, _, diagnostic⟩ := bind_eq_ok returned
                    cases Result.ok_injective diagnostic
                    exact .inl ⟨returned, readyViews⟩
                  | Ok count =>
                    obtain ⟨borrow, borrowed, run⟩ := bind_lift_ok run
                    obtain ⟨rev, reversed, run⟩ := bind_lift_ok run
                    have borrowedAt : borrow = alloc.vec.Vec.deref_mut decls :=
                      (Result.ok_injective borrowed).symm
                    subst borrow
                    have reversedAt : rev = core.slice.Slice.reverse (alloc.vec.Vec.deref_mut decls).1 :=
                      (Result.ok_injective reversed).symm
                    subst rev
                    refine replay_block_split_bind borrowed (replay_block_split_bind reversed ?_)
                    obtain ⟨installed, _, publish, run⟩ := bind_body_ok run
                    have placed := parse.artifact.decls.BlockReader.read_block_loop0_loop1_src
                      (input := { ready with count })
                      phys.keys.keys.tables.1
                      (fun fm hf => (phys.nameMapFlat.flatOK fm hf).1)
                      (fun fm hf => (phys.declsFlat.flatOK fm hf).1)
                      readyViews.identities
                      (fun _ _ => readyViews.closures)
                      legal publish
                    have viewsCount : ImportAccess.ReplayViewBacking { ready with count } :=
                      readyViews.congr rfl
                    have kept := ImportAccess.read_block_loop0_loop1_backing viewsCount placed
                    refine replay_block_split_bind placed ?_
                    cases installed with
                    | inr stopped =>
                      obtain ⟨status, after, tail⟩ := stopped
                      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                      exact .inl ⟨rfl, kept⟩
                    | inl returned =>
                      obtain ⟨after, tail⟩ := returned
                      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
                      exact .inl ⟨rfl, kept⟩

private def ReplayBlocksViews (out : ReplayBlockResult) : Prop :=
  out.1 = .Ok () → ∃ rows, RepPacked out.2.1 rows ∧ ImportAccess.ReplayViewBacking out.2.1

/-- The configurations the quotient checks of blocks `ord` onwards read, by block. -/
private def BlocksFrom (g : Std.Usize → limits.Config) (ord : Std.Usize) (P : (Std.Usize → limits.Config) → Prop) :
    Prop :=
  ∀ cfgAt, (∀ b : Std.Usize, ord.val ≤ b.val → cfgAt b = g b) → P cfgAt

private theorem replay_blocks_loop_src {owner : Option InputId}
    {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {arows : parse.artifact.arena.Rows}
    {dir : parse.artifact.decls.Directory} {index ord : Usize} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature} {out : ReplayBlockResult}
    (packed : RepPacked input rows) (views : ImportAccess.ReplayViewBacking input)
    (bounds : BlockHandleBounds input arows imports)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.artifact.decls.read_blocks_loop imports needs input reader
      arows dir index ord).eval (Twin.Body.Kernel.parse.artifact.decls.read_blocks_loop imports needs
        input reader arows dir index ord).entry q = .ok (out, rest))
    (success : out.1 = .Ok ()) :
    ∃ g, BlocksFrom g ord fun cfgAt =>
      readBlocksLoopAt cfgAt imports needs input reader arows dir index ord = .ok out ∧ ReplayBlocksViews out := by
  rw [Twin.Body.Kernel.parse.artifact.decls.read_blocks_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice parse.artifact.InstalledRows × Slice parse.artifact.arena.Needs × parse.Input ×
      parse.artifact.wire.Reader × parse.artifact.arena.Rows × parse.artifact.decls.Directory × Usize × Usize)
      q (out : ReplayBlockResult) (_ : Cursor pureSignature) : Prop :=
    let (imports, needs, s, reader, arows, dir, index, ord) := p
    ∀ rows, RepPacked s rows → ImportAccess.ReplayViewBacking s → BlockHandleBounds s arows imports →
      AllReplies (LegalReply pureClosures owner) q → out.1 = .Ok () →
      ∃ g, BlocksFrom g ord fun cfgAt =>
        readBlocksLoopAt cfgAt imports needs s reader arows dir index ord = .ok out ∧ ReplayBlocksViews out
  refine Body.mutual_spec (spec := spec) _ ?_ () (imports, needs, input, reader, arows, dir, index, ord)
    q out rest run rows packed views bounds legal success
  intro _ ⟨imports, needs, s, reader, arows, dir, index, ord⟩ calls ih q out rest run rows packed views bounds legal success
  dsimp only at run ⊢
  by_cases more : ord < dir.groups.len
  · replace run := (evalWith_dite_pos more).symm.trans run
    obtain ⟨group, groupAt, run⟩ := bind_lift_ok run
    obtain ⟨size, sizeAt, run⟩ := bind_lift_ok run
    obtain ⟨following, followingAt, run⟩ := bind_lift_ok run
    obtain ⟨status, blockAt, run⟩ := bind_lift_ok run
    cases status with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact ⟨fun _ => (⟨0#u64, ()⟩ : limits.Config), fun cfgAt _ => ⟨by
        rw [readBlocksLoopAt.eq_1]
        simp only [ite_eq_left more, groupAt, sizeAt, followingAt, blockAt, bind_ok], fun impossible => nomatch impossible⟩⟩
    | Ok number =>
      obtain ⟨⟨read, after, tail⟩, _, block, run⟩ := bind_body_ok run
      cases read with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        cases success
      | Ok accepted =>
        cases accepted
        rcases replay_block_loop_run packed views bounds
          (by simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val]) legal block with
          ⟨cfgB, source, preserved⟩ | ⟨_, refused, _⟩
        · have legal := replay_source_replies legal block
          obtain ⟨table, grow, ready, _⟩ := import_read_block_sim packed bounds source
          have nextBounds := bounds.mono packed ready grow
          obtain ⟨index', advance, run⟩ := bind_lift_ok run
          obtain ⟨ord', next, run⟩ := bind_lift_ok run
          obtain ⟨g, rest⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok run)
            table ready preserved nextBounds legal success
          have ordLt : ord.val < Usize.max := by
            have := (alloc.vec.Vec.len dir.groups).hBounds; scalar_tac
          have ordNext : ord'.val = ord.val + 1 := by
            cases Result.ok_injective next
            exact Leap.Refinement.Models.usize_wrapping_add_val _ _ (by simp; omega)
          refine ⟨fun b => if b = ord then cfgB else g b, fun cfgAt agree => ?_⟩
          have here : cfgAt ord = cfgB := by simpa using agree ord le_rfl
          obtain ⟨call, kept⟩ := rest cfgAt (fun b hb => by
            have ne : b ≠ ord := fun h => by subst h; omega
            simpa [ne] using agree b (by omega))
          refine ⟨?_, kept⟩
          rw [readBlocksLoopAt.eq_1]
          simp only [ite_eq_left more, groupAt, sizeAt, followingAt, blockAt, bind_ok]
          rw [here]
          have same : ord' = following := Result.ok_injective (next.symm.trans followingAt)
          subst same
          exact Layered.Check.bind_ok_of source (Layered.Check.bind_ok_of advance call)
        · exact (refused rfl).elim
  · have returned := (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    cases Result.ok_injective returned
    exact ⟨fun _ => (⟨0#u64, ()⟩ : limits.Config), fun cfgAt _ => ⟨by rw [readBlocksLoopAt.eq_1]; simp only [ite_eq_right more],
      fun _ => ⟨rows, packed, views⟩⟩⟩

private theorem replay_read_blocks_src {owner : Option InputId}
    {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {imports : Slice parse.artifact.InstalledRows} {arows : parse.artifact.arena.Rows}
    {dir : parse.artifact.decls.Directory} {needs : Slice parse.artifact.arena.Needs}
    {rows : U32 → Option env.Decl} {q rest : Cursor pureSignature} {out : ReplayBlockResult}
    (packed : RepPacked s rows) (views : ImportAccess.ReplayViewBacking s)
    (bounds : BlockHandleBounds s arows imports)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.artifact.decls.read_blocks s reader imports arows dir needs).eval
      (Twin.Body.Kernel.parse.artifact.decls.read_blocks s reader imports arows dir needs).entry q =
        .ok (out, rest))
    (success : out.1 = .Ok ()) :
    ∃ cfgAt, readBlocksAt cfgAt s reader imports arows dir needs = .ok out ∧ ReplayBlocksViews out := by
  obtain ⟨g, all⟩ := replay_blocks_loop_src packed views bounds legal run success
  exact ⟨g, all g (fun _ _ => rfl)⟩

private theorem replay_block_refusal_frame_run {owner : Option InputId}
    {br : parse.artifact.decls.BlockReader} {input output : parse.Input}
    {reader tail : parse.artifact.wire.Reader} {group : parse.artifact.decls.Group}
    {size start : Usize} {k : Model.KM} {g : RepGhost} {ctr : Nat}
    {rows : U32 → Option env.Decl} {q rest : Cursor pureSignature}
    {err : error_ast.Error error.Diagnostic}
    (packed : RepPacked input rows) (marks : RepMarksM input k g ctr) (caches : RepCachesFailed input)
    (views : ImportAccess.ReplayViewBacking input) (bounds : BlockHandleBounds input br.rows br.imported)
    (active : g.marks ≠ []) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block br input reader group size start).eval
      (Twin.Body.Kernel.parse.artifact.decls.BlockReader.read_block br input reader group size start).entry q =
        .ok ((.Err err, output, tail), rest)) :
    ReplayRollbackFrame input output k g ctr ∧ output.views.«local».flat = none := by
  rcases replay_block_loop_run packed views bounds
      (by simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val]) legal run with
    ⟨_, source, preserved⟩ | ⟨_, _, frame⟩
  · exact ⟨replayOneBlockRollback packed marks caches bounds active source, preserved.localFlat⟩
  · have sameViews : output.views = input.views := congrArg (·.views) frame.shape
    exact ⟨frame.rollback packed marks caches, sameViews.symm ▸ views.localFlat⟩

private def ReplayBlocksRollback (input : parse.Input) (out : ReplayBlockResult) : Prop :=
  ∀ {k : Model.KM} {g : RepGhost} {ctr : Nat},
    RepMarksM input k g ctr → RepCachesFailed input → g.marks ≠ [] →
    ReplayRollbackFrame input out.2.1 k g ctr ∧ out.2.1.views.«local».flat = none

private theorem replay_blocks_loop_run {owner : Option InputId}
    {imports : Slice parse.artifact.InstalledRows} {needs : Slice parse.artifact.arena.Needs}
    {input : parse.Input} {reader : parse.artifact.wire.Reader} {arows : parse.artifact.arena.Rows}
    {dir : parse.artifact.decls.Directory} {index ord : Usize} {rows : U32 → Option env.Decl}
    {q rest : Cursor pureSignature} {out : ReplayBlockResult}
    (packed : RepPacked input rows) (views : ImportAccess.ReplayViewBacking input)
    (bounds : BlockHandleBounds input arows imports)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.artifact.decls.read_blocks_loop imports needs input reader
      arows dir index ord).eval (Twin.Body.Kernel.parse.artifact.decls.read_blocks_loop imports needs
        input reader arows dir index ord).entry q = .ok (out, rest)) :
    ReplayBlocksRollback input out := by
  rw [Twin.Body.Kernel.parse.artifact.decls.read_blocks_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice parse.artifact.InstalledRows × Slice parse.artifact.arena.Needs × parse.Input ×
      parse.artifact.wire.Reader × parse.artifact.arena.Rows × parse.artifact.decls.Directory × Usize × Usize)
      q (out : ReplayBlockResult) (_ : Cursor pureSignature) : Prop :=
    let (imports, needs, s, reader, arows, dir, index, ord) := p
    ∀ rows, RepPacked s rows → ImportAccess.ReplayViewBacking s → BlockHandleBounds s arows imports →
      AllReplies (LegalReply pureClosures owner) q → ReplayBlocksRollback s out
  intro k g ctr marks caches active
  refine (Body.mutual_spec (spec := spec) _ ?_ () (imports, needs, input, reader, arows, dir, index, ord)
    q out rest run rows packed views bounds legal) marks caches active
  intro _ ⟨imports, needs, s, reader, arows, dir, index, ord⟩ calls ih q out rest run rows packed views bounds legal
  dsimp only at run
  by_cases more : ord < dir.groups.len
  · replace run := (evalWith_dite_pos more).symm.trans run
    iterate 3 obtain ⟨_, _, run⟩ := bind_lift_ok run
    obtain ⟨status, _, run⟩ := bind_lift_ok run
    cases status with
    | Err _ =>
      cases Result.ok_injective (MBody.evalWith_lift_ok run).1
      exact fun marks caches _ => ⟨.refl packed marks caches, views.localFlat⟩
    | Ok number =>
      obtain ⟨⟨read, after, tail⟩, _, block, run⟩ := bind_body_ok run
      cases read with
      | Err _ =>
        cases Result.ok_injective (MBody.evalWith_lift_ok run).1
        exact fun marks caches active =>
          replay_block_refusal_frame_run packed marks caches views bounds active legal block
      | Ok accepted =>
        cases accepted
        rcases replay_block_loop_run packed views bounds
          (by simp [alloc.vec.Vec.new, alloc.vec.Vec.from_val]) legal block with
          ⟨_, source, preserved⟩ | ⟨_, refused, _⟩
        · have legal := replay_source_replies legal block
          obtain ⟨table, grow, ready, _⟩ := import_read_block_sim packed bounds source
          have nextBounds := bounds.mono packed ready grow
          iterate 2 obtain ⟨_, _, run⟩ := bind_lift_ok run
          intro marks caches active
          obtain ⟨growth, transaction, modules, indices, _, _, nextMarks, nextCaches, data⟩ :=
            replayOneBlockRollback packed marks caches bounds active source
          obtain ⟨frame, localFlat⟩ := ih () _ _ _ _ (MBody.evalWith_call_ok run)
            table ready preserved nextBounds legal nextMarks nextCaches active
          exact ⟨frame.prepend growth transaction modules indices data, localFlat⟩
        · exact (refused rfl).elim
  · have returned := (MBody.evalWith_lift_ok ((evalWith_dite_neg more).symm.trans run)).1
    cases Result.ok_injective returned
    exact fun marks caches _ => ⟨.refl packed marks caches, views.localFlat⟩

private theorem replay_read_blocks_run {owner : Option InputId}
    {s : parse.Input} {reader : parse.artifact.wire.Reader}
    {imports : Slice parse.artifact.InstalledRows} {arows : parse.artifact.arena.Rows}
    {dir : parse.artifact.decls.Directory} {needs : Slice parse.artifact.arena.Needs}
    {rows : U32 → Option env.Decl} {q rest : Cursor pureSignature} {out : ReplayBlockResult}
    (packed : RepPacked s rows) (views : ImportAccess.ReplayViewBacking s)
    (bounds : BlockHandleBounds s arows imports)
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.parse.artifact.decls.read_blocks s reader imports arows dir needs).eval
      (Twin.Body.Kernel.parse.artifact.decls.read_blocks s reader imports arows dir needs).entry q =
        .ok (out, rest)) :
    ReplayBlocksRollback s out :=
  replay_blocks_loop_run packed views bounds legal run


private theorem replay_ex_bind_ok_of {γ α β : Type} {x : Result α} {f : γ → α → Result β} {a : α} {b : β}
    (head : x = .ok a) (tail : ∃ c, f c a = .ok b) : ∃ c, Aeneas.Std.bind x (f c) = .ok b :=
  let ⟨c, run⟩ := tail; ⟨c, Layered.Check.bind_ok_of head run⟩

private theorem replay_ex_unfold {γ β : Type} {L B : γ → Result β} {b : β}
    (unfold : ∀ c, L c = B c) (tail : ∃ c, B c = .ok b) : ∃ c, L c = .ok b :=
  let ⟨c, run⟩ := tail; ⟨c, (unfold c).trans run⟩

/-- An accepting replay agrees with the source body and returns an unpacked local map. -/
theorem import_replay_success_src {owner : Option InputId}
    {input : parse.Input} {reader : parse.artifact.wire.Reader}
    {arg : parse.artifact.Module} {prov : parse.artifact.manifest.Provenance}
    {k : Model.KM} {g : RepGhost} {ctr : Nat} (rep : RepM input k g ctr) :
    ∀ q rest result output, AllReplies (LegalReply pureClosures owner) q →
      (Twin.Body.Kernel.parse.artifact.replay input reader arg prov).eval
        (Twin.Body.Kernel.parse.artifact.replay input reader arg prov).entry q = .ok ((.Ok result, output), rest) →
      (∃ cfgAt, replayAt cfgAt input reader arg prov = .ok (.Ok result, output)) ∧
        output.views.«local».flat = none := by
  intro q rest result output legal run
  rw [Twin.Body.Kernel.parse.artifact.replay.eq_body] at run
  refine And.imp_left (replay_ex_unfold (fun c => replayAt.eq_1 c _ _ _ _)) ?_
  obtain ⟨⟨read, afterRefs⟩, _, refsRun, run⟩ := body_bind_ok run
  have refsAt := Leap.Host.Transfer.parse.artifact.manifest.read_references_src
    (fun fm impossible => by rw [rep.views.nativeIndicesFlatNone] at impossible; cases impossible) legal refsRun
  have legal := replay_source_replies legal refsRun
  apply And.imp (replay_ex_bind_ok_of refsAt) id
  cases read with
  | Err _ => cases Result.ok_injective (body_lift_ok run).1
  | Ok refs =>
    obtain ⟨imported, importedAt, run⟩ := body_bind_lift_ok run
    obtain ⟨initial, init, run⟩ := body_bind_lift_ok run
    apply And.imp (fun tail => replay_ex_bind_ok_of importedAt (replay_ex_bind_ok_of init tail)) id
    have mapped : imported.val = refs.val.map (fun entry => (alloc.sync.Arc.deref entry).rows) := by
      simpa [alloc.vec.Vec.with_capacity] using
        replay_loop_spec refs (alloc.vec.Vec.with_capacity _ _) 0#usize imported importedAt
    obtain ⟨depNames, depDecls, depLevels⟩ := replayImportedBounds rep.views refsAt mapped
    obtain ⟨initialNames, initialLevels, initialFlags, initialTerms, initialDecls⟩ := replayDefaultRows init
    have emptyNames : LocalNameBounds input initial := by simp [LocalNameBounds, initialNames]
    have emptyLevels : LocalUniversesOK input.t.u.levels initial := by
      simp [LocalUniversesOK, initialLevels, initialFlags]
    obtain ⟨⟨read, afterTables, tableTail, tableRows⟩, _, tablesRun, run⟩ := body_bind_ok run
    have tablesAt := Leap.Host.Transfer.parse.artifact.arena.read_tables_src
      rep.packed.namesBase rep.packed.nameKeysBase
      (fun fm hf => (rep.packed.nameInternFlat.flatOK fm hf).1)
      (fun fm hf => (rep.packed.nameMapFlat.flatOK fm hf).1)
      rep.packed.terms.phys.levels.mem
      (fun fm hf => (rep.packed.levelMapFlat.flatOK fm hf).1)
      legal tablesRun
    have legal := replay_source_replies legal tablesRun
    apply And.imp (replay_ex_bind_ok_of tablesAt) id
    cases read with
    | Err _ => cases Result.ok_injective (body_lift_ok run).1
    | Ok done =>
      obtain ⟨growTables, packedTables, journalTables, namesTables, depNameTables, levelsTables, depLevelTables,
        tablesShape, declsTables, termsTables, _, _, _⟩ :=
        replayTablesPacked rep.packed rep.marks.journaled emptyNames depNames emptyLevels depLevels tablesAt
      have viewTables : afterTables.views = input.views := congrArg (·.views) tablesShape
      have ⟨loc, closures⟩ : afterTables.views.«local».flat = none ∧
          FlatBaseOK GetKind.VecU64.kind.record afterTables.views.closures := by
        rw [viewTables]
        exact ⟨rep.views.localFlatNone, rep.views.viewsBases.2⟩
      obtain ⟨⟨read, afterDir, dirTail, dirRows⟩, _, dirRun, run⟩ := body_bind_ok run
      have dirAt := Leap.Host.Transfer.parse.artifact.decls.read_directory_src
        (fun fm hf => (packedTables.declsFlat.flatOK fm hf).1)
        (fun _ _ => closures)
        packedTables.keys.keys.tables.1.base
        packedTables.keys.keys.tables.2.1.base
        (fun fm hf => (packedTables.nameInternFlat.flatOK fm hf).1)
        (fun fm hf => (packedTables.nameMapFlat.flatOK fm hf).1)
        legal dirRun
      obtain ⟨localDir, closureDir⟩ := ImportAccess.read_directory_view_backing loc closures dirAt
      have legal := replay_source_replies legal dirRun
      apply And.imp (replay_ex_bind_ok_of dirAt) id
      cases read with
      | Err _ => cases Result.ok_injective (body_lift_ok run).1
      | Ok d =>
        have lengthTables := nameArena_le rep.packed packedTables growTables
        have localRoute := rep.views.localNameRoute.transport rep.packed.keys.keys growTables lengthTables
          (congrArg (·.«local») viewTables)
        have mintedRoute := MintedNameRoute.transport rep.views.displayRouting.2.2.1 growTables lengthTables
          (congrArg (·.minted) viewTables)
        have declsEmpty : tableRows.declarations.val = [] := by rw [declsTables, initialDecls]
        have keysEmpty : LocalDeclBounds afterTables tableRows := by simp [LocalDeclBounds, declsEmpty]
        obtain ⟨growDir, packedDir, dirShape, _, _, _⟩ :=
          DirectoryReadEffects.replayPacked (read_directory_effects dirAt) packedTables
            localRoute mintedRoute journalTables namesTables keysEmpty depNameTables
        have dirTerms : afterDir.t = afterTables.t := congrArg (·.t) dirShape.shape
        obtain ⟨nameCol, levelCol, flagCol, termCol, localKeys, _⟩ :=
          replayDirectorySuccessFacts packedTables localRoute mintedRoute declsEmpty dirAt
        have lengthDir := nameArena_le packedTables packedDir growDir
        have localLevelDir : LocalUniversesOK afterDir.t.u.levels dirRows := by
          simpa only [LocalUniversesOK, dirTerms, levelCol, flagCol] using levelsTables
        have importedLevelDir : ImportedUniversesOK afterDir.t.u.levels imported.deref := by
          simpa only [dirTerms] using depLevelTables
        have depDeclDir : ImportedDeclBounds afterDir imported.deref := by
          intro slot layout i h atSlot read
          exact (depDecls slot layout i h atSlot read).trans_le (lengthTables.trans lengthDir)
        have termsEmpty : ∀ h ∈ dirRows.terms.val, h.val < termLen afterDir.t.scope := by
          simp [termCol, termsTables, initialTerms]
        obtain ⟨⟨read, afterTerms, termTail, termRows⟩, _, termsRun, run⟩ := body_bind_ok run
        have termsAt := Leap.Host.Transfer.parse.artifact.arena.read_terms_src
          packedDir.terms.phys.store.terms.store
          packedDir.keys.keys.tables.1
          (fun fm hf => (packedDir.declsFlat.flatOK fm hf).1)
          legal termsRun
        have legal := replay_source_replies legal termsRun
        apply And.imp (replay_ex_bind_ok_of termsAt) id
        cases read with
        | Err _ => cases Result.ok_injective (body_lift_ok run).1
        | Ok found =>
          obtain ⟨needs, required⟩ := found
          obtain ⟨growTerms, packedTerms, termShape, termsNames, termsLevels, _, termsDecls, termBound, _⟩ :=
            replayTermsPrefixPacked packedDir (.of_columns localLevelDir importedLevelDir) localKeys depDeclDir
              termsEmpty termsAt
          have envTerms : afterTerms.env = afterDir.env := congrArg (·.env) termShape
          have viewTerms : afterTerms.views = afterDir.views := congrArg (·.views) termShape
          have levelLength := arenaLen_le_of_extends packedDir.terms.phys.levels.mem
            packedTerms.terms.phys.levels.mem growTerms.2.2.2.1
          have blockBounds : BlockHandleBounds afterTerms termRows imported.deref := by
            refine ⟨?_, ?_, ?_, termBound, ?_, ?_, ?_⟩
            · intro h mem
              rw [termsNames, nameCol] at mem
              rw [envTerms]
              exact (namesTables h mem).trans_le lengthDir
            · simpa only [LocalDeclBounds, envTerms, termsDecls] using localKeys
            · intro h mem
              rw [termsLevels] at mem
              exact (localUniverseBounds localLevelDir h mem).trans_le levelLength
            · simpa only [ImportedDeclBounds, envTerms] using depDeclDir
            · intro slot layout i h atSlot read
              rw [envTerms]
              exact (depNameTables slot layout i h atSlot read).trans_le lengthDir
            · intro slot layout i h flag atSlot read
              exact (importedLevelDir slot layout i h flag atSlot read).1.trans_le levelLength
          obtain ⟨⟨read, afterBlocks, blockTail⟩, _, blocksRun, run⟩ := body_bind_ok run
          have dirIdentities : afterDir.views.identities = afterTables.views.identities :=
            congrArg (·.views.identities) dirShape.shape
          have identities : FlatBaseOK GetKind.OptionArcStr.kind.record afterTerms.views.identities := by
            rw [viewTerms, dirIdentities, viewTables]
            exact rep.views.identitiesFlatOK
          have blockViews : ImportAccess.ReplayViewBacking afterTerms :=
            ⟨identities, viewTerms ▸ closureDir, viewTerms ▸ localDir⟩
          cases read with
          | Err _ =>
            cases Result.ok_injective (body_lift_ok run).1
          | Ok done =>
            cases done
            obtain ⟨cfgAt, blocksAt, success⟩ := replay_read_blocks_src packedTerms blockViews blockBounds legal blocksRun rfl
            have legal := replay_source_replies legal blocksRun
            obtain ⟨_, packedBlocks, blockViews⟩ := success rfl
            have localBlocks := blockViews.localFlat
            have closureBlocks := blockViews.closures
            have outputEq : output = afterBlocks := replay_post_block_input
              (status := .Ok ()) (rows := termRows) (addresses := d.addresses)
              (literals := required) run
            refine ⟨⟨cfgAt, Layered.Check.bind_ok_of blocksAt ?_⟩, outputEq.symm ▸ localBlocks⟩
            obtain ⟨read, endAt, run⟩ := body_bind_lift_ok run
            refine Layered.Check.bind_ok_of endAt ?_
            cases read with
            | Err err => exact (body_lift_ok run).1
            | Ok done =>
              by_cases isString : required.string = true
              · replace run := (body_dite_pos isString).symm.trans run
                simp only [isString]
                obtain ⟨_, namesAt, run⟩ := body_bind_lift_ok run
                obtain ⟨_, _, literalsRun, finish⟩ := body_bind_ok run
                exact Layered.Check.bind_ok_of namesAt (Layered.Check.bind_ok_of
                  (Leap.Host.Transfer.parse.Input.literal_dependencies_src
                    (fun fm hf => (packedBlocks.nameMapFlat.flatOK fm hf).1)
                    (fun fm hf => (packedBlocks.declsFlat.flatOK fm hf).1)
                    (fun _ _ => closureBlocks)
                    packedBlocks.keys.keys.tables.1
                    legal literalsRun)
                  (body_lift_ok finish).1)
              · replace run := (body_dite_neg isString).symm.trans run
                simp only [isString]
                by_cases isNat : required.nat = true
                · replace run := (body_dite_pos isNat).symm.trans run
                  simp only [isNat]
                  obtain ⟨_, namesAt, run⟩ := body_bind_lift_ok run
                  obtain ⟨_, _, literalsRun, finish⟩ := body_bind_ok run
                  exact Layered.Check.bind_ok_of namesAt (Layered.Check.bind_ok_of
                    (Leap.Host.Transfer.parse.Input.literal_dependencies_src
                    (fun fm hf => (packedBlocks.nameMapFlat.flatOK fm hf).1)
                    (fun fm hf => (packedBlocks.declsFlat.flatOK fm hf).1)
                    (fun _ _ => closureBlocks)
                    packedBlocks.keys.keys.tables.1
                    legal literalsRun)
                    (body_lift_ok finish).1)
                · replace run := (body_dite_neg isNat).symm.trans run
                  simp only [isNat]
                  exact (body_lift_ok run).1

end

section
open Leap.Host Leap.Host.PureRun Leap.Statement
open Leap.Host.Occurrence (Body)
open Layered.Check.ModuleCodec

/-- A returning replay refusal leaves the actual failed input available for both checkpoint rollbacks. -/
theorem import_replay_failed_block_frame_run {cfgAt : Std.Usize → limits.Config}
    {opened failed : parse.Input} {arg : parse.artifact.Module}
    {reader : parse.artifact.wire.Reader} {tag : parse.artifact.manifest.Provenance}
    {error : error_ast.Error error.Diagnostic}
    {k₀ k : Model.KM} {g : RepGhost} {ctr : Nat} {M : Model.ModuleArg}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (inv : OpenImportInv k₀ k M) (rep : RepM opened k g ctr)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (replay : (Twin.Body.Kernel.parse.artifact.replay opened reader arg tag).eval
      (Twin.Body.Kernel.parse.artifact.replay opened reader arg tag).entry q = .ok ((.Err error, failed), rest)) :
    (replayAt cfgAt opened reader arg tag = .ok (.Err error, failed) ∧ failed.views.«local».flat = none) ∨
    (failed.transaction = opened.transaction ∧ failed.views.«local».flat = none ∧
      ∃ rows, RepPacked failed rows ∧ RepMarksM failed k { g with rows } ctr ∧ RepCachesFailed failed) := by
  rcases replay_prefix_refusal_or_block_continuation rep legal replay with prelude | blocks
  · exact .inl prelude
  · obtain ⟨input, after, r, tail, imports, rows, dir, needs, literals, used, unused, status,
      packed, initial, views, bounds, blockLegal, block, continuation⟩ := blocks
    have outputEq : failed = after := replay_post_block_input continuation
    subst failed
    have active : g.marks ≠ [] := by
      intro empty
      have length := rep.marks.model.lenEq
      rw [empty, inv.2.2.2.2.2.2.2] at length
      simp at length
    obtain ⟨_, tx, _, _, _, _, marks, caches, _⟩ := initial
    have post := replay_read_blocks_run packed views bounds blockLegal block marks caches active
    obtain ⟨_, transaction, _, _, rows', packed', marks', caches', _⟩ := post.1
    exact .inr ⟨transaction.trans tx, post.2, rows', packed', marks', caches'⟩

end

end Layered.Stateful

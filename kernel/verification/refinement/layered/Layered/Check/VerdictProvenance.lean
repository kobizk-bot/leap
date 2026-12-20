import Layered.Check.InstantiationInvariant
import Layered.Check.KnownResolutions
import LeapRefinement.Host.Twin.Bodies.L031_0
import LeapRefinement.Host.Twin.Program
import LeapRefinement.Host.PureRun

/-! # Native verdicts at their verification and reuse contexts -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe

open Leap.Host Leap.Host.PureRun Leap.Statement

namespace Layered.Check

abbrev NativeVerdicts :=
  std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global

/-- The replies consumed by a positive run of the generated native verifier. -/
structure NativeVerifierRun (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context)
    (vs : NativeVerdicts) (n : U32) (out : term.Terms) (after : NativeVerdicts)
    (owner : Option InputId) (used : Cursor pureSignature) : Prop where
  legal : AllReplies (LegalReply pureClosures owner) used
  returns : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
    body.eval body.entry used = .ok ((true, out, after), [])

theorem NativeVerifierRun.of_run {t out : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {vs after : NativeVerdicts} {n : U32}
    {owner : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
      body.eval body.entry q = .ok ((true, out, after), rest)) :
    ∃ used, q = used ++ rest ∧ NativeVerifierRun t ev ctx vs n out after owner used := by
  dsimp only at run
  obtain ⟨used, rfl⟩ := body_prefix _ _ run
  exact ⟨used, rfl, ⟨fun reply hit => legal reply (List.mem_append_left _ hit), body_truncate _ run⟩⟩

/-- A successful verifier run and the transports from its origin to the current state. -/
inductive NativeMatch : term.Terms → env.Environment → synthetic.Context → U32 → Prop
  | run {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
      {rows : U32 → Option env.Decl} {k : nbe.Known} {vs vs' : NativeVerdicts} {n : U32}
      {owner : Option InputId} {used : Cursor pureSignature} :
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
      FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base →
      nbe.Known.new ev ctx = Result.ok k → KnownResolutions ev ctx k → DeclsClosed t ev →
      (∀ m, (m, true) ∈ vs.contents.entries → NativeMatch t ev ctx m) →
      NativeVerifierRun t ev ctx vs n t' vs' owner used → NativeMatch t ev ctx n
  | grow {ts tt : term.Terms} {evs evt : env.Environment} {ctxs ctxt : synthetic.Context} {n : U32} :
      TermArenasExtend ts.scope tt.scope → ArenaExtends ts.u.levels tt.u.levels →
      IndexExtends evs.name_keys evt.name_keys → IndexExtends evs.names evt.names →
      HeadsKept evs ctxs evt ctxt → RowsKept evs evt →
      NativeMatch ts evs ctxs n → NativeMatch tt evt ctxt n
  | shrink {ts tt : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
      {rows : U32 → Option env.Decl} {n : U32} :
      StoreOK tt.u.levels tt.scope → LevelArenaWF tt.u.levels → EnvOK tt ev ctx rows →
      TermArenasExtend tt.scope ts.scope → ArenaExtends tt.u.levels ts.u.levels →
      NativeMatch ts ev ctx n → NativeMatch tt ev ctx n

def VerdictsOK (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (vs : NativeVerdicts) : Prop :=
  ∀ m, (m, true) ∈ vs.contents.entries → NativeMatch t ev ctx m

/-- The positive resolutions recorded by a verifier cache key. -/
def HeadsAt (ev : env.Environment) (ctx : synthetic.Context) (hs : nbe.Known) : Prop :=
  ∀ (i : Nat) text m, (knownTexts.map toStr)[i]? = some text →
    (knownOptions hs)[i]? = some (some m) → synthetic.resolve ev ctx text = Result.ok (some m)

/-- Each positive map entry has a receipt in every context matching the holder's key. -/
def HolderOK (t : term.Terms) (ev : env.Environment) (hs : nbe.Known) (vs : NativeVerdicts) : Prop :=
  ∀ ctx, HeadsAt ev ctx hs → VerdictsOK t ev ctx vs

theorem VerdictsOK.grow {ts tt : term.Terms} {evs evt : env.Environment}
    {ctxs ctxt : synthetic.Context} {vs : NativeVerdicts}
    (h : VerdictsOK ts evs ctxs vs)
    (hn : TermArenasExtend ts.scope tt.scope) (hl : ArenaExtends ts.u.levels tt.u.levels)
    (hk : IndexExtends evs.name_keys evt.name_keys) (hm : IndexExtends evs.names evt.names)
    (hHeads : HeadsKept evs ctxs evt ctxt) (hRows : RowsKept evs evt) : VerdictsOK tt evt ctxt vs :=
  fun n hmem => .grow hn hl hk hm hHeads hRows (h n hmem)

theorem KnownResolutions.headsAt {ev ctx k} (h : KnownResolutions ev ctx k) : HeadsAt ev ctx k :=
  fun i text m ht hm => h i text (some m) ht hm

theorem KnownResolutions.headsKept {ev ctx k ev' ctx'} (h : KnownResolutions ev ctx k)
    (target : HeadsAt ev' ctx' k) : HeadsKept ev ctx ev' ctx' := by
  intro text mem m src
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  have bound : i < (knownOptions k).length := hi
  have atText := List.getElem?_eq_getElem hi
  have atOption := List.getElem?_eq_getElem bound
  have same := Result.ok_injective ((h i _ _ atText atOption).symm.trans src)
  exact target i _ m atText (same ▸ atOption)

theorem VerdictsOK.holder {t ev ctx k vs} (h : VerdictsOK t ev ctx vs) (res : KnownResolutions ev ctx k) :
    HolderOK t ev k vs :=
  fun _ target => h.grow (TermArenasExtend.refl _) (.refl _) (.refl _) (.refl _) (res.headsKept target)
    (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)

end Layered.Check

import Layered.Check.GenerateInner
import Layered.Check.FreshEngine
import Layered.Check.InternName
import Layered.Check.RecursorClosed
import Layered.Check.FreshUniverse
import Layered.Check.HolderTransport
import Layered.Check.InferHeads

/-!
# Lemmas Around `generate_inner`

Row-table updates, the checkers' gadget state, the known constants of an environment, and the frame of
`check_computation_rules`, used by the phases of `generate_inner` and by the passes around it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- A row of a `foldl` of updates is a row of the start or the update of one of the list's members. -/
theorem foldl_update_some {α : Type} (g : α → U32) (f : α → env.Decl) {n : U32} {d : env.Decl} :
    ∀ (l : List α) (r : U32 → Option env.Decl),
      l.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (g x) (some (f x))) r n = some d →
      r n = some d ∨ ∃ x ∈ l, g x = n ∧ d = f x
  | [], _, h => .inl h
  | x :: l, r, h => by
    rw [List.foldl_cons] at h
    rcases foldl_update_some g f l _ h with h1 | ⟨y, hy, hgy, rfl⟩
    · by_cases hn : n = g x
      · subst hn
        simp only [Function.update_self, Option.some.injEq] at h1
        exact .inr ⟨x, List.mem_cons_self, rfl, h1.symm⟩
      · rw [Function.update_of_ne hn] at h1
        exact .inl h1
    · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hgy, rfl⟩

theorem vec_insert_zero {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.insert v 0#usize x = Result.ok v') : v'.val = x :: v.val := by
  unfold alloc.vec.Vec.insert at h
  split at h
  · split at h
    · cases Result.ok_injective h
      simp [alloc.vec.Vec.from, alloc.vec.Vec.val]
    · simp at h
  · simp at h

/-- A checker made by `Checker::with_safety` holds no gadgets yet. -/
theorem with_safety_gadgets {cfg : limits.Config} {t : term.Terms} {e : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {ps : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    (h : check.Checker.with_safety cfg t e ctx st ps unsafe_ = Result.ok ck) : ck.gadgets = none := by
  unfold check.Checker.with_safety at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

/-- A checker holding no gadgets keeps the gadget invariant over any rows. -/
theorem gadgetsInv_none {t : term.Terms} {rows : U32 → Option env.Decl} : GadgetsInv t rows none :=
  fun _ h => by cases h

/-- The known constants of an environment depend only on its name map. -/
theorem known_new_name_map {ev ev' : env.Environment} (h : ev'.name_map = ev.name_map) (ctx : synthetic.Context) :
    nbe.Known.new ev' ctx = nbe.Known.new ev ctx := by
  have hc : ∀ text, synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev' text =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := fun text => by
    unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call env.Environment.impl.name_map
    rw [h]
  unfold nbe.Known.new synthetic.known nbe.Known.resolved
  simp only [hc]

/-- Checker entry at the input's captured context. The retained value store admits a witness map,
while the actual native map and the base map carry their own keyed receipts. -/
structure GenerationCheckInput (inp : parse.Input) (checks : nbe.Store)
    (rows : U32 → Option env.Decl) : Prop where
  storeOK : StoreOK inp.t.u.levels inp.t.scope
  levelWF : LevelArenaWF inp.t.u.levels
  instOK : InstOK inp.t
  envOK : EnvOK inp.t inp.env inp.context rows
  liveEnvOK : EnvOK inp.t inp.env synthetic.Context.LIVE rows
  captured : inp.context.live = false
  generationBound : inp.context.generation.val ≤ inp.generations.val
  resolutions : KnownResolutions inp.env inp.context inp.context.known
  natReserved :
    (∃ n, (staticWorld inp.t inp.env inp.context inp.context.known).authorized n) →
    NatReservedOK (staticWorld inp.t inp.env inp.context inp.context.known)
  retained :
    (checks.generation = none ∨ checks.generation = some inp.context.generation) →
    ∃ (G : Ghost) (vs : NativeVerdicts),
      StoreInv (staticWorld inp.t inp.env inp.context inp.context.known)
        G { checks with native := vs } inp.env
  holder : HolderOK inp.t inp.env checks.verdict_known checks.native
  base : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2

/-- The name tables justify LIVE reserved-name lookups at any row table whose environment invariant
holds at a captured context. -/
theorem EnvOK.live_of_nameTables {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows) (tables : NameTablesOK ev) :
    EnvOK t ev synthetic.Context.LIVE rows := by
  refine { h with reservedNamed := ?_ }
  intro text n _ hresolve
  rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hresolve
  obtain ⟨o, ho, hr⟩ := bind_eq_ok hresolve
  cases Result.ok_injective hr
  exact tables.2.2.2.2.2.1 text n ho

/-- A reset leaves default value storage at an untagged generation. Its value-store invariant can
use the default map in any world. -/
theorem reset_keeping_verdicts_retained {before after : nbe.Store}
    (h : nbe.Store.reset_keeping_verdicts before = Result.ok after) (W : Layered.Nbe.World) (ev : env.Environment) :
    after.generation = none ∧
      ∃ vs : NativeVerdicts, StoreInv W Ghost.init { after with native := vs } ev := by
  obtain ⟨⟨fresh, hf, rfl⟩, _⟩ := reset_keeping_verdicts_spec h
  refine ⟨?_, fresh.native, ?_⟩
  · exact (store_default_spec hf).2.2.2
  · have hinv := (store_default_inv (W := W) (env := ev) hf).1
    exact hinv.transport (hnat := hinv.native) (by cases hinv.clearable; constructor <;> assumption)
      (fun _ _ h => h) rfl rfl (fun _ _ h => h) hinv.cache.scopes hinv.scopesValid hinv.scopesBound
      hinv.lastScopeValid

/-- A store staged at the prior context's generation is discarded after a refresh. -/
theorem GenerationCheckInput.not_retained_after_refresh {inp out : parse.Input} {checks : nbe.Store}
    {rows : U32 → Option env.Decl} (h : GenerationCheckInput inp checks rows)
    (hg : checks.generation = some inp.context.generation)
    (fresh : inp.generations.val < out.context.generation.val) :
    ¬ (checks.generation = none ∨ checks.generation = some out.context.generation) := by
  rw [hg]
  rintro (he | he)
  · cases he
  · have hv := congrArg UScalar.val (Option.some.inj he)
    exact (Nat.not_lt_of_ge h.generationBound) (by simpa only [← hv] using fresh)

/-- `inductive::check_computation_rules` (`inductive.rs`) grows the term store, keeping its invariants, and hands
back a checking store whose positive verdicts come from the store it was handed or from the input's base verdicts,
each under a key equal to the returned store's.

Each recursor's check (`check_recursor_rules`) selects its store with `stage_store` (`parse.rs`): `for_context` keeps
the map only under an equal key, and base entries are seeded only under the base key (`stage_store_from`).
`with_safety` keeps the selected store's map and key (`checker_with_safety_store`), and `into_parts` (`check.rs`)
hands back the engine's store. The verdict map's inserters are `native::authorized` and `native::record`
(`native.rs`), which the engine does not call.

Negative entries are unconstrained: receipts are owed only for positive entries (`HolderOK`, `VerdictsOK`).
Which fields of the input change is `check_computation_rules_frame`. -/
def ComputationRulesFrame : Prop :=
  ∀ {cfg : limits.Config} (rows : U32 → Option env.Decl) (inp inp' : parse.Input)
    (checks checks' : nbe.Store) (recs : Slice env.Decl),
    inductive.check_computation_rules inp cfg checks recs = Result.ok (.Ok (), inp', checks') →
    GenerationCheckInput inp checks rows →
    (∀ d ∈ recs.val, d.ty.val < termLen inp.t.scope ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ rule ∈ rules.val, rule.rhs.val < termLen inp.t.scope) →
    inp' = { inp with t := inp'.t } ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
      (∀ m, (m, true) ∈ checks'.native.contents.entries →
        ((m, true) ∈ checks.native.contents.entries ∧ checks'.verdict_known = checks.verdict_known) ∨
        ((m, true) ∈ inp.base_verdicts.2.contents.entries ∧ checks'.verdict_known = inp.base_verdicts.1)) ∧
      GenerationCheckInput inp' checks' rows ∧
      (∀ d ∈ recs.val, d.unsafe_ = false → SafeHeads (termCell inp.t.scope) rows d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
          ∀ rule ∈ rules.val, SafeHeads (termCell inp.t.scope) rows rule.rhs)

/-- Select a generation-check store. Its value-storage ghost follows the generation guard, and its
actual native map is justified by the receipts for the selected key. -/
theorem GenerationCheckInput.stage {inp : parse.Input} {checks store rest : nbe.Store}
    {rows : U32 → Option env.Decl} (h : GenerationCheckInput inp checks rows)
    (sel : parse.Input.stage_store inp checks inp.context = Result.ok (store, rest)) :
    ∃ G, StoreInv (staticWorld inp.t inp.env inp.context inp.context.known) G store inp.env ∧
      store.generation = some inp.context.generation ∧ VerdictsFrom store checks inp.base_verdicts := by
  obtain ⟨selected, _, hForContext, hStore⟩ := stage_store_fields sel
  obtain ⟨hKey, hProv⟩ := stage_store_from sel
  have hPrev : synthetic.Context.impl.known inp.context = Result.ok checks.verdict_known →
      NativeOK (staticWorld inp.t inp.env inp.context inp.context.known) ⟨checks, inp.env⟩ := by
    intro hk
    have hk' : inp.context.known = checks.verdict_known := by
      simpa [synthetic.Context.impl.known, h.captured] using hk
    exact (h.holder _ (hk' ▸ h.resolutions.headsAt)).nativeOK_static
  have hNext : VerdictsOK inp.t inp.env inp.context store.native := by
    intro n hn
    rcases hProv n hn with ⟨hm, hk⟩ | ⟨hm, hk⟩
    · exact h.holder _ (hKey.symm.trans hk ▸ h.resolutions.headsAt) n hm
    · exact h.base _ (hKey.symm.trans hk ▸ h.resolutions.headsAt) n hm
  have hFor : ∃ G, StoreInv (staticWorld inp.t inp.env inp.context inp.context.known) G selected inp.env ∧
      selected.generation = some inp.context.generation := by
    by_cases keep : checks.generation = none ∨ checks.generation = some inp.context.generation
    · obtain ⟨G, vs, hinv⟩ := h.retained keep
      obtain ⟨G', hinv', hg, _, _⟩ := store_for_context_inv (G := G) (fun _ => ⟨vs, hinv⟩) hPrev hForContext
      exact ⟨G', hinv', hg⟩
    · obtain ⟨G', hinv', hg, _, _⟩ :=
        store_for_context_inv (G := Ghost.init) (fun hk => (keep hk).elim) hPrev hForContext
      exact ⟨G', hinv', hg⟩
  obtain ⟨G, hinv, hg⟩ := hFor
  have hn := hNext.nativeOK_static (reader := inp.env) (kn := inp.context.known)
  rw [hStore] at hn hProv ⊢
  exact ⟨G, hinv.transport (hnat := hn) (by cases hinv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) hinv.cache.scopes hinv.scopesValid hinv.scopesBound
    hinv.lastScopeValid, hg, hProv⟩

section

variable {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}

private def RuleHandles (s : scope_backend.Storage) (xs : List U32) : Prop :=
  ∀ x ∈ xs, ∃ raw, RawTermDenotes (termCell s) x raw

private theorem RuleHandles.mono {s t : scope_backend.Storage} {xs : List U32}
    (h : RuleHandles s xs) (growth : TermArenasExtend s t) : RuleHandles t xs :=
  fun x hx => (h x hx).imp fun _ hraw => hraw.mono growth.cells

private theorem RuleHandles.forall₂ {s : scope_backend.Storage} {xs : List U32}
    (h : RuleHandles s xs) : ∃ rs, List.Forall₂ (RawTermDenotes (termCell s)) xs rs := by
  induction xs with
  | nil => exact ⟨[], .nil⟩
  | cons x xs ih =>
    obtain ⟨r, hr⟩ := h x List.mem_cons_self
    obtain ⟨rs, hrs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨r :: rs, .cons hr hrs⟩

private theorem RuleHandles.of_forall₂ {s : scope_backend.Storage} {xs : List U32} {rs : List RawTerm}
    (h : List.Forall₂ (RawTermDenotes (termCell s)) xs rs) : RuleHandles s xs :=
  fun x hx => Layered.Terms.forall2_mem_left h x hx

private theorem ruleSubstPost {en : nbe.Engine} {t : term.Terms} {body result : U32}
    {values : alloc.vec.Vec U32} {raw : RawTerm}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (denotes : RawTermDenotes (termCell en.t.scope) body raw)
    (handles : RuleHandles en.t.scope values.val)
    (run : term.Terms.subst_many en.t body (alloc.vec.Vec.deref values) = Result.ok (result, t)) :
    QuotePost rows G Δ en { en with t } G ∧
      ∃ raw', RawTermDenotes (termCell t.scope) result raw' := by
  have sliceHandles : RuleHandles en.t.scope (alloc.vec.Vec.deref values).val := by
    rwa [vec_deref_val]
  obtain ⟨_, hargs⟩ := sliceHandles.forall₂
  obtain ⟨scopeOnly, store, grow, hresult⟩ := terms_subst_many_ok outer.store denotes hargs run
  exact ⟨scope_write_post inv outer scopeOnly store grow, _, hresult⟩

private def ComputationBinderStep {α : Type}
    (f : core.ops.function.FnMut α (check.Checker × Usize × U32 × U32)
      (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker))
    (available : scope_backend.Storage → α → Prop) : Prop :=
  ∀ {ck ck' : check.Checker} {next next' : α} {i : Usize} {dom binder : U32}
    {r : Option U32} {G Δ},
    f.call_mut next (ck, i, dom, binder) = Result.ok ((.Ok r, ck'), next') →
    Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en → available ck.en.t.scope next →
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ next' = next ∧
      ∀ x, r = some x → ∃ raw, RawTermDenotes (termCell ck'.en.t.scope) x raw

private theorem computationTelescopeLoop {α : Type}
    (f : core.ops.function.FnMut α (check.Checker × Usize × U32 × U32)
      (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker))
    {available : scope_backend.Storage → α → Prop}
    (mono : ∀ {a b next}, TermArenasExtend a b → available a next → available b next)
    (step : ComputationBinderStep (rows := rows) f available) :
    ∀ ck next values body out,
      check.Checker.telescope_loop f ck next values body = Result.ok out →
      ∀ vs rest ck', out = (.Ok (vs, rest), ck') →
      ∀ G Δ, Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        (∃ raw, RawTermDenotes (termCell ck.en.t.scope) body raw) →
        RuleHandles ck.en.t.scope values.val → available ck.en.t.scope next →
        ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ RuleHandles ck'.en.t.scope vs.val ∧
          ∃ raw, RawTermDenotes (termCell ck'.en.t.scope) rest raw := by
  partial_induct check.Checker.telescope_loop
  intro loop ih ck next values body out run vs rest ck' hout G Δ inv outer hbody handles ready
  subst hout
  obtain ⟨raw, hraw⟩ := hbody
  simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
  obtain ⟨nv, hview, run⟩ := bind_eq_ok run
  have finish : ∀ {ck0 : check.Checker} {G0},
      QuotePost rows G Δ ck.en ck0.en G0 →
      (term.Terms.subst_many ck0.en.t body (alloc.vec.Vec.deref values) >>= fun (r, t) =>
        Result.ok ((core.result.Result.Ok (values, r) : core.result.Result _ (error_ast.Error error.Diagnostic)), { ck0 with en := { ck0.en with t } }))
        = Result.ok (.Ok (vs, rest), ck') →
      ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ RuleHandles ck'.en.t.scope vs.val ∧
        ∃ raw, RawTermDenotes (termCell ck'.en.t.scope) rest raw := by
    intro ck0 G0 post h
    obtain ⟨⟨r, t⟩, substRun, h⟩ := bind_eq_ok h
    have equality := Result.ok_injective h
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at equality
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := equality
    obtain ⟨tail, hresult⟩ := ruleSubstPost post.inv post.outer (hraw.mono post.xN.cells)
      (handles.mono post.xN) substRun
    exact ⟨G0, post.trans tail, handles.mono (post.xN.trans tail.xN), hresult⟩
  cases nv with
  | Pi a b =>
    obtain ⟨node, cell⟩ := rawTermDenotes_cell hraw
    have hn : node = .Pi a b := view_node_cell outer.store.terms.store.packed outer.store.terms.store.extra hview cell
    subst node
    obtain ⟨_, rawB, rfl, denA, denB⟩ := raw_inv cell hraw
    obtain ⟨⟨dom, t⟩, substRun, run⟩ := bind_eq_ok run
    obtain ⟨p1, _⟩ := ruleSubstPost inv outer denA handles substRun
    obtain ⟨⟨⟨r, middle⟩, next'⟩, nextRun, run⟩ := bind_eq_ok run
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok value =>
      obtain ⟨G1, p2, rfl, hvalue⟩ := step nextRun p1.inv p1.outer (mono p1.xN ready)
      have post := p1.trans p2
      cases value with
      | none => exact finish post run
      | some x =>
        obtain ⟨values', push, run⟩ := bind_eq_ok run
        have hvalues' : RuleHandles middle.en.t.scope values'.val := by
          intro y hy
          rw [Layered.Nbe.vec_push push, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact (handles.mono post.xN) y hy
          · exact hvalue _ rfl
        obtain ⟨G', tail, hvs, hrest⟩ := ih middle _ values' b _ run vs rest ck' rfl
          G1 Δ post.inv post.outer ⟨rawB, denB.mono post.xN.cells⟩ hvalues' (mono post.xN ready)
        exact ⟨G', post.trans tail, hvs, hrest⟩
  | _ => exact finish (QuotePost.refl inv outer) run

private theorem computationTelescope {α : Type}
    {f : core.ops.function.FnMut α (check.Checker × Usize × U32 × U32)
      (core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker)}
    {ck ck' : check.Checker} {next : α} {body rest : U32} {vs : alloc.vec.Vec U32}
    {available : scope_backend.Storage → α → Prop}
    (mono : ∀ {a b next}, TermArenasExtend a b → available a next → available b next)
    (step : ComputationBinderStep (rows := rows) f available)
    (ready : available ck.en.t.scope next)
    (inv : Inv (engineWorld ck.en) G Δ ck.en) (outer : OuterOK rows ck.en)
    (hbody : ∃ raw, RawTermDenotes (termCell ck.en.t.scope) body raw)
    (run : check.Checker.telescope f ck body next = Result.ok (.Ok (vs, rest), ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ RuleHandles ck'.en.t.scope vs.val ∧
      ∃ raw, RawTermDenotes (termCell ck'.en.t.scope) rest raw :=
  computationTelescopeLoop f (available := available) (fun h => mono h) step _ _ _ _ _ run _ _ _ rfl G Δ inv outer hbody
    (by simp [RuleHandles, alloc.vec.Vec.new]) ready

private theorem computationLeadingStep :
    ComputationBinderStep (rows := rows)
      inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      (fun _ _ => True) := by
  intro ck ck' next next' i dom binder r G Δ run inv outer _
  simp only [inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut] at run
  obtain ⟨⟨result, middle, saved⟩, inner, finish⟩ := bind_eq_ok run
  have eq := Result.ok_injective finish
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
  change (if i < next then
    (check.Checker.local ck dom none (some binder) >>= fun (x, ck0) =>
      Result.ok (core.result.Result.Ok (some x), ck0, next))
    else Result.ok (core.result.Result.Ok none, ck, next)) = _ at inner
  split at inner
  · obtain ⟨⟨localTerm, middle⟩, hlocal, inner⟩ := bind_eq_ok inner
    have eq := Result.ok_injective inner
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, hnext⟩ := eq
    obtain ⟨x, _, _, cell, _, post⟩ := checker_local_post inv outer hlocal
    exact ⟨G, post, hnext.symm, fun _ h => by cases Option.some.inj h; exact ⟨.free x, .free cell⟩⟩
  · have eq := Result.ok_injective inner
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
    obtain ⟨rfl, rfl, hnext⟩ := eq
    exact ⟨G, .refl inv outer, hnext.symm, fun _ h => by cases h⟩

private theorem computationCtorStep :
    ComputationBinderStep (rows := rows)
      inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      (fun scope next => RuleHandles scope next.1.val) := by
  intro ck ck' next next' i dom binder r G Δ run inv outer available
  obtain ⟨args, count⟩ := next
  simp only [inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut] at run
  obtain ⟨⟨result, saved, middle⟩, inner, finish⟩ := bind_eq_ok run
  have eq := Result.ok_injective finish
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
  obtain ⟨selected, sub, inner⟩ := bind_eq_ok inner
  obtain ⟨elem, get, inner⟩ := bind_eq_ok inner
  obtain ⟨copied, copy, inner⟩ := bind_eq_ok inner
  have hcopy : copied = elem := by cases elem <;>
    simpa [core.option.OptionShared0T.copied, core.marker.CopyU32, core.clone.CloneU32] using
      (Result.ok_injective copy).symm
  obtain ⟨hr, htail⟩ := Prod.mk.inj (Result.ok_injective inner)
  obtain ⟨hnext, hc⟩ := Prod.mk.inj htail
  cases hr
  cases hc
  refine ⟨G, .refl inv outer, hnext.symm, ?_⟩
  intro x hx
  have helem := core_slice_get_eq get
  have hx' : selected.val[i.val]? = some x := helem.symm.trans (hcopy ▸ hx)
  apply available
  rw [(slice_range_to_val sub).1] at hx'
  exact List.mem_of_mem_take (List.mem_of_getElem? hx')

private theorem computationFieldsStep :
    ComputationBinderStep (rows := rows)
      inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic
      (fun _ _ => True) := by
  intro ck ck' next next' i dom binder r G Δ run inv outer _
  cases next
  simp only [inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut] at run
  obtain ⟨⟨result, middle, saved⟩, inner, finish⟩ := bind_eq_ok run
  obtain ⟨he, hnext⟩ := Prod.mk.inj (Result.ok_injective finish)
  obtain ⟨hr, hc⟩ := Prod.mk.inj he
  cases hr
  cases hc
  obtain ⟨⟨a, ck1⟩, hun, inner⟩ := bind_eq_ok inner
  obtain ⟨⟨x, middle⟩, hlocal, inner⟩ := bind_eq_ok inner
  have eq := Result.ok_injective inner
  simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
  obtain ⟨rfl, rfl, hnext⟩ := eq
  obtain ⟨g, rfl, _, _, _⟩ := unannotated_ok outer.store.terms.store hun
  obtain ⟨f, _, _, cell, _, post⟩ := checker_local_post (ck := { ck with gadgets := some g }) inv outer hlocal
  exact ⟨G, post, Subsingleton.elim _ _, fun _ h => by cases Option.some.inj h; exact ⟨.free f, .free cell⟩⟩

private theorem computationExtendLoop :
    ∀ (input : alloc.vec.into_iter.IntoIter U32) (acc out : alloc.vec.Vec U32),
      StdModel.extendLoop (core.iter.traits.iterator.IteratorVecIntoIter U32) input acc =
        Result.ok out → out.val = acc.val ++ input.val := by
  partial_induct StdModel.extendLoop
  intro loop ih input acc out run
  simp only [alloc.vec.into_iter.IteratorIntoIter.next] at run
  split at run
  · rename_i hnil
    simp only [bind_ok] at run
    cases Result.ok_injective run
    simp [hnil]
  · rename_i x xs htail
    simp only [bind_ok] at run
    obtain ⟨acc1, push, run⟩ := bind_eq_ok run
    rw [ih _ _ _ run, Layered.Nbe.vec_push push, alloc.vec.Vec.from_val, htail]
    simp

private theorem computationExtendFields {fields more all : alloc.vec.Vec U32}
    (run : alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
      (core.iter.traits.collect.IntoIteratorVec U32) fields more = Result.ok all) :
    all.val = fields.val ++ more.val := by
  unfold alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend at run
  obtain ⟨it, started, run⟩ := bind_eq_ok run
  have same : it = more := (Result.ok_injective started).symm
  cases same
  exact computationExtendLoop more fields all run

private theorem computationWhnfFields :
    ∀ ck body (fields : alloc.vec.Vec U32) ev ctx out,
      inductive.whnf_fields_loop ck body fields ev ctx = Result.ok out →
      ∀ ck' fs last, out = (.Ok (fs, last), ck') →
        ∀ G Δ, Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        (∃ raw, RawTermDenotes (termCell ck.en.t.scope) body raw) →
        RuleHandles ck.en.t.scope fields.val →
        ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ RuleHandles ck'.en.t.scope fs.val ∧
          ∃ raw, RawTermDenotes (termCell ck'.en.t.scope) last raw := by
  partial_induct inductive.whnf_fields_loop
  intro loop ih ck body fields ev ctx out run ck' fs last eq G Δ inv outer hbody available
  subst eq
  obtain ⟨⟨r, middle⟩, walked, run⟩ := bind_eq_ok run
  cases r with
  | Err err =>
    unwind run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok info =>
    obtain ⟨more, rest⟩ := info
    obtain ⟨G1, p1, moreOK, raw, hr⟩ := computationTelescope (fun _ _ => True.intro)
      computationFieldsStep True.intro inv outer hbody walked
    peel run as ⟨fields', added⟩
    peel run as ⟨reduced, whnf⟩
    obtain ⟨status, endCheck⟩ := reduced
    cases status with
    | Err err =>
      unwind run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok whnfBody =>
      obtain ⟨G2, p2, _, present, _, _, _, _⟩ := checker_whnf_ok p1.inv p1.outer
        (rawTermDenotes_lt p1.outer.store.terms.store hr) whnf
      have post := p1.trans p2
      have present' := p2.outer.store.terms.decodes _ present
      have handles : RuleHandles endCheck.en.t.scope fields'.val := by
        intro x hx
        rw [computationExtendFields added, List.mem_append] at hx
        exact hx.elim ((available.mono post.xN) x) ((moreOK.mono p2.xN) x)
      simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref] at run
      peel run as ⟨node, read⟩
      cases node with
      | Pi domain codomain =>
        simp only [bind_ok, ↓reduceIte] at run
        obtain ⟨G', tail, outHandles, lastPresent⟩ :=
          ih endCheck whnfBody fields' ev ctx _ run ck' fs last rfl G2 Δ post.inv post.outer present' handles
        exact ⟨G', post.trans tail, outHandles, lastPresent⟩
      | _ =>
        unwind run
        all_goals first
          | contradiction
          | have eq := Result.ok_injective run
            simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at eq
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
            exact ⟨G2, post, handles, present'⟩

private theorem ruleAppsPost {en : nbe.Engine} {t : term.Terms} {fn result : U32}
    {args : Slice U32} {raw : RawTerm}
    (inv : Inv (engineWorld en) G Δ en) (outer : OuterOK rows en)
    (denotes : RawTermDenotes (termCell en.t.scope) fn raw)
    (handles : RuleHandles en.t.scope args.val)
    (run : term.Terms.apps en.t fn args = Result.ok (result, t)) :
    QuotePost rows G Δ en { en with t } G ∧
      ∃ ras : List RawTerm, RawTermDenotes (termCell t.scope) result (ras.foldl .app raw) := by
  obtain ⟨ras, hargs⟩ := handles.forall₂
  obtain ⟨store, grow, _, hresult⟩ := apps_store_ok outer.store denotes hargs run
  exact ⟨scope_write_post inv outer (apps_scope run) store grow, ras, hresult⟩

/-- A check-mode inference in a safe frame gives safe heads for the inferred term. -/
private theorem computationInferHeads {ck ck' : check.Checker} {e w : U32}
    (inv : Inv (engineWorld ck.en) G Δ ck.en) (outer : OuterOK rows ck.en) (safe : Δ.unsafe_ = false)
    (run : check.Checker.infer ck e true = Result.ok (.Ok w, ck')) :
    SafeHeads (termCell ck.en.t.scope) rows e := by
  obtain ⟨_, _, replay⟩ := checker_infer_check_replays (engineWorld ck.en) inv run
  exact replay.safeHeads outer.env.table safe

private theorem computationInferPost {ck ck' : check.Checker} {e w : U32}
    (inv : Inv (engineWorld ck.en) G Δ ck.en) (outer : OuterOK rows ck.en)
    (run : check.Checker.infer ck e true = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' := by
  unfold check.Checker.infer at run
  obtain ⟨⟨r, en1⟩, hinfer, run⟩ := bind_eq_ok run
  cases r with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok v =>
    unfold nbe.Engine.infer_term at hinfer
    obtain ⟨⟨status, middle⟩, infer, verdict⟩ := bind_eq_ok hinfer
    cases status with
    | Err fail =>
      obtain ⟨_, impossible⟩ := verdict_err (f := fail) verdict
      cases impossible
    | Ok val =>
      obtain ⟨hr, rfl⟩ := verdict_ok verdict
      cases core.result.Result.Ok.inj hr
      have root := envRep_root_id inv.cache.substRoots
      have allows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
      obtain ⟨G1, before, τ, reads, bound, use, _⟩ :=
        engine_infer_sound (engineWorld ck.en) inv root CEnv.Below.root allows infer
      have post := QuotePost.of_engine outer before
      obtain ⟨⟨answer, en2⟩, hread, run⟩ := bind_eq_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      unfold nbe.Engine.read_back at hread
      obtain ⟨⟨status, en3⟩, quote, verdict⟩ := bind_eq_ok hread
      cases status with
      | Err fail =>
        obtain ⟨_, impossible⟩ := verdict_err (f := fail) verdict
        cases impossible
      | Ok result =>
        obtain ⟨hr, rfl⟩ := verdict_ok verdict
        cases core.result.Result.Ok.inj hr
        obtain ⟨G2, after, _, _, _, _, _⟩ := quote_inv post.inv post.outer reads
          (by rw [before.sameD]; exact bound _ CEnv.Below.root)
          (use Δ (evalOrigin_allows_of_env allows)) quote
        exact ⟨G2, post.trans after⟩

private theorem computationRulePost {app : inductive.RecursorApp} {rule : env.Rule}
    {ck ck' : check.Checker} {levels : List Lvl}
    (run : inductive.RecursorApp.check_rule app ck rule = Result.ok (.Ok (), ck'))
    (inv : Inv (engineWorld ck.en) G Δ ck.en) (outer : OuterOK rows ck.en)
    (prefixOK : RuleHandles ck.en.t.scope app.prefix.val)
    (argsOK : RuleHandles ck.en.t.scope app.induct_args.val)
    (levelsOK : List.Forall₂ (LvlEval (arenaCell ck.en.t.u.levels)) app.induct_levels.val levels)
    (rhsOK : ∃ raw, RawTermDenotes (termCell ck.en.t.scope) rule.rhs raw) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
      (Δ.unsafe_ = false → SafeHeads (termCell ck.en.t.scope) rows rule.rhs) := by
  unfold inductive.RecursorApp.check_rule at run
  obtain ⟨status, lookup, run⟩ := bind_eq_ok run
  cases status with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok decl =>
    have hrow := (env_get_rows outer.env.table rule.ctor decl).mp lookup
    obtain ⟨tyRaw, tyDen, _⟩ := outer.env.tyClosed _ _ hrow
    have hctor : ∃ induct ctorParams fields, decl.kind = .Constructor induct ctorParams fields := by
      cases kind : decl.kind with
      | Constructor induct ctorParams fields => exact ⟨induct, ctorParams, fields, rfl⟩
      | _ =>
        simp only [kind] at run
        obtain ⟨_, -, run⟩ := bind_eq_ok run
        cases (Prod.mk.inj (Result.ok_injective run)).1
    obtain ⟨induct, ctorParams, fields, kind⟩ := hctor
    simp only [kind] at run
    by_cases differs : (induct != app.induct) = true
    · simp only [differs, ↓reduceIte] at run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    simp only [differs] at run
    by_cases short : app.induct_args.len < ctorParams
    · simp only [short, ↓reduceIte] at run
      obtain ⟨_, -, run⟩ := bind_eq_ok run
      cases (Prod.mk.inj (Result.ok_injective run)).1
    simp only [short, ↓reduceIte] at run
    obtain ⟨⟨cty, t⟩, instantiate, run⟩ := bind_eq_ok run
    obtain ⟨xN, xL, store, levelWF, instOK, read⟩ :=
      instantiate_levels_ok outer.store outer.levels levelsOK outer.inst instantiate
    obtain ⟨raw, den, _⟩ := read tyRaw tyDen
    obtain ⟨inv1, outer1, world⟩ := inv.term_step outer
      (lv := ck.en.locals) (lb := ck.en.local_binders) (xs := []) (by simp) store levelWF instOK xN xL
    have p1 := QuotePost.of_terms inv1 outer1 xN xL world
    obtain ⟨⟨status, ck1⟩, opened, run⟩ := bind_eq_ok run
    cases status with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok val =>
      obtain ⟨ps, cty1⟩ := val
      obtain ⟨G2, p2, _, present⟩ :=
        computationTelescope (ck := { ck with en := { ck.en with t } })
          (available := fun scope next => RuleHandles scope next.1.val)
          (fun growth h => RuleHandles.mono h growth) computationCtorStep
          (argsOK.mono p1.xN) p1.inv p1.outer ⟨raw, den⟩ opened
      change (if ps.len < ctorParams then _ else _) = Result.ok (core.result.Result.Ok (), ck') at run
      split at run
      · obtain ⟨_, -, run⟩ := bind_eq_ok run
        cases (Prod.mk.inj (Result.ok_injective run)).1
      obtain ⟨⟨status, ck2⟩, fieldsRun, run⟩ := bind_eq_ok run
      cases status with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
      | Ok info =>
        obtain ⟨fields, cty2⟩ := info
        obtain ⟨G3, p3, fieldsOK, raw, hcty⟩ := computationWhnfFields _ _ _ _ _ _ fieldsRun _ _ _ rfl
          G2 Δ p2.inv p2.outer present (by simp [RuleHandles, alloc.vec.Vec.new])
        have post := (p1.trans p2).trans p3
        obtain ⟨⟨_, retargs⟩, spine, run⟩ := bind_eq_ok run
        obtain ⟨packed, _, retOK⟩ := terms_spine_spec post.outer.store.terms.store.packed post.outer.store.terms.store.extra hcty spine
        obtain ⟨retSlice, retRead, run⟩ := bind_eq_ok run
        split at run
        · obtain ⟨_, -, run⟩ := bind_eq_ok run
          cases (Prod.mk.inj (Result.ok_injective run)).1
        obtain ⟨⟨cf, t1⟩, constant, run⟩ := bind_eq_ok run
        obtain ⟨p4, denCf⟩ := constant_post post.inv post.outer constant
        obtain ⟨args, argsRead, run⟩ := bind_eq_ok run
        have hargs : RuleHandles t1.scope args.val := by
          intro x hx
          rw [(slice_range_to_val argsRead).1] at hx
          exact (argsOK.mono (post.xN.trans p4.xN)) x (List.mem_of_mem_take hx)
        obtain ⟨⟨cv, t2⟩, apps, run⟩ := bind_eq_ok run
        obtain ⟨p5, rawCv, denCv⟩ := ruleAppsPost p4.inv p4.outer denCf hargs apps
        obtain ⟨⟨cv1, t3⟩, apps, run⟩ := bind_eq_ok run
        have fieldsOK3 : RuleHandles t2.scope (alloc.vec.Vec.deref fields).val := by
          rw [vec_deref_val]
          exact fieldsOK.mono (p4.xN.trans p5.xN)
        obtain ⟨p6, rawCv1, denCv1⟩ := ruleAppsPost p5.inv p5.outer denCv fieldsOK3 apps
        have throughCtor := ((post.trans p4).trans p5).trans p6
        obtain ⟨⟨rf, t4⟩, constant, run⟩ := bind_eq_ok run
        obtain ⟨p7, denRf⟩ := constant_post throughCtor.inv throughCtor.outer constant
        obtain ⟨⟨lhs, t5⟩, apps, run⟩ := bind_eq_ok run
        obtain ⟨p8, rawLhs, denLhs⟩ := ruleAppsPost p7.inv p7.outer denRf
          (prefixOK.mono (throughCtor.xN.trans p7.xN)) apps
        obtain ⟨retSlice', retRead', run⟩ := bind_eq_ok run
        obtain ⟨indices, skipParams, run⟩ := bind_eq_ok run
        have hindices : RuleHandles t5.scope indices.val := by
          intro x hx
          rw [(slice_range_from_val skipParams).1, args_deref packed retRead'] at hx
          exact ((RuleHandles.of_forall₂ retOK).mono
            (((p4.xN.trans p5.xN).trans p6.xN).trans (p7.xN.trans p8.xN))) x (List.mem_of_mem_drop hx)
        obtain ⟨⟨lhs1, t6⟩, apps, run⟩ := bind_eq_ok run
        obtain ⟨p9, rawLhs1, denLhs1⟩ := ruleAppsPost p8.inv p8.outer denLhs hindices apps
        obtain ⟨⟨lhs2, t7⟩, appCall, run⟩ := bind_eq_ok run
        obtain ⟨p10, _⟩ := app_post p9.inv p9.outer denLhs1
          (denCv1.mono ((p7.xN.trans p8.xN).trans p9.xN).cells) appCall
        have lhsPost := (((throughCtor.trans p7).trans p8).trans p9).trans p10
        obtain ⟨⟨status, ck3⟩, infer, run⟩ := bind_eq_ok run
        cases status with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
        | Ok lhsTy =>
          obtain ⟨G4, p11⟩ := computationInferPost (ck := { ck2 with en := { ck2.en with t := t7 } })
            lhsPost.inv lhsPost.outer infer
          have throughLhs := lhsPost.trans p11
          obtain ⟨rhsRaw, rhsDen⟩ := rhsOK
          obtain ⟨⟨rhs, t8⟩, apps, run⟩ := bind_eq_ok run
          obtain ⟨p12, ras1, denRhs⟩ := ruleAppsPost throughLhs.inv throughLhs.outer
            (rhsDen.mono throughLhs.xN.cells) (prefixOK.mono throughLhs.xN) apps
          obtain ⟨⟨rhs1, t9⟩, apps, run⟩ := bind_eq_ok run
          have fieldsOK8 : RuleHandles t8.scope (alloc.vec.Vec.deref fields).val := by
            rw [vec_deref_val]
            exact fieldsOK.mono (((((p4.trans p5).trans p6).trans p7).trans p8).trans
              (((p9.trans p10).trans p11).trans p12)).xN
          obtain ⟨p13, ras2, denRhs1⟩ := ruleAppsPost p12.inv p12.outer denRhs fieldsOK8 apps
          obtain ⟨⟨status, ck4⟩, infer, run⟩ := bind_eq_ok run
          cases status with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
          | Ok rhsTy =>
            obtain ⟨G5, p14⟩ := computationInferPost (ck := { ck3 with en := { ck3.en with t := t9 } })
              p13.inv p13.outer infer
            have toRhs := (throughLhs.trans p12).trans p13
            have heads : Δ.unsafe_ = false → SafeHeads (termCell ck.en.t.scope) rows rule.rhs := fun safe =>
              (SafeHeads.of_apps (ras := ras1 ++ ras2) (rhsDen.mono toRhs.xN.cells)
                (by rw [List.foldl_append]; exact denRhs1)
                (computationInferHeads (ck := { ck3 with en := { ck3.en with t := t9 } })
                  p13.inv p13.outer safe infer)).shrink toRhs.xN.cells
            obtain ⟨⟨status, ck5⟩, defeq, run⟩ := bind_eq_ok run
            cases status with
            | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
            | Ok agrees =>
              cases agrees with
              | false =>
                iterate 8 obtain ⟨_, -, run⟩ := bind_eq_ok run
                cases (Prod.mk.inj (Result.ok_injective run)).1
              | true =>
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
                obtain ⟨G6, _, _, final, _, _, _, _⟩ :=
                  checker_defeq_true (engineWorld ck4.en) p14.inv defeq
                exact ⟨G6, (toRhs.trans p14).trans (QuotePost.of_engine p14.outer final), heads⟩

private theorem computationRulesLoopPost {app : inductive.RecursorApp} :
    ∀ (iter : core.slice.iter.Iter env.Rule) ck out,
      inductive.recursor_rules_preserve_types_loop iter ck app = Result.ok out →
      ∀ ck', (out = .inl ck' ∨ out = .inr (.Ok (), ck')) →
        ∀ G Δ, Inv (engineWorld ck.en) G Δ ck.en → OuterOK rows ck.en →
        RuleHandles ck.en.t.scope app.prefix.val → RuleHandles ck.en.t.scope app.induct_args.val →
        ∀ levels : List Lvl, List.Forall₂ (LvlEval (arenaCell ck.en.t.u.levels)) app.induct_levels.val levels →
        (∀ rule ∈ sliceRest iter, ∃ raw, RawTermDenotes (termCell ck.en.t.scope) rule.rhs raw) →
        ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
          (Δ.unsafe_ = false → ∀ rule ∈ sliceRest iter, SafeHeads (termCell ck.en.t.scope) rows rule.rhs) := by
  partial_induct inductive.recursor_rules_preserve_types_loop
  intro loop ih iter ck out run ck' accepted G Δ inv outer prefixOK argsOK levels lvlOK rhsOK
  obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases remaining : sliceRest iter with
  | nil =>
    simp only [remaining, List.head?_nil] at head
    cases head
    cases Result.ok_injective run
    rcases accepted with same | impossible
    · cases Sum.inl.inj same
      exact ⟨G, .refl inv outer, fun _ rule mem => by simp at mem⟩
    · cases impossible
  | cons rule rest =>
    simp only [remaining, List.head?_cons, List.tail_cons] at head tail
    cases head
    obtain ⟨⟨status, middle⟩, checked, run⟩ := bind_eq_ok run
    cases status with
    | Err _ =>
      cases Result.ok_injective run
      rcases accepted with impossible | impossible
      · cases impossible
      · cases (Prod.mk.inj (Sum.inr.inj impossible)).1
    | Ok done =>
      cases done
      obtain ⟨G1, step, headSafe⟩ := computationRulePost checked inv outer prefixOK argsOK lvlOK
        (rhsOK rule (by rw [remaining]; exact List.mem_cons_self))
      obtain ⟨G2, restPost, restSafe⟩ := ih iter' middle _ run ck' accepted G1 Δ step.inv step.outer
        (prefixOK.mono step.xN) (argsOK.mono step.xN) levels
        (lvlOK.imp fun _ _ h => LvlEval.mono step.xL h) (fun d hd =>
          (rhsOK d (by rw [remaining]; exact List.mem_cons_of_mem _ (tail ▸ hd))).imp fun _ h => h.mono step.xN.cells)
      refine ⟨G2, step.trans restPost, fun safe r mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | later
      · exact headSafe safe
      · exact (restSafe safe r (tail ▸ later)).shrink step.xN.cells

private theorem computationMajorLevels {t : term.Terms} {head majorName : U32}
    {empty : Bool} {args : smallvec.SmallVec (Array U32 4#usize) U32}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels)
    (present : ∃ raw, RawTermDenotes (termCell t.scope) head raw)
    (hview : scope_backend.Storage.view_node t.scope head = Result.ok (.Const majorName empty))
    (hargs : (if empty then smallvec.SmallVec.new (ArrayT4.Insts.SmallvecArray U32)
      else scope_backend.Storage.const_universe_args t.scope head) = Result.ok args) :
    ∃ values, List.Forall₂ (LvlEval (arenaCell t.u.levels)) args.data.val values := by
  apply lvlEval_list levels
  cases empty
  · simp only [Bool.false_eq_true, ↓reduceIte] at hargs
    obtain ⟨raw, den⟩ := present
    obtain ⟨node, cell⟩ := rawTermDenotes_cell den
    obtain ⟨p, ls, us, packed, constLs, argsOf, rfl, _⟩ := view_node_cell store.terms.store.packed store.terms.store.extra hview cell
    unfold scope_backend.Storage.const_universe_args at hargs
    simp only [lift, bind_ok] at hargs
    obtain ⟨p', hp', hargs⟩ := bind_eq_ok hargs
    have read := store.terms.store.packed.arenaCell_of_packed_uncached hp'
    rw [cast_usize_val, packed] at read
    cases Option.some.inj read
    rw [const_universe_args_spec store.terms.store.level_args store.terms.store.levelArgsBound constLs hargs,
      ← universeArgsOfList_toList argsOf]
    exact store.terms.levelsIn _ _ cell
  · simp only [↓reduceIte] at hargs
    rw [smallvec_new_val hargs]
    simp

private theorem computationRecursorPost {ck ck' : check.Checker} {d : env.Decl}
    (run : inductive.recursor_rules_preserve_types ck d = Result.ok (.Ok (), ck'))
    (inv : Inv (engineWorld ck.en) G Δ ck.en) (outer : OuterOK rows ck.en)
    (hty : d.ty.val < termLen ck.en.t.scope)
    (hRhs : ∀ params indices motives minors rules k owner,
      d.kind = .Recursor params indices motives minors rules k owner →
      ∀ rule ∈ rules.val, rule.rhs.val < termLen ck.en.t.scope) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧
      (Δ.unsafe_ = false → SafeHeads (termCell ck.en.t.scope) rows d.ty ∧
        ∀ params indices motives minors rules k owner,
          d.kind = .Recursor params indices motives minors rules k owner →
          ∀ rule ∈ rules.val, SafeHeads (termCell ck.en.t.scope) rows rule.rhs) := by
  unfold inductive.recursor_rules_preserve_types at run
  have hrec : ∃ params indices motives minors rules k owner,
      d.kind = .Recursor params indices motives minors rules k owner := by
    cases kind : d.kind with
    | Recursor params indices motives minors rules k owner =>
      exact ⟨params, indices, motives, minors, rules, k, owner, rfl⟩
    | _ =>
      simp only [kind] at run
      exact (vis_not_ok run).elim
  obtain ⟨params, indices, motives, minors, rules, k, owner, kind⟩ := hrec
  simp only [kind] at run
  obtain ⟨⟨levelHandles, t⟩, paramLevels, run⟩ := bind_eq_ok run
  obtain ⟨scopeEq, _, levelWF, instOK, levelGrow⟩ :=
    (terms_param_levels_steps paramLevels).ok outer.store outer.levels outer.inst
  obtain ⟨inv1, outer1, world⟩ := inv.levels_step outer scopeEq levelWF levelGrow instOK
  have p1 := QuotePost.of_terms inv1 outer1 (by rw [scopeEq]; exact TermArenasExtend.refl _) levelGrow world
  obtain ⟨⟨status, ck1⟩, infer, run⟩ := bind_eq_ok run
  cases status with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
    obtain ⟨G2, p2, _, _, _, _, tyReplay, _, _⟩ :=
      infer_sort_post (ck := { ck with en := { ck.en with t } }) p1.inv p1.outer infer
    have tyHeads : Δ.unsafe_ = false → SafeHeads (termCell ck.en.t.scope) rows d.ty := fun safe =>
      (tyReplay.safeHeads p2.outer.env.table safe).shrink (p1.trans p2).xN.cells
    iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
    obtain ⟨leading, -, run⟩ := bind_eq_ok run
    obtain ⟨⟨status, ck2⟩, opened, run⟩ := bind_eq_ok run
    cases status with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok info =>
      obtain ⟨binders, rest⟩ := info
      have start : ∃ raw, RawTermDenotes (termCell ck1.en.t.scope) d.ty raw :=
        (outer.store.terms.decodes d.ty hty).imp fun _ h => h.mono (p1.xN.trans p2.xN).cells
      obtain ⟨G3, p3, hbinders, raw, hrest⟩ := computationTelescope (fun _ _ => True.intro)
        computationLeadingStep True.intro p2.inv p2.outer start opened
      change (if binders.len < leading then _ else _) = Result.ok (core.result.Result.Ok (), ck') at run
      split at run
      · obtain ⟨_, -, run⟩ := bind_eq_ok run
        cases (Prod.mk.inj (Result.ok_injective run)).1
      iterate 2 obtain ⟨_, -, run⟩ := bind_eq_ok run
      obtain ⟨prefix', trimmed, run⟩ := bind_eq_ok run
      obtain ⟨⟨status, ck3⟩, piRun, run⟩ := bind_eq_ok run
      cases status with
      | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
      | Ok pi =>
        obtain ⟨arrow, majorTy, _⟩ := pi
        obtain ⟨G4, p4, _, cell, _, _, _, _⟩ := checker_pi_ok p3.inv p3.outer
          (rawTermDenotes_lt p3.outer.store.terms.store hrest) piRun
        have post := ((p1.trans p2).trans p3).trans p4
        have hArrow := termCell_some_lt p4.outer.store.terms.store.packed cell
        obtain ⟨raw, den⟩ := p4.outer.store.terms.decodes arrow hArrow
        obtain ⟨rawMajor, _, _, denMajor, _⟩ := raw_inv cell den
        obtain ⟨⟨major, args⟩, spine, run⟩ := bind_eq_ok run
        obtain ⟨argsPacked, majorDen, argsDen⟩ := terms_spine_spec post.outer.store.terms.store.packed post.outer.store.terms.store.extra denMajor spine
        simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at run
        obtain ⟨node, view, run⟩ := bind_eq_ok run
        cases node <;> try
          (obtain ⟨_, -, refused⟩ := bind_eq_ok run
           cases (Prod.mk.inj (Result.ok_injective refused)).1)
        obtain ⟨lvArgs, getLevels, run⟩ := bind_eq_ok run
        obtain ⟨termsLevels, levelsOK⟩ := computationMajorLevels post.outer.store post.outer.levels ⟨_, majorDen⟩ view getLevels
        obtain ⟨lvSlice, readLevels, run⟩ := bind_eq_ok run
        obtain ⟨majorArgs, readArgs, run⟩ := bind_eq_ok run
        obtain ⟨iter, intoIter, run⟩ := bind_eq_ok run
        obtain ⟨result, rulesRun, run⟩ := bind_eq_ok run
        have accepted : result = .inl ck' ∨ result = .inr (.Ok (), ck') := by
          cases result with
          | inl endCheck =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
            exact .inl rfl
          | inr pair => exact .inr (congrArg Sum.inr (Result.ok_injective run))
        obtain ⟨G5, tail, rulesSafe⟩ := computationRulesLoopPost _ _ _ rulesRun _ accepted G4 Δ post.inv post.outer
          (by
            intro x hx
            rw [vec_deref_val] at hx
            unfold alloc.vec.Vec.truncate at trimmed
            cases Result.ok_injective trimmed
            simp only [alloc.vec.Vec.from_val] at hx
            exact (hbinders.mono p4.xN) x (List.mem_of_mem_take hx))
          (by rw [args_deref argsPacked readArgs]; exact RuleHandles.of_forall₂ argsDen)
          termsLevels (by rw [smallvec_deref_val readLevels]; exact levelsOK) (by
            simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
              core.slice.Slice.iter] at intoIter
            cases Result.ok_injective intoIter
            intro rule mem
            have rhs := hRhs params indices motives minors rules k owner kind rule (by
              simpa [sliceRest, alloc.vec.Vec.val] using mem)
            exact (outer.store.terms.decodes rule.rhs rhs).imp fun _ h => h.mono post.xN.cells)
        refine ⟨G5, post.trans tail, fun safe => ⟨tyHeads safe, ?_⟩⟩
        intro params' indices' motives' minors' rules' k' owner' kind' rule mem
        rw [kind] at kind'
        cases kind'
        simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter,
          core.slice.Slice.iter] at intoIter
        cases Result.ok_injective intoIter
        exact (rulesSafe safe rule (by simpa [sliceRest, alloc.vec.Vec.val] using mem)).shrink post.xN.cells

private theorem computationRecursorFrame {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store}
    {d : env.Decl} (run : inductive.check_recursor_rules inp cfg checks d = Result.ok (.Ok (), out, checks'))
    (entry : GenerationCheckInput inp checks rows) (hty : d.ty.val < termLen inp.t.scope)
    (hRhs : ∀ params indices motives minors rules k owner,
      d.kind = .Recursor params indices motives minors rules k owner →
      ∀ rule ∈ rules.val, rule.rhs.val < termLen inp.t.scope) :
    (d.unsafe_ = false → SafeHeads (termCell inp.t.scope) rows d.ty ∧
      ∀ params indices motives minors rules k owner,
        d.kind = .Recursor params indices motives minors rules k owner →
        ∀ rule ∈ rules.val, SafeHeads (termCell inp.t.scope) rows rule.rhs) ∧
    out = { inp with t := out.t } ∧
      TermArenasExtend inp.t.scope out.t.scope ∧ ArenaExtends inp.t.u.levels out.t.u.levels ∧
      VerdictsFrom checks' checks inp.base_verdicts ∧ GenerationCheckInput out checks' rows := by
  unfold inductive.check_recursor_rules at run
  obtain ⟨ctx, hctx, run⟩ := bind_eq_ok run
  cases input_context_eq hctx
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at run
  obtain ⟨⟨store, _⟩, hstage, run⟩ := bind_eq_ok run
  obtain ⟨⟨t, _⟩, htake, run⟩ := bind_eq_ok run
  cases take_terms htake
  obtain ⟨params, _, run⟩ := bind_eq_ok run
  obtain ⟨ck, opened, run⟩ := bind_eq_ok run
  obtain ⟨⟨status, endCheck⟩, checked, run⟩ := bind_eq_ok run
  simp only [check.Checker.into_parts, nbe.Engine.into_parts, bind_ok] at run
  obtain ⟨rfl, hOut⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hOut
  obtain ⟨G, hstore, _, prov⟩ := entry.stage hstage
  have knownRun : nbe.Known.new inp.env inp.context = Result.ok inp.context.known := by
    simp [nbe.Known.new, synthetic.known, entry.captured]
  have selectedKey := (stage_store_from hstage).1
  have held := checker_with_safety_store opened (by rw [selectedKey]; exact knownRun)
  obtain ⟨G0, Δ, inv0, outer0, _, _, ht, env0, context0, known0, _, _, safety, _, _⟩ :=
    checker_with_safety_ok opened entry.storeOK entry.levelWF entry.instOK entry.envOK knownRun
      entry.resolutions.knownOK (worldOf_static _ _ _ _) (fun n hn => entry.natReserved ⟨n, hn⟩) hstore
  obtain ⟨G1, post, heads⟩ := computationRecursorPost checked inv0 outer0
    (by simpa only [ht] using hty) (by simpa only [ht] using hRhs)
  have xN : TermArenasExtend inp.t.scope endCheck.en.t.scope := ht ▸ post.xN
  have xL : ArenaExtends inp.t.u.levels endCheck.en.t.u.levels := ht ▸ post.xL
  have env := post.env.trans env0
  have ctx := post.context.trans context0
  have known := post.known.trans known0
  have verdicts := (VerdictsFrom.of_eq _ (post.native.trans held.1) (post.verdictKnown.trans held.2)).trans prov
  have finalEnv := entry.envOK.grow xN entry.levelWF.mem post.outer.levels.mem xL
  have finalLive := entry.liveEnvOK.grow xN entry.levelWF.mem post.outer.levels.mem xL
  have worldEq := engineWorld_eq_staticWorld rfl env ctx known
  have initialWorld := engineWorld_eq_staticWorld ht env0 context0 known0
  have worldGrow : WorldExtends (staticWorld inp.t inp.env inp.context inp.context.known)
      (staticWorld endCheck.en.t inp.env inp.context inp.context.known) := by
    rw [← initialWorld, ← worldEq]
    exact post.wx
  refine ⟨fun safe => by simpa only [ht] using heads (safety.trans safe), rfl, xN, xL, verdicts,
    post.outer.store, post.outer.levels, post.outer.inst, finalEnv, finalLive, entry.captured,
    entry.generationBound, entry.resolutions, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    change _ ∧ NativeMatch endCheck.en.t inp.env inp.context n at hn
    have old := (nativeAuthorizedFrame _ _ _ _ _ _ entry.storeOK entry.levelWF entry.envOK xN xL).mp hn.2
    exact NatReservedOK.mono_world worldGrow (entry.natReserved ⟨n, hn.1, old⟩)
  · intro _
    have store := post.inv.toStoreInv
    rw [worldEq, env] at store
    exact ⟨G1, endCheck.en.s.native, by simpa using store⟩
  · have receipts : HolderOK inp.t inp.env endCheck.en.s.verdict_known endCheck.en.s.native := by
      intro context h n hn
      rcases verdicts n hn with ⟨present, key⟩ | ⟨present, key⟩
      · exact entry.holder context (key ▸ h) n present
      · exact entry.base context (key ▸ h) n present
    exact receipts.grow xN xL (.refl _) (.refl _) (fun _ _ h => ⟨_, h, RowKept.refl _⟩)
  · exact entry.base.grow xN xL (.refl _) (.refl _) (fun _ _ h => ⟨_, h, RowKept.refl _⟩)

private theorem computationLoopFrame {cfg : limits.Config} :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input) (checks : nbe.Store) out,
      inductive.check_computation_rules_loop iter inp cfg checks = Result.ok out →
      ∀ inp' checks', out = (.Ok (), inp', checks') → GenerationCheckInput inp checks rows →
        (∀ d ∈ sliceRest iter, d.ty.val < termLen inp.t.scope ∧
          ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
            ∀ rule ∈ rules.val, rule.rhs.val < termLen inp.t.scope) →
        inp' = { inp with t := inp'.t } ∧
          TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          VerdictsFrom checks' checks inp.base_verdicts ∧ GenerationCheckInput inp' checks' rows ∧
          (∀ d ∈ sliceRest iter, d.unsafe_ = false → SafeHeads (termCell inp.t.scope) rows d.ty ∧
            ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
              ∀ rule ∈ rules.val, SafeHeads (termCell inp.t.scope) rows rule.rhs) := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih iter inp checks out run inp' checks' eq entry hterms
  subst eq
  obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest pop
  cases remaining : sliceRest iter with
  | nil =>
    simp only [remaining, List.head?_nil] at head
    cases head
    obtain ⟨_, rest⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact ⟨rfl, .refl _, .refl _, VerdictsFrom.refl _ _, entry, fun _ h => by cases h⟩
  | cons d more =>
    simp only [remaining, List.head?_cons, List.tail_cons] at head tail
    cases head
    obtain ⟨⟨status, inp1, store1⟩, check, run⟩ := bind_eq_ok run
    cases status with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok done =>
      cases done
      obtain ⟨bound, rhs⟩ := hterms d (by rw [remaining]; exact List.mem_cons_self)
      obtain ⟨headsD, step, xn, xl, v1, entry1⟩ := computationRecursorFrame check entry bound rhs
      have keepsBound : ∀ {i : U32}, i.val < termLen inp.t.scope → i.val < termLen inp1.t.scope := by
        intro i hi
        obtain ⟨raw, den⟩ := entry.storeOK.terms.decodes i hi
        exact rawTermDenotes_lt entry1.storeOK.terms.store (den.mono xn.cells)
      obtain ⟨rest, xn', xl', v2, final, headsTail⟩ := ih iter' inp1 store1 _ run inp' checks' rfl entry1 (by
        intro row hmem
        obtain ⟨old, oldRhs⟩ := hterms row (by rw [remaining]; exact List.mem_cons_of_mem _ (tail ▸ hmem))
        exact ⟨keepsBound old, fun np ni nm nmin rules k ind kind rule mem =>
          keepsBound (oldRhs np ni nm nmin rules k ind kind rule mem)⟩)
      have sameBase : inp1.base_verdicts = inp.base_verdicts := by rw [step]
      rw [sameBase] at v2
      refine ⟨rest.trans (by rw [step]), xn.trans xn', xl.trans xl', v2.trans v1, final, fun row hmem hsafe => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact headsD hsafe
      · obtain ⟨hty', hrhs'⟩ := headsTail row (tail.symm ▸ hmem') hsafe
        exact ⟨hty'.shrink xn.cells, fun np ni nm nmin rules k ind kind rule rmem =>
          (hrhs' np ni nm nmin rules k ind kind rule rmem).shrink xn.cells⟩

theorem computationRulesFrame : ComputationRulesFrame := by
  intro cfg rows inp inp' checks checks' recs run entry hterms
  unfold inductive.check_computation_rules at run
  obtain ⟨iter, start, run⟩ := bind_eq_ok run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at start
  cases Result.ok_injective start
  obtain ⟨same, xN, xL, verdicts, final, heads⟩ := computationLoopFrame _ _ _ _ run _ _ rfl entry
    (by simpa [sliceRest] using hterms)
  exact ⟨same, final.storeOK, final.levelWF, final.instOK, xN, xL, verdicts, final,
    by simpa [sliceRest] using heads⟩


end

/-- An admissible row stays admissible over a larger term store and an environment with the same names. -/
theorem RowOK.mono {t t' : term.Terms} {ev ev' : env.Environment} {d : env.Decl} (h : RowOK t ev d)
    (hn : TermArenasExtend t.scope t'.scope) (hlw : ArenaWF t.u.levels)
    (hlw' : ArenaWF t'.u.levels) (hl : ArenaExtends t.u.levels t'.u.levels) (hnm : ev'.names = ev.names) :
    RowOK t' ev' d := by
  obtain ⟨⟨r1, hr1, h1⟩, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨⟨r1, hr1.mono hn.cells, h1⟩, fun val hints hk => ?_, fun np ni nm nmin rules k ind r hk hm => ?_,
    fun np ni ctors rec refl nst all res idx hk =>
      Nat.lt_of_lt_of_le (h4 np ni ctors rec refl nst all res idx hk) (arenaLen_le_of_extends hlw hlw' hl),
    h5, by rw [hnm]; exact h6, by rw [hnm]; exact h7, h8⟩
  · exact (h2 val hints hk).mono hn.cells
  · obtain ⟨r', hr, h0⟩ := h3 np ni nm nmin rules k ind r hk hm
    exact ⟨r', hr.mono hn.cells, h0⟩


/-- The terms read by the computation-rules checker are in range for admissible rows. -/
theorem RowOK.computationHandles {t : term.Terms} {ev : env.Environment} {d : env.Decl}
    (h : RowOK t ev d) (hw : TermStoreWF t.scope) :
    d.ty.val < termLen t.scope ∧
      ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
        ∀ rule ∈ rules.val, rule.rhs.val < termLen t.scope := by
  obtain ⟨r, hr, _⟩ := h.1
  refine ⟨rawTermDenotes_lt hw hr, ?_⟩
  intro np ni nm nmin rules k ind hk rule hm
  obtain ⟨r, hr, _⟩ := h.2.2.1 np ni nm nmin rules k ind rule hk hm
  exact rawTermDenotes_lt hw hr

theorem foldl_update_eq_of_forall_ne {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32),
      (∀ x ∈ xs, key x ≠ n) →
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = base n
  | [], _, _, _ => rfl
  | x :: xs, base, n, hne => by
    rw [List.foldl_cons, foldl_update_eq_of_forall_ne key val xs _ n (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
    exact Function.update_of_ne (Ne.symm (hne x List.mem_cons_self)) _ _

theorem foldl_update_congr :
    ∀ (ds : List env.Decl) (r r' : U32 → Option env.Decl), (∀ n, n ∉ ds.map (·.name) → r n = r' n) →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r =
        ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r'
  | [], _, _, h => funext fun n => h n List.not_mem_nil
  | d :: ds, r, r', h => by
    rw [List.foldl_cons, List.foldl_cons]
    refine foldl_update_congr ds _ _ fun n hn => ?_
    by_cases hd : n = d.name
    · subst hd; simp only [Function.update_self]
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
      exact h n (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨hd, hn⟩)

theorem clearRules_name (d : env.Decl) : (clearRules d).name = d.name := by
  unfold clearRules; split <;> rfl

/-- Installing the full rows over their rule-free ones leaves the full rows. -/
theorem foldl_update_clearRules (ds : List env.Decl) (r : U32 → Option env.Decl) :
    ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        ((ds.map clearRules).foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r) =
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r :=
  foldl_update_congr ds _ _ fun n hn => foldl_update_eq_of_forall_ne (·.name) id (ds.map clearRules) r n (by
    intro d hd hdn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
    have hxn : x.name = n := (clearRules_name x).symm.trans hdn
    exact hn (List.mem_map.mpr ⟨x, hx, hxn⟩))

/-- Native authorization reads the environment only through its declarations and name tables. -/
def AuthorizedEnvCongr : Prop :=
  ∀ (t : term.Terms) (ev ev' : env.Environment) (ctx : synthetic.Context) (n : U32),
    (∀ m, lookupDeclInMap ev'.decls m = lookupDeclInMap ev.decls m) → ev'.checking_cache = ev.checking_cache → ev'.names = ev.names →
    ev'.name_map = ev.name_map → ev'.name_keys = ev.name_keys → ev'.name_intern = ev.name_intern →
    (NativeMatch t ev' ctx n ↔ NativeMatch t ev ctx n)

end Layered.Check

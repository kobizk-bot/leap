import Layered.Check.KnownResolutions
import Layered.Check.StageTrack
import Layered.Check.HolderTransport

/-!
# Stage obligations at a captured context

A stage of an inductive block captures the context, selects its store and starts a checker there. At a capture from an input whose cache is clean, the captured context is not live, so its known constants are the ones it recorded, which resolve as the context does; a spelling it resolves names a present row, so the reserved `Nat` constructors are safe rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem known_new_nonlive {ev : env.Environment} {ctx : synthetic.Context} (hl : ctx.live = false) :
    nbe.Known.new ev ctx = Result.ok ctx.known := by
  simp [nbe.Known.new, synthetic.known, hl]

/-- Looking up the known constants succeeds when the name map answers every query. -/
theorem known_new_total {ev : env.Environment} (h : NameMapTotal ev) (ctx : synthetic.Context) :
    ∃ kn, nbe.Known.new ev ctx = Result.ok kn := by
  classical
  cases hl : ctx.live
  · exact ⟨ctx.known, known_new_nonlive hl⟩
  · have read (text : Str) :
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text =
          Result.ok (Classical.choose (h text)) := by
      unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
        env.Environment.impl.name_map
      have found := Classical.choose_spec (h text)
      unfold nameGet at found
      rw [bind_ok, found, bind_ok]
      have copied (o : Option U32) :
          core.option.OptionShared0T.copied core.marker.CopyU32 o = Result.ok o := by
        cases o <;> rfl
      exact copied _
    simp only [nbe.Known.new, synthetic.known, hl, ite_eq_left, nbe.Known.resolved, read, bind_ok]
    exact ⟨_, rfl⟩

/-- Fixed spelling resolutions of a checker agree with the view it captured. -/
def SpellingAgrees (inp : parse.Input) (ctx : synthetic.Context) : Prop :=
  ∀ text, SpellingText text → synthetic.resolve inp.env ctx text = parse.views.Input.spelling inp text

theorem PackageCapture.spelling_agrees {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    (cache : CachedContextOK entry) (names : NameMapTotal entry.env) (route : SpellingRouteTotal entry)
    {rows : U32 → Option env.Decl} (table : EnvRows entry.env rows) : SpellingAgrees entry p.ctx := by
  intro text fixed
  rw [input_context_eq p.capture]
  obtain ⟨o, ho⟩ := spelling_returns table names route fixed
  exact (cache.2.2.2 text fixed o ho).trans ho.symm

/-- A captured spelling can drop a raw LIVE slot. A positive result
still names the same raw key. -/
theorem SpellingAgrees.resolve_live {inp : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (agreement : SpellingAgrees inp ctx) (table : EnvRows inp.env rows)
    {text : Str} (fixed : SpellingText text) {result : Option U32}
    (captured : synthetic.resolve inp.env ctx text = Result.ok result) :
    result = none ∨ synthetic.resolve inp.env synthetic.Context.LIVE text = Result.ok result := by
  cases result with
  | none => exact .inl rfl
  | some key =>
    have read := (agreement text fixed).symm.trans captured
    have lookup := (spelling_positive table read).1
    exact .inr (by rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE]), lookup, bind_ok])

/-- A positive spelling in the captured context names a present row in
the actual view. -/
theorem PackageCapture.resolve_present {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    (cache : CachedContextOK entry) (names : NameMapTotal entry.env) (route : SpellingRouteTotal entry)
    {rows : U32 → Option env.Decl} (table : EnvRows entry.env rows) :
    ∀ text, SpellingText text → ∀ n, synthetic.resolve entry.env p.ctx text = Result.ok (some n) → (rows n).isSome := by
  intro text hst n hr
  rw [input_context_eq p.capture] at hr
  obtain ⟨o, ho⟩ := spelling_returns table names route hst
  have hr' := cache.2.2.2 text hst o ho
  have hone : o = some n := Result.ok_injective (hr'.symm.trans hr)
  cases hone
  exact (spelling_positive table ho).2.1

theorem spellings_val : synthetic.SPELLINGS.val = spellingStrings.map toStr := by
  unfold synthetic.SPELLINGS spellingStrings
  simp [Aeneas.Std.Array.make]

theorem spellingText_natZero : SpellingText (toStr "Nat.zero") :=
  ⟨13, by rw [spellings_val]; simp [spellingStrings]⟩

theorem spellingText_natSucc : SpellingText (toStr "Nat.succ") :=
  ⟨12, by rw [spellings_val]; simp [spellingStrings]⟩

/-- When the engine's context resolves the `Nat` constructors' spellings to present rows, they are safe
rows of the engine's world. -/
theorem natReservedOK_engine {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (hE : EnvOK en.t en.env en.context rows) (hK : KnownOK en.env en.context en.known)
    (hpres : ∀ text, SpellingText text → ∀ n, synthetic.resolve en.env en.context text = Result.ok (some n) →
      (rows n).isSome) : NatReservedOK (engineWorld en) := by
  have reserved : ∀ (k : Option U32) (text : Str) (z : U32), (k, text) ∈ knownSlots en.known →
      SpellingText text → text ∈ reservedTexts → k = some z → (engineWorld en).ReservedSafe k z := by
    intro k text z hm hst htx hk
    have hres : synthetic.resolve en.env en.context text = Result.ok (some z) := by rw [← hk]; exact hK k text hm
    have hp := hpres text hst z hres
    cases hrz : rows z with
    | none => rw [hrz] at hp; cases hp
    | some d =>
      have hname := hE.reservedNamed text z htx hres
      obtain ⟨hu, hpa⟩ := hE.reservedSafe z d text hrz hname htx
      exact ⟨hk, declInfo d, by rw [engineWorld_decl_rows hE.table, hrz]; rfl, hu, hpa⟩
  exact ⟨fun z hz => reserved en.known.nat_zero (toStr "Nat.zero") z (by simp [knownSlots]) spellingText_natZero
      (by simp [reservedTexts]) hz,
    fun s hs => reserved en.known.nat_succ (toStr "Nat.succ") s (by simp [knownSlots]) spellingText_natSucc
      (by simp [reservedTexts]) hs⟩

theorem source_ne_self (a : U64 × Option U32 × U64) :
    TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne core.cmp.PartialEqU64
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU32) core.cmp.PartialEqU64 a a =
      Result.ok false := by
  obtain ⟨i, o, j⟩ := a
  cases o <;> simp [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne, core.cmp.impls.PartialEqU64.ne,
    core.cmp.PartialEq.ne.default, core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2,
    core.cmp.impls.PartialEqU32.eq, bind_ok]

theorem rowsKept_refl (ev : env.Environment) : RowsKept ev ev := fun _ d h => ⟨d, h, RowKept.refl d⟩

theorem PackageCapture.live {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks) (cache : CachedContextOK entry) :
    p.ctx.live = false := by
  have hctx := input_context_eq p.capture
  rw [hctx]
  exact cache.2.1

theorem PackageCapture.knownNew {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks) (cache : CachedContextOK entry) :
    nbe.Known.new entry.env p.ctx = Result.ok p.ctx.known :=
  known_new_nonlive (p.live cache)

theorem PackageCapture.resolutions {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    (cache : KnownResolutions entry.env entry.context entry.context.known) :
    KnownResolutions entry.env p.ctx p.ctx.known  := by
  rw [input_context_eq p.capture]
  exact cache

theorem PackageCapture.knownOK {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    (cache : KnownResolutions entry.env entry.context entry.context.known) :
    KnownOK entry.env p.ctx p.ctx.known :=
  (p.resolutions cache).knownOK

/-- The verdict map of the previous checker is justified at a stage checker when the stage context's
known constants are its key. -/
theorem PackageCapture.nativeOld {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks) {ck : check.Checker}
    {s : nbe.Store} (cache : KnownResolutions entry.env entry.context entry.context.known)
    (holder : HolderOK entry.t entry.env s.verdict_known s.native)
    (ht : ck.en.t = entry.t) (he : ck.en.env = entry.env) (hc : ck.en.context = p.ctx) :
    synthetic.Context.impl.known p.ctx = Result.ok s.verdict_known → NativeOK (engineWorld ck.en) ⟨s, entry.env⟩ := by
  intro hk
  rw [p.ctx_eq] at hk hc
  unfold synthetic.Context.impl.known at hk
  obtain ⟨_, _, hk⟩ := bind_eq_ok hk
  have valid : VerdictsOK ck.en.t ck.en.env ck.en.context s.native := by
    rw [ht, he, hc]
    exact holder entry.context ((Result.ok_injective hk) ▸ cache.headsAt)
  exact valid.nativeOK_for

/-- A continuing checker over a store whose key is the context's known constants keeps its verdict map. -/
theorem checker_continuing_store {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    (h : check.Checker.continuing cfg t ev ctx s params unsafe_ locals lbs = Result.ok ck)
    (hk : nbe.Known.new ev ctx = Result.ok s.verdict_known) :
    ck.en.s.native = s.native ∧ ck.en.s.verdict_known = s.verdict_known := by
  unfold check.Checker.continuing at h
  obtain ⟨e, hnew, h⟩ := bind_eq_ok h
  obtain ⟨e1, hil, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Engine.initialize_locals at hil
  obtain ⟨b, -, hil⟩ := bind_eq_ok hil
  obtain ⟨_, -, hil⟩ := bind_eq_ok hil
  cases Result.ok_injective hil
  obtain ⟨-, -, -, hkn, -, -, -, -, hvk, hkeep, -⟩ := engine_new_fields hnew
  have hkk : e.known = s.verdict_known := Result.ok_injective (hkn.symm.trans hk)
  exact ⟨hkeep hkk.symm, hvk.trans hkk⟩

theorem declsKept_of_rows {ev ev' : env.Environment} {rows rows' : U32 → Option env.Decl} (h : EnvRows ev rows)
    (h' : EnvRows ev' rows') (hsub : ∀ m d, rows m = some d → rows' m = some d) :
    ∀ m d, lookupDeclInMap ev.decls m = Result.ok (some d) → lookupDeclInMap ev'.decls m = Result.ok (some d) := fun m d hd => by
  rw [h'.map, hsub m d (Result.ok_injective ((h.map m).symm.trans hd))]

theorem rowsKept_of_rows {ev ev' : env.Environment} {rows rows' : U32 → Option env.Decl} (h : EnvRows ev rows)
    (h' : EnvRows ev' rows') (hsub : ∀ m d, rows m = some d → rows' m = some d) : RowsKept ev ev' :=
  fun m d hd => ⟨d, declsKept_of_rows h h' hsub m d hd, RowKept.refl d⟩

end Layered.Check

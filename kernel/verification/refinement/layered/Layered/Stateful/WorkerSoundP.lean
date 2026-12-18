import Model.ProofParts
import Layered.Stateful.Flush
import Layered.Stateful.HostBridge
import Layered.Check.VerifierNatRows
import Layered.Check.RowNodesCongr
import Layered.Stateful.Native.Sound

/-!
# Worker Declaration-Certificate Soundness (`WorkerSoundP`)

Connects a worker `DeclDerivesCert` on `staticWorld s.t ev job.context job.context.known`
(for a queued safe declaration job) to `Model.Checks e.spelled (k.entries.take idx) e.decl e.rows`
via `HostBridge.constCheckEv_of_derives` and the masked `Native.nativeMatch_verifiedClosed`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Metalean CategoryTheory
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Leap.EndStatement
open Layered.Terms Layered.Check Layered.Sim Layered.Session Layered.Nbe Layered.Nbe.Physical
open Layered.Nbe.Sound Layered.Stateful.HostBridge Layered.Stateful.Native
open Model.Native

namespace Layered.Stateful.WorkerSoundP

open scoped Model.ProofParts

/-! ### 1. Name decoding, spelling context, and cone membership helpers -/

private noncomputable def workerDecodeName (s : parse.Input) (h : U32) : Option Model.Name := by
  classical
  exact if p : ∃ nm, DenotesName s h nm then some p.choose else none

private theorem workerDecodeName_of {s : parse.Input} {h : U32} {nm : Model.Name}
    (den : DenotesName s h nm) : workerDecodeName s h = some nm := by
  classical
  unfold workerDecodeName
  have hex : ∃ m, DenotesName s h m := ⟨nm, den⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg some (DenotesName.functional hex.choose_spec den)

private theorem workerDecodeName_denotes {s : parse.Input} {h : U32} {nm : Model.Name}
    (read : workerDecodeName s h = some nm) : DenotesName s h nm := by
  classical
  unfold workerDecodeName at read
  split at read
  · rename_i hex
    cases Option.some.inj read
    exact hex.choose_spec
  · cases read

private theorem workerDecodeName_inj {s : parse.Input} (keys : NameKeysOK s.env) :
    ∀ h₁ h₂ nm, workerDecodeName s h₁ = some nm → workerDecodeName s h₂ = some nm → h₁ = h₂ :=
  fun _ _ _ h₁ h₂ => DenotesName.inj keys (workerDecodeName_denotes h₁) (workerDecodeName_denotes h₂)

private theorem workerSpellingBytes {nm : Model.Name} (fixed : nm ∈ fixedSpellings) :
    bv (toStr (nm.toStringWithSep "." false)) = joinBytes nm := by
  have short : ∀ n ∈ fixedSpellings, (joinBytes n).length ≤ 1000 := by decide
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  have bytes := plain_text_bytes plain nonempty
  have len : (nm.toStringWithSep "." false).length ≤ 1000 := by
    have eq := congrArg List.length bytes
    rw [List.length_map, String.length_toList] at eq
    rw [eq]
    exact short nm fixed
  have ascii : ∀ c ∈ (nm.toStringWithSep "." false).toList, c.toNat < 128 := fun c hc =>
    joinBytes_lt plain _ (bytes ▸ List.mem_map_of_mem (f := Char.toNat) hc)
  unfold bv
  rw [toStr_ascii (lit_fits _ len) ascii, bytes]

private theorem workerFixed_spellingText {nm : Model.Name} (fixed : nm ∈ fixedSpellings) :
    SpellingText (toStr (nm.toStringWithSep "." false)) := by
  have hperm : ((Leap.EndStatement.fixedSpellings).map fun k => toStr (k.toStringWithSep "." false)).Perm
      synthetic.SPELLINGS.val := by
    change (((Leap.EndStatement.fixedSpellings).map fun k => k.toStringWithSep "." false).map toStr).Perm _
    rw [spellings_val]
    exact List.Perm.map toStr (by decide)
  exact List.mem_iff_getElem?.mp (hperm.mem_iff.mp (List.mem_map_of_mem fixed))

private theorem workerDenotes_nameCell {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32} (den : DenotesName s h nm) :
    arenaCell s.env.names h.val = some (toStr (nm.toStringWithSep "." false)) := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  obtain ⟨q, cell, bytes⟩ := denotes_display keys.tables den plain nonempty
  have text : q = toStr (nm.toStringWithSep "." false) := by
    apply Slice.ext
    exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab)
      (bytes.trans (workerSpellingBytes fixed).symm)
  exact text ▸ cell

private theorem workerSpellingDenotes_of_cell {s : parse.Input} (keys : NameKeysOK s.env)
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {h : U32}
    (cell : arenaCell s.env.names h.val = some (toStr (nm.toStringWithSep "." false))) :
    DenotesName s h nm := by
  obtain ⟨plain, nonempty⟩ := fixed_plain nm fixed
  exact display_denotes keys.tables plain nonempty cell (workerSpellingBytes fixed)

private noncomputable def workerResolve (ev : env.Environment) (ctx : synthetic.Context)
    (nm : Model.Name) : Option U32 := by
  classical
  exact if nm ∈ fixedSpellings then
    if h : ∃ o, synthetic.resolve ev ctx (toStr (nm.toStringWithSep "." false)) = .ok o
    then h.choose else none
  else none

private theorem workerResolve_some {ev : env.Environment} {ctx : synthetic.Context}
    {nm : Model.Name} {h : U32} (read : workerResolve ev ctx nm = some h) :
    nm ∈ fixedSpellings ∧ synthetic.resolve ev ctx (toStr (nm.toStringWithSep "." false)) = .ok (some h) := by
  classical
  unfold workerResolve at read
  split at read
  · rename_i fixed
    split at read
    · rename_i hex
      exact ⟨fixed, hex.choose_spec.trans (congrArg Result.ok read)⟩
    · cases read
  · cases read

private theorem workerResolve_eq {ev : env.Environment} {ctx : synthetic.Context}
    {nm : Model.Name} (fixed : nm ∈ fixedSpellings) {o : Option U32}
    (read : synthetic.resolve ev ctx (toStr (nm.toStringWithSep "." false)) = .ok o) :
    workerResolve ev ctx nm = o := by
  classical
  unfold workerResolve
  simp only [fixed, ↓reduceIte]
  split
  · rename_i hex
    exact Result.ok_injective (hex.choose_spec.symm.trans read)
  · rename_i missing
    exact (missing ⟨o, read⟩).elim

private noncomputable def workerGen (s : parse.Input) (keys : NameKeysOK s.env)
    (ctx : synthetic.Context)
    (spec : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env ctx text = Result.ok (some h) →
        ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text) :
    GenContextC where
  resolve := workerResolve s.env ctx
  domainOnly _ missing := by classical simp [workerResolve, missing]
  injective a b h ra rb := by
    obtain ⟨fa, ha⟩ := workerResolve_some ra
    obtain ⟨fb, hb⟩ := workerResolve_some rb
    obtain ⟨_, _, ca⟩ := spec _ (workerFixed_spellingText fa) h ha
    obtain ⟨_, _, cb⟩ := spec _ (workerFixed_spellingText fb) h hb
    exact (workerSpellingDenotes_of_cell keys fa ca).functional
      (workerSpellingDenotes_of_cell keys fb cb)

private theorem workerGen_known {s : parse.Input} (keys : NameKeysOK s.env)
    {ctx : synthetic.Context} {W : Layered.Nbe.World}
    (spec : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env ctx text = Result.ok (some h) →
        ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text)
    (known : KnownResolutions s.env ctx W.known) :
    GenKnownMatch W (workerGen s keys ctx spec) := by
  have atSlot (i : Nat) (nm : Model.Name) (v : Option U32) (fixed : nm ∈ fixedSpellings)
      (ht : (knownTexts.map toStr)[i]? = some (toStr (nm.toStringWithSep "." false)))
      (hv : (knownOptions W.known)[i]? = some v) :
      v = (workerGen s keys ctx spec).resolve nm :=
    (workerResolve_eq fixed (known i _ _ ht hv)).symm
  exact ⟨atSlot 0 _ _ (by decide) rfl rfl, atSlot 1 _ _ (by decide) rfl rfl,
    atSlot 2 _ _ (by decide) rfl rfl, atSlot 3 _ _ (by decide) rfl rfl,
    atSlot 4 _ _ (by decide) rfl rfl, atSlot 5 _ _ (by decide) rfl rfl,
    atSlot 6 _ _ (by decide) rfl rfl, atSlot 7 _ _ (by decide) rfl rfl,
    atSlot 8 _ _ (by decide) rfl rfl, atSlot 9 _ _ (by decide) rfl rfl,
    atSlot 10 _ _ (by decide) rfl rfl, atSlot 11 _ _ (by decide) rfl rfl,
    atSlot 12 _ _ (by decide) rfl rfl, atSlot 13 _ _ (by decide) rfl rfl⟩

/-- A cached context presents the known slots and the names of positive spelling lookups
through one injective resolution map. -/
theorem worker_spelling_context {s : parse.Input} {ctx : synthetic.Context} {W : Layered.Nbe.World}
    (keys : NameKeysOK s.env) (known : KnownResolutions s.env ctx W.known)
    (spec : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env ctx text = .ok (some h) →
        ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text) :
    ∃ gen : GenContextC, GenKnownMatch W gen ∧ ∀ nm ∈ fixedSpellings, ∀ h,
      gen.resolve nm = some h ↔ ∃ text, SpellingText text ∧
        synthetic.resolve s.env ctx text = .ok (some h) ∧ DenotesName s h nm := by
  refine ⟨workerGen s keys ctx spec, workerGen_known keys spec known, ?_⟩
  intro nm fixed h
  constructor
  · intro hit
    have read := (workerResolve_some hit).2
    have text := workerFixed_spellingText fixed
    obtain ⟨_, _, cell⟩ := spec _ text _ read
    exact ⟨_, text, read, workerSpellingDenotes_of_cell keys fixed cell⟩
  · rintro ⟨text, fixedText, read, den⟩
    obtain ⟨_, _, cell⟩ := spec _ fixedText _ read
    obtain rfl := Option.some.inj (cell.symm.trans (workerDenotes_nameCell keys fixed den))
    exact workerResolve_eq fixed read

private theorem inv_allRows_nodup {k : Model.K} (hinv : Model.Inv k) :
    ((Model.allRows k.entries).map (·.name)).Nodup :=
  Model.Inv.allRows_names_nodup
    ⟨hinv.rows, hinv.checks, hinv.spelled, hinv.refsInCone, ⟨List.Pairwise.nil, fun _ h => by cases h⟩⟩

private theorem inv_row_eq_of_name {k : Model.K} (hinv : Model.Inv k)
    {r₁ r₂ : Model.Row} (h₁ : r₁ ∈ Model.allRows k.entries) (h₂ : r₂ ∈ Model.allRows k.entries)
    (hname : r₁.name = r₂.name) : r₁ = r₂ := by
  have hnd := inv_allRows_nodup hinv
  have hgo : ∀ {l : List Model.Row}, (l.map (·.name)).Nodup →
      ∀ {a b}, a ∈ l → b ∈ l → a.name = b.name → a = b := by
    intro l
    induction l with
    | nil => intro _ _ _ ha; cases ha
    | cons x xs ih =>
      intro hnd a b ha hb heq
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (List.mem_map.mpr ⟨b, hb', heq.symm⟩)).elim
      · exact (hnd.1 (List.mem_map.mpr ⟨a, ha', heq⟩)).elim
      · exact ih hnd.2 ha' hb' heq
  exact hgo hnd h₁ h₂ hname

private theorem allRows_take_subset {es : List Model.Entry} {idx : Nat} :
    ∀ {r}, r ∈ Model.allRows (es.take idx) → r ∈ Model.allRows es := by
  intro r hr
  simp only [Model.allRows, List.mem_flatMap] at hr ⊢
  obtain ⟨e, he, hre⟩ := hr
  exact ⟨e, List.mem_of_mem_take he, hre⟩

private theorem logical_subset_allRows {es : List Model.Entry} :
    ∀ {r}, r ∈ Model.logical es → r ∈ Model.allRows es :=
  fun hr => (List.mem_filter.mp hr).1

/-! ### 2. Term/level/row coupling and `staticWorld` helpers -/

private theorem staticWorld_decl_some {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (table : EnvRows ev rows) {n : U32} {d : DeclInfo}
    (h : (staticWorld t ev ctx kn).decl n = some d) :
    ∃ raw, rows n = some raw ∧ d = declInfo raw := by
  rw [staticWorld_decl_rows table n] at h
  cases hr : rows n with
  | none => simp [hr] at h
  | some raw =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨raw, rfl, h.symm⟩

private theorem workerLevelTree {s : parse.Input} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {l : U32} {u : Model.ULevel}
    (h : DenotesLevel s l u) :
    PhysLevelTree (srcLevelsOfWorld (staticWorld s.t ev ctx kn)) (workerDecodeName s) l u := by
  have cell {p : U32} {raw : level_ast.Univ} (hc : arenaCell s.t.u.levels p.val = some raw) :
      srcLevelsOfWorld (staticWorld s.t ev ctx kn) p.val = some raw :=
    (srcLevelsOfWorld_u32 _ _).trans hc
  induction h with
  | zero hc => exact .zero (cell hc)
  | param hc hn => exact .param (cell hc) (workerDecodeName_of hn)
  | succ hc _ ih => exact .succ (cell hc) ih
  | max hc _ _ ih1 ih2 => exact .max (cell hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (cell hc) ih1 ih2

private theorem workerTermTree {s : parse.Input} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {e : U32} {tm : Model.Term}
    (h : DenotesTerm s e tm) :
    PhysTermTree (nodesOfWorld (staticWorld s.t ev ctx kn))
      (srcLevelsOfWorld (staticWorld s.t ev ctx kn)) (workerDecodeName s) e tm := by
  have cell {p : U32} {raw : expr_ast.Node} (hc : termCell s.t.scope p.val = some raw) :
      nodesOfWorld (staticWorld s.t ev ctx kn) p.val = some raw :=
    (nodesOfWorld_u32 _ _).trans hc
  induction h with
  | bound hc => exact .bound (cell hc)
  | free hc => exact .free (cell hc)
  | sort hc hl => exact .sort (cell hc) (workerLevelTree hl)
  | const hc hn hls =>
    exact .const (cell hc) (workerDecodeName_of hn) (hls.imp fun _ _ h => workerLevelTree h)
  | app hc _ _ ih1 ih2 => exact .app (cell hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (cell hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (cell hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (cell hc) ih1 ih2 ih3
  | proj hc hn _ ih => exact .proj (cell hc) (workerDecodeName_of hn) ih
  | natLit hc => exact .natLit (cell hc)
  | strLit hc => exact .strLit (cell hc)

private theorem workerRowCoupled {s : parse.Input} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {raw : env.Decl} {r : Model.Row}
    (den : DenotesRow s raw r) :
    PhysRowCoupled (nodesOfWorld (staticWorld s.t ev ctx kn))
      (srcLevelsOfWorld (staticWorld s.t ev ctx kn)) (workerDecodeName s) (declInfo raw) r := by
  have kind := den.kind
  have params := den.params.imp fun _ _ h => workerDecodeName_of h
  have ty := workerTermTree (ev := ev) (ctx := ctx) (kn := kn) den.type
  have hu := den.unsafeEq
  have hp := den.partialEq
  cases rawKind : raw.kind <;> cases modelKind : r.kind <;>
    rw [rawKind, modelKind] at kind <;> simp only [DenotesKind] at kind
  all_goals
    refine ⟨params, ty, hu, hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      try (simp only [declInfo, rawKind, modelKind, reduceCtorEq, iff_self, false_implies, implies_true]; done)
  case Definition.definition.refine_3 =>
    intro v h eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, _, modelKind, workerTermTree kind.1⟩
  case Definition.definition.refine_4 =>
    intro v h eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, rawKind, workerTermTree kind.1⟩
  case Inductive.former.refine_5 =>
    intro np ni ctors rec refl nst as_ res idx eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hCs, hRec, hRefl, hNst, hAs, hRes, hIdx⟩ := kind
    refine ⟨_, _, _, _, ?_, hCs.imp (fun _ _ h => workerDecodeName_of h),
      hAs.imp (fun _ _ h => workerDecodeName_of h), workerLevelTree hRes, workerLevelTree hIdx⟩
    simpa only [hNp, hNi, hRec, hRefl, hNst] using modelKind
  case Constructor.ctor.refine_6 =>
    intro ind np nf eq
    simp only [declInfo, rawKind] at eq
    cases eq
    exact ⟨_, by simpa only [kind.2.1, kind.2.2] using modelKind, workerDecodeName_of kind.1⟩
  case Constructor.ctor.refine_7 =>
    intro ind np nf eq
    rw [modelKind] at eq
    cases eq
    exact ⟨_, _, _, rawKind, workerDecodeName_of kind.1, kind.2⟩
  case Recursor.recursor.refine_8 =>
    intro np ni nm nmin rules k ind eq
    simp only [declInfo, rawKind] at eq
    cases eq
    obtain ⟨hNp, hNi, hNm, hNmin, hRules, hK, hInd⟩ := kind
    refine ⟨_, _, ?_, workerDecodeName_of hInd, hRules.imp fun _ _ h =>
      ⟨workerDecodeName_of h.1, h.2.1, workerTermTree h.2.2⟩⟩
    simpa only [hNp, hNi, hNm, hNmin, hK] using modelKind
  case Quot.quotient.refine_9 =>
    intro str eq
    simp only [declInfo, rawKind] at eq
    cases eq
    refine ⟨_, _, _, modelKind, ?_⟩
    unfold quotKindOfStr? at kind
    split at kind <;> cases kind <;> simp

private theorem workerLevelsAgree {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {l : U32} {u : Layered.Nbe.Lvl}
    (read : (staticWorld t ev ctx kn).level l = some u) :
    Layered.Nbe.RawUnivEval (srcLevelsOfWorld (staticWorld t ev ctx kn)) l u := by
  classical
  have cell {p : U32} {raw : level_ast.Univ} (hit : arenaCell t.u.levels p.val = some raw) :
      srcLevelsOfWorld (staticWorld t ev ctx kn) p.val = some raw := (srcLevelsOfWorld_u32 _ _).trans hit
  unfold staticWorld at read
  dsimp only at read
  split at read
  · rename_i hex
    cases Option.some.inj read
    have go : ∀ {p v},
        LvlEval (arenaCell t.u.levels) p v →
          Layered.Nbe.RawUnivEval (srcLevelsOfWorld (staticWorld t ev ctx kn)) p v := by
      intro p v h
      induction h with
      | zero h => exact .zero (cell h)
      | param h => exact .param (cell h)
      | succ h _ ih => exact .succ (cell h) ih
      | max h _ _ ih1 ih2 => exact .max (cell h) ih1 ih2
      | imax h _ _ ih1 ih2 => exact .imax (cell h) ih1 ih2
    exact go hex.choose_spec
  · cases read

private theorem workerLevelParams {ps : List Lean.Name} {u : Model.ULevel} {lv : Level ps.length}
    (read : Model.ULevel.Denotes ps u lv) : u.ParamsIn ps := by
  induction read with
  | zero => trivial
  | param i => exact List.getElem_mem i.isLt
  | succ _ ih => exact ih
  | max _ _ ih1 ih2 | imax _ _ ih1 ih2 => exact ⟨ih1, ih2⟩

private theorem workerReadLevels {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {R : HeadRuleSet ζ} {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n}
    (read : Model.Reads E R ρ ps hnd Ξ φ t e) : t.LevelsIn ps := by
  induction read with
  | bound _ | free _ | natLit _ | strLit _ => trivial
  | sort hl => exact workerLevelParams hl
  | const hls hhead =>
    clear hhead
    intro l mem
    induction hls with
    | nil => cases mem
    | cons h _ ih =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact workerLevelParams h
      · exact ih mem
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem term_levelsIn_of_rename {ν : Model.Renaming} {ps : List Model.Name} :
    ∀ (t : Model.Term), (t.rename ν).LevelsIn ps → t.LevelsIn ps := by
  intro t
  induction t with
  | bound _ | free _ | natLit _ | strLit _ => intro _; trivial
  | sort _ | const _ _ => intro h; exact h
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    rintro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    rintro ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro h; exact ih h

/-- Reading a renamed term bounds the universe parameters of its source. -/
theorem workerReadLevelsOfRename {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {R : HeadRuleSet ζ} {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {ν : Model.Renaming} {t : Model.Term} {e : Expr ζ ps.length n}
    (read : Model.Reads E R ρ ps hnd Ξ φ (t.rename ν) e) : t.LevelsIn ps :=
  term_levelsIn_of_rename _ (workerReadLevels read)

/-- A hosted row uses only its declared universe parameters. -/
theorem workerRowLevels {P : Model.Pred} {ν : Model.Renaming} {r : Model.Row}
    (row : r.rename ν ∈ P.rows) :
    r.type.LevelsIn r.params ∧
      (∀ v hs, r.kind = .definition v hs → v.LevelsIn r.params) ∧
      (∀ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind →
        ∀ rl ∈ rules, rl.rhs.LevelsIn r.params) := by
  obtain ⟨_, _, _, _, _, ty, _, _, _, defn, _, _, recur, _⟩ := P.denotes.reads (r.rename ν) row
  refine ⟨workerReadLevelsOfRename ty, ?_, ?_⟩
  · intro v hs kind
    obtain ⟨hu, hp⟩ := P.denotes.safe (r.rename ν) row
    obtain ⟨_, read, _⟩ := defn (v.rename ν) hs (by simp [Model.Row.rename, Model.Kind.rename, kind]) hu hp
    exact workerReadLevelsOfRename read
  · intro np ni nm nmin rules k ind kind rule mem
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, reads⟩ :=
      recur np ni nm nmin (rules.map (·.rename ν)) k (ν.f ind)
        (by simp [Model.Row.rename, Model.Kind.rename, kind])
    obtain ⟨_, _, _, _, read, _⟩ := reads (rule.rename ν) (List.mem_map.mpr ⟨rule, mem, rfl⟩)
    exact workerReadLevelsOfRename read

theorem workerTree_hasStr {nodes : Nat → Option expr_ast.Node}
    {srcLevels : Nat → Option level_ast.Univ} {decodeName : U32 → Option Model.Name}
    {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t) :
    Layered.Check.CTermHasStr (fun u => nodes u.val) e → Model.TermHasStrTree t := by
  have eqNode {u : U32} {a b : expr_ast.Node} (h1 : nodes u.val = some a) (h2 : nodes u.val = some b) : a = b :=
    Option.some.inj (h1.symm.trans h2)
  induction ht with
  | strLit _ => intro _; trivial
  | bound h | free h | sort h _ | const h _ _ | natLit h =>
    intro hs; cases hs <;> exact absurd (eqNode h ‹_›) (by simp)
  | app h _ _ ihf iha =>
    intro hs; simp only [Model.TermHasStrTree]
    cases hs with
    | appL h' s => cases eqNode h h'; exact .inl (ihf s)
    | appR h' s => cases eqNode h h'; exact .inr (iha s)
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | lam h _ _ ihd ihb =>
    intro hs; simp only [Model.TermHasStrTree]
    cases hs with
    | lamDom h' s => cases eqNode h h'; exact .inl (ihd s)
    | lamBody h' s => cases eqNode h h'; exact .inr (ihb s)
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | pi h _ _ ihd ihb =>
    intro hs; simp only [Model.TermHasStrTree]
    cases hs with
    | piDom h' s => cases eqNode h h'; exact .inl (ihd s)
    | piBody h' s => cases eqNode h h'; exact .inr (ihb s)
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | letE h _ _ _ iht ihv ihb =>
    intro hs; simp only [Model.TermHasStrTree]
    cases hs with
    | letTy h' s => cases eqNode h h'; exact .inl (iht s)
    | letVal h' s => cases eqNode h h'; exact .inr (.inl (ihv s))
    | letBody h' s => cases eqNode h h'; exact .inr (.inr (ihb s))
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | proj h _ _ ihs =>
    intro hs; simp only [Model.TermHasStrTree]
    cases hs with
    | projRecv h' s => cases eqNode h h'; exact ihs s
    | _ => exact absurd (eqNode h ‹_›) (by simp)

private theorem workerTree_hasNat {nodes : Nat → Option expr_ast.Node}
    {srcLevels : Nat → Option level_ast.Univ} {decodeName : U32 → Option Model.Name}
    {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t) :
    Layered.Check.CTermHasNat (fun u => nodes u.val) e → Model.TermHasNatTree t := by
  have eqNode {u : U32} {a b : expr_ast.Node} (h1 : nodes u.val = some a) (h2 : nodes u.val = some b) : a = b :=
    Option.some.inj (h1.symm.trans h2)
  induction ht with
  | natLit _ => intro _; trivial
  | bound h | free h | sort h _ | const h _ _ | strLit h =>
    intro hs; cases hs <;> exact absurd (eqNode h ‹_›) (by simp)
  | app h _ _ ihf iha =>
    intro hs; simp only [Model.TermHasNatTree]
    cases hs with
    | appL h' s => cases eqNode h h'; exact .inl (ihf s)
    | appR h' s => cases eqNode h h'; exact .inr (iha s)
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | lam h _ _ ihd ihb =>
    intro hs; simp only [Model.TermHasNatTree]
    cases hs with
    | lamDom h' s => cases eqNode h h'; exact .inl (ihd s)
    | lamBody h' s => cases eqNode h h'; exact .inr (ihb s)
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | pi h _ _ ihd ihb =>
    intro hs; simp only [Model.TermHasNatTree]
    cases hs with
    | piDom h' s => cases eqNode h h'; exact .inl (ihd s)
    | piBody h' s => cases eqNode h h'; exact .inr (ihb s)
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | letE h _ _ _ iht ihv ihb =>
    intro hs; simp only [Model.TermHasNatTree]
    cases hs with
    | letTy h' s => cases eqNode h h'; exact .inl (iht s)
    | letVal h' s => cases eqNode h h'; exact .inr (.inl (ihv s))
    | letBody h' s => cases eqNode h h'; exact .inr (.inr (ihb s))
    | _ => exact absurd (eqNode h ‹_›) (by simp)
  | proj h _ _ ihs =>
    intro hs; simp only [Model.TermHasNatTree]
    cases hs with
    | projRecv h' s => cases eqNode h h'; exact ihs s
    | _ => exact absurd (eqNode h ‹_›) (by simp)

/-- A string occurrence in a model row witnesses a string literal in its syntax tree. -/
theorem rowHasStrTree_of_rowHasString {text : String} {r : Model.Row}
    (h : RowHasString text r) : Model.RowHasStrTree r := by
  have go : ∀ (t : Model.Term), TermHasString text t → Model.TermHasStrTree t := by
    intro t
    induction t with
    | strLit _ => intro _; trivial
    | app _ _ ihf iha =>
      rintro (hf | ha)
      · exact .inl (ihf hf)
      · exact .inr (iha ha)
    | lam _ _ ihd ihb | pi _ _ ihd ihb =>
      rintro (hd | hb)
      · exact .inl (ihd hd)
      · exact .inr (ihb hb)
    | letE _ _ _ iht ihv ihb =>
      rintro (ht | hv | hb)
      · exact .inl (iht ht)
      · exact .inr (.inl (ihv hv))
      · exact .inr (.inr (ihb hb))
    | proj _ _ _ ihs => intro hs; exact ihs hs
    | _ => intro h; exact h.elim
  rcases h with hty | hkind
  · exact .inl (go _ hty)
  · right
    cases hk : r.kind with
    | definition v hints =>
      rw [hk] at hkind
      exact go _ hkind
    | recursor np ni nm nmin rules k ind =>
      rw [hk] at hkind
      obtain ⟨rl, hmem, hs⟩ := hkind
      exact ⟨rl, hmem, go _ hs⟩
    | _ =>
      rw [hk] at hkind
      exact hkind.elim

private theorem fixedOfNatLit {sp : Model.Name} (h : sp ∈ Model.natLitNames) :
    sp ∈ fixedSpellings ∧ sp ∈ Model.fixedNames := by
  simp only [Model.natLitNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem fixedOfStrLit {sp : Model.Name} (h : sp ∈ Model.strLitNames) :
    sp ∈ fixedSpellings ∧ sp ∈ Model.fixedNames := by
  simp only [Model.strLitNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

private theorem natLitNames_eq : natLitNames = Model.natLitNames := rfl
private theorem strLitNames_eq : strLitNames = Model.strLitNames := rfl

/-! ### 3. Snapshot environment transport and native-op spelling helpers -/

private theorem snapshot_resolve_eq {ev ev₀ : env.Environment}
    (snap : EnvSnapshotOf ev ev₀) (ctx : synthetic.Context) (text : Str) :
    synthetic.resolve ev ctx text = synthetic.resolve ev₀ ctx text := by
  unfold synthetic.resolve
  split
  · unfold env.Environment.impl.name_map
    rw [snap.2.1]
  · rfl

private theorem snapshot_envOK {t : term.Terms} {ev ev₀ : env.Environment}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev₀ ctx rows) (hrows : EnvRows ev rows)
    (snap : EnvSnapshotOf ev ev₀) (hkeys : FlushNameKeysOK ev) :
    EnvOK t ev ctx rows where
  table := hrows
  tyClosed := hE.tyClosed
  valueClosed := hE.valueClosed
  rhsClosed := hE.rhsClosed
  resLevel := hE.resLevel
  ctorFields := hE.ctorFields
  reservedSafe := fun n d text hr hc hmem =>
    hE.reservedSafe n d text hr ((congrFun (arenaCell_agree hE.namesWF hkeys.tables.1 snap.2.2.1) n.val).symm.trans hc) hmem
  reservedNamed := fun text n hmem hres =>
    (congrFun (arenaCell_agree hE.namesWF hkeys.tables.1 snap.2.2.1) n.val).trans
      (hE.reservedNamed text n hmem ((snapshot_resolve_eq snap ctx text).symm.trans hres))
  rowsNamed := fun n d hr => by
    have hlen : arenaLen ev.names = arenaLen ev₀.names := by
      rw [← arenaVals_length hkeys.tables.1, ← arenaVals_length hE.namesWF, snap.2.2.1]
    rw [hlen]; exact hE.rowsNamed n d hr
  namesWF := hkeys.tables.1
  declsFlat := fun fm hfm => hE.declsFlat fm (snap.1 ▸ hfm)
  nameMapFlat := fun fm hfm => hE.nameMapFlat fm (snap.2.1 ▸ hfm)
  quotKind := hE.quotKind

private theorem snapshot_knownResolutions {ev ev₀ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (snap : EnvSnapshotOf ev ev₀) (h : KnownResolutions ev₀ ctx kn) :
    KnownResolutions ev ctx kn :=
  fun i text o ht ho => (snapshot_resolve_eq snap ctx text).trans (h i text o ht ho)

private theorem workerNatFreeEq {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (table : EnvRows ev rows) :
    natFreeWorld t ev kn = { staticWorld t ev ctx kn with authorized := fun _ => False } := by
  have decl (n : U32) (d : env.Decl) :
      env.Environment.get ev n = Result.ok (.Ok d) ↔ ev.get_opt n = Result.ok (some d) := by
    rw [env_get_rows table n d, env_get_opt_rows table n]
    constructor
    · intro h; rw [h]
    · intro h; exact Result.ok_injective h
  have nameCell (n : U32) (s : Str) :
      (do
        let a ← env.Environment.impl.names ev
        let i ← lift (UScalar.cast .Usize n)
        let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
          alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
        Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s ↔ arenaCell ev.names n.val = some s := by
    unfold env.Environment.impl.names
    simp only [bind_ok, lift, alloc.sync.Arc.deref]
    constructor
    · intro h
      obtain ⟨nm, read, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      simpa only [cast_usize_val] using arenaCell_of_index (α := alloc.sync.Arc Str) read
    · intro h
      have read := Terms.arena_index_of_cell (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
      change (do
        let a ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record
          ev.names (UScalar.cast .Usize n)
        Result.ok a) = Result.ok s
      rw [read, bind_ok]
  unfold natFreeWorld staticWorld
  congr 1
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · have eq := Result.ok_injective (((decl n _).mp left.choose_spec).symm.trans right.choose_spec)
      exact congrArg (fun d => some (declInfo d)) (Option.some.inj eq)
    · exact (right ⟨_, (decl n _).mp left.choose_spec⟩).elim
    · exact (left ⟨_, (decl n _).mpr right.choose_spec⟩).elim
    · rfl
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · obtain ⟨sl, readl, opl⟩ := left.choose_spec
      obtain ⟨sr, readr, opr⟩ := right.choose_spec
      have eq := Result.ok_injective (((nameCell n _).mpr readl).symm.trans readr)
      cases eq
      exact congrArg some (Option.some.inj (Result.ok_injective (opl.symm.trans opr)))
    · obtain ⟨s, read, spell⟩ := left.choose_spec
      exact (right ⟨_, s, (nameCell n _).mpr read, spell⟩).elim
    · obtain ⟨s, read, spell⟩ := right.choose_spec
      exact (left ⟨_, s, (nameCell n _).mp read, spell⟩).elim
    · rfl

private theorem workerStringOfStr {bytes : Str} {text : String}
    (utf : strToUTF8? bytes = some text) : StdModel.stringOfStr bytes = .ok text := by
  unfold strToUTF8? at utf
  have ba : ByteArray.mk (bytes.val.map fun b => UInt8.ofNat b.val).toArray =
      ByteArray.mk (bytes.val.toArray.map fun b => b.val.toUInt8) := by
    congr 1
    simp [Nat.toUInt8]
  simp only [StdModel.stringOfStr, ba, utf]

private theorem workerSpellingTwoStrings {ev : env.Environment} {n : U32} {label : String}
    (denotes : NameKeyDenotes (arenaCell ev.name_keys) n (.str (.str .anonymous "Nat") label)) :
    native.spelling ev n = .ok ("Nat." ++ label) := by
  cases denotes with
  | str outer bytes outerPrefix =>
    rename_i middle piece
    cases outerPrefix with
    | str inner natBytes root =>
      rename_i rootId natPart
      cases root with
      | root rootCell =>
        have readOuter := Terms.arena_index_of_cell (i := UScalar.cast .Usize n) (by rwa [cast_usize_val])
        have readInner := Terms.arena_index_of_cell (i := UScalar.cast .Usize middle) (by rwa [cast_usize_val])
        have readRoot := Terms.arena_index_of_cell (i := UScalar.cast .Usize rootId) (by rwa [cast_usize_val])
        have fp : alloc.string.String.Insts.CoreConvertFromShared0Str.from piece = .ok label :=
          workerStringOfStr bytes
        have fn : alloc.string.String.Insts.CoreConvertFromShared0Str.from natPart = .ok "Nat" :=
          workerStringOfStr natBytes
        have max2 : 2 ≤ Usize.max := by
          have := Layered.Terms.u32_max_le_usize_max
          rw [U32.max_eq] at this
          omega
        let parts1 : alloc.vec.Vec (Bool × String) := .from [(false, label)] (by simp; omega)
        let parts2 : alloc.vec.Vec (Bool × String) := .from [(false, label), (false, "Nat")] (by simpa using max2)
        have push1 : alloc.vec.Vec.push (alloc.vec.Vec.new (Bool × String)) (false, label) = .ok parts1 := by
          unfold alloc.vec.Vec.push
          simp [alloc.vec.Vec.new, parts1, U32.max_eq]
        have push2 : alloc.vec.Vec.push parts1 (false, "Nat") = .ok parts2 := by
          unfold alloc.vec.Vec.push
          simp [parts1, parts2, U32.max_eq, alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
        have readKeys : native.spelling_loop0 n ev.name_keys (alloc.vec.Vec.new (Bool × String)) = .ok (rootId, parts2) := by
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize n) = _ at readOuter
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize middle) = _ at readInner
          change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index env.NameKey.Insts.Leap_kernelStoragePageRecord
            ev.name_keys (UScalar.cast .Usize rootId) = _ at readRoot
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readOuter, alloc.sync.Arc.as_ref, fp, push1]
          change native.spelling_loop0 middle ev.name_keys parts1 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readInner, alloc.sync.Arc.as_ref, fn, push2]
          change native.spelling_loop0 rootId ev.name_keys parts2 = _
          rw [native.spelling_loop0]
          simp only [lift, bind_ok, readRoot]
        unfold native.spelling env.Environment.impl.name_keys
        simp only [bind_ok, readKeys, Aeneas.Std.uncurry_apply_pair]
        have len : alloc.vec.Vec.len parts2 = 2#usize := by apply UScalar.eq_of_val_eq; rfl
        have one : Usize.wrapping_sub 2#usize 1#usize = 1#usize := by
          apply UScalar.eq_of_val_eq; exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have zero : Usize.wrapping_sub 1#usize 1#usize = 0#usize := by
          apply UScalar.eq_of_val_eq; exact Leap.Refinement.Models.uscalar_wrapping_sub_val _ _ (by decide)
        have gt2 : (2#usize : Usize) > 0#usize := by scalar_tac
        have gt1 : (1#usize : Usize) > 0#usize := by scalar_tac
        have ngt0 : ¬ (0#usize : Usize) > 0#usize := by scalar_tac
        have read1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 1#usize =
            .ok (false, "Nat") := by rfl
        have read0 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts2 0#usize =
            .ok (false, label) := by rfl
        have noPrivate : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq "Nat" (toStr "_private") = .ok false := by
          unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq alloc.string.String.Insts.CoreCmpPartialEqStr.eq
          rw [strOfString_stringOfStr (workerStringOfStr natBytes), bind_ok]
          have named : natPart = toStr "Nat" :=
            strOfString_eq_toStr (strOfString_stringOfStr (workerStringOfStr natBytes))
              (lit_fits "Nat" (by decide)) |>.2 rfl
          rw [named]
          have different : toStr "Nat" ≠ toStr "_private" := by
            intro eq
            have bytes := congrArg bv eq
            simp only [bv, toStr_ascii (s := "Nat") (lit_fits _ (by decide)) (by simp),
              toStr_ascii (s := "_private") (lit_fits _ (by decide)) (by simp)] at bytes
            cases bytes
          simp [different]
        simp only [len, gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          Bool.false_eq_true, noPrivate, alloc.string.String.new]
        rw [native.spelling_loop2]
        simp only [gt2, ↓reduceIte, lift, bind_ok, one, read1, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (workerStringOfStr natBytes),
          alloc.string.String.push_str, workerStringOfStr natBytes, gt1, alloc.string.String.push]
        change native.spelling_loop2 parts2 1#usize "Nat." = _
        rw [native.spelling_loop2]
        simp only [gt1, ↓reduceIte, lift, bind_ok, zero, read0, Aeneas.Std.uncurry_apply_pair,
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, strOfString_stringOfStr (workerStringOfStr bytes),
          alloc.string.String.push_str, workerStringOfStr bytes, ngt0]
        rw [native.spelling_loop2]
        simp

private def workerOpSuffix : native.Op → String
  | .Add => "add" | .Sub => "sub" | .Mul => "mul" | .Pow => "pow"
  | .Div => "div" | .Mod => "mod" | .Gcd => "gcd" | .Beq => "beq" | .Ble => "ble"
  | .Land => "land" | .Lor => "lor" | .Xor => "xor"
  | .ShiftLeft => "shiftLeft" | .ShiftRight => "shiftRight"

private theorem workerOpPrefix {s : Slice U8}
    (run : core.slice.Slice.starts_with core.cmp.PartialEqU8 s
      (Array.to_slice (Array.make 4#usize ([78#u8, 97#u8, 116#u8, 46#u8]))) = .ok true) :
    s.val.take 4 = [78#u8, 97#u8, 116#u8, 46#u8] := by
  simp only [core.slice.Slice.starts_with, to_slice_make_val, List.length_cons, List.length_nil] at run
  generalize hs : s.val = data at run ⊢
  match data with
  | a :: b :: c :: d :: rest => simp [List.allM, pure] at run; aesop
  | [] | [_] | [_, _] | [_, _, _] => simp at run

private theorem workerOpPlain (op : native.Op) :
    PlainName (.str (.str .anonymous "Nat") (workerOpSuffix op)) := by
  apply (plainName_of ?_).1
  cases op <;> rfl

private theorem workerOpJoinBytes (op : native.Op) :
    bv (toStr ("Nat." ++ workerOpSuffix op)) =
      joinBytes (.str (.str .anonymous "Nat") (workerOpSuffix op)) := by
  cases op <;> simp only [workerOpSuffix, bv] <;>
    rw [toStr_ascii (lit_fits _ (by decide)) (by simp)] <;> rfl

private theorem workerOpBytes (op : native.Op) : (toStr ("Nat." ++ workerOpSuffix op)).val =
    [78#u8, 97#u8, 116#u8, 46#u8] ++ (toStr (workerOpSuffix op)).val := by
  have tail : bv (toStr (workerOpSuffix op)) = cb (workerOpSuffix op) :=
    toStr_ascii (lit_fits _ (by cases op <;> decide)) (fun c hc => ((workerOpPlain op).2.2 c hc).1)
  apply List.map_injective_iff.mpr (fun (a b : U8) h => UScalar.eq_of_val_eq h)
  rw [List.map_append]
  change bv (toStr ("Nat." ++ workerOpSuffix op)) = [78, 97, 116, 46] ++ bv (toStr (workerOpSuffix op))
  rw [workerOpJoinBytes, tail]
  rfl

private theorem workerOpRecognize {text : Str} {op : native.Op}
    (call : native.Op.of text = .ok (some op)) :
    text = toStr ("Nat." ++ workerOpSuffix op) := by
  unfold native.Op.of at call
  peel call as ⟨bytes, getBytes⟩
  peel call as ⟨started, starts⟩
  by_cases pre : started = true
  · rw [ite_eq_left pre] at call
    peel call as ⟨i, len⟩
    peel call as ⟨tail, slice⟩
    have take := workerOpPrefix (pre ▸ starts)
    have bytesEq : bytes = text := by
      simpa only [core.str.Str.as_bytes] using (Result.ok_injective getBytes).symm
    have dropBytes : tail.val = text.val.drop 4 := by
      have iEq : i = 4#usize := Result.ok_injective (len.symm.trans op_of_prefix_len)
      subst i
      change (do
        let res ← StdModel.strGet { start := 4#usize, «end» := text.len } text
        match res with | none => Result.fail .panic | some sub => Result.ok sub) = Result.ok tail at slice
      unfold StdModel.strGet at slice
      split at slice <;> simp only [bind_ok] at slice
      · cases Result.ok_injective slice; simp [Slice.len, Slice.from_val]
      · simp at slice
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at call
    have finish {found : native.Op} (ret : Result.ok (some found) = Result.ok (some op))
        (eq : tail = toStr (workerOpSuffix found)) : text = toStr ("Nat." ++ workerOpSuffix op) := by
      cases Option.some.inj (Result.ok_injective ret)
      apply Slice.ext
      have orig := List.take_append_drop 4 text.val
      rw [← bytesEq] at orig dropBytes
      rw [take, ← dropBytes, eq] at orig
      exact (congrArg Slice.val bytesEq).symm.trans (orig.symm.trans (workerOpBytes _).symm)
    by_cases same : tail = toStr "add"
    · exact finish (found := .Add) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "sub"
    · exact finish (found := .Sub) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mul"
    · exact finish (found := .Mul) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "pow"
    · exact finish (found := .Pow) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "div"
    · exact finish (found := .Div) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "mod"
    · exact finish (found := .Mod) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "gcd"
    · exact finish (found := .Gcd) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "beq"
    · exact finish (found := .Beq) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "ble"
    · exact finish (found := .Ble) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "land"
    · exact finish (found := .Land) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "lor"
    · exact finish (found := .Lor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "xor"
    · exact finish (found := .Xor) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftLeft"
    · exact finish (found := .ShiftLeft) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    by_cases same : tail = toStr "shiftRight"
    · exact finish (found := .ShiftRight) (by simpa only [same, decide_true, ↓reduceIte] using call) same
    simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte] at call
    cases Result.ok_injective call
  · rw [ite_eq_right pre] at call
    cases Result.ok_injective call

private theorem staticWorld_natOp_to_opOfSpelling {t : term.Terms} {ev ev₀ : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} (keys₀ : NameKeysOK ev₀)
    (snap : EnvSnapshotOf ev ev₀) (keys : FlushNameKeysOK ev)
    {n : U32} {op : native.Op} (read : (staticWorld t ev ctx kn).natOp n = some op) :
    opOfSpelling ev n op := by
  classical
  simp only [staticWorld] at read
  split at read
  · rename_i h
    cases Option.some.inj read
    obtain ⟨text, readName, readOp⟩ := h.choose_spec
    have nameAt : arenaCell ev.names n.val = some text := by
      simp only [env.Environment.impl.names, bind_ok, lift, alloc.sync.Arc.deref] at readName
      peel readName as ⟨entry, getEntry⟩
      cases Result.ok_injective readName
      have cell := arenaCell_of_index (α := alloc.sync.Arc Str) getEntry
      rwa [cast_usize_val] at cell
    have nameAt₀ : arenaCell ev₀.names n.val = some text :=
      (congrFun (arenaCell_agree keys₀.tables.1 keys.tables.1 snap.2.2.1) n.val).symm.trans nameAt
    have txt := workerOpRecognize readOp
    have plain := workerOpPlain h.choose
    have bytes : bv text = joinBytes (.str (.str .anonymous "Nat") (workerOpSuffix h.choose)) :=
      txt.symm ▸ workerOpJoinBytes h.choose
    have den₀ := display_denotes keys₀.tables plain (by simp) nameAt₀ bytes
    have hkc : arenaCell ev.name_keys = arenaCell ev₀.name_keys :=
      arenaCell_agree keys₀.tables.2.1 keys.tables.2.1 snap.2.2.2
    have den : NameKeyDenotes (arenaCell ev.name_keys) n (.str (.str .anonymous "Nat") (workerOpSuffix h.choose)) :=
      hkc.symm ▸ den₀
    exact ⟨_, workerSpellingTwoStrings den, txt ▸ readOp⟩
  · cases read

private theorem workerExprDenotesLevels {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {src₀ src₁ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} (hS : ∀ l : U32, src₁ l.val = src₀ l.val)
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes src₀ ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes src₁ ps hnodup Ξ φ e t := by
  have levels {l : U32} {u : Level ps.length} (h : UnivDenotes src₀ ps hnodup l u) :
      UnivDenotes src₁ ps hnodup l u := by
    obtain ⟨r, hr, hden⟩ := h
    exact ⟨r, rawUnivDenotes_congr_u32 hS hr, hden⟩
  induction h with
  | bound hlt hc => exact .bound hlt hc
  | free hc hφ => exact .free hc hφ
  | sort hc hu => exact .sort hc (levels hu)
  | const hc hres hco hus hden => exact .const hc hres hco (hus.imp fun _ _ h => levels h) hden
  | app hc _ _ ih1 ih2 => exact .app hc ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam hc ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi hc ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE hc ih1 ih2 ih3
  | natLit hc hlit => exact .natLit hc hlit
  | strLit hc hlit => exact .strLit hc hlit
  | proj hc hres hco hdec hcu hlt hf _ hty hst hgp ih =>
    exact .proj hc hres hco hdec hcu hlt hf ih hty hst hgp

private theorem workerRowWithCells {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {src : Nat → Option level_ast.Univ}
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val)
    {d : DeclInfo} {occ : Occurrence} (row : RowReadsAsC L d occ) :
    RowReadsAsC { L with nodes := nodes, srcLevels := src } d occ := by
  obtain ⟨rc, nd, ty, u, coord, read, proj, typed, den, body, former, ctor, recursor, quot⟩ := row
  refine ⟨rc, nd, ty, u, coord, workerExprDenotesLevels hS (read.mono_nodes hGrow),
    proj.mono_nodes hGrow, typed, den, ?_, ?_, ?_, ?_, quot⟩
  · intro v hints shape safe
    obtain ⟨vt, read, proj, typing, eq⟩ := body v hints shape safe
    exact ⟨vt, workerExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, typing, eq⟩
  · intro np ni ctors rec refl nst all res idx shape
    obtain ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, levels, ul, eq, ev, den⟩ :=
      former np ni ctors rec refl nst all res idx shape
    exact ⟨ι, η, ss, dec, co, decor, pn, ins, alls, ctors, noRec, exchange, levels, ul, eq,
      rawUnivEval_congr_u32 hS ev, den⟩
  · intro ind np nf shape
    obtain ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, tele⟩ := ctor ind np nf shape
    refine ⟨ι, η, ss, c, oi, coord, resolves, ico, p, f, fun hz hc hi dec hdec => ?_⟩
    obtain ⟨eq, hTele⟩ := tele hz hc hi dec hdec
    exact ⟨eq, writtenCtorTele_of_nodes (fun h => by simp only [Layered.Session.nodesV, Layered.Session.index, hN h]) hTele⟩
  · intro np ni nm nmin rules k ind shape
    obtain ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, rule⟩ :=
      recursor np ni nm nmin rules k ind shape
    refine ⟨ι, η, ss, dec, oi, len, co, decor, resolves, ico, p, i, m, mm, K, ?_⟩
    intro _ _ r mem
    obtain ⟨c, oc, rhs, fields, resolve, ctorCoord, read, proj, type, eq⟩ := rule r mem
    exact ⟨c, oc, rhs, fields, resolve, ctorCoord,
      workerExprDenotesLevels hS (read.mono_nodes hGrow), proj.mono_nodes hGrow, type, eq⟩

private theorem workerAgreeWithCells {W : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node} {src : Nat → Option level_ast.Univ}
    (agree : WorldAgreesC W g K L)
    (hN : ∀ u : U32, nodes u.val = L.nodes u.val)
    (hGrow : ∀ i nd, L.nodes i = some nd → nodes i = some nd)
    (hS : ∀ u : U32, src u.val = L.srcLevels u.val) :
    WorldAgreesC W g K { L with nodes := nodes, srcLevels := src } where
  declSound := fun n d occ read res => workerRowWithCells hN hGrow hS (agree.declSound n d occ read res)
  resolveSafe := agree.resolveSafe
  resolvesSafeFoot := agree.resolvesSafeFoot
  spellingsAgree := agree.spellingsAgree
  knownMatch := agree.knownMatch
  nodesAgree := fun e nd h => (hN e).trans (agree.nodesAgree e nd h)
  nodesAgreeInv := fun e nd h => agree.nodesAgreeInv e nd ((hN e).symm.trans h)
  ctorCoordKind := agree.ctorCoordKind
  srcLevelsAgree := fun l u h => (hS l).trans (agree.srcLevelsAgree l u h)
  levelsAgree := fun l u h => rawUnivEval_congr_u32 hS (agree.levelsAgree l u h)
  reservedBuiltins := agree.reservedBuiltins
  nativeSound := agree.nativeSound
  propProjMotiveOK := agree.propProjMotiveOK

private theorem workerBooleanSlots {ev : env.Environment} {kn : nbe.Known} {b ff tt : U32}
    (map : DeclsMapAgree ev) (run : native.boolean ev kn = .ok (some (b, ff, tt))) :
    kn.bool_false = some ff ∧ kn.bool_true = some tt ∧
      (∃ (d : env.Decl) (np nf : Usize), env.Environment.get ev tt = .ok (.Ok d) ∧
        d.kind = .Constructor b np nf) ∧
      ∃ d : env.Decl, env.Environment.get ev ff = .ok (.Ok d) := by
  unfold native.boolean at run
  cases hF : kn.bool_false with
  | none => rw [hF] at run; cases Result.ok_injective run
  | some f =>
    cases hT : kn.bool_true with
    | none => rw [hF, hT] at run; cases Result.ok_injective run
    | some t =>
      rw [hF, hT] at run
      peel run as ⟨ds, dsRead⟩
      peel run as ⟨ot, lookupT⟩
      cases ot with
      | none => cases Result.ok_injective run
      | some d =>
        simp only [alloc.sync.Arc.deref] at run
        split at run
        · rename_i parent np nf kind
          peel run as ⟨ds', dsRead'⟩
          peel run as ⟨of_, lookupF⟩
          cases of_ with
          | none => cases Result.ok_injective run
          | some fDecl =>
            dsimp only at run
            split at run
            · rename_i other np' nf' kind'
              by_cases eq : (parent != other) = true
              · rw [ite_eq_left eq] at run; cases Result.ok_injective run
              · rw [ite_eq_right eq] at run
                obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj (Result.ok_injective run)
                refine ⟨rfl, rfl, ⟨d, np, nf, (map _ _).mp ?_, kind⟩, fDecl, (map _ _).mp ?_⟩
                · rw [dsRead, bind_ok]
                  exact lookupT
                · rw [dsRead', bind_ok]
                  exact lookupF
            · cases Result.ok_injective run
        · cases Result.ok_injective run

private theorem workerRowReserved {k : Model.K} (inv : Model.Inv k) {r : Model.Row}
    (mem : r ∈ Model.logical k.entries) : ∃ rows, Model.ReservedOK rows r := by
  obtain ⟨entry, entryMem, rowMem⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp entryMem
  exact Model.rowsOf_reservedOK (inv.rows i entry atEntry) r rowMem

private theorem workerHeadAt {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {gen : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W gen decodeName C) {sp : Model.Name}
    (fixed : sp ∈ fixedSpellings) (fixedModel : sp ∈ Model.fixedNames)
    {h : U32} {d : DeclInfo} (resolve : gen.resolve sp = some h)
    (decl : W.decl h = some d) (safe : d.Safe) {x : Expr P.ζ 0 0}
    (head : P.ρ.head sp List.nil = some x) :
    DenotesHead (predLogicalWorld P ν W gen decodeName C hc.decodeInj List.nil List.nodup_nil false false) h 0 x := by
  obtain ⟨r, mem, named⟩ := hc.spellingsInCone sp fixed fixedModel h d resolve decl safe
  have dec : decodeName h = some r.name := named ▸ hc.spellingsDecode sp fixed h resolve
  have keep := keepOfCone_eq_true_iff.mpr ⟨r, mem, dec⟩
  have hLit := (predBindingTable_litC_eq (P := P) (ν := ν) hc fixed fixedModel resolve decl safe List.nil).trans head
  let B := predBindingTable P ν gen decodeName C hc.decodeInj
  have hr : B.resolve h = some (handleOcc h) := by simp [B, predBindingTable, keep]
  have hs : B.support sp = some (handleOcc h) := by simp [B, predBindingTable, resolve, keep]
  change litC P.E B sp List.nil = some x at hLit
  unfold litC at hLit
  rw [hs] at hLit
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hLit
  obtain ⟨rc, coord, reading⟩ := hLit
  exact ⟨handleOcc h, rc, hr, coord, reading⟩

private theorem workerHeadAtOfCone {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {gen : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W gen decodeName C) {sp : Model.Name}
    (fixedModel : sp ∈ Model.fixedNames)
    {h : U32} {r : Model.Row} (hrC : r ∈ C) (hdec : decodeName h = some r.name) (hrn : r.name = sp)
    {x : Expr P.ζ 0 0} (head : P.ρ.head sp List.nil = some x) :
    DenotesHead (predLogicalWorld P ν W gen decodeName C hc.decodeInj List.nil List.nodup_nil false false) h 0 x := by
  let B := predBindingTable P ν gen decodeName C hc.decodeInj
  have keep : keepOfCone C decodeName h = true := keepOfCone_eq_true_iff.mpr ⟨r, hrC, hdec⟩
  have hr : B.resolve h = some (handleOcc h) := by simp [B, predBindingTable, keep]
  have hcoEq : B.coord (handleOcc h) = P.ρ.coord sp := by
    rw [predBindingTable_coord_eq (P := P) (ν := ν) (g := gen) (hdecodeInj := hc.decodeInj) hrC hdec,
      hrn, ν.fixed sp fixedModel]
  unfold Model.Roles.head at head
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at head
  obtain ⟨rc, hrc, hden⟩ := head
  exact ⟨handleOcc h, rc, hr, hcoEq.trans hrc, by
    change denoteCoord P.E B rc List.nil = some x
    rw [predBindingTable_denoteCoord_eq (P := P) (ν := ν) (g := gen) (hdecodeInj := hc.decodeInj)]
    exact hden⟩

private theorem nativeMatch_knownNat {t ev ctx n} (receipt : NativeMatch t ev ctx n) :
    (∃ nat, synthetic.resolve ev ctx (toStr "Nat") = Result.ok (some nat)) ∧
    (∃ zero, synthetic.resolve ev ctx (toStr "Nat.zero") = Result.ok (some zero)) ∧
    (∃ succ, synthetic.resolve ev ctx (toStr "Nat.succ") = Result.ok (some succ)) := by
  induction receipt with
  | run _ _ _ envOK _ known resolve _ _ receipt _ =>
    obtain ⟨observed, nat, zero, succ, returned, natAt, zeroAt, succAt⟩ :=
      nativeVerify_knownNatP envOK.nameMapFlat receipt.legal receipt.returns
    have same := Result.ok_injective (known.symm.trans returned)
    refine ⟨⟨nat, resolve 0 _ _ rfl (by change some _ = some (some nat); rw [same, natAt])⟩,
      ⟨zero, resolve 1 _ _ rfl (by change some _ = some (some zero); rw [same, zeroAt])⟩,
      ⟨succ, resolve 2 _ _ rfl (by change some _ = some (some succ); rw [same, succAt])⟩⟩
  | grow _ _ _ _ heads _ _ ih =>
    obtain ⟨⟨nat, hn⟩, ⟨zero, hz⟩, ⟨succ, hs⟩⟩ := ih
    exact ⟨⟨nat, heads _ (by simp [knownTexts]) _ hn⟩,
      ⟨zero, heads _ (by simp [knownTexts]) _ hz⟩,
      ⟨succ, heads _ (by simp [knownTexts]) _ hs⟩⟩
  | shrink => assumption

/-- A coupled cone closed under row references keeps all dependencies of the masked world,
including the string slots used by literal-bearing rows. -/
theorem worker_keep_closed {W : Layered.Nbe.World} {gen : GenContextC}
    {C : List Model.Row} {decodeName : U32 → Option Model.Name}
    (hc : PhysWorldCoupled W gen decodeName C) (hClosed : Model.RowRefsClosed C)
    (hStrInConeOf : (∃ r ∈ C, Model.RowHasStrTree r) → StrLitInCone W gen C decodeName) :
    KeepClosed W (keepOfCone C decodeName) := by
  apply keepClosed_of_coneRefsClosed hc hClosed
  intro h r d hrC hdec hd hstrD
  obtain ⟨d', hd', hrow⟩ := hc.coneRow h r hrC hdec
  rw [hd] at hd'; cases hd'
  have hNodesEq : (fun u : U32 => nodesOfWorld W u.val) = W.node := funext (nodesOfWorld_u32 W)
  have hRowStr : Model.RowHasStrTree r := by
    rcases hstrD with hty | ⟨val, hints, hk, hv⟩ | ⟨np, ni, nm, nmin, rules, kf, ind, rl, hk, hrl, hrhs⟩
    · exact .inl (workerTree_hasStr hrow.ty (hNodesEq.symm ▸ hty))
    · obtain ⟨vt, hst, hrk, hpt⟩ := hrow.kindDef val hints hk
      exact .inr (by simp [hrk]; exact workerTree_hasStr hpt (hNodesEq.symm ▸ hv))
    · obtain ⟨rls, indN, hrk, _, hfa⟩ := hrow.kindRec np ni nm nmin rules kf ind hk
      have memLeft : ∀ {xs : List env.Rule} {ys : List Model.Rule},
          List.Forall₂ (fun (a : env.Rule) (b : Model.Rule) =>
            decodeName a.ctor = some b.ctor ∧ a.nfields.val = b.nfields ∧
              PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName a.rhs b.rhs) xs ys →
          ∀ {x}, x ∈ xs → ∃ y ∈ ys,
            decodeName x.ctor = some y.ctor ∧ x.nfields.val = y.nfields ∧
              PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName x.rhs y.rhs := by
        intro xs ys hfa
        induction hfa with
        | nil => intro _ hx; cases hx
        | cons hab _ ih =>
          intro _ hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨_, List.mem_cons_self, hab⟩
          · obtain ⟨y, hy, hr⟩ := ih hx
            exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩
      obtain ⟨rlM, hrlM, _, _, hpt⟩ := memLeft hfa hrl
      exact .inr (by simp [hrk]; exact ⟨rlM, hrlM, workerTree_hasStr hpt (hNodesEq.symm ▸ hrhs)⟩)
  have hS : StrLitInCone W gen C decodeName := hStrInConeOf ⟨r, hrC, hRowStr⟩
  exact stringKnownKept_of_cone hc hS

private theorem workerMaskKeep {W : Layered.Nbe.World} {H keep : U32 → Bool}
    (off : ∀ n, keep n = true → H n = false)
    (closed : KeepClosed (maskWorld W H) keep) : KeepClosed W keep := by
  have same {n : U32} {d : DeclInfo} (hk : keep n = true) (hd : W.decl n = some d) :
      (maskWorld W H).decl n = some d := by simp only [maskWorld, off n hk, Bool.false_eq_true, ↓reduceIte, hd]
  refine ⟨fun n d m hk hd edge => closed.rowClosed n d m hk (same hk hd) ?_,
    fun n d hk hd => closed.declSafe n d hk (same hk hd),
    fun n d hk hd => closed.declNoFree n d hk (same hk hd),
    fun n d hk hd => closed.declStrClean n d hk (same hk hd)⟩
  cases edge with
  | ty h hc => exact .ty (same hk h) hc
  | defVal h hs he hc => exact .defVal (same hk h) hs he hc
  | recRuleCtor h he hr => exact .recRuleCtor (same hk h) he hr
  | recRuleRhs h he hr hc => exact .recRuleRhs (same hk h) he hr hc
  | ctorInduct h he => exact .ctorInduct (same hk h) he
  | recInduct h he => exact .recInduct (same hk h) he
  | indCtor h he hm => exact .indCtor (same hk h) he hm
  | indAll h he hm => exact .indAll (same hk h) he hm

private theorem workerMaskKnown {W : Layered.Nbe.World} {H keep : U32 → Bool}
    (off : KnownKept W (fun n => !H n))
    (known : KnownKept (maskWorld W H) (fun n => keep n || ((maskWorld W H).decl n).isNone)) :
    KnownKept W (fun n => keep n || (W.decl n).isNone) := by
  have same {n} (h : (!H n) = true) (hk : (keep n || ((maskWorld W H).decl n).isNone) = true) :
      (keep n || (W.decl n).isNone) = true := by
    have off : H n = false := by simpa using h
    simpa [maskWorld, off] using hk
  exact ⟨fun n e => same (off.1 n e) (known.1 n e),
    fun n e => same (off.2.1 n e) (known.2.1 n e),
    fun n e => same (off.2.2.1 n e) (known.2.2.1 n e),
    fun n e => same (off.2.2.2.1 n e) (known.2.2.2.1 n e),
    fun n e => same (off.2.2.2.2 n e) (known.2.2.2.2 n e)⟩

private theorem workerMaskRestrict {W : Layered.Nbe.World} {H keep : U32 → Bool}
    (off : ∀ n, keep n = true → H n = false) :
    restrictWorld (maskWorld W H) keep = restrictWorld W keep := by
  unfold restrictWorld maskWorld
  congr 1
  funext n
  cases hk : keep n with
  | false => rfl
  | true => simp [off n hk]

start_proof worker_cone_native_proof
    {s : parse.Input} {k : Model.K} {rows : U32 → Option env.Decl} {ev : env.Environment}
    {ctx : synthetic.Context} {gen : GenContextC} {decodeName : U32 → Option Model.Name}
    {C : List Model.Row} {P : Model.Pred} {ν : Model.Renaming}
    (hphysTerms : TermsPhysOK s.t) (hkeysS : NameKeysOK s.env)
    (hsnapE : EnvRows ev rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hEnvOK : EnvOK s.t ev ctx rows) (hKnownRes : KnownResolutions ev ctx ctx.known)
    (hKnownNew : nbe.Known.new ev ctx = .ok ctx.known)
    (hinv : Model.Inv k) (hsub : C ⊆ Model.logical k.entries)
    (hdecode : ∀ {h n}, DenotesName s h n → decodeName h = some n)
    (hHosts : Model.Hosts P ν C) (hClosed : Model.RowRefsClosed C)
    {H : U32 → Bool} (visible : KnownKept (staticWorld s.t ev ctx ctx.known) (fun n => !H n))
    (hc : PhysWorldCoupled (maskWorld (staticWorld s.t ev ctx ctx.known) H) gen decodeName C)
    (hKeepClosed : KeepClosed (maskWorld (staticWorld s.t ev ctx ctx.known) H) (keepOfCone C decodeName)) :
    ConeNativeVerified P ν (maskWorld (staticWorld s.t ev ctx ctx.known) H) gen decodeName C hc := by
  let base := staticWorld s.t ev ctx ctx.known
  let W := maskWorld base H
  have off (n : U32) (hk : keepOfCone C decodeName n = true) : H n = false := by
    obtain ⟨r, hr, dec⟩ := keepOfCone_eq_true_iff.mp hk
    obtain ⟨d, row, -⟩ := hc.coneRow n r hr dec
    cases hv : H n with
    | false => rfl
    | true => simp [maskWorld, hv] at row
  have hKeepBase := workerMaskKeep off hKeepClosed
  have hDecodeInj := hc.decodeInj
  have hKnownMatch := hc.knownMatch
  have hSpellsDecode := hc.spellingsDecode
  have hSpellsInCone := hc.spellingsInCone
  let W₀ := natFreeWorld s.t ev ctx.known
  have hW₀Eq : W₀ = { base with authorized := fun _ => False } :=
    workerNatFreeEq hsnapE.1
  let L := predLogicalWorld P ν W gen decodeName C hDecodeInj List.nil List.nodup_nil false false
  let N := { L with srcLevels := arenaCell s.t.u.levels }
  let keep (m : U32) : Bool := keepOfCone C decodeName m || (W₀.decl m).isNone
  let S_drop (m : U32) : Bool := !keep m
  have hc₀ : PhysWorldCoupled (maskWorld W₀ H) gen decodeName C := by
    rw [hW₀Eq]
    obtain ⟨a, b, d, f, km, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hc
    rcases km with ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩
    exact ⟨a, b, d, f, ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩,
      g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  have hKeepClosed₀ : KeepClosed W₀ (keepOfCone C decodeName) := by
    rw [hW₀Eq]
    refine ⟨fun n d m hk hd he => hKeepBase.rowClosed n d m hk hd ?_,
      hKeepBase.declSafe, hKeepBase.declNoFree, hKeepBase.declStrClean⟩
    cases he with
    | ty hd' hc => exact .ty hd' hc
    | defVal hd' hs hk' hc => exact .defVal hd' hs hk' hc
    | recRuleCtor hd' hk' hr => exact .recRuleCtor hd' hk' hr
    | recRuleRhs hd' hk' hr hc => exact .recRuleRhs hd' hk' hr hc
    | ctorInduct hd' hk' => exact .ctorInduct hd' hk'
    | recInduct hd' hk' => exact .recInduct hd' hk'
    | indCtor hd' hk' hm => exact .indCtor hd' hk' hm
    | indAll hd' hk' hm => exact .indAll hd' hk' hm
  have hMaskEq : maskWorld W₀ S_drop = restrictWorld W₀ (keepOfCone C decodeName) := by
    have h1 : maskWorld W₀ S_drop = restrictWorld W₀ keep := by
      unfold maskWorld restrictWorld S_drop
      congr 1; funext m; cases keep m <;> rfl
    exact h1.trans (restrictWorld_keep_or_isNone W₀ (keepOfCone C decodeName))
  have hsubW : WorldSubClosed (maskWorld W₀ S_drop) W₀ S_drop := by
    have h1 : maskWorld W₀ S_drop = restrictWorld W₀ keep := by
      unfold maskWorld restrictWorld S_drop
      congr 1; funext m; cases keep m <;> rfl
    rw [h1]
    exact worldSubClosed_restrict hKeepClosed₀.or_isNone
  have hcleanW : KnownClean W₀ S_drop :=
    knownClean_restrict (workerMaskKnown (by rw [hW₀Eq]; exact visible) (knownKept_of_coupled hc₀))
  have hAgreeMasked : WorldAgreesC (maskWorld W₀ S_drop) gen (fun m => keepOfCone C decodeName m = true) (withTerms N s.t) := by
    rw [hMaskEq]
    have h0 : WorldAgreesC (restrictWorld (maskWorld W₀ H) (keepOfCone C decodeName)) gen
        (fun m => keepOfCone C decodeName m = true)
        (predLogicalWorld P ν (maskWorld W₀ H) gen decodeName C hc₀.decodeInj List.nil List.nodup_nil false false) :=
      worldAgreesC_of_hosts hc₀ hHosts hClosed (by rintro ⟨_, _, _, _, auth⟩; exact auth.elim)
    have hL0 : predLogicalWorld P ν (maskWorld W₀ H) gen decodeName C hc₀.decodeInj List.nil List.nodup_nil false false = L := by
      have hn : nodesOfWorld (maskWorld W₀ H) = nodesOfWorld W := by
        funext i; unfold nodesOfWorld; split <;> simp [hW₀Eq, W, maskWorld]
      have hs : srcLevelsOfWorld (maskWorld W₀ H) = srcLevelsOfWorld W := by
        funext i; unfold srcLevelsOfWorld; split <;> simp [hW₀Eq, W, maskWorld]
      change predLogicalWorld P ν (maskWorld W₀ H) gen decodeName C hc₀.decodeInj List.nil List.nodup_nil false false =
        predLogicalWorld P ν W gen decodeName C hDecodeInj List.nil List.nodup_nil false false
      unfold predLogicalWorld
      simp only [hn, hs]
    rw [hL0, workerMaskRestrict off] at h0
    exact workerAgreeWithCells (L := L) (nodes := termCell s.t.scope) (src := arenaCell s.t.u.levels) h0
      (fun e => (nodesOfWorld_u32 W e).symm)
      (fun i nd read => by
        change nodesOfWorld W i = some nd at read
        unfold nodesOfWorld at read
        split at read
        · rename_i hi
          change termCell s.t.scope (⟨BitVec.ofNat 32 i⟩ : U32).val = some nd at read
          have bound : i < 4294967296 := hi
          rwa [show (⟨BitVec.ofNat 32 i⟩ : U32).val = i from by
            simp [UScalar.val, Nat.mod_eq_of_lt bound]] at read
        · contradiction)
      (fun u => (srcLevelsOfWorld_u32 W u).symm)
  have vf : VerifyPhysOK s.t ev ctx ctx.known :=
    ⟨hphysTerms.store, hphysTerms.levels, hphysTerms.inst,
      ⟨rows, hEnvOK⟩, hsnapE.2.2.tables.2.1.base, hKnownRes, Layered.Stateful.Native.declsMapAgree_of_envRows hsnapE.1⟩
  rintro ⟨witness, op, _, _, auth⟩
  obtain ⟨⟨hN, rN⟩, ⟨hZ, rZ⟩, ⟨hS, rS⟩⟩ := nativeMatch_knownNat auth.2
  have hknN : ctx.known.nat = some hN :=
    Result.ok_injective ((hKnownRes 0 (toStr "Nat") ctx.known.nat rfl rfl).symm.trans rN)
  have hknZ : ctx.known.nat_zero = some hZ :=
    Result.ok_injective ((hKnownRes 1 (toStr "Nat.zero") ctx.known.nat_zero rfl rfl).symm.trans rZ)
  have hknS : ctx.known.nat_succ = some hS :=
    Result.ok_injective ((hKnownRes 2 (toStr "Nat.succ") ctx.known.nat_succ rfl rfl).symm.trans rS)
  have natSafe := auth.2.natReservedOK hEnvOK hKnownRes.knownOK
  obtain ⟨_, dZ, rdZ, sfZ⟩ := natSafe.1 hZ hknZ
  obtain ⟨_, dS, rdS, sfS⟩ := natSafe.2 hS hknS
  have rdZ : W.decl hZ = some dZ := by
    simpa [W, maskWorld, show H hZ = false by simpa using visible.2.1 hZ hknZ] using rdZ
  have rdS : W.decl hS = some dS := by
    simpa [W, maskWorld, show H hS = false by simpa using visible.2.2.1 hS hknS] using rdS
  have hrZ : gen.resolve `Nat.zero = some hZ := hKnownMatch.nat_zero.symm.trans hknZ
  have hrS : gen.resolve `Nat.succ = some hS := hKnownMatch.nat_succ.symm.trans hknS
  have hrN : gen.resolve `Nat = some hN := hKnownMatch.nat.symm.trans hknN
  obtain ⟨rZero, hrZeroC, hrZeroName⟩ := hSpellsInCone `Nat.zero (by decide) (by decide) hZ dZ hrZ rdZ sfZ
  have hZeroLog := hsub hrZeroC
  obtain ⟨_, schemaZ⟩ := workerRowReserved hinv hZeroLog
  have hZeroShape : rZero.kind = .ctor `Nat 0 0 := by
    simp [Model.ReservedOK, hrZeroName] at schemaZ; exact schemaZ.2.2.2.1
  obtain ⟨rNat, hrNatC, hrNatName⟩ := hClosed rZero hrZeroC `Nat (by simp [Model.Row.refs, hZeroShape, Model.Kind.refs])
  have hNatMemP : `Nat ∈ P.rows.map (·.name) := List.mem_map.mpr
    ⟨rNat.rename ν, hHosts rNat hrNatC, by simp [Model.Row.rename, hrNatName, ν.fixed `Nat (by decide)]⟩
  obtain ⟨natT, zeroT, succT, pNat, pZero, pSucc, zeroTy, succTy⟩ := P.denotes.reserved.nat hNatMemP
  let Pe : Peano P.E := ⟨natT, zeroT, succT, peano_of_typing P.wf zeroTy succTy⟩
  obtain ⟨dN, rdN, hrowN⟩ := hc.coneRow hN rNat hrNatC (hrNatName ▸ hSpellsDecode `Nat (by decide) hN hrN)
  have sfN : dN.Safe := by
    have ⟨hu, hp⟩ := hc.coneSafe rNat hrNatC
    exact ⟨hrowN.unsafeEq.trans hu, hrowN.partialEq.trans hp⟩
  have hLitN : ∀ j, litN P.E L.B j = some (Pe.lit j) := fun j => by
    have eq : Nat.rec zeroT (fun _ acc => .app succT acc) j = Pe.lit j := by
      induction j with | zero => rfl | succ j ih => exact congrArg (Expr.app succT) ih
    exact (predBindingTable_litN_eq (P := P) (ν := ν) hc hrZ rdZ sfZ hrS rdS sfS pZero pSucc j).trans
      (congrArg some eq)
  have hKeepN : keepOfCone C decodeName hN = true :=
    keepOfCone_eq_true_iff.mpr ⟨rNat, hrNatC, hrNatName ▸ hSpellsDecode `Nat (by decide) hN hrN⟩
  have hKeepZ : keepOfCone C decodeName hZ = true :=
    keepOfCone_eq_true_iff.mpr ⟨rZero, hrZeroC, hrZeroName ▸ hSpellsDecode `Nat.zero (by decide) hZ hrZ⟩
  obtain ⟨rSucc, hrSuccC, hrSuccName⟩ := hSpellsInCone `Nat.succ (by decide) (by decide) hS dS hrS rdS sfS
  have hKeepS : keepOfCone C decodeName hS = true :=
    keepOfCone_eq_true_iff.mpr ⟨rSucc, hrSuccC, hrSuccName ▸ hSpellsDecode `Nat.succ (by decide) hS hrS⟩
  have hNatHead : ∀ h, ctx.known.nat = some h → DenotesHead N h 0 Pe.nat := fun h eq => by
    have same := Option.some.inj (eq.symm.trans hknN)
    exact same ▸ workerHeadAt (ν := ν) hc (by decide) (by decide) hrN rdN sfN pNat
  have hZeroHead : ∀ h, ctx.known.nat_zero = some h → DenotesHead N h 0 Pe.zero := fun h eq => by
    have same := Option.some.inj (eq.symm.trans hknZ)
    exact same ▸ workerHeadAt (ν := ν) hc (by decide) (by decide) hrZ rdZ sfZ pZero
  have hSuccHead : ∀ h, ctx.known.nat_succ = some h → DenotesHead N h 0 Pe.succ := fun h eq => by
    have same := Option.some.inj (eq.symm.trans hknS)
    exact same ▸ workerHeadAt (ν := ν) hc (by decide) (by decide) hrS rdS sfS pSucc
  -- Bools: case split on whether `Bool ∈ C.map (·.name)`
  have hBoolOfCtor : ∀ {sp : Model.Name} {h : U32} {d : DeclInfo},
      (sp = `Bool.true ∨ sp = `Bool.false) → gen.resolve sp = some h → W.decl h = some d → d.Safe →
      (∃ rB ∈ C, rB.name = `Bool) ∧
        ∃ parent np nf, d.kind = .Constructor parent np nf ∧ decodeName parent = some `Bool := by
    intro sp h d hwhich hres hd hsafeD
    have hspF : sp ∈ fixedSpellings := by rcases hwhich with rfl | rfl <;> decide
    have hspM : sp ∈ Model.fixedNames := by rcases hwhich with rfl | rfl <;> decide
    obtain ⟨rC, hrCC, hrCName⟩ := hSpellsInCone sp hspF hspM h d hres hd hsafeD
    have hrCLog := hsub hrCC
    obtain ⟨_, schemaC⟩ := workerRowReserved hinv hrCLog
    have hshape : rC.kind = .ctor `Bool 0 0 := by
      rcases hwhich with rfl | rfl <;> simp [Model.ReservedOK, hrCName] at schemaC
      all_goals exact schemaC.2.2.2.1
    obtain ⟨rB, hrBC, hrBName⟩ := hClosed rC hrCC `Bool (by simp [Model.Row.refs, hshape, Model.Kind.refs])
    obtain ⟨d', hd', hphys⟩ := hc.coneRow h rC hrCC (hrCName ▸ hSpellsDecode sp hspF h hres)
    rw [hd] at hd'; cases hd'
    obtain ⟨parent, np, nf, hdk, hpd, _, _⟩ := hphys.kindCtorRev `Bool 0 0 hshape
    exact ⟨⟨rB, hrBC, hrBName⟩, parent, np, nf, hdk, hpd⟩
  have hBoolWitness : ∀ {b ff tt : U32}, native.boolean ev ctx.known = .ok (some (b, ff, tt)) →
      (∃ rB ∈ C, rB.name = `Bool) ∧ decodeName b = some `Bool ∧
        ctx.known.bool_false = some ff ∧ ctx.known.bool_true = some tt := by
    intro b ff tt hrun
    obtain ⟨eqF, eqT, ⟨d, np, nf, hget, hkind⟩, _⟩ := workerBooleanSlots (Layered.Stateful.Native.declsMapAgree_of_envRows hsnapE.1) hrun
    have hread : W.decl tt = some (declInfo d) := by
      simp only [W, maskWorld, show H tt = false by simpa using visible.2.2.2.1 tt eqT, Bool.false_eq_true, ↓reduceIte]
      rw [staticWorld_decl_rows hsnapE.1 tt, (env_get_rows hsnapE.1 _ _).mp hget]; rfl
    have hsf := hc.knownReservedSafe.2.2.2.1 tt _ eqT hread
    obtain ⟨hBC, parent, np', nf', hshape, hdec⟩ :=
      hBoolOfCtor (.inl rfl) (hKnownMatch.bool_true.symm.trans eqT) hread hsf
    change d.kind = .Constructor parent np' nf' at hshape
    rw [hkind] at hshape; cases hshape
    exact ⟨hBC, hdec, eqF, eqT⟩
  suffices hBoolsEx : ∃ Bl : Option (Bools P.E),
      (∀ h, (restrictWorld W (keepOfCone C decodeName)).ReservedSafe W.known.bool_true h →
        ∃ B, Bl = some B ∧ DenotesHead N h 0 B.tt) ∧
      (∀ h, (restrictWorld W (keepOfCone C decodeName)).ReservedSafe W.known.bool_false h →
        ∃ B, Bl = some B ∧ DenotesHead N h 0 B.ff) ∧
      (∀ b ff tt, native.boolean ev ctx.known = .ok (some (b, ff, tt)) →
        ∃ B, Bl = some B ∧
          keepOfCone C decodeName b = true ∧ keepOfCone C decodeName ff = true ∧
          keepOfCone C decodeName tt = true ∧
          DenotesHead N b 0 B.bool ∧ DenotesHead N ff 0 B.ff ∧ DenotesHead N tt 0 B.tt) by
    obtain ⟨Bl, trueHead, falseHead, boolHeads⟩ := hBoolsEx
    refine ⟨Pe, Bl, hLitN, ?_, ?_, ?_⟩
    · intro j hsafeJ
      obtain ⟨B, eq, occ, rc, res, co, den⟩ := trueHead j hsafeJ
      exact ⟨B, occ, rc, eq, res, co, den⟩
    · intro j hsafeJ
      obtain ⟨B, eq, occ, rc, res, co, den⟩ := falseHead j hsafeJ
      exact ⟨B, occ, rc, eq, res, co, den⟩
    · intro cname opC occ rc _ opReadC authC resC coC
      obtain ⟨d, hread, harity, hsafeC⟩ := authC.2.queryRow
      have hrow : rows cname = some d := Result.ok_injective ((hEnvOK.table.map cname).symm.trans hread)
      have hKeepC : keepOfCone C decodeName cname = true := by
        change (if keepOfCone C decodeName cname = true then some (handleOcc cname) else none) = some occ at resC
        cases hk : keepOfCone C decodeName cname with
        | false => simp [hk] at resC
        | true => rfl
      have hSdropC : S_drop cname = false := by simp [S_drop, keep, hKeepC]
      have hReadM : (maskWorld W₀ S_drop).decl cname = some (declInfo d) := by
        rw [hMaskEq, restrictWorld]
        simp only [hKeepC, ↓reduceIte, hW₀Eq]
        rw [staticWorld_decl_rows hsnapE.1 cname, hrow]; rfl
      obtain ⟨coord, nd, ty, u, coordRead, _, _, _, head, _⟩ :=
        hAgreeMasked.declSound cname _ occ hReadM resC
      have eq : rc = coord := Option.some.inj (coC.symm.trans coordRead)
      subst rc
      obtain ⟨hOp, hden, _⟩ := head (ℓ := 0) List.nil (by simp [declInfo, harity])
      have atHead : DenotesHead N cname 0 hOp := ⟨occ, coord, resC, coC, hden⟩
      refine ⟨hOp, hden, Layered.Stateful.Native.nativeMatch_verifiedClosed
        (S_drop := S_drop) (L := N) (P := Pe) (Bl := Bl)
        authC.2 vf hKnownNew (fun sp hsp m₁ m₂ hden hres => by
          have hkc := arenaCell_agree hkeysS.tables.2.1 hsnapE.2.2.tables.2.1 hsnapE.2.1.2.2.2
          rw [hkc] at hden
          exact hDecodeInj m₁ m₂ sp (hdecode hden)
            (hSpellsDecode sp (Layered.Session.strLit_fixed sp hsp) m₂ hres))
        rfl rfl rfl hsubW hcleanW hSdropC hAgreeMasked
        (staticWorld_natOp_to_opOfSpelling (t := s.t) (ctx := ctx) (kn := ctx.known) hkeysS hsnapE.2.1 hsnapE.2.2 opReadC)
        (.ofKey hKeepC) ?_ atHead ?_ ?_⟩
      · intro d' hread'
        rw [hReadM] at hread'; cases hread'; exact hsafeC
      · intro na ze su hn hz hs
        have hna : na = hN := Option.some.inj (hn.symm.trans hknN)
        have hze : ze = hZ := Option.some.inj (hz.symm.trans hknZ)
        have hsu : su = hS := Option.some.inj (hs.symm.trans hknS)
        subst hna hze hsu
        exact ⟨.ofKey hKeepN, .ofKey hKeepZ, .ofKey hKeepS,
          hNatHead na hknN, hZeroHead ze hknZ, hSuccHead su hknS, hLitN⟩
      · intro b ff tt hrun
        obtain ⟨B, eq, hKB, hKF, hKT, hb, hf, ht⟩ := boolHeads b ff tt hrun
        exact ⟨B, eq, .ofKey hKB, .ofKey hKF, .ofKey hKT, hb, hf, ht⟩

  revert hBoolWitness

finish_proof worker_cone_native_proof := by
  by_cases hBoolIn : ∃ rB ∈ C, rB.name = `Bool
  · obtain ⟨rB, hrBC, hrBName⟩ := hBoolIn
    have hBoolMemP : `Bool ∈ P.rows.map (·.name) := List.mem_map.mpr
      ⟨rB.rename ν, hHosts rB hrBC, by simp [Model.Row.rename, hrBName, ν.fixed `Bool (by decide)]⟩
    obtain ⟨B, T, F, pB, pT, pF, _, _⟩ := P.denotes.reserved.bool hBoolMemP
    let bools : Bools P.E := ⟨B, F, T⟩
    refine ⟨some bools, ?_, ?_, ?_⟩
    · intro h ⟨hres, d, hread, hsf⟩
      exact ⟨bools, rfl, workerHeadAt (ν := ν) hc (by decide) (by decide)
        (hKnownMatch.bool_true.symm.trans hres) (restrict_decl_some hread).2 hsf pT⟩
    · intro h ⟨hres, d, hread, hsf⟩
      exact ⟨bools, rfl, workerHeadAt (ν := ν) hc (by decide) (by decide)
        (hKnownMatch.bool_false.symm.trans hres) (restrict_decl_some hread).2 hsf pF⟩
    · intro b ff tt hrun
      obtain ⟨_, hdecB, eqF, eqT⟩ := hBoolWitness hrun
      have hKeepB : keepOfCone C decodeName b = true :=
        keepOfCone_eq_true_iff.mpr ⟨rB, hrBC, hrBName.symm ▸ hdecB⟩
      have hDenB : DenotesHead N b 0 bools.bool :=
        workerHeadAtOfCone (ν := ν) hc (by decide) hrBC (hrBName.symm ▸ hdecB) hrBName pB
      obtain ⟨dT, hrdT, hsfT⟩ : ∃ dT, W.decl tt = some dT ∧ dT.Safe := by
        obtain ⟨_, _, ⟨d, _, _, hget, _⟩, _⟩ := workerBooleanSlots (Layered.Stateful.Native.declsMapAgree_of_envRows hsnapE.1) hrun
        have hr : W.decl tt = some (declInfo d) := by
          simp only [W, maskWorld, show H tt = false by simpa using visible.2.2.2.1 tt eqT, Bool.false_eq_true, ↓reduceIte]
          rw [staticWorld_decl_rows hsnapE.1 tt, (env_get_rows hsnapE.1 _ _).mp hget]; rfl
        exact ⟨declInfo d, hr, hc.knownReservedSafe.2.2.2.1 tt _ eqT hr⟩
      obtain ⟨rT, hrTC, hrTName⟩ :=
        hSpellsInCone `Bool.true (by decide) (by decide) tt _ (hKnownMatch.bool_true.symm.trans eqT) hrdT hsfT
      have hKeepT : keepOfCone C decodeName tt = true :=
        keepOfCone_eq_true_iff.mpr ⟨rT, hrTC, hrTName ▸ hSpellsDecode `Bool.true (by decide) tt (hKnownMatch.bool_true.symm.trans eqT)⟩
      have hDenT : DenotesHead N tt 0 bools.tt :=
        workerHeadAt (ν := ν) hc (by decide) (by decide) (hKnownMatch.bool_true.symm.trans eqT) hrdT hsfT pT
      -- Also Bool.false from native.boolean
      have hrdF : ∃ dF, W.decl ff = some dF ∧ dF.Safe := by
        obtain ⟨_, _, _, d, getDecl⟩ :=
          workerBooleanSlots (Layered.Stateful.Native.declsMapAgree_of_envRows hsnapE.1) hrun
        have read : W.decl ff = some (declInfo d) := by
          simp only [W, maskWorld, show H ff = false by simpa using visible.2.2.2.2 ff eqF, Bool.false_eq_true, ↓reduceIte]
          rw [staticWorld_decl_rows hsnapE.1 ff, (env_get_rows hsnapE.1 _ _).mp getDecl]
          rfl
        exact ⟨declInfo d, read, hc.knownReservedSafe.2.2.2.2 ff _ eqF read⟩
      obtain ⟨dF, hreadF, hsfF⟩ := hrdF
      obtain ⟨rF, hrFC, hrFName⟩ :=
        hSpellsInCone `Bool.false (by decide) (by decide) ff dF (hKnownMatch.bool_false.symm.trans eqF) hreadF hsfF
      have hKeepF : keepOfCone C decodeName ff = true :=
        keepOfCone_eq_true_iff.mpr ⟨rF, hrFC, hrFName ▸ hSpellsDecode `Bool.false (by decide) ff (hKnownMatch.bool_false.symm.trans eqF)⟩
      have hDenF : DenotesHead N ff 0 bools.ff :=
        workerHeadAt (ν := ν) hc (by decide) (by decide) (hKnownMatch.bool_false.symm.trans eqF) hreadF hsfF pF
      exact ⟨bools, rfl, hKeepB, hKeepF, hKeepT, hDenB, hDenF, hDenT⟩
  · refine ⟨none, ?_, ?_, ?_⟩
    · rintro h ⟨hres, d, hread, hsf⟩
      exact (hBoolIn (hBoolOfCtor (.inl rfl) (hKnownMatch.bool_true.symm.trans hres)
        (restrict_decl_some hread).2 hsf).1).elim
    · rintro h ⟨hres, d, hread, hsf⟩
      exact (hBoolIn (hBoolOfCtor (.inr rfl) (hKnownMatch.bool_false.symm.trans hres)
        (restrict_decl_some hread).2 hsf).1).elim
    · intro _ _ _ hrun
      exact (hBoolIn (hBoolWitness hrun).1).elim

/-- The receipt runs in the physical environment. Its cone may hide fresh declarations
provided the five builtin slots used for native arithmetic remain visible. -/
theorem worker_cone_native_masked
    {s : parse.Input} {k : Model.K} {rows : U32 → Option env.Decl} {ev : env.Environment}
    {ctx : synthetic.Context} {gen : GenContextC} {decodeName : U32 → Option Model.Name}
    {C : List Model.Row} {P : Model.Pred} {ν : Model.Renaming}
    (hphysTerms : TermsPhysOK s.t) (hkeysS : NameKeysOK s.env)
    (hsnapE : EnvRows ev rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hEnvOK : EnvOK s.t ev ctx rows) (hKnownRes : KnownResolutions ev ctx ctx.known)
    (hKnownNew : nbe.Known.new ev ctx = .ok ctx.known)
    (hinv : Model.Inv k) (hsub : C ⊆ Model.logical k.entries)
    (hdecode : ∀ {h n}, DenotesName s h n → decodeName h = some n)
    (hHosts : Model.Hosts P ν C) (hClosed : Model.RowRefsClosed C)
    {H : U32 → Bool} (visible : KnownKept (staticWorld s.t ev ctx ctx.known) (fun n => !H n))
    (hc : PhysWorldCoupled (maskWorld (staticWorld s.t ev ctx ctx.known) H) gen decodeName C)
    (hKeepClosed : KeepClosed (maskWorld (staticWorld s.t ev ctx ctx.known) H) (keepOfCone C decodeName)) :
    ConeNativeVerified P ν (maskWorld (staticWorld s.t ev ctx ctx.known) H) gen decodeName C hc :=
  worker_cone_native_proof hphysTerms hkeysS hsnapE hEnvOK hKnownRes hKnownNew hinv
    hsub hdecode hHosts hClosed visible hc hKeepClosed

/-- A cached checker verifies native operations in every host of its closed logical cone. -/
theorem worker_cone_native
    {s : parse.Input} {k : Model.K} {rows : U32 → Option env.Decl} {ev : env.Environment}
    {ctx : synthetic.Context} {gen : GenContextC} {decodeName : U32 → Option Model.Name}
    {C : List Model.Row} {P : Model.Pred} {ν : Model.Renaming}
    (hphysTerms : TermsPhysOK s.t) (hkeysS : NameKeysOK s.env)
    (hsnapE : EnvRows ev rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hEnvOK : EnvOK s.t ev ctx rows) (hKnownRes : KnownResolutions ev ctx ctx.known)
    (hKnownNew : nbe.Known.new ev ctx = .ok ctx.known)
    (hinv : Model.Inv k) (hsub : C ⊆ Model.logical k.entries)
    (hdecode : ∀ {h n}, DenotesName s h n → decodeName h = some n)
    (hHosts : Model.Hosts P ν C) (hClosed : Model.RowRefsClosed C)
    (hc : PhysWorldCoupled (staticWorld s.t ev ctx ctx.known) gen decodeName C)
    (hKeepClosed : KeepClosed (staticWorld s.t ev ctx ctx.known) (keepOfCone C decodeName)) :
    ConeNativeVerified P ν (staticWorld s.t ev ctx ctx.known) gen decodeName C hc := by
  have visible : KnownKept (staticWorld s.t ev ctx ctx.known) (fun _ => !false) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have step := worker_cone_native_masked (s := s) (gen := gen) (H := fun _ => false) hphysTerms hkeysS hsnapE
    hEnvOK hKnownRes hKnownNew hinv hsub hdecode hHosts hClosed visible
  rw [maskWorld_false] at step
  exact step hc hKeepClosed

/-! ### 4. Headline worker certificate soundness -/

start_proof worker_declDerivesCert_sound_proof
    {s : parse.Input} {k : Model.K} {g : RepGhost} {ev : env.Environment}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hphysTerms : TermsPhysOK s.t) (hkeysS : NameKeysOK s.env) (henvRowsS : EnvRows s.env g.rows)
    (hjobs : RepJobs s k g)
    (hsafeSound : ∀ h d, g.rows h = some d → d.unsafe_ = false → d.«partial» = false →
      ∃ r ∈ Model.logical k.entries, DenotesRow s d r)
    (hsafePrefix : ∀ r ∈ Model.logical (k.entries.take idx), ∃ n d, g.rows n = some d ∧ DenotesRow s d r)
    (hsafeCone : ∀ r ∈ Model.cone e.spelled (k.entries.take idx) e.decl e.rows,
      ∃ n d, g.rows n = some d ∧ DenotesRow s d r)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hcert : DeclDerivesCert (staticWorld s.t ev job.context job.context.known)
      job.decl job.value job.theorem) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows := by
  have hjLt : j < s.jobs.val.length := by
    cases h : s.jobs.val[j]? with
    | none => rw [h] at hj; cases hj
    | some _ => exact List.getElem?_eq_some_iff.mp hj |>.1
  have hjobMem : job ∈ s.jobs.val := List.mem_of_getElem? hj
  have jobOK : JobOK s g.rows job := hjobs.jobs job hjobMem
  obtain ⟨e', he', _, ⟨row, hrowsEq, _, hdenRow⟩, hbody, hmentions, hspec, hspelled,
    hnatC, hboolC, hnatL, hstrL⟩ := hjobs.model.entries j hjLt
  have hjobEq : s.jobs.val[j]'hjLt = job := Option.some.inj ((List.getElem?_eq_getElem hjLt).symm.trans hj)
  have hidxEq : (deferredIndices k.entries)[j]'(hjobs.model.lenEq ▸ hjLt) = idx :=
    Option.some.inj ((List.getElem?_eq_getElem (hjobs.model.lenEq ▸ hjLt)).symm.trans hidx)
  rw [hidxEq] at he' hmentions hspec hnatC hboolC hnatL hstrL
  rw [hjobEq] at hdenRow hbody hspec hspelled
  have heEq : e' = e := Option.some.inj (he'.symm.trans he)
  subst e'
  let before := k.entries.take idx
  let C := Model.cone e.spelled before e.decl e.rows
  let W := staticWorld s.t ev job.context job.context.known
  let decodeName := workerDecodeName s
  have hspecShort : ∀ text, SpellingText text → ∀ h,
      synthetic.resolve s.env job.context text = Result.ok (some h) →
        ∃ nm, DenotesName s h nm ∧ arenaCell s.env.names h.val = some text := fun text ht h hr =>
    let ⟨nm, hd, hc, _⟩ := hspec text ht h hr; ⟨nm, hd, hc⟩
  let gen := workerGen s hkeysS job.context hspecShort
  have hEnvOK : EnvOK s.t ev job.context g.rows :=
    snapshot_envOK jobOK.env hsnapE.1 hsnapE.2.1 hsnapE.2.2
  have hKnownRes : KnownResolutions ev job.context job.context.known :=
    snapshot_knownResolutions hsnapE.2.1 jobOK.known
  have hKnownNew : nbe.Known.new ev job.context = .ok job.context.known :=
    known_new_nonlive jobOK.dead.1
  have hDecodeInj := workerDecodeName_inj hkeysS
  have hKnownMatch : GenKnownMatch W gen := workerGen_known hkeysS hspecShort jobOK.known
  have hSpellsDecode : ∀ sp ∈ fixedSpellings, ∀ h, gen.resolve sp = some h → decodeName h = some sp := by
    intro sp hsp h hr
    obtain ⟨_, hres⟩ := workerResolve_some hr
    obtain ⟨_, _, hcell⟩ := hspecShort _ (workerFixed_spellingText hsp) h hres
    exact workerDecodeName_of (workerSpellingDenotes_of_cell hkeysS hsp hcell)
  have hSpellsInCone : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ h d,
      gen.resolve sp = some h → W.decl h = some d → d.Safe → ∃ r ∈ C, r.name = sp := by
    intro sp hsp hfix h d hr hd hsafeD
    obtain ⟨_, hres⟩ := workerResolve_some hr
    obtain ⟨nm, hden, hcell, hmem⟩ := hspec _ (workerFixed_spellingText hsp) h hres
    have hspDen : DenotesName s h sp := workerSpellingDenotes_of_cell hkeysS hsp hcell
    have hnmEq : nm = sp := DenotesName.functional hden hspDen
    subst nm
    have hspIn : sp ∈ e.spelled := (hspelled sp hfix).mpr ⟨_, h, workerFixed_spellingText hsp, hres, hspDen⟩
    obtain ⟨r, hrAll, hrName⟩ := List.mem_map.mp hmem
    obtain ⟨raw, hraw, rfl⟩ := staticWorld_decl_some hsnapE.1 hd
    obtain ⟨r', hr'Log, hr'Den⟩ := hsafeSound h raw hraw hsafeD.1 hsafeD.2
    have hr'Name : r'.name = sp :=
      DenotesName.functional (henvRowsS.names h raw hraw ▸ hr'Den.name) hspDen
    have hrr' : r = r' := inv_row_eq_of_name hinv (allRows_take_subset hrAll)
      (logical_subset_allRows hr'Log) (hrName.trans hr'Name.symm)
    subst r'
    have hrLog : r ∈ Model.logical before :=
      List.mem_filter.mpr ⟨hrAll, (List.mem_filter.mp hr'Log).2⟩
    exact ⟨r, Model.cone_seed_mem hrLog (List.mem_append_left _ (List.mem_append_right _ (hrName.symm ▸ hspIn))), hrName⟩
  have hReadyInCone : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames →
      (sp ∈ e.spelled ∧ ∃ r ∈ Model.logical before, r.name = sp) →
      ∃ h d, gen.resolve sp = some h ∧ W.decl h = some d ∧ d.Safe ∧
        keepOfCone C decodeName h = true := by
    intro sp hsp hfix ⟨hspIn, r, hrLog, hrName⟩
    obtain ⟨text, h, hst, hres, hden⟩ := (hspelled sp hfix).mp hspIn
    obtain ⟨_, _, hcell, _⟩ := hspec text hst h hres
    have hcellSp := workerDenotes_nameCell hkeysS hsp hden
    have htextEq : text = toStr (sp.toStringWithSep "." false) :=
      Option.some.inj (hcell.symm.trans hcellSp)
    subst htextEq
    have hgen : gen.resolve sp = some h := workerResolve_eq hsp hres
    obtain ⟨h', raw, hraw, hdenR⟩ := hsafePrefix r hrLog
    have hh' : h' = h := DenotesName.inj hkeysS
      (henvRowsS.names h' raw hraw ▸ hdenR.name) (hrName ▸ hden)
    subst h'
    have hrSafe : r.unsafeFlag = false ∧ r.partialFlag = false := by
      have hs := (List.mem_filter.mp hrLog).2
      simpa only [Model.Row.safe, Bool.and_eq_true, Bool.not_eq_true'] using hs
    have hdecl : W.decl h = some (declInfo raw) := by
      rw [staticWorld_decl_rows hsnapE.1 h, hraw]; rfl
    have hrC : r ∈ C := Model.cone_seed_mem hrLog (List.mem_append_left _ (List.mem_append_right _ (hrName.symm ▸ hspIn)))
    exact ⟨h, declInfo raw, hgen, hdecl,
      ⟨hdenR.unsafeEq.trans hrSafe.1, hdenR.partialEq.trans hrSafe.2⟩,
      keepOfCone_eq_true_iff.mpr ⟨r, hrC, workerDecodeName_of (hrName ▸ hden)⟩⟩
  have hReserved : ∀ {sp : Model.Name}, toStr (sp.toStringWithSep "." false) ∈ reservedTexts →
      ∀ {h d}, gen.resolve sp = some h → W.decl h = some d → d.Safe := by
    intro sp hmem h d hr hd
    obtain ⟨_, hres⟩ := workerResolve_some hr
    obtain ⟨raw, hraw, rfl⟩ := staticWorld_decl_some hsnapE.1 hd
    exact jobOK.env.reservedResolved hmem hres hraw
  have hConeNoFree : ∀ h r d, r ∈ C → decodeName h = some r.name → W.decl h = some d →
      NoFree W.node d.ty ∧
      (∀ val hints, d.kind = .Definition val hints → NoFree W.node val) ∧
      (∀ np ni nm nmin rules k ind r', d.kind = .Recursor np ni nm nmin rules k ind →
        r' ∈ rules.val → NoFree W.node r'.rhs) := by
    intro h _ d _ _ hd
    obtain ⟨raw, hraw, rfl⟩ := staticWorld_decl_some hsnapE.1 hd
    exact ⟨Layered.Check.TermClosed.noFree (hEnvOK.tyClosed h raw hraw),
      fun v hs hk => Layered.Check.TermClosed.noFree (hEnvOK.valueClosed h raw v hs hraw hk).toTermClosed,
      fun np ni nm nmin rules k ind rl hk hr =>
        Layered.Check.TermClosed.noFree (hEnvOK.rhsClosed h raw np ni nm nmin rules k ind rl hraw hk hr)⟩
  have hConeRow : ∀ h r, r ∈ C → decodeName h = some r.name →
      ∃ d, W.decl h = some d ∧ PhysRowCoupled (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d r := by
    intro h r hrC hdec
    obtain ⟨j', raw, hraw, hden⟩ := hsafeCone r hrC
    have hdenJ : DenotesName s j' r.name := henvRowsS.names j' raw hraw ▸ hden.name
    have heq := DenotesName.inj hkeysS hdenJ (workerDecodeName_denotes hdec)
    subst j'
    exact ⟨declInfo raw, by rw [staticWorld_decl_rows hsnapE.1 h, hraw]; rfl, workerRowCoupled hden⟩
  have hNatInConeOf : ((∃ r ∈ C, Model.RowHasNatTree r) ∨ Model.DeclHasNatTree e.decl) →
      NatLitInCone W gen C decodeName := fun htrig sp hsp => by
    have ⟨hf1, hf2⟩ := fixedOfNatLit hsp
    exact hReadyInCone sp hf1 hf2 (hnatL htrig sp hsp)
  have hStrInConeOf : ((∃ r ∈ C, Model.RowHasStrTree r) ∨ Model.DeclHasStrTree e.decl) →
      StrLitInCone W gen C decodeName := fun htrig sp hsp => by
    have ⟨hf1, hf2⟩ := fixedOfStrLit hsp
    exact hReadyInCone sp hf1 hf2 (hstrL htrig sp hsp)
  intro hClosed P ν hHosts _

  clear * - hphysTerms hkeysS henvRowsS hsafeSound hinv he hsnapE hcert jobOK row hrowsEq hdenRow
    hbody hmentions hspelled hnatC hboolC hnatL hstrL hEnvOK hKnownRes hKnownNew hDecodeInj
    hKnownMatch hSpellsDecode hSpellsInCone hReserved hConeNoFree hConeRow hNatInConeOf hStrInConeOf
    P ν hClosed hHosts hReadyInCone hspecShort

resume_proof worker_declDerivesCert_sound_proof := by
  have hc : PhysWorldCoupled W gen decodeName C := {
    decodeInj := hDecodeInj
    coneSafe := fun r hrC => by
      have hs := (List.mem_filter.mp ((Model.cone_sublist _ _ _ _).subset hrC)).2
      simpa only [Model.Row.safe, Bool.and_eq_true, Bool.not_eq_true'] using hs
    coneRow := hConeRow
    coneNoFree := hConeNoFree
    knownMatch := hKnownMatch
    spellingsDecode := hSpellsDecode
    spellingsInCone := hSpellsInCone
    levelsAgree := fun _ _ h => workerLevelsAgree h
    knownReservedSafe := knownReservedSafe hKnownMatch (fun _ res _ _ hr hd => hReserved res hr hd)
    natCtorsResolved := fun n d hr hd hsafeD => by
      obtain ⟨r, hrC, hrName⟩ := hSpellsInCone `Nat (by decide) (by decide) n d hr hd hsafeD
      have hr' : workerResolve s.env job.context `Nat = some n := hr
      have hspIn : `Nat ∈ e.spelled := (hspelled `Nat (by decide)).mpr
        ⟨_, n, workerFixed_spellingText (by decide), (workerResolve_some hr').2,
          workerDecodeName_denotes (hSpellsDecode `Nat (by decide) n hr)⟩
      have ⟨hZ, hS⟩ := hnatC ⟨hspIn, r, (Model.cone_sublist _ _ _ _).subset hrC, hrName⟩
      obtain ⟨h1, d1, r1, hd1, hs1, _⟩ := hReadyInCone `Nat.zero (by decide) (by decide) hZ
      obtain ⟨h2, d2, r2, hd2, hs2, _⟩ := hReadyInCone `Nat.succ (by decide) (by decide) hS
      exact ⟨⟨h1, d1, r1, hd1, hs1⟩, ⟨h2, d2, r2, hd2, hs2⟩⟩
    boolCtorsResolved := fun n d hr hd hsafeD => by
      obtain ⟨r, hrC, hrName⟩ := hSpellsInCone `Bool (by decide) (by decide) n d hr hd hsafeD
      have hr' : workerResolve s.env job.context `Bool = some n := hr
      have hspIn : `Bool ∈ e.spelled := (hspelled `Bool (by decide)).mpr
        ⟨_, n, workerFixed_spellingText (by decide), (workerResolve_some hr').2,
          workerDecodeName_denotes (hSpellsDecode `Bool (by decide) n hr)⟩
      have ⟨hT, hF⟩ := hboolC ⟨hspIn, r, (Model.cone_sublist _ _ _ _).subset hrC, hrName⟩
      obtain ⟨h1, d1, r1, hd1, hs1, _⟩ := hReadyInCone `Bool.true (by decide) (by decide) hT
      obtain ⟨h2, d2, r2, hd2, hs2, _⟩ := hReadyInCone `Bool.false (by decide) (by decide) hF
      exact ⟨⟨h1, d1, r1, hd1, hs1⟩, ⟨h2, d2, r2, hd2, hs2⟩⟩
    coneLevelsScoped := fun r hrC => workerRowLevels (hHosts r hrC)
    natLitInCone := fun h => hNatInConeOf (.inl h)
    strLitInCone := fun text ⟨r, hrC, hstr⟩ =>
      (hStrInConeOf (.inl ⟨r, hrC, rowHasStrTree_of_rowHasString hstr⟩)).toHeads text }

  revert hc

resume_proof worker_declDerivesCert_sound_proof := by
  have hKeepClosed := worker_keep_closed hc hClosed (fun hr => hStrInConeOf (.inl hr))
  suffices hNatVer : ConeNativeVerified P ν W gen decodeName C hc by
    -- Shared mentions/nat/str bridge from `e.decl`
    have hMentionsOf : ∀ {eH : U32} {tM : Model.Term},
        PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName eH tM →
        (∀ nm ∈ tM.mentions, nm ∈ e.decl.mentions) →
        ∀ c dc, CTermNames W.node eH c → W.decl c = some dc → dc.Safe →
          ∃ r ∈ C, decodeName c = some r.name := by
      intro eH tM hpt hsub c dc hcn hdc hsf
      have hNodesEq : (fun u : U32 => nodesOfWorld W u.val) = W.node := funext (nodesOfWorld_u32 W)
      obtain ⟨nm, hdec, hmem⟩ := ctermNames_in_mentions hpt (hNodesEq ▸ hcn)
      have hnmMent : nm ∈ e.decl.mentions := hsub nm hmem
      obtain ⟨r', hr'All, hr'Name⟩ := List.mem_map.mp (hmentions nm hnmMent)
      obtain ⟨raw, hraw, rfl⟩ := staticWorld_decl_some hsnapE.1 hdc
      obtain ⟨r'', hr''Log, hr''Den⟩ := hsafeSound c raw hraw hsf.1 hsf.2
      have hr''Name : r''.name = nm :=
        DenotesName.functional (henvRowsS.names c raw hraw ▸ hr''Den.name) (workerDecodeName_denotes hdec)
      have heq := inv_row_eq_of_name hinv (allRows_take_subset hr'All)
        (logical_subset_allRows hr''Log) (hr'Name.trans hr''Name.symm)
      subst r''
      have hr'Log : r' ∈ Model.logical before :=
        List.mem_filter.mpr ⟨hr'All, (List.mem_filter.mp hr''Log).2⟩
      exact ⟨r', Model.cone_seed_mem hr'Log (List.mem_append_left _ (List.mem_append_left _ (hr'Name.symm ▸ hnmMent))), hr'Name.symm ▸ hdec⟩
    have hRowOf := hinv.rows idx e he
    have hNodesEq : (fun u : U32 => nodesOfWorld W u.val) = W.node := funext (nodesOfWorld_u32 W)
    have hps : List.Forall₂ (fun h nm => decodeName h = some nm) job.decl.params.val row.params :=
      hdenRow.params.imp fun _ _ h => workerDecodeName_of h
    have hty : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName job.decl.ty row.type :=
      workerTermTree hdenRow.type
    have hnoFreeTy : NoFree W.node job.decl.ty := Layered.Check.TermClosed.noFree jobOK.closed.1
    -- Dispatch the 4 safe declaration kinds of `JobBodyMatches`
    cases hdecl : e.decl <;> rw [hdecl] at hbody hRowOf hmentions hnatL hstrL
    all_goals try exact hbody.elim
    · -- axiom sig u
      rename_i sig u
      cases u
      · -- axiom sig false
        obtain ⟨hvalNone, hthmFalse⟩ := hbody
        obtain ⟨_, _, _, hrowsDef⟩ := hRowOf
        have hrowEq : row = ⟨sig.name, sig.params, sig.type, .axiom, false, false⟩ :=
          List.cons.inj (hrowsEq.symm.trans hrowsDef) |>.1
        have hps' : List.Forall₂ (fun h nm => decodeName h = some nm) job.decl.params.val sig.params := by
          rw [hrowEq] at hps; exact hps
        have hty' : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName job.decl.ty sig.type := by
          rw [hrowEq] at hty; exact hty
        have hcert' : DeclDerivesCert W job.decl none false := by
          simpa only [hvalNone, hthmFalse] using hcert
        exact constCheckEv_of_derives (val := none) hc hHosts hClosed hKeepClosed hNatVer hcert'
          jobOK.params hps' hty' hnoFreeTy
          (hMentionsOf hty' (fun nm h => by rw [hdecl]; exact h))
          (fun hn => hNatInConeOf (.inr (by
            rw [hdecl]; exact workerTree_hasNat hty' (hNodesEq.symm ▸ hn))))
          (fun hs => hStrInConeOf (.inr (by
            rw [hdecl]; exact workerTree_hasStr hty' (hNodesEq.symm ▸ hs))))
          trivial
      · exact hbody.elim
    · -- definition sig v hints safety
      rename_i sig v hints safety
      cases safety
      · -- safe
        obtain ⟨vh, hvalSome, hdenV, hthmFalse⟩ := hbody
        obtain ⟨_, _, _, hrowsDef⟩ := hRowOf
        have hrowEq : row = ⟨sig.name, sig.params, sig.type, .definition v hints, false, false⟩ :=
          List.cons.inj (hrowsEq.symm.trans hrowsDef) |>.1
        have hps' : List.Forall₂ (fun h nm => decodeName h = some nm) job.decl.params.val sig.params := by
          rw [hrowEq] at hps; exact hps
        have hty' : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName job.decl.ty sig.type := by
          rw [hrowEq] at hty; exact hty
        have hvTree : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName vh v :=
          workerTermTree hdenV
        have hnoFreeV : NoFree W.node vh :=
          Layered.Check.TermClosed.noFree (jobOK.closed.2 vh (by simp [hvalSome]))
        have hcert' : DeclDerivesCert W job.decl (some vh) false := by
          simpa only [hvalSome, hthmFalse] using hcert
        exact constCheckEv_of_derives (val := some v) hc hHosts hClosed hKeepClosed hNatVer hcert'
          jobOK.params hps' hty' hnoFreeTy
          (hMentionsOf hty' (fun nm h => by rw [hdecl]; exact List.mem_append_left _ h))
          (fun hn => hNatInConeOf (.inr (by
            rw [hdecl]; exact .inl (workerTree_hasNat hty' (hNodesEq.symm ▸ hn)))))
          (fun hs => hStrInConeOf (.inr (by
            rw [hdecl]; exact .inl (workerTree_hasStr hty' (hNodesEq.symm ▸ hs)))))
          ⟨hvTree, hnoFreeV,
            hMentionsOf hvTree (fun nm h => by rw [hdecl]; exact List.mem_append_right _ h),
            fun hn => hNatInConeOf (.inr (by
              rw [hdecl]; exact .inr (workerTree_hasNat hvTree (hNodesEq.symm ▸ hn)))),
            fun hs => hStrInConeOf (.inr (by
              rw [hdecl]; exact .inr (workerTree_hasStr hvTree (hNodesEq.symm ▸ hs))))⟩
      · exact hbody.elim
      · exact hbody.elim
    · -- theorem sig v
      rename_i sig v
      obtain ⟨vh, hvalSome, hdenV, hthmTrue⟩ := hbody
      obtain ⟨_, _, _, hrowsDef⟩ := hRowOf
      have hrowEq : row = ⟨sig.name, sig.params, sig.type, .opaque, false, false⟩ :=
        List.cons.inj (hrowsEq.symm.trans hrowsDef) |>.1
      have hps' : List.Forall₂ (fun h nm => decodeName h = some nm) job.decl.params.val sig.params := by
        rw [hrowEq] at hps; exact hps
      have hty' : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName job.decl.ty sig.type := by
        rw [hrowEq] at hty; exact hty
      have hvTree : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName vh v :=
        workerTermTree hdenV
      have hnoFreeV : NoFree W.node vh :=
        Layered.Check.TermClosed.noFree (jobOK.closed.2 vh (by simp [hvalSome]))
      have hcert' : DeclDerivesCert W job.decl (some vh) true := by
        simpa only [hvalSome, hthmTrue] using hcert
      exact constCheckEv_of_derives (val := some v) hc hHosts hClosed hKeepClosed hNatVer hcert'
        jobOK.params hps' hty' hnoFreeTy
        (hMentionsOf hty' (fun nm h => by rw [hdecl]; exact List.mem_append_left _ h))
        (fun hn => hNatInConeOf (.inr (by
          rw [hdecl]; exact .inl (workerTree_hasNat hty' (hNodesEq.symm ▸ hn)))))
        (fun hs => hStrInConeOf (.inr (by
          rw [hdecl]; exact .inl (workerTree_hasStr hty' (hNodesEq.symm ▸ hs)))))
        ⟨hvTree, hnoFreeV,
          hMentionsOf hvTree (fun nm h => by rw [hdecl]; exact List.mem_append_right _ h),
          fun hn => hNatInConeOf (.inr (by
            rw [hdecl]; exact .inr (workerTree_hasNat hvTree (hNodesEq.symm ▸ hn)))),
          fun hs => hStrInConeOf (.inr (by
            rw [hdecl]; exact .inr (workerTree_hasStr hvTree (hNodesEq.symm ▸ hs))))⟩
    · -- opaque sig v u
      rename_i sig v u
      cases u
      · obtain ⟨vh, hvalSome, hdenV, hthmFalse⟩ := hbody
        obtain ⟨_, _, _, hrowsDef⟩ := hRowOf
        have hrowEq : row = ⟨sig.name, sig.params, sig.type, .opaque, false, false⟩ :=
          List.cons.inj (hrowsEq.symm.trans hrowsDef) |>.1
        have hps' : List.Forall₂ (fun h nm => decodeName h = some nm) job.decl.params.val sig.params := by
          rw [hrowEq] at hps; exact hps
        have hty' : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName job.decl.ty sig.type := by
          rw [hrowEq] at hty; exact hty
        have hvTree : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName vh v :=
          workerTermTree hdenV
        have hnoFreeV : NoFree W.node vh :=
          Layered.Check.TermClosed.noFree (jobOK.closed.2 vh (by simp [hvalSome]))
        have hcert' : DeclDerivesCert W job.decl (some vh) false := by
          simpa only [hvalSome, hthmFalse] using hcert
        exact constCheckEv_of_derives (val := some v) hc hHosts hClosed hKeepClosed hNatVer hcert'
          jobOK.params hps' hty' hnoFreeTy
          (hMentionsOf hty' (fun nm h => by rw [hdecl]; exact List.mem_append_left _ h))
          (fun hn => hNatInConeOf (.inr (by
            rw [hdecl]; exact .inl (workerTree_hasNat hty' (hNodesEq.symm ▸ hn)))))
          (fun hs => hStrInConeOf (.inr (by
            rw [hdecl]; exact .inl (workerTree_hasStr hty' (hNodesEq.symm ▸ hs)))))
          ⟨hvTree, hnoFreeV,
            hMentionsOf hvTree (fun nm h => by rw [hdecl]; exact List.mem_append_right _ h),
            fun hn => hNatInConeOf (.inr (by
              rw [hdecl]; exact .inr (workerTree_hasNat hvTree (hNodesEq.symm ▸ hn)))),
            fun hs => hStrInConeOf (.inr (by
              rw [hdecl]; exact .inr (workerTree_hasStr hvTree (hNodesEq.symm ▸ hs))))⟩
      · exact hbody.elim

finish_proof worker_declDerivesCert_sound_proof := by
  apply worker_cone_native hphysTerms hkeysS hsnapE hEnvOK hKnownRes hKnownNew hinv
    _ (fun h => workerDecodeName_of h) hHosts hClosed hc hKeepClosed
  intro r hr
  have h1 := (Model.cone_sublist _ _ _ _).subset hr
  exact List.mem_filter.mpr ⟨allRows_take_subset (List.mem_filter.mp h1).1, (List.mem_filter.mp h1).2⟩

/-- A `DeclDerivesCert` on the worker's static world `staticWorld s.t ev job.context job.context.known`
discharges `Model.Checks e.spelled (k.entries.take idx) e.decl e.rows` for a queued safe job. -/
theorem worker_declDerivesCert_sound
    {s : parse.Input} {k : Model.K} {g : RepGhost} {ev : env.Environment}
    {j idx : Nat} {job : parse.Job} {e : Model.Entry}
    (hphysTerms : TermsPhysOK s.t) (hkeysS : NameKeysOK s.env) (henvRowsS : EnvRows s.env g.rows)
    (hjobs : RepJobs s k g)
    (hsafeSound : ∀ h d, g.rows h = some d → d.unsafe_ = false → d.«partial» = false →
      ∃ r ∈ Model.logical k.entries, DenotesRow s d r)
    (hsafePrefix : ∀ r ∈ Model.logical (k.entries.take idx), ∃ n d, g.rows n = some d ∧ DenotesRow s d r)
    (hsafeCone : ∀ r ∈ Model.cone e.spelled (k.entries.take idx) e.decl e.rows,
      ∃ n d, g.rows n = some d ∧ DenotesRow s d r)
    (hinv : Model.Inv k)
    (hj : s.jobs.val[j]? = some job)
    (hidx : (deferredIndices k.entries)[j]? = some idx)
    (he : k.entries[idx]? = some e)
    (hsnapE : EnvRows ev g.rows ∧ EnvSnapshotOf ev s.env ∧ FlushNameKeysOK ev)
    (hcert : DeclDerivesCert (staticWorld s.t ev job.context job.context.known)
      job.decl job.value job.theorem) :
    Model.Checks e.spelled (k.entries.take idx) e.decl e.rows :=
  worker_declDerivesCert_sound_proof hphysTerms hkeysS henvRowsS hjobs
    hsafeSound hsafePrefix hsafeCone hinv hj hidx he hsnapE hcert

end Layered.Stateful.WorkerSoundP

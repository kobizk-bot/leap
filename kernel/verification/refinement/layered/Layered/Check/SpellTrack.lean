import Layered.Check.PackageContext
import Layered.Check.EnvInsert
import Layered.Check.NativeFrame
import Layered.Check.InternName

/-!
# The spelling cache across row writes

`SpellTrack` follows an environment since a capture through writes of rows whose names are not spellings: every spelling text keeps its name, and the row of every spelling slot is present exactly when it was; a write of a spelling row refreshes the context instead. A captured (non-live) context resolves without reading the environment, so it still resolves every spelling as the input does (`SpellTrack.cached`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement Leap.Refinement.Terms

namespace Layered.Check

/-- At a captured (non-live) context a resolution reads only the context's slots, not the environment. -/
theorem resolve_nonlive_env {ev ev' : env.Environment} {ctx : synthetic.Context} (hl : ctx.live = false)
    (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  unfold synthetic.resolve
  simp only [hl, Bool.false_eq_true, ↓reduceIte]

/-- A name that is not a spelling has a text that is not a kernel spelling. -/
theorem is_spelling_false {ev : env.Environment} {n : U32} (hwf : ArenaWF ev.names)
    (h : synthetic.is_spelling ev n = Result.ok false) :
    ∀ text, arenaCell ev.names n.val = some text → ¬ SpellingText text := by
  intro text hc hs
  have hcv : (UScalar.cast .Usize n).val = n.val := by simp
  unfold synthetic.is_spelling at h
  simp only [env.Environment.impl.names, lift, bind_ok] at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlenVal : len.val = arenaLen ev.names := arena_len_of_bounded hwf.bounded hlen
  have hlt : (UScalar.cast .Usize n).val < len.val := by
    rw [hcv, hlenVal]; exact hwf.some_lt hc
  have hnotge : ¬ ((UScalar.cast .Usize n) ≥ len) := by
    change ¬ (len.val ≤ (UScalar.cast .Usize n).val); omega
  simp only [hnotge, ↓reduceIte] at h
  obtain ⟨er, her, h⟩ := bind_eq_ok h
  obtain ⟨s, hsref, h⟩ := bind_eq_ok h
  have hcell : arenaCell ev.names n.val = some s := by
    have := hwf.arenaCell_of_get_uncached her hsref
    rwa [hcv] at this
  have hsame : s = text := Option.some.inj (hcell.symm.trans hc)
  subst hsame
  simp only [alloc.sync.Arc.as_ref] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, -⟩ := spelling_position hs
  cases Result.ok_injective (ho.symm.trans hi)
  simp [core.option.Option.is_some] at h
/-- Under idle views a spelling is the named row when it is present. -/
theorem spelling_idle_rows {inp : parse.Input} {rows : U32 → Option env.Decl} (hr : EnvRows inp.env rows)
    (idle : inp.views.current = none)
    (localLen : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash inp.views.local = Result.ok 0#usize)
    {text : Str} {o : Option U32} (hn : nameGet inp.env text = Result.ok o) :
    parse.views.Input.spelling inp text = Result.ok (o.bind fun n => if (rows n).isSome then some n else none) := by
  unfold parse.views.Input.spelling
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [show storage.Map.get _ _ _ _ _ _ _ _ _ _ = Result.ok o from hn, bind_ok]
  cases o with
  | none => rfl
  | some val =>
    simp only [parse.views.Input.visible_constant, localLen, bind_ok, ↓reduceIte,
      env.Environment.impl.decls, storage.Map.contains_key, alloc.sync.Arc.deref]
    have row := hr.map val
    unfold lookupDeclInMap at row
    rw [row, bind_ok]
    cases hrv : rows val <;> simp [hrv, parse.views.ModuleViews.visible, idle, core.bool.Bool.then_some]
/-- Since a capture at `e0` with rows `rows0`, the environment `e` with rows `rows` keeps every spelling: the
spelling texts name the same slots, and the row of every spelling slot is present exactly when it was. -/
structure SpellTrack (e0 e : env.Environment) (rows0 rows : U32 → Option env.Decl) : Prop where
  names : ∀ text, SpellingText text → nameGet e text = nameGet e0 text
  rows : ∀ text n, SpellingText text → nameGet e0 text = Result.ok (some n) →
    (rows n).isSome = (rows0 n).isSome

theorem SpellTrack.refl (e : env.Environment) (rows : U32 → Option env.Decl) : SpellTrack e e rows rows :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Writing a row whose name is not a spelling keeps the track. -/
theorem SpellTrack.insert {e0 e e' : env.Environment} {rows0 rows : U32 → Option env.Decl}
    {d : env.Decl} (T : SpellTrack e0 e rows0 rows) (hr : EnvRows e rows) (hnt : NameTablesOK e)
    (hns : synthetic.is_spelling e d.name = Result.ok false)
    (hi : env.Environment.insert e d = Result.ok (.Ok (), e')) :
    SpellTrack e0 e' rows0 (Function.update rows d.name (some d)) := by
  obtain ⟨-, -, -, hm, -, -⟩ := env_insert_rows hr hi
  have hng : ∀ text, nameGet e' text = nameGet e text := fun text => by unfold nameGet; rw [hm]
  refine ⟨fun text h => (hng text).trans (T.names text h), fun text n ht hn => ?_⟩
  have hne : n ≠ d.name := by
    rintro rfl
    exact is_spelling_false hnt.1 hns text (hnt.2.2.2.2.2.1 text d.name ((T.names text ht).trans hn)) ht
  rw [Function.update_of_ne hne]
  exact T.rows text n ht hn
/-- A step that writes no row and keeps the spelling texts' slots keeps the track. -/
theorem SpellTrack.keep {e0 e e' : env.Environment} {rows0 rows : U32 → Option env.Decl}
    (T : SpellTrack e0 e rows0 rows)
    (hnames : ∀ text, SpellingText text → nameGet e' text = nameGet e text) :
    SpellTrack e0 e' rows0 rows :=
  ⟨fun text h => (hnames text h).trans (T.names text h), T.rows⟩

/-- A step that keeps which rows are present keeps the track. -/
theorem SpellTrack.rowsPresent {e0 e : env.Environment} {rows0 rows rows' : U32 → Option env.Decl}
    (T : SpellTrack e0 e rows0 rows) (hp : ∀ n, (rows' n).isSome = (rows n).isSome) :
    SpellTrack e0 e rows0 rows' :=
  ⟨T.names, fun text n h hn => (hp n).trans (T.rows text n h hn)⟩

/-- At an input whose context, views and generations are those of a fresh capture, a tracked environment keeps the
cache clean. -/
theorem SpellTrack.cached {cap inp : parse.Input} {rows0 rows : U32 → Option env.Decl}
    (T : SpellTrack cap.env inp.env rows0 rows) (hr0 : EnvRows cap.env rows0) (hr : EnvRows inp.env rows)
    (cache : CachedContextOK cap) (nameMap : NameMapTotal cap.env)
    (hctx : inp.context = cap.context) (hv : inp.views = cap.views) (hgen : inp.generations = cap.generations) :
    CachedContextOK inp := by
  obtain ⟨hres, hlive, hle, hspell⟩ := cache
  refine ⟨fun i text o ht hk => ?_, by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hle,
    fun text hst o ho => ?_⟩
  · rw [hctx, resolve_nonlive_env hlive]
    exact hres i text o ht (by rw [← hctx]; exact hk)
  · obtain ⟨o', hn0⟩ := nameMap text
    have hn : nameGet inp.env text = Result.ok o' := (T.names text hst).trans hn0
    have hsp : parse.views.Input.spelling inp text = parse.views.Input.spelling cap text := by
      rw [spelling_rows hr hn, spelling_rows hr0 hn0]
      cases o' with
      | none => rfl
      | some n =>
        have hsame : parse.views.Input.visible_constant inp n = parse.views.Input.visible_constant cap n := by
          unfold parse.views.Input.visible_constant
          rw [hv]
        simp only [spellingWithRows, hsame, hv, T.rows text n hst hn0]
    rw [hctx, resolve_nonlive_env hlive]
    exact hspell text hst o (by rw [← hsp]; exact ho)
/-- The cached context of `inp` is the one captured fresh at `cap`, and since then the environment only
wrote tracked rows. -/
structure CacheTrack (cap inp : parse.Input) : Prop where
  cache : CachedContextOK cap
  route : SpellingRouteTotal cap
  capturedTotal : NameMapTotal cap.env
  track : ∃ rows0 rows, EnvRows cap.env rows0 ∧ EnvRows inp.env rows ∧ SpellTrack cap.env inp.env rows0 rows
  tables : NameTablesOK inp.env
  total : NameMapTotal inp.env
  context : inp.context = cap.context
  views : inp.views = cap.views
  generations : inp.generations = cap.generations

theorem CacheTrack.cached {cap inp : parse.Input} (T : CacheTrack cap inp) : CachedContextOK inp := by
  obtain ⟨rows0, rows, hr0, hr, S⟩ := T.track
  exact S.cached hr0 hr T.cache T.capturedTotal T.context T.views T.generations

/-- A fresh capture starts a track at itself. -/
theorem CacheTrack.start {inp : parse.Input} {rows : U32 → Option env.Decl} (cache : CachedContextOK inp)
    (route : SpellingRouteTotal inp)
    (total : NameMapTotal inp.env) (hr : EnvRows inp.env rows) (hnt : NameTablesOK inp.env) :
    CacheTrack inp inp :=
  ⟨cache, route, total, ⟨rows, rows, hr, hr, SpellTrack.refl _ _⟩, hnt, total, rfl, rfl, rfl⟩

/-- Refreshing the context of a tracked input starts a track at its output. -/
theorem CacheTrack.refresh {cap inp out : parse.Input} {force : Bool} (T : CacheTrack cap inp)
    (built : ContextBuilt inp) (h : parse.views.Input.refresh_context inp force = Result.ok out) :
    CacheTrack out out := by
  obtain ⟨hout, -, -, hcache⟩ := refresh_context_cached built h
  obtain ⟨rows0, rows, hr0, hrw, S⟩ := T.track
  have henv : out.env = inp.env := by rw [hout]
  have hviews : out.views = cap.views := by rw [hout]; exact T.views
  exact CacheTrack.start (inp := out) (rows := rows) hcache
    (SpellingRouteTotal.of_frame T.route hviews (fun text hst => by rw [henv]; exact S.names text hst))
    (by rw [henv]; exact T.total) (by rw [henv]; exact hrw) (by rw [henv]; exact T.tables)
/-- A step that keeps the environment and the context fields keeps the track. -/
theorem CacheTrack.congr {cap inp inp' : parse.Input} (T : CacheTrack cap inp) (he : inp'.env = inp.env)
    (hc : inp'.context = inp.context) (hv : inp'.views = inp.views) (hg : inp'.generations = inp.generations) :
    CacheTrack cap inp' := by
  obtain ⟨rows0, rows, hr0, hrw, S⟩ := T.track
  refine ⟨T.cache, T.route, T.capturedTotal, ⟨rows0, rows, hr0, ?_, ?_⟩, ?_, ?_,
    hc.trans T.context, hv.trans T.views, hg.trans T.generations⟩
  · rw [he]; exact hrw
  · rw [he]; exact S
  · rw [he]; exact T.tables
  · rw [he]; exact T.total
/-- Writing a row whose name is not a spelling keeps the track; a spelling row goes through `CacheTrack.refresh`. -/
theorem CacheTrack.insert {cap inp : parse.Input} {d : env.Decl} {e : env.Environment} (T : CacheTrack cap inp)
    (hns : synthetic.is_spelling inp.env d.name = Result.ok false)
    (hi : env.Environment.insert inp.env d = Result.ok (.Ok (), e)) : CacheTrack cap { inp with env := e } := by
  obtain ⟨rows0, rows, hr0, hrw, S⟩ := T.track
  obtain ⟨-, hrw', hn, hm, hk, hint⟩ := env_insert_rows hrw hi
  refine ⟨T.cache, T.route, T.capturedTotal, ⟨rows0, _, hr0, hrw', S.insert hrw T.tables hns hi⟩,
    T.tables.congr hn hm hk hint, ?_, T.context, T.views, T.generations⟩
  unfold NameMapTotal nameGet
  rw [hm]
  exact T.total
/-- A write of a row whose name is not a spelling, refused or not, keeps the track. -/
theorem CacheTrack.insertAny {cap inp : parse.Input} {d : env.Decl} {e : env.Environment}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (T : CacheTrack cap inp)
    (hns : synthetic.is_spelling inp.env d.name = Result.ok false)
    (hi : env.Environment.insert inp.env d = Result.ok (r, e)) : CacheTrack cap { inp with env := e } := by
  cases r with
  | Ok u => cases u; exact T.insert hns hi
  | Err x => rw [env_insert_err hi]; exact T

end Layered.Check

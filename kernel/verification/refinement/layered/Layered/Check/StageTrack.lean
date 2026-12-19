import Layered.Check.SpellTrack
import Layered.Check.GenerateInner
import Layered.Check.FreshUniverse
import Layered.Check.CheckBlockBasics
import Layered.Check.GenerateInnerCalls

/-!
# A clean context cache along an inductive block

Each step of an inductive block writes rows, replaces present rows, interns a name that is not a spelling, or leaves the environment and the context fields alone. `CacheTracked` (the input's context is tracked from some earlier input) survives all of them, so the cache is clean at every stage entry and at the block's end.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- The input's cached context is tracked from a fresh capture. -/
def CacheTracked (inp : parse.Input) : Prop := ∃ cap, CacheTrack cap inp

theorem CacheTracked.cached {inp : parse.Input} (T : CacheTracked inp) : CachedContextOK inp :=
  T.elim fun _ T => T.cached

theorem CacheTracked.congr {inp inp' : parse.Input} (T : CacheTracked inp) (he : inp'.env = inp.env)
    (hc : inp'.context = inp.context) (hv : inp'.views = inp.views)
    (hg : inp'.generations = inp.generations) :
    CacheTracked inp' :=
  T.elim fun cap T => ⟨cap, T.congr he hc hv hg⟩

/-- Replacing a present row keeps the track from the same capture. -/
theorem CacheTrack.replace {cap inp out : parse.Input} {d : env.Decl} (T : CacheTrack cap inp)
    (hp : ∃ x, lookupDeclInMap inp.env.decls d.name = Result.ok (some x)) (h : inductive.replace inp d = Result.ok out) :
    CacheTrack cap out := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨e, hpu, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨rows0, rows, hr0, hrw, S⟩ := T.track
  obtain ⟨hrw', hn, hm, hk, hint⟩ := env_put_rows hrw hpu rfl rfl rfl rfl rfl
  obtain ⟨x, hx⟩ := hp
  have hpres : ∀ n, (Function.update rows d.name (some d) n).isSome = (rows n).isSome := fun n => by
    by_cases hn' : n = d.name
    · rw [hn']
      have := hrw.map d.name
      rw [hx] at this
      rw [Function.update_self, ← Result.ok_injective this]; rfl
    · rw [Function.update_of_ne hn']
  have S' := (S.keep (fun text _ => by unfold nameGet; rw [hm])).rowsPresent hpres
  exact ⟨T.cache, T.route, T.capturedTotal, ⟨rows0, _, hr0, hrw', S'⟩,
    T.tables.congr hn hm hk hint, by unfold NameMapTotal nameGet; rw [hm]; exact T.total, T.context, T.views, T.generations⟩

/-- `Input::insert_decl_arc` (`parse.rs`) keeps the cache tracked, from the same capture or, when it refreshes the
context after inserting a spelling, from a fresh capture at its output with the same spelling lookups. Route: split on
the insert's verdict and `is_spelling` (it reads only `names`, which the insert keeps). A refused insert leaves the
environment (`env_insert_err`): `cap`. A non-spelling insert: `cap`, by `CacheTrack.insert`. A spelling insert:
`CacheTrack.start` at the output, with `refresh_context_cached_of_wf` for the cache (its three premises are those of
`T.cached`, which do not read the environment), `SpellingRouteTotal.of_frame T.route`, and the post-insert rows and
name tables of `env_insert_rows`; the insert keeps `name_map`, so the spelling lookups are `cap`'s. -/
theorem CacheTrack.insert_decl_arc {cap inp out : parse.Input} {d : alloc.sync.Arc env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (T : CacheTrack cap inp)
    (h : parse.Input.insert_decl_arc inp d = Result.ok (r, out)) :
    ∃ cap', CacheTrack cap' out ∧ ∀ text, SpellingText text → nameGet cap'.env text = nameGet cap.env text := by
  unfold parse.Input.insert_decl_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨answer, ev⟩, hia, h⟩ := bind_eq_ok h
  have hi : env.Environment.insert inp.env d = Result.ok (answer, ev) := by
    simpa only [env.Environment.insert, lift, alloc.sync.Arc.new, bind_ok] using hia
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases answer with
  | Err err =>
    cases Result.ok_injective h
    rw [env_insert_err hi]
    exact ⟨cap, T, fun _ _ => rfl⟩
  | Ok u =>
    cases u
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨rows0, rows, hr0, hr, spell⟩ := T.track
    obtain ⟨_, hr', hn, hm, hk, hint⟩ := env_insert_rows hr hi
    cases b with
    | false =>
      have hnsp : synthetic.is_spelling inp.env d.name = Result.ok false := by
        unfold synthetic.is_spelling env.Environment.impl.names at hb ⊢
        rw [hn] at hb
        exact hb
      cases Result.ok_injective h
      exact ⟨cap, T.insert hnsp hi, fun _ _ => rfl⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨refreshed, href, h⟩ := bind_eq_ok h
      obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective h)
      subst out
      obtain ⟨fields, _, _, _⟩ := refresh_context_progress href
      have outEnv : refreshed.env = ev := by rw [fields]
      have views : refreshed.views = cap.views := by rw [fields]; exact T.views
      have cache := T.cached
      have allKnown (env' : env.Environment) : KnownResolutions env' inp.context inp.context.known := by
        intro i text o ht ho
        rw [resolve_nonlive_env cache.2.1 text (ev := inp.env)]
        exact cache.1 i text o ht ho
      have cached : CachedContextOK refreshed :=
        refresh_context_cached_of_wf (inp := { inp with env := ev }) allKnown cache.2.1 cache.2.2.1 href
      have same (text : Str) (hs : SpellingText text) : nameGet refreshed.env text = nameGet cap.env text := by
        rw [outEnv]
        exact (show nameGet ev text = nameGet inp.env text by unfold nameGet; rw [hm]).trans (spell.names text hs)
      refine ⟨refreshed, CacheTrack.start (rows := Function.update rows d.name (some d)) cached (SpellingRouteTotal.of_frame T.route views same) ?_ ?_ ?_, same⟩
      · rw [outEnv]
        unfold NameMapTotal nameGet
        rw [hm]
        exact T.total
      · rw [outEnv]
        exact hr'
      · rw [outEnv]
        exact T.tables.congr hn hm hk hint

/-- A tracking predicate: it follows every step that keeps the track from the same capture and every declaration
insert, which may restart the track at a fresh capture, and gives a track. The stages below hold for every tracking
predicate. -/
structure TrackPred (P : parse.Input → Prop) : Prop where
  keep : ∀ {inp out : parse.Input}, P inp → (∀ cap, CacheTrack cap inp → CacheTrack cap out) → P out
  insertDecl : ∀ {inp out : parse.Input} {d : alloc.sync.Arc env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)},
    P inp → parse.Input.insert_decl_arc inp d = Result.ok (r, out) → P out
  tracked : ∀ {inp : parse.Input}, P inp → CacheTracked inp

theorem cacheTracked_trackPred : TrackPred CacheTracked :=
  ⟨fun T f => T.elim fun cap Tc => ⟨cap, f cap Tc⟩,
    fun T h => T.elim fun _ Tc => (Tc.insert_decl_arc h).elim fun cap' ⟨T', _⟩ => ⟨cap', T'⟩, id⟩

/-- The input's cached context is tracked from a fresh capture whose spellings are those of `e0`. -/
def CacheTrackedAt (e0 : env.Environment) (inp : parse.Input) : Prop :=
  ∃ cap, CacheTrack cap inp ∧ ∀ text, SpellingText text → nameGet cap.env text = nameGet e0 text

/-- An input tracked from `e0` has `e0`'s spellings. -/
theorem CacheTrackedAt.names {e0 : env.Environment} {inp : parse.Input} (T : CacheTrackedAt e0 inp) :
    ∀ text, SpellingText text → nameGet inp.env text = nameGet e0 text := by
  obtain ⟨cap, Tc, ha⟩ := T
  obtain ⟨_rows0, _rows, _hr0, _hrw, S⟩ := Tc.track
  exact fun text hs => (S.names text hs).trans (ha text hs)

/-- A tracked input is tracked from its own spellings. -/
theorem CacheTracked.at {inp : parse.Input} (T : CacheTracked inp) : CacheTrackedAt inp.env inp := by
  obtain ⟨cap, Tc⟩ := T
  obtain ⟨_rows0, _rows, _hr0, _hrw, S⟩ := Tc.track
  exact ⟨cap, Tc, fun text hs => (S.names text hs).symm⟩

theorem cacheTrackedAt_trackPred (e0 : env.Environment) : TrackPred (CacheTrackedAt e0) where
  keep T f := T.elim fun cap ⟨Tc, ha⟩ => ⟨cap, f cap Tc, ha⟩
  insertDecl T h := T.elim fun _ ⟨Tc, ha⟩ => (Tc.insert_decl_arc h).elim fun cap' ⟨T', hn⟩ =>
    ⟨cap', T', fun text hs => (hn text hs).trans (ha text hs)⟩
  tracked T := T.elim fun cap ⟨Tc, _⟩ => ⟨cap, Tc⟩

namespace TrackPred

variable {P : parse.Input → Prop} (hP : TrackPred P)
include hP

theorem congr {inp inp' : parse.Input} (T : P inp) (he : inp'.env = inp.env)
    (hc : inp'.context = inp.context) (hv : inp'.views = inp.views)
    (hg : inp'.generations = inp.generations) : P inp' :=
  hP.keep T fun _ Tc => Tc.congr he hc hv hg

theorem replace {inp out : parse.Input} {d : env.Decl} (T : P inp)
    (hp : ∃ x, lookupDeclInMap inp.env.decls d.name = Result.ok (some x)) (h : inductive.replace inp d = Result.ok out) : P out :=
  hP.keep T fun _ Tc => Tc.replace hp h

/-- `Input::insert_decl` keeps `P`. Route: unfold to `Arc.new` and `insert_decl_arc`, then `hP.insertDecl`. -/
theorem insert_decl {inp out : parse.Input} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (T : P inp)
    (h : parse.Input.insert_decl inp d = Result.ok (r, out)) : P out := by
  unfold parse.Input.insert_decl at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  exact hP.insertDecl T h

end TrackPred

theorem CacheTracked.replace {inp out : parse.Input} {d : env.Decl} (T : CacheTracked inp)
    (hp : ∃ x, lookupDeclInMap inp.env.decls d.name = Result.ok (some x)) (h : inductive.replace inp d = Result.ok out) :
    CacheTracked out :=
  cacheTracked_trackPred.replace T hp h

theorem declare_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
    (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
    inductive.declare_loop iter inp = Result.ok res → P inp → P res.2 := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact T
  | some d =>
    obtain ⟨d1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    have T' := hP.insert_decl T hins
    cases r with
    | Ok _ => exact ih _ _ _ h T'
    | Err _ =>
      cases Result.ok_injective h
      exact T'

theorem declare_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {decls : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare inp decls = Result.ok (r, out)) (T : P inp) : P out := by
  unfold inductive.declare at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact declare_loop_trackP hP _ _ _ h T

theorem declare_constructors_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) (np : Usize) : ∀ (iter : core.slice.iter.Iter inductive.Ctor)
    (inp : parse.Input) (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
    inductive.declare_constructors_loop iter inp np = Result.ok res → P inp → P res.2 := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact T
  | some c =>
    obtain ⟨d1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    have T' := hP.insert_decl T hins
    cases r with
    | Ok _ => exact ih _ _ _ h T'
    | Err _ =>
      cases Result.ok_injective h
      exact T'

theorem declare_constructors_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_constructors inp ctors np = Result.ok (r, out)) (T : P inp) : P out := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact declare_constructors_loop_trackP hP np _ _ _ h T

/-- The declaration loop of `inductive::declare_checked_inductives` keeps every tracking predicate. Route: induction
on the loop; each family's row goes in through `Input::insert_decl` (`TrackPred.insert_decl`). -/
theorem declare_checked_inductives_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (names : Slice U32) (recursive : Bool) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error
        error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok out →
      P inp → P (match out with | .inl i => i | .inr p => p.2) := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    cases Result.ok_injective h
    exact T
  | some p =>
    obtain ⟨i1, index⟩ := p
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨sres, hs, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨e, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact T
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      iterate 7 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r, input1⟩, hins, hs⟩ := bind_eq_ok hs
      have T' := hP.insert_decl T hins
      cases r with
      | Ok _ =>
        cases Result.ok_injective hs
        exact ih _ _ _ h T'
      | Err _ =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact T'

/-- Reopened: it went through a fixed-capture loop lemma, which a spelling refresh breaks; old proof:
a1d2d80717:kernel/verification/refinement/layered/Layered/Check/StageTrack.lean (`declare_checked_inductives_trackAt`). Route: the same unfolding, with
`declare_checked_inductives_loop_trackP hP` in place of the fixed-capture loop. -/
theorem declare_checked_inductives_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {index_levels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = Result.ok (r, out))
    (T : P inp) : P out := by
  unfold inductive.declare_checked_inductives at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  change (if core.option.Option.is_none o then _ else _) = _ at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact T
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have T' := declare_checked_inductives_loop_trackP hP _ _ _ _ _ _ _ _ hs T
    cases s with
    | inl i => cases Result.ok_injective h; exact T'
    | inr p => cases Result.ok_injective h; exact T'

/-- A row write keeps every present row present. -/
theorem env_put_present {ev ev' : env.Environment} {d : env.Decl} {rows : U32 → Option env.Decl}
    (h : EnvRows ev rows) (hpu : env.Environment.put ev d = Result.ok ev') {n : U32}
    (hn : ∃ x, lookupDeclInMap ev.decls n = Result.ok (some x)) : ∃ x, lookupDeclInMap ev'.decls n = Result.ok (some x) := by
  obtain ⟨x, hx⟩ := hn
  have hrw' := (env_put_rows h hpu rfl rfl rfl rfl rfl).1
  have hrd : some x = rows n := Result.ok_injective (hx.symm.trans (h.map n))
  by_cases heq : n = d.name
  · exact ⟨d, by rw [hrw'.map, heq, Function.update_self]⟩
  · exact ⟨x, by rw [hrw'.map, Function.update_of_ne heq, ← hrd]⟩

theorem install_rules_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) : ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
    inductive.install_rules_loop iter inp = Result.ok out → P inp →
    (∀ d ∈ iter.slice.val.drop iter.i, ∃ x, lookupDeclInMap inp.env.decls d.name = Result.ok (some x)) →
    P out := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out h T hp
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  next hlt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd1
    subst this
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    have T' := hP.keep T fun cap Tc => Tc.replace (hp _ (by rw [hdrop]; exact List.mem_cons_self)) hrep
    unfold inductive.replace at hrep
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hrep
    obtain ⟨e, hpu, hrep⟩ := bind_eq_ok hrep
    cases Result.ok_injective hrep
    refine ih _ _ _ h T' fun d hd => ?_
    obtain ⟨cap, Tc⟩ := hP.tracked T
    obtain ⟨_rows0, _rows, _hr0, hrw, _S⟩ := Tc.track
    exact env_put_present hrw hpu (hp d (by rw [hdrop]; exact List.mem_cons_of_mem _ hd))
  next =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact T

private theorem spellingStrings_ascii :
    spellingStrings.all (fun s => s.toList.all (fun c => decide (c.toNat < 128))) = true := by
  decide

private theorem spellingStrings_head_ne :
    spellingStrings.all (fun s => decide ((s.toList.map Char.toNat).head? ≠ some 117)) = true := by
  decide

theorem spellingStrings_head {K : String} (hK : K ∈ spellingStrings) :
    ((toStr K).val.map (·.val)).head? ≠ some 117 := by
  have ha : ∀ c ∈ K.toList, c.toNat < 128 := fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp spellingStrings_ascii K hK) c hc)
  rw [toStr_ascii (lit_fits K (rec_safe_spellings K hK).1) ha]
  exact of_decide_eq_true (List.all_eq_true.mp spellingStrings_head_ne K hK)

/-- `inductive::fresh_universe` (`inductive.rs`) interns a name starting with `u`, so no spelling text changes its
slot, and the name map's flat table stays. -/
private theorem fresh_universe_spell_total {ev ev' : env.Environment} {ps : Slice U32} {n : U32} (hnt : NameTablesOK ev)
    (hc : ev.compact_name_intern = none) (h : inductive.fresh_universe ev ps = Result.ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ K ∈ spellingStrings, nameGet ev' (toStr K) = nameGet ev (toStr K)) ∧
      ev'.name_map.flat = ev.name_map.flat ∧
      ArenaExtends ev.name_keys ev'.name_keys ∧ (NameMapTotal ev → NameMapTotal ev') ∧
      ev'.compact_name_intern = none := by
  unfold inductive.fresh_universe at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0' : s0 = "u" := stringOfStr_toStr (lit_fits _ (by decide)) hs0
  subst hs0'
  obtain ⟨out, hout, h⟩ := bind_eq_ok h
  obtain ⟨hU, -⟩ := fresh_universe_loop_ok ps ev _ _ _ hout (.inl rfl)
  obtain ⟨enc, henc, h⟩ := bind_eq_ok h
  simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref] at henc
  obtain ⟨hhead, hchars⟩ := universeText_chars hU
  have hmap := strOfString_ascii henc fun c hc => (hchars c hc).1
  have hencHead : (enc.val.map (·.val)).head? = some 117 := by
    rw [hmap, List.head?_map, hhead]; rfl
  have hne : enc.val ≠ [] := fun he => by rw [he] at hencHead; simp at hencHead
  have h35 : ∀ x, enc.val.head? = some x → x.val ≠ 35 := fun x hx => by
    rw [List.head?_map, hx] at hencHead
    simp at hencHead
    omega
  have hb : ∀ x ∈ enc.val, x.val ≠ 46 ∧ x.val ≠ 194 := fun x hx => by
    have hm : x.val ∈ out.toList.map Char.toNat := by rw [← hmap]; exact List.mem_map_of_mem hx
    obtain ⟨c, hc, hcx⟩ := List.mem_map.mp hm
    have := hchars c hc
    omega
  unfold env.Environment.name at h
  obtain ⟨m0, hm0, h⟩ := bind_eq_ok h
  simp only [lift] at hm0
  cases Result.ok_injective hm0
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | some n0 =>
    cases Result.ok_injective h
    exact ⟨hnt, fun _ _ => rfl, rfl, ArenaExtends.refl _, id, hc⟩
  | none =>
    obtain ⟨bytes, hbytes, h⟩ := bind_eq_ok h
    simp only [core.str.Str.as_bytes] at hbytes
    cases Result.ok_injective hbytes
    have hpos : 0 < enc.val.length := List.length_pos_iff.mpr hne
    have hstr := (name_loop_plain enc enc ev 0#u32 0#usize 0#usize (n, ev') h rfl (fun x hx => (hb x hx).1)
      hpos).2 (Nat.zero_le _) rfl rfl
    obtain ⟨hnt', hgets, -, hxk⟩ := str_name_tables hnt hc hstr
    have hflat := (str_name_flat hstr).2
    have hdisp : ∀ ev0 d, keyDisplay ev0 (.Str 0#u32 enc) = Result.ok (some d) → d = enc :=
      fun _ _ hd => keyDisplay_root_plain hd hne h35 hb
    refine ⟨hnt', (fun K hK => ?_), hflat, hxk, ?_, str_name_compact hc hstr⟩
    · rcases hgets (toStr K) with h1 | ⟨d, hd, hdq, -⟩
      · exact h1
      · have hk : toStr K = enc := hdq.trans (hdisp _ _ hd)
        exact absurd (by rw [hk]; exact hencHead) (spellingStrings_head hK)
    · intro total text
      rcases hgets text with same | ⟨_, _, _, found⟩
      · obtain ⟨result, look⟩ := total text
        exact ⟨result, same.trans look⟩
      · exact ⟨some n, found⟩

/-- A fresh universe name preserves the spelling lookups and extends the name keys. -/
theorem fresh_universe_spell {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : inductive.fresh_universe ev ps = Result.ok (n, ev')) :
    NameTablesOK ev' ∧ (∀ K ∈ spellingStrings, nameGet ev' (toStr K) = nameGet ev (toStr K)) ∧
      ev'.name_map.flat = ev.name_map.flat ∧ ArenaExtends ev.name_keys ev'.name_keys := by
  obtain ⟨tables, spellings, flat, keys, _, _⟩ := fresh_universe_spell_total hnt hc h
  exact ⟨tables, spellings, flat, keys⟩

theorem fresh_universe_compact {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (tables : NameTablesOK ev) (compact : ev.compact_name_intern = none)
    (h : inductive.fresh_universe ev ps = .ok (n, ev')) : ev'.compact_name_intern = none :=
  (fresh_universe_spell_total tables compact h).2.2.2.2.2

theorem CacheTrack.fresh_universe {cap inp : parse.Input} {ev' : env.Environment} {ps : Slice U32} {n : U32}
    (T : CacheTrack cap inp) (hc : inp.env.compact_name_intern = none)
    (h : inductive.fresh_universe inp.env ps = Result.ok (n, ev')) :
    CacheTrack cap { inp with env := ev' } := by
  obtain ⟨hnt', hsp, -, -, total, _⟩ := fresh_universe_spell_total T.tables hc h
  obtain ⟨hd, hcc⟩ := (fresh_universe_interns h).1
  obtain ⟨rows0, rows, hr0, hrw, S⟩ := T.track
  have hrw' : EnvRows ev' rows := hrw.kept ⟨hd, hcc⟩
  have S' := S.keep (fun text hst => by
    obtain ⟨K, hK, rfl⟩ := spellingText_mem hst
    exact hsp K hK)
  exact ⟨T.cache, T.route, T.capturedTotal, ⟨rows0, rows, hr0, hrw', S'⟩, hnt',
    total T.total, T.context, T.views, T.generations⟩

theorem TrackPred.fresh_universe {P : parse.Input → Prop} (hP : TrackPred P) {inp : parse.Input}
    {ev' : env.Environment} {ps : Slice U32} {n : U32} (T : P inp)
    (hc : inp.env.compact_name_intern = none)
    (h : inductive.fresh_universe inp.env ps = Result.ok (n, ev')) : P { inp with env := ev' } := by
  exact hP.keep T fun cap Tc => Tc.fresh_universe hc h

theorem CacheTracked.fresh_universe {inp : parse.Input} {ev' : env.Environment} {ps : Slice U32} {n : U32}
    (T : CacheTracked inp) (hc : inp.env.compact_name_intern = none)
    (h : inductive.fresh_universe inp.env ps = Result.ok (n, ev')) :
    CacheTracked { inp with env := ev' } :=
  cacheTracked_trackPred.fresh_universe T hc h

theorem check_recursor_rules_trackP {cfg : limits.Config} {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {d : env.Decl}
    {checks checks' : nbe.Store} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_recursor_rules inp cfg checks d = Result.ok (r, out, checks')) (T : P inp) : P out := by
  unfold inductive.check_recursor_rules at h
  obtain ⟨⟨ctx, i1⟩, _hc, h⟩ := bind_eq_ok h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨⟨st, i2⟩, _hp, h⟩ := bind_eq_ok h
  obtain ⟨⟨t, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, ck1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨t1, s⟩, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hP.congr T rfl rfl rfl rfl

theorem check_computation_rules_loop_trackP {cfg : limits.Config} {P : parse.Input → Prop} (hP : TrackPred P) : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
    (checks : nbe.Store) (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store),
    inductive.check_computation_rules_loop iter inp cfg checks = Result.ok res → P inp → P res.2.1 := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih iter inp checks res h T
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact T
  | some d =>
    obtain ⟨⟨r, i1, ch1⟩, hc, h⟩ := bind_eq_ok h
    have T' := check_recursor_rules_trackP hP hc T
    cases r with
    | Ok _ => exact ih _ _ _ _ h T'
    | Err _ => cases Result.ok_injective h; exact T'

theorem check_computation_rules_trackP {cfg : limits.Config} {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {decls : Slice env.Decl}
    {checks checks' : nbe.Store} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_computation_rules inp cfg checks decls = Result.ok (r, out, checks')) (T : P inp) : P out := by
  unfold inductive.check_computation_rules at h
  obtain ⟨iter, -, h⟩ := bind_eq_ok h
  exact check_computation_rules_loop_trackP hP _ _ _ _ h T

theorem install_rules_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {decls : Slice env.Decl}
    {checks checks' : nbe.Store} (h : inductive.install_rules inp checks decls = Result.ok (out, checks')) (T : P inp)
    (hp : ∀ d ∈ decls.val, ∃ x, lookupDeclInMap inp.env.decls d.name = Result.ok (some x)) : P out := by
  unfold inductive.install_rules at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨inp1, hl, h⟩ := bind_eq_ok h
  obtain ⟨s, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hP.congr (install_rules_loop_trackP hP _ _ _ hl T (by simpa using hp)) rfl rfl rfl rfl

theorem install_inductive_metadata_loop_trackP {P : parse.Input → Prop} (hP : TrackPred P) (recursive reflexive : Bool) (nested : Usize) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp out : parse.Input),
      inductive.install_inductive_metadata_loop iter inp recursive reflexive nested result = Result.ok out →
      P inp → (∀ i ∈ sliceRest iter.fst, ∃ x, lookupDeclInMap inp.env.decls i.d.name = Result.ok (some x)) →
      P out := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter inp out h T hp
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, hfst, -⟩
  · cases Result.ok_injective h; exact T
  · simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd
    subst this
    iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨inp1, hrep, h⟩ := bind_eq_ok h
    have hp1 : ∃ x, lookupDeclInMap inp.env.decls i1.d.name = Result.ok (some x) :=
      hp _ (by rw [hfst]; exact List.mem_cons_self)
    have T' := hP.replace (out := inp1) T (by exact hp1) hrep
    refine ih _ _ _ h T' fun i hi => ?_
    unfold inductive.replace at hrep
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hrep
    obtain ⟨e, hpu, hrep⟩ := bind_eq_ok hrep
    cases Result.ok_injective hrep
    obtain ⟨cap, Tc⟩ := hP.tracked T
    obtain ⟨rows0, rows, -, hrw, -⟩ := Tc.track
    exact env_put_present hrw hpu (hp i (by rw [hfst]; exact List.mem_cons_of_mem _ hi))


theorem install_inductive_metadata_trackP {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {inds : Slice inductive.Ind}
    {recursive reflexive : Bool} {nested : Usize} {result : U32} {index_levels : Slice U32}
    (h : inductive.install_inductive_metadata inp inds recursive reflexive nested result index_levels = Result.ok out)
    (T : P inp) (hp : ∀ i ∈ inds.val, ∃ x, lookupDeclInMap inp.env.decls i.d.name = Result.ok (some x)) :
    P out := by
  unfold inductive.install_inductive_metadata at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, h2⟩ := bind_eq_ok h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  exact install_inductive_metadata_loop_trackP hP _ _ _ _ _ _ _ h2 T (by simpa [sliceRest] using hp)

theorem CacheTracked.rows {inp : parse.Input} (T : CacheTracked inp) : ∃ rows, EnvRows inp.env rows := by
  obtain ⟨_, T⟩ := T
  obtain ⟨-, rows, -, hr, -⟩ := T.track
  exact ⟨rows, hr⟩

theorem declare_loop_present : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
    (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
    inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () → ∀ rows, EnvRows inp.env rows →
    ∃ rows', EnvRows res.2.env rows' ∧ (∀ n, (rows n).isSome → (rows' n).isSome) ∧
      ∀ d ∈ sliceRest iter, (rows' d.name).isSome := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨hnx, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none =>
    cases Result.ok_injective h
    have hnil : sliceRest iter = [] := by
      cases hr : sliceRest iter with
      | nil => rfl
      | cons _ _ => rw [hr] at hnx; simp at hnx
    rw [hnil]
    exact ⟨rows, hrows, fun _ h => h, fun _ h => by cases h⟩
  | some d =>
    simp only at h
    obtain ⟨d1, hd1, hA⟩ := bind_eq_ok h
    obtain ⟨⟨r, input1⟩, hins, hB⟩ := bind_eq_ok hA
    simp only [Aeneas.Std.uncurry_apply_pair] at hB
    have := decl_clone_eq hd1
    subst d1
    cases r with
    | Err _ => cases Result.ok_injective hB; cases hok
    | Ok u =>
      cases u
      have hins' := insert_decl_env hins
      obtain ⟨-, htab, -⟩ := env_insert_rows hrows hins'
      obtain ⟨rows', h1, h2, h3⟩ := ih iter1 input1 res hB hok _ htab
      have hcons : sliceRest iter = d :: sliceRest iter1 := by
        cases hr : sliceRest iter with
        | nil => rw [hr] at hnx; simp at hnx
        | cons x xs => rw [hr] at hnx hrest; simp at hnx; rw [hnx, hrest]; rfl
      have hgrow : ∀ n, (rows n).isSome → (Function.update rows d.name (some d) n).isSome := fun n hn => by
        by_cases he : n = d.name
        · rw [he, Function.update_self]; rfl
        · rw [Function.update_of_ne he]; exact hn
      refine ⟨rows', h1, fun n hn => h2 n (hgrow n hn), fun x hx => ?_⟩
      rw [hcons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h2 _ (by rw [Function.update_self]; rfl)
      · exact h3 x hx

/-- After `inductive::declare` every declared row is present. -/
theorem declare_present {inp out : parse.Input} {decls : Slice env.Decl} {rows : U32 → Option env.Decl}
    (h : inductive.declare inp decls = Result.ok (.Ok (), out)) (hr : EnvRows inp.env rows) :
    ∃ rows', EnvRows out.env rows' ∧ ∀ d ∈ decls.val, (rows' d.name).isSome := by
  unfold inductive.declare at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨rows', h1, -, h3⟩ := declare_loop_present _ _ _ h rfl rows hr
  exact ⟨rows', h1, fun d hd => h3 d (by simpa [sliceRest] using hd)⟩

private theorem env_put_compact {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = Result.ok ev') : ev'.compact_name_intern = ev.compact_name_intern := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back_fields hdm m1).2.2.2.1
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨written1, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back_fields hdm m1).2.2.2.1

private theorem env_insert_arc_compact {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : env.Environment.insert_arc ev d = Result.ok (r, ev')) :
    ev'.compact_name_intern = ev.compact_name_intern := by
  unfold env.Environment.insert_arc at h
  unwind h using [env_put_compact]
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (cases Result.ok_injective h; clear_steps; assumption)

theorem insert_decl_compact {inp out : parse.Input} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.insert_decl inp d = Result.ok (r, out)) :
    out.env.compact_name_intern = inp.env.compact_name_intern := by
  unfold parse.Input.insert_decl at h
  simp only [lift, bind_ok] at h
  unfold parse.Input.insert_decl_arc at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨w, hins, h⟩ := bind_eq_ok h
  have he := env_insert_arc_compact hins
  obtain ⟨rr, e⟩ := w
  cases rr with
  | Err _ =>
    cases Result.ok_injective h
    exact he
  | Ok _ =>
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | false =>
      cases Result.ok_injective h
      exact he
    | true =>
      obtain ⟨self1, href, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [(refresh_context_progress href).1]
      exact he

private theorem declare_constructors_loop_compact (np : Usize) :
    ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = Result.ok res →
      res.2.env.compact_name_intern = inp.env.compact_name_intern := by
  partial_induct inductive.declare_constructors_loop
  intro loop ih iter inp res h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  obtain ⟨-, -⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases o with
  | none => cases Result.ok_injective h; rfl
  | some c =>
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    have hdd := decl_clone_eq hd
    subst hdd
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    have hstep := insert_decl_compact hins
    cases r with
    | Ok _ => exact (ih _ _ _ h).trans hstep
    | Err _ => cases Result.ok_injective h; exact hstep

private theorem declare_checked_inductives_loop_compact (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (names : Slice U32) (recursive : Bool) (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : _root_.Sum parse.Input ((core.result.Result Unit (error_ast.Error
        error.Diagnostic)) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok out →
      (∀ i, out = .inl i → i.env.compact_name_intern = inp.env.compact_name_intern) ∧
      ∀ p, out = .inr p → p.2.env.compact_name_intern = inp.env.compact_name_intern := by
  partial_induct inductive.declare_checked_inductives_loop
  intro loop ih iter inp out h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  rcases zip_slice_next hnext with ⟨rfl, -⟩ | ⟨i1, index, rfl, hfst, -⟩
  · cases Result.ok_injective h
    exact ⟨(fun i hi => by cases hi; rfl), (fun p hp => by cases hp)⟩
  · obtain ⟨v, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨sres, hs, h⟩ := bind_eq_ok h
    cases b with
    | true =>
      simp only [↓reduceIte] at hs
      obtain ⟨e, -, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      cases Result.ok_injective h
      exact ⟨(fun i hi => by cases hi), (fun p hp => by cases hp; rfl)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨d, hd, hs⟩ := bind_eq_ok hs
      have hdd := decl_clone_eq hd
      subst hdd
      iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨r, input1⟩, hins, hs⟩ := bind_eq_ok hs
      have hstep := insert_decl_compact hins
      cases r with
      | Ok _ =>
        cases Result.ok_injective hs
        obtain ⟨hin, hout⟩ := ih _ _ _ h
        exact ⟨fun i hi => (hin i hi).trans hstep, fun p hp => (hout p hp).trans hstep⟩
      | Err err =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        exact ⟨(fun i hi => by cases hi), (fun p hp => by cases hp; exact hstep)⟩

/-- `inductive::declare_checked_inductives` writes declarations only: the compact interning table stays. -/
theorem declare_checked_inductives_compact {inp out : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {names : Slice U32} {recursive : Bool} {result : U32} {index_levels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_checked_inductives inp inds ctors names recursive result index_levels = Result.ok (r, out)) :
    out.env.compact_name_intern = inp.env.compact_name_intern := by
  have loopKeeps {iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind)
      (core.slice.iter.Iter U32)} {returned}
      (run : inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = Result.ok returned) :
      (Sum.elim id Prod.snd returned).env.compact_name_intern = inp.env.compact_name_intern := by
    obtain ⟨left, right⟩ := declare_checked_inductives_loop_compact _ _ _ _ _ _ _ _ run
    cases returned with
    | inl input => exact left input rfl
    | inr p => exact right p rfl
  unfold inductive.declare_checked_inductives at h
  unwind h using [loopKeeps]
  all_goals
    cases Result.ok_injective h
    first | rfl | assumption

/-- `inductive::declare_constructors` writes declarations only: the compact interning table stays. -/
theorem declare_constructors_compact {inp out : parse.Input} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.declare_constructors inp ctors np = Result.ok (r, out)) :
    out.env.compact_name_intern = inp.env.compact_name_intern := by
  unfold inductive.declare_constructors at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  exact declare_constructors_loop_compact np _ _ _ h

#decompose inductive.generate_inner GenInnerTrackC.split
  afterLets (branch 0 (full)) => GenInnerTrackC.stage2

private theorem generate_inner_trackP_stage2 {cfg : limits.Config} {P : parse.Input → Prop} (hP : TrackPred P)
    {inp out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {names : alloc.vec.Vec U32} {i1 : inductive.Ind}
    {ps levels : alloc.vec.Vec U32} {i3 : inductive.Ind} {params : alloc.vec.Vec U32}
    {saved_locals : alloc.vec.Vec (U32 × Option U32)} {saved_binders : alloc.vec.Vec (U32 × U32)}
    {t2 : term.Terms} {checks1 checks' : nbe.Store} {v : U32 × alloc.vec.Vec U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (run : GenInnerTrackC.stage2 inp cfg inds ctors recnames names i1 ps levels i3 params
      saved_locals saved_binders t2 checks1 v = Result.ok (r, out, checks'))
    (T : P inp) (hc : inp.env.compact_name_intern = none) :
    P out := by
  have withTerms {i : parse.Input} (Ti : P i) (t : term.Terms) : P { i with t } :=
    hP.congr Ti rfl rfl rfl rfl
  unfold GenInnerTrackC.stage2 at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at run
  obtain ⟨res, ils⟩ := v
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨d2, before2⟩, declare2, run⟩ := bind_eq_ok run
  have T2 := declare_checked_inductives_trackP hP declare2 (withTerms T _)
  have hc2 : before2.env.compact_name_intern = none := (declare_checked_inductives_compact declare2).trans hc
  cases d2 with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact T2
  | Ok u =>
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r2, _⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
  cases r2 with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact withTerms T2 _
  | Ok v =>
  obtain ⟨refl, shapes⟩ := v
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r3, _⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
  cases r3 with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact withTerms T2 _
  | Ok prop =>
  obtain ⟨⟨d3, before3⟩, declare3, run⟩ := bind_eq_ok run
  have T3 := declare_constructors_trackP hP declare3 (withTerms T2 _)
  have hc3 : before3.env.compact_name_intern = none := (declare_constructors_compact declare3).trans hc2
  cases d3 with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact T3
  | Ok u =>
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨input3, rps, elim⟩, branch, run⟩ := bind_eq_ok run
  have T4 : P input3 := by
    split at branch
    · cases Result.ok_injective branch
      exact T3
    · obtain ⟨⟨n, e1⟩, hfu, branch⟩ := bind_eq_ok branch
      obtain ⟨_, -, branch⟩ := bind_eq_ok branch
      obtain ⟨⟨_, _⟩, -, branch⟩ := bind_eq_ok branch
      cases Result.ok_injective branch
      exact withTerms (hP.fresh_universe T3 hc3 hfu) _
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r4, _⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
  cases r4 with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact withTerms T4 _
  | Ok ds =>
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨dep, -, run⟩ := bind_eq_ok run
  cases dep with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact withTerms T4 _
  | Ok u =>
  obtain ⟨without, withoutEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d, declared⟩, declareD, run⟩ := bind_eq_ok run
  have T5 := declare_trackP hP declareD (withTerms T4 _)
  cases d with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact T5
  | Ok u =>
  obtain ⟨⟨cr, checked, checks5⟩, checkD, run⟩ := bind_eq_ok run
  have T6 := check_computation_rules_trackP hP checkD T5
  cases cr with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact T6
  | Ok u =>
  obtain ⟨⟨last, checks6⟩, install, run⟩ := bind_eq_ok run
  cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
  refine install_rules_trackP hP install T6 fun x hx => ?_
  obtain ⟨rows4, hr4⟩ := (hP.tracked T4).rows
  obtain ⟨rows', hr', hp'⟩ := declare_present declareD hr4
  have henv : checked.env = declared.env := by
    rw [check_computation_rules_frame checkD]
  have hx' : clearRules x ∈ without.val := by
    rw [without_rules_val withoutEq]
    exact List.mem_map_of_mem hx
  have hpx := hp' _ (by simpa [vec_deref_val] using hx')
  rw [clearRules_name] at hpx
  rw [henv, hr'.map]
  cases hrx : rows' x.name with
  | none => rw [hrx] at hpx; cases hpx
  | some y => exact ⟨y, rfl⟩

/-- `inductive::generate_inner` (`inductive.rs`) keeps the cache tracked on every return. -/
theorem generate_inner_trackP {cfg : limits.Config} {P : parse.Input → Prop} (hP : TrackPred P) {inp out : parse.Input} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    {checks checks' : nbe.Store} (run : inductive.generate_inner inp cfg checks inds ctors recnames = Result.ok (r, out, checks')) (T : P inp)
    (hc : inp.env.compact_name_intern = none) :
    P out := by
  have withTerms {i : parse.Input} (Ti : P i) (t : term.Terms) : P { i with t } :=
    hP.congr Ti rfl rfl rfl rfl
  rw [GenInnerTrackC.split] at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default] at run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, t⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨r1, _, _⟩, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok run
  cases r1 with
  | Err err =>
    cases (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).1
    exact withTerms T _
  | Ok v =>
    exact generate_inner_trackP_stage2 hP run T hc

theorem CacheTracked.route {inp : parse.Input} (T : CacheTracked inp) : SpellingRouteTotal inp := by
  obtain ⟨_, track⟩ := T
  obtain ⟨_rows0, _rows, _hr0, _hrw, names⟩ := track.track
  exact track.route.of_frame track.views names.names

theorem CacheTracked.total {inp : parse.Input} (T : CacheTracked inp) : NameMapTotal inp.env :=
  T.elim fun _ T => T.total

end Layered.Check

import Layered.Terms.ScopeContract
import Layered.Check.SpellingSearch
import Layered.Check.WorldMatches
import Layered.Check.CheckEq
import Layered.Check.EnvNames

/-!
# Declaring a Quotient Primitive

The steps of `quotient::declare` (`quotient.rs:16-96`) around the two signature checks: the
closedness check of the declared type and `builtins::validate` on a quotient name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Input::check_closed` (`parse.rs`): an accepted root is a value-closed term of the store. -/
theorem check_closed_ok {inp : parse.Input} {n root : U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (h : parse.Input.check_closed inp n root = Result.ok (.Ok ())) : ValueClosed inp.t root := by
  unfold parse.Input.check_closed at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs' : s = inp.t.scope := by
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
    exact (Result.ok_injective hs).symm
  subst hs'
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | false =>
    unfold scope_backend.Storage.has_free_at at hb
    simp only [lift, bind_ok] at hb
    obtain ⟨p, hp, hf⟩ := bind_eq_ok hb
    have hc : arenaCell inp.t.scope.packed root.val = some p := by
      have := hok.terms.store.packed.arenaCell_of_packed_uncached hp
      rwa [cast_usize_val] at this
    obtain ⟨raw, hraw⟩ := hok.terms.decodes root (hok.terms.store.packed.some_lt hc)
    have hm := hok.terms.cells root p raw hc hraw
    unfold scope_backend.PackedNode.has_free at hf
    simp only [lift, bind_ok] at hf
    have hz : inlineFree p = 0#u8 := by simpa [inlineFree] using Result.ok_injective hf
    have hlt : inlineFree p < scope_backend.FREE_SAT := by rw [hz, free_sat_val]; decide
    have hfb := hm.freeInline hlt
    rw [hz] at hfb
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1' : s1 = inp.t.scope := by
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
      exact (Result.ok_injective hs1).symm
    subst hs1'
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    unfold scope_backend.Storage.short_bound_at at hi
    simp only [lift, bind_ok] at hi
    obtain ⟨p1, hp1, hi⟩ := bind_eq_ok hi
    have hc1 : arenaCell inp.t.scope.packed root.val = some p1 := by
      have := hok.terms.store.packed.arenaCell_of_packed_uncached hp1
      rwa [cast_usize_val] at this
    cases Option.some.inj (hc1.symm.trans hc)
    cases Result.ok_injective hi
    split at h
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
    · rename_i hne
      have hrng0 : p.rng.val = 0 := by simpa using hne
      have hshort : p.rng ≠ core.num.U16.MAX := by
        intro heq; rw [heq] at hrng0; exact absurd hrng0 (by decide)
      have hlb : raw.looseBound = 0 := (hm.short hshort).symm.trans hrng0
      exact ⟨raw, hraw, by simpa using hfb.symm, by rw [RawTerm.maxBound_eq_looseBound raw, hlb]⟩
  | true =>
    simp only [↓reduceIte] at h
    iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h

/-- The quotient names have no reserved shape. -/
theorem reserved_shape_quot {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.reserved_shape x = Result.ok none := by
  unfold builtins.reserved_shape
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp (disch := (rw [U32.max_eq]; decide)) [toStr_eq_iff]

/-! ### Engines a checker starts -/

/-- `Engine::new` (`nbe.rs`) without a frozen store keeps the term store, environment and context it is
given, starts with empty overlays and no locals, and reads its known constants from the environment. -/
theorem engine_new_fields {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ partial_ : Bool} {en : nbe.Engine}
    (h : nbe.Engine.new cfg t none ev ctx s params unsafe_ partial_ = Result.ok en) :
    en.t = t ∧ en.env = ev ∧ en.context = ctx ∧ nbe.Known.new ev ctx = Result.ok en.known ∧
      en.packed.val = [] ∧ en.extra.val = [] ∧ en.locals.val = [] ∧ en.d = 0#u32 ∧
      en.s.verdict_known = en.known ∧
      (s.verdict_known = en.known → en.s.native = s.native) ∧
      (s.verdict_known ≠ en.known → en.s.native.contents.entries = []) ∧
      en.decl_meta.val = ((ev.checking_cache.bind fun c => (alloc.sync.Arc.deref c).decl_meta).elim ([] : List _)
        fun v => v.val) := engine_new_overlay_fields h

/-- `synthetic::position` (`synthetic.rs`) always answers. -/
theorem position_ok (text : Str) : ∃ r, synthetic.position text = Result.ok r := by
  obtain ⟨o, ho, _⟩ := synthetic_position_total_framing text
  exact ⟨o, ho⟩

/-- A live context's known constants are what their names resolve to. -/
private theorem resolve_live (ev : env.Environment) (text : Str) :
    synthetic.resolve ev synthetic.Context.LIVE text =
      synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev text := by
  obtain ⟨r, hr⟩ := position_ok text
  unfold synthetic.resolve
  rw [hr, bind_ok]
  simp only [synthetic.Context.LIVE, ↓reduceIte]
  rfl

theorem knownOK_live {ev : env.Environment} {known : nbe.Known}
    (h : nbe.Known.new ev synthetic.Context.LIVE = Result.ok known) : KnownOK ev synthetic.Context.LIVE known := by
  unfold nbe.Known.new synthetic.known at h
  simp only [synthetic.Context.LIVE, ↓reduceIte] at h
  unfold nbe.Known.resolved at h
  obtain ⟨o0, h0, h⟩ := bind_eq_ok h
  obtain ⟨o1, h1, h⟩ := bind_eq_ok h
  obtain ⟨o2, h2, h⟩ := bind_eq_ok h
  obtain ⟨o3, h3, h⟩ := bind_eq_ok h
  obtain ⟨o4, h4, h⟩ := bind_eq_ok h
  obtain ⟨o5, h5, h⟩ := bind_eq_ok h
  obtain ⟨o6, h6, h⟩ := bind_eq_ok h
  obtain ⟨o7, h7, h⟩ := bind_eq_ok h
  obtain ⟨o8, h8, h⟩ := bind_eq_ok h
  obtain ⟨o9, h9, h⟩ := bind_eq_ok h
  obtain ⟨o10, h10, h⟩ := bind_eq_ok h
  obtain ⟨o11, h11, h⟩ := bind_eq_ok h
  obtain ⟨o12, _, h⟩ := bind_eq_ok h
  obtain ⟨o13, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  intro slot text hmem
  simp only [knownSlots, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [resolve_live] <;> assumption

end Layered.Check

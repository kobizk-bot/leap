import Layered.Session.Flush
import Layered.Check.EnvInsert
import Layered.Check.InputShape

/-!
# The physical core across declaring a row

Inserting a declaration writes its row into the environment's declaration map, keeps the name tables, and clears the checking cache; the input's core holds with the row function updated at the new name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Name tables -/

theorem nameGet_congr {ev ev' : env.Environment} (h : ev'.name_map = ev.name_map) (q : Str) :
    nameGet ev' q = nameGet ev q := by
  unfold nameGet; rw [h]

theorem internGet_congr {ev ev' : env.Environment} (h : ev'.name_intern = ev.name_intern) (k : env.NameKey) :
    internGet ev' k = internGet ev k := by
  unfold internGet; rw [h]

/-- The name keys and their tables read only the name fields of the environment. -/
theorem NameKeysOK.congr_names {ev ev' : env.Environment} (h : NameKeysOK ev) (hn : ev'.names = ev.names)
    (hm : ev'.name_map = ev.name_map) (hk : ev'.name_keys = ev.name_keys) (hi : ev'.name_intern = ev.name_intern) :
    NameKeysOK ev' := by
  obtain ⟨⟨hwN, hwK, hlen, hk0, hn0, hname, hintern, hkeys, hdisp⟩, hstr, hnum, hutf, hspell⟩ := h
  have hwN' : ArenaWF ev'.names := by rw [hn]; exact hwN
  have hdispEq : ∀ k, keyDisplay ev' k = keyDisplay ev k :=
    fun k => keyDisplay_agree hwN hwN' (by rw [hn]) k
  refine ⟨⟨hwN', by rw [hk]; exact hwK, by rw [hn, hk]; exact hlen, by rw [hk]; exact hk0, by rw [hn]; exact hn0,
    fun q n hq => ?_, fun k n hkk => ?_, fun i k hkk => ?_, fun i k hi0 hkk => ?_⟩,
    fun i p s hs => hstr i p s (by rw [← hk]; exact hs), fun i p s hs => hnum i p s (by rw [← hk]; exact hs),
    fun i p s hs => hutf i p s (by rw [← hk]; exact hs), fun sp hsp n q hd hq => ?_⟩
  · rw [nameGet_congr hm] at hq; rw [hn]; exact hname q n hq
  · rw [internGet_congr hi] at hkk; rw [hk]; exact hintern k n hkk
  · rw [hk] at hkk
    obtain ⟨n, hnv, hg⟩ := hkeys i k hkk
    exact ⟨n, hnv, by rw [internGet_congr hi]; exact hg⟩
  · rw [hk] at hkk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi0 hkk
    exact ⟨d, by rw [hdispEq]; exact hd, by rw [hn]; exact hc⟩
  · rw [nameGet_congr hm]
    rw [hk] at hd
    rw [hn] at hq
    exact hspell sp hsp n q hd hq

/-! ### Writing a row -/

theorem env_put_decls_flat {ev0 ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev0 d = Result.ok ev') : ev'.decls.flat = ev0.decls.flat := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hm1, hdecls, -⟩ := decls_mut_back hdm m2
    rw [hdecls, map_insert_flat hins, hm1]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hm1, hdecls, -⟩ := decls_mut_back hdm m2
    rw [hdecls, map_insert_flat hins, hm1]

/-! ### Validation of a flagged row -/

/-- Validating an unsafe or partial row returns the terms unchanged: a non-reserved name is accepted as is, and a reserved shape refuses a flagged row before building anything. -/
theorem validate_flagged_terms {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfl : d.unsafe_ = true ∨ d.«partial» = true)
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : t' = t := by
  unfold builtins.validate at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨quotient1, _, h⟩ := bind_eq_ok h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    cases quotient1 with
    | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs
    | false =>
      cases shape with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs); rfl
      | some sh =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        cases Result.ok_injective hs
  | inl shape1 =>
    rcases hfl with hdu | hdp
    · simp only [hdu, ↓reduceIte] at h
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    · cases hdu : d.unsafe_ with
      | true =>
        simp only [hdu, ↓reduceIte] at h
        iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact (Prod.mk.inj (Result.ok_injective h)).2.symm
      | false =>
        simp only [hdu, Bool.false_eq_true, ↓reduceIte, hdp] at h
        iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact (Prod.mk.inj (Result.ok_injective h)).2.symm

end Layered.Session

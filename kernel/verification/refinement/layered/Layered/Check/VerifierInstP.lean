import Layered.Check.VerifierLevelP
import Model.ProofParts
import Layered.Check.Instantiate
import Layered.Check.TermsPrivExt
import Layered.Check.BaseLen
import Layered.Check.MapFlat
import Layered.Nbe.LevelPrimitiveBE
import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.UniverseSubstitute

/-!
# Run-level level substitution, instantiation, and level export without `LevelMapBaseOK`

`VerifierLevelP.verified_level_store_intern_frameP` validates untrusted hints against the well-formed
level arena without requiring `LevelMapBaseOK`. This module lifts that frame through:
- `verified_level_store.{make_max, make_imax}` and `verified_level_subst.substitute`,
- `term.{Universes, Terms}.subst_level` and `term.Terms.instantiate_levels`,
- `nbe.Engine.export_level`, `nbe.Engine.quote`'s level loop, and `nbe.diagnostic.diagnostic_expr_loop0_loop0`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Accessors
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Session Metalean
open scoped Model.ProofParts

namespace Layered.Check

private abbrev Levels := verified_arena.Arena level_ast.Univ
private abbrev LevelHints := verified_interner.Interner level_ast.Univ U32

/-- Frame preserved by level-store steps (`intern`, `make_max`, `make_imax`, `substitute`). -/
structure LevelStepPost (src src' : Levels) (hints hints' : LevelHints) : Prop where
  wf : LevelArenaWF src'
  ext : ArenaExtends src src'
  fork : ArenaForkKeep src src'
  mapFlat : hints'.base.flat = hints.base.flat
  mapLeases : hints'.leases = hints.leases
  mapPriv : hints'.private = hints.private
  leases : src'.leases = src.leases
  baseFlat : src'.base.flat = src.base.flat

theorem LevelStepPost.refl {src : Levels} {hints : LevelHints} (hw : LevelArenaWF src) :
    LevelStepPost src src hints hints :=
  ⟨hw, .refl _, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem LevelStepPost.trans {s0 s1 s2 : Levels} {h0 h1 h2 : LevelHints}
    (a : LevelStepPost s0 s1 h0 h1) (b : LevelStepPost s1 s2 h1 h2) :
    LevelStepPost s0 s2 h0 h2 :=
  ⟨b.wf, a.ext.trans b.ext, ⟨b.fork.1.trans a.fork.1, b.fork.2.trans a.fork.2⟩,
    b.mapFlat.trans a.mapFlat, b.mapLeases.trans a.mapLeases, b.mapPriv.trans a.mapPriv,
    b.leases.trans a.leases, b.baseFlat.trans a.baseFlat⟩

private theorem levelStepPost_of_intern {src src' : Levels} {hints hints' : LevelHints}
    {node : level_ast.Univ} {idx : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF src) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_level_store.intern src hints node).eval
      (Twin.Body.Kernel.verified_level_store.intern src hints node).entry q =
        .ok ((some idx, src', hints'), rest)) :
    LevelStepPost src src' hints hints' ∧ arenaCell src' idx.val = some node ∧ idx.val < arenaLen src' := by
  obtain ⟨hw', hext, hfk, hcell, hlt, _, hmF, hmL, hmP, hl, hf⟩ :=
    verified_level_store_intern_frameP hw legal run
  exact ⟨⟨hw', hext, hfk, hmF, hmL, hmP, hl, hf⟩, hcell, hlt⟩

private theorem intern_none_post {src src' : Levels} {hints hints' : LevelHints}
    {node : level_ast.Univ} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF src) (_legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_level_store.intern src hints node).eval
      (Twin.Body.Kernel.verified_level_store.intern src hints node).entry q =
        .ok ((none, src', hints'), rest)) :
    LevelStepPost src src' hints hints' := by
  rw [Twin.Body.Kernel.verified_level_store.intern.eq_body] at run
  obtain ⟨len, _, run⟩ := body_bind_lift_ok run
  obtain ⟨okFits, _, run⟩ := body_bind_lift_ok run
  by_cases hc : okFits = true
  · replace run := (body_dite_pos hc).symm.trans run
    obtain ⟨cached, mid, hget, run⟩ := body_bind_ok run
    cases cached with
    | none =>
      obtain ⟨sel, hsel, run⟩ := body_bind_lift_ok run
      obtain rfl : sel = Sum.inl () := (Result.ok_injective hsel).symm
      by_cases hm : len = core.num.Usize.MAX
      · replace run := (body_dite_pos hm).symm.trans run
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        exact .refl hw
      · replace run := (body_dite_neg hm).symm.trans run
        obtain ⟨umax, _, run⟩ := body_bind_lift_ok run
        by_cases hgt : len > umax
        · replace run := (body_dite_pos hgt).symm.trans run
          obtain ⟨fin, _⟩ := body_lift_ok run
          obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact .refl hw
        · replace run := (body_dite_neg hgt).symm.trans run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, _, run⟩ := body_bind_ok run
          obtain ⟨fin, _⟩ := body_lift_ok run
          obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective fin)
          cases hno
    | some cand =>
      obtain ⟨sel, _, hcheck, run⟩ := body_bind_ok run
      cases sel with
      | inr found =>
        obtain ⟨fin, _⟩ := body_lift_ok run
        cases Result.ok_injective fin
        obtain ⟨_, _, hcheck⟩ := body_bind_lift_ok hcheck
        obtain ⟨a4, _, _, hcheck⟩ := body_bind_ok hcheck
        obtain ⟨hfin, _⟩ := body_lift_ok hcheck
        obtain ⟨s1, hs1, hfin⟩ := bind_eq_ok hfin
        cases a4 with
        | none =>
          cases Result.ok_injective hs1
          cases Result.ok_injective hfin
        | some u =>
          obtain ⟨eqB, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · cases Result.ok_injective hs1
            cases Result.ok_injective hfin
          · cases Result.ok_injective hs1
            cases Result.ok_injective hfin
      | inl _ =>
        by_cases hm : len = core.num.Usize.MAX
        · replace run := (body_dite_pos hm).symm.trans run
          obtain ⟨fin, _⟩ := body_lift_ok run
          obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          exact .refl hw
        · replace run := (body_dite_neg hm).symm.trans run
          obtain ⟨umax, _, run⟩ := body_bind_lift_ok run
          by_cases hgt : len > umax
          · replace run := (body_dite_pos hgt).symm.trans run
            obtain ⟨fin, _⟩ := body_lift_ok run
            obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            exact .refl hw
          · replace run := (body_dite_neg hgt).symm.trans run
            obtain ⟨_, _, run⟩ := body_bind_lift_ok run
            obtain ⟨_, _, run⟩ := body_bind_lift_ok run
            obtain ⟨_, _, _, run⟩ := body_bind_ok run
            obtain ⟨fin, _⟩ := body_lift_ok run
            obtain ⟨hno, _, _⟩ := Prod.mk.inj (Result.ok_injective fin)
            cases hno
  · replace run := (body_dite_neg hc).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    exact .refl hw

/-- `verified_level_store.make_max` without `LevelMapBaseOK`. -/
theorem verified_level_store_make_max_frameP {src src' : Levels} {hints hints' : LevelHints}
    {a b : U32} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF src) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_level_store.make_max src hints a b).eval
      (Twin.Body.Kernel.verified_level_store.make_max src hints a b).entry q =
        .ok ((res, src', hints'), rest)) :
    LevelStepPost src src' hints hints' ∧
      ∀ idx, res = some idx →
        (∀ ua ub, LvlEval (arenaCell src) a ua → LvlEval (arenaCell src) b ub →
          LvlEval (arenaCell src') idx (Lvl.max ua ub)) ∧
        (∀ {ps : List U32} {hps : ps.Nodup} {u v : Level ps.length},
          UnivDenotes (arenaCell src) ps hps a u → UnivDenotes (arenaCell src) ps hps b v →
          UnivDenotes (arenaCell src') ps hps idx (u.max v)) := by
  rw [Twin.Body.Kernel.verified_level_store.make_max.eq_body] at run
  by_cases h1 : a = 0#u32
  · replace run := (body_dite_pos h1).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    subst h1
    refine ⟨.refl hw, fun idx hi => ?_⟩
    cases hi
    refine ⟨fun ua ub ha hb => ?_, fun {ps hps u v} ha hb => ?_⟩
    · have h0 : ua = Lvl.zero := ha.functional (LvlEval.zero_of_wf hw)
      subst h0
      have hEq : Lvl.max Lvl.zero ub = ub := by funext φ; simp [Lvl.max, Lvl.zero]
      rwa [hEq]
    · have h0 : u = Level.zero := ha.functional (hw.zero_denotes hps)
      subst h0
      have hEq : Level.zero.max v = v := by apply Level.ext; intro ν; simp
      rwa [hEq]
  · replace run := (body_dite_neg h1).symm.trans run
    by_cases h2 : a = b
    · replace run := (body_dite_pos h2).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      subst h2
      refine ⟨.refl hw, fun idx hi => ?_⟩
      cases hi
      refine ⟨fun ua ub ha hb => ?_, fun {ps hps u v} ha hb => ?_⟩
      · have hEq : ua = ub := ha.functional hb
        subst hEq
        have hM : Lvl.max ua ua = ua := by funext φ; simp [Lvl.max]
        rwa [hM]
      · have hEq : u = v := ha.functional hb
        subst hEq
        have hM : u.max u = u := by apply Level.ext; intro ν; simp
        rwa [hM]
    · replace run := (body_dite_neg h2).symm.trans run
      by_cases h3 : b = 0#u32
      · replace run := (body_dite_pos h3).symm.trans run
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        subst h3
        refine ⟨.refl hw, fun idx hi => ?_⟩
        cases hi
        refine ⟨fun ua ub ha hb => ?_, fun {ps hps u v} ha hb => ?_⟩
        · have h0 : ub = Lvl.zero := hb.functional (LvlEval.zero_of_wf hw)
          subst h0
          have hEq : Lvl.max ua Lvl.zero = ua := by funext φ; simp [Lvl.max, Lvl.zero]
          rwa [hEq]
        · have h0 : v = Level.zero := hb.functional (hw.zero_denotes hps)
          subst h0
          have hEq : u.max Level.zero = u := by apply Level.ext; intro ν; simp
          rwa [hEq]
      · replace run := (body_dite_neg h3).symm.trans run
        cases res with
        | none =>
          exact ⟨intern_none_post hw legal run, fun _ hi => by cases hi⟩
        | some idx =>
          obtain ⟨post, hcell, _⟩ := levelStepPost_of_intern hw legal run
          refine ⟨post, fun idx' hi => ?_⟩
          cases hi
          refine ⟨fun ua ub ha hb => .max hcell (ha.mono post.ext) (hb.mono post.ext), fun ha hb => ?_⟩
          obtain ⟨ra, hra, rfl⟩ := ha
          obtain ⟨rb, hrb, rfl⟩ := hb
          exact ⟨.max ra rb, .max hcell (hra.mono post.ext) (hrb.mono post.ext), rfl⟩

/-- `verified_level_store.make_imax` without `LevelMapBaseOK`. -/
theorem verified_level_store_make_imax_frameP {src src' : Levels} {hints hints' : LevelHints}
    {a b : U32} {res : Option U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF src) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_level_store.make_imax src hints a b).eval
      (Twin.Body.Kernel.verified_level_store.make_imax src hints a b).entry q =
        .ok ((res, src', hints'), rest)) :
    LevelStepPost src src' hints hints' ∧
      ∀ idx, res = some idx →
        (∀ ua ub, LvlEval (arenaCell src) a ua → LvlEval (arenaCell src) b ub →
          LvlEval (arenaCell src') idx (Lvl.imax ua ub)) ∧
        (∀ {ps : List U32} {hps : ps.Nodup} {u v : Level ps.length},
          UnivDenotes (arenaCell src) ps hps a u → UnivDenotes (arenaCell src) ps hps b v →
          UnivDenotes (arenaCell src') ps hps idx (u.imax v)) := by
  rw [Twin.Body.Kernel.verified_level_store.make_imax.eq_body] at run
  by_cases h1 : b = 0#u32
  · replace run := (body_dite_pos h1).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    subst h1
    refine ⟨.refl hw, fun idx hi => ?_⟩
    cases hi
    refine ⟨fun ua ub _ hb => ?_, fun {ps hps u v} _ hb => ?_⟩
    · have h0 : ub = Lvl.zero := hb.functional (LvlEval.zero_of_wf hw)
      subst h0
      have hEq : Lvl.imax ua Lvl.zero = Lvl.zero := by funext φ; simp [Lvl.imax, Lvl.zero]
      rw [hEq]; exact LvlEval.zero_of_wf hw
    · have h0 : v = Level.zero := hb.functional (hw.zero_denotes hps)
      subst h0
      rw [Level.imax_zero]; exact hw.zero_denotes hps
  · replace run := (body_dite_neg h1).symm.trans run
    by_cases h2 : a = 0#u32
    · replace run := (body_dite_pos h2).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      subst h2
      refine ⟨.refl hw, fun idx hi => ?_⟩
      cases hi
      refine ⟨fun ua ub ha hb => ?_, fun {ps hps u v} ha hb => ?_⟩
      · have h0 : ua = Lvl.zero := ha.functional (LvlEval.zero_of_wf hw)
        subst h0
        have hEq : Lvl.imax Lvl.zero ub = ub := by
          funext φ; by_cases h : ub φ = 0 <;> simp [Lvl.imax, Lvl.zero, h]
        rwa [hEq]
      · have h0 : u = Level.zero := ha.functional (hw.zero_denotes hps)
        subst h0
        have hEq : Level.zero.imax v = v := by apply Level.ext; intro ν; simp [Nat.imax]
        rwa [hEq]
    · replace run := (body_dite_neg h2).symm.trans run
      by_cases h3 : a = b
      · replace run := (body_dite_pos h3).symm.trans run
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        subst h3
        refine ⟨.refl hw, fun idx hi => ?_⟩
        cases hi
        refine ⟨fun ua ub ha hb => ?_, fun {ps hps u v} ha hb => ?_⟩
        · have hEq : ua = ub := ha.functional hb
          subst hEq
          have hM : Lvl.imax ua ua = ua := by
            funext φ; by_cases h : ua φ = 0 <;> simp [Lvl.imax, h]
          rwa [hM]
        · have hEq : u = v := ha.functional hb
          subst hEq
          have hM : u.imax u = u := by apply Level.ext; intro ν; simp [Nat.imax]
          rwa [hM]
      · replace run := (body_dite_neg h3).symm.trans run
        obtain ⟨pos, mid, hposRun, run⟩ := body_bind_ok run
        obtain ⟨_, cut⟩ := body_prefix _ _ hposRun
        have legalMid := allReplies_suffix (cut ▸ legal)
        have hpos := Leap.Host.Transfer.verified_universe.definitely_positive_src hw.mem legal hposRun
        by_cases hp : pos = true
        · replace run := (body_dite_pos hp).symm.trans run
          obtain ⟨post, sem⟩ := verified_level_store_make_max_frameP hw legalMid run
          refine ⟨post, fun idx hi => ?_⟩
          obtain ⟨semL, semU⟩ := sem idx hi
          refine ⟨fun ua ub ha hb => ?_, fun {ps hps u v} ha hb => ?_⟩
          · have hgt := definitely_positive_lvlEval hb (hp ▸ hpos)
            have hEq : Lvl.max ua ub = Lvl.imax ua ub := by
              funext φ; have := hgt φ; simp [Lvl.max, Lvl.imax, show ub φ ≠ 0 by omega]
            rw [← hEq]; exact semL ua ub ha hb
          · have hvpos := definitely_positive_sound hb (hp ▸ hpos)
            have hEq : u.max v = u.imax v := by
              apply Level.ext; intro ν; have := hvpos ν
              simp [Nat.imax, show v.eval ν ≠ 0 by omega]
            rw [← hEq]; exact semU ha hb
        · replace run := (body_dite_neg hp).symm.trans run
          cases res with
          | none =>
            exact ⟨intern_none_post hw legalMid run, fun _ hi => by cases hi⟩
          | some idx =>
            obtain ⟨post, hcell, _⟩ := levelStepPost_of_intern hw legalMid run
            refine ⟨post, fun idx' hi => ?_⟩
            cases hi
            refine ⟨fun ua ub ha hb => .imax hcell (ha.mono post.ext) (hb.mono post.ext), fun ha hb => ?_⟩
            obtain ⟨ra, hra, rfl⟩ := ha
            obtain ⟨rb, hrb, rfl⟩ := hb
            exact ⟨.imax ra rb, .imax hcell (hra.mono post.ext) (hrb.mono post.ext), rfl⟩

private theorem selected_lvlEval' {source : Levels} {ps args : List U32} {vals : List Lvl} {n : U32}
    (hlen : ps.length = args.length)
    (hvals : List.Forall₂ (LvlEval (arenaCell source)) args vals) :
    (∀ a, selected ps args n = some a →
      LvlEval (arenaCell source) a (fun φ => substOf ps vals φ n)) ∧
    (selected ps args n = none → (fun φ => substOf ps vals φ n) = Lvl.param n) := by
  induction ps generalizing args vals with
  | nil =>
    cases args with
    | nil => cases hvals; exact ⟨(fun _ h => nomatch h), fun _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases args with
    | nil => simp at hlen
    | cons a args =>
      cases vals with
      | nil => cases hvals
      | cons v vs =>
        cases hvals with
        | cons ha htl =>
          by_cases hpn : p = n
          · subst hpn
            simp only [selected, ↓reduceIte]
            refine ⟨fun a' ha' => ?_, fun h => by cases h⟩
            cases ha'
            have hEq : (fun φ => substOf (p :: ps) (v :: vs) φ p) = v := by
              funext φ; simp [substOf]
            rwa [hEq]
          · have hbeq : (p == n) = false := beq_eq_false_iff_ne.mpr hpn
            have hsubEq : ∀ φ, substOf (p :: ps) (v :: vs) φ n = substOf ps vs φ n := by
              intro φ; simp [substOf, hbeq]
            simp only [selected, hpn, ↓reduceIte, hsubEq]
            exact ih (by simpa using hlen) htl

/-- `verified_level_subst.substitute` without `LevelMapBaseOK`. -/
theorem verified_level_subst_substitute_frameP {src src' : Levels} {hints hints' : LevelHints}
    {index : U32} {params args : Slice U32} {res : Option U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF src) (hlen : params.val.length = args.val.length)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.verified_level_subst.substitute src hints index params args).eval
      (Twin.Body.Kernel.verified_level_subst.substitute src hints index params args).entry q =
        .ok ((res, src', hints'), rest)) :
    LevelStepPost src src' hints hints' ∧
      ∀ idx, res = some idx →
        (∀ vals, List.Forall₂ (LvlEval (arenaCell src)) args.val vals →
          ∀ lv, LvlEval (arenaCell src) index lv →
            LvlEval (arenaCell src') idx (fun φ => lv (substOf params.val vals φ))) ∧
        (∀ {qs : List U32} {hqs : qs.Nodup} {hps : params.val.Nodup}
            {σ : Param params.val.length → Level qs.length},
          (∀ (i : Fin params.val.length) (hi : i.val < args.val.length),
            UnivDenotes (arenaCell src) qs hqs (args.val[i.val]'hi) (σ i)) →
          ∀ lv, UnivDenotes (arenaCell src) params.val hps index lv →
            UnivDenotes (arenaCell src') qs hqs idx (lv{σ})) := by
  rw [Twin.Body.Kernel.verified_level_subst.substitute.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : Levels × LevelHints × U32 × Slice U32 × Slice U32)
      (start : Cursor pureSignature) (out : Option U32 × Levels × LevelHints) (finish : Cursor pureSignature) =>
      (∃ used, start = used ++ finish) ∧
        (LevelArenaWF p.1 → p.2.2.2.1.val.length = p.2.2.2.2.val.length →
          AllReplies (LegalReply pureClosures o) start →
          LevelStepPost p.1 out.2.1 p.2.1 out.2.2 ∧
            ∀ idx, out.1 = some idx →
              (∀ vals, List.Forall₂ (LvlEval (arenaCell p.1)) p.2.2.2.2.val vals →
                ∀ lv, LvlEval (arenaCell p.1) p.2.2.1 lv →
                  LvlEval (arenaCell out.2.1) idx (fun φ => lv (substOf p.2.2.2.1.val vals φ))) ∧
              (∀ {qs : List U32} {hqs : qs.Nodup} {hps : p.2.2.2.1.val.Nodup}
                  {σ : Param p.2.2.2.1.val.length → Level qs.length},
                (∀ (i : Fin p.2.2.2.1.val.length) (hi : i.val < p.2.2.2.2.val.length),
                  UnivDenotes (arenaCell p.1) qs hqs (p.2.2.2.2.val[i.val]'hi) (σ i)) →
                ∀ lv, UnivDenotes (arenaCell p.1) p.2.2.2.1.val hps p.2.2.1 lv →
                  UnivDenotes (arenaCell out.2.1) qs hqs idx (lv{σ}))))
    _ ?_ () (src, hints, index, params, args) q (res, src', hints') rest run).2 hw hlen legal
  intro _ ⟨src, cache, idx, ps, us⟩ calls ih start out finish run
  have consumed := fun j x q w mid hs => (ih j x q w mid hs).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hw hlen legal
  dsimp only at run ⊢
  obtain ⟨offset, offsetEq, offsetRun⟩ := bind_lift_ok run
  obtain ⟨node, mid, nodeRun, afterNodeRun⟩ := bind_body_ok offsetRun
  have nodeEq : verified_arena.Arena.get level_ast.Univ.Insts.Leap_kernelStoragePageRecord src offset = Result.ok node :=
    arena_get_transfer .Univ hw.mem.base legal nodeRun
  have hcellIdx : arenaCell src idx.val = some node := by
    have h := arenaCell_of_get nodeEq
    simp only [lift] at offsetEq
    cases Result.ok_injective offsetEq
    simpa [U32.cast_Usize_val_eq] using h
  obtain ⟨_, nodePrefix⟩ := body_prefix _ _ nodeRun
  have legalNode := allReplies_suffix (nodePrefix ▸ legal)
  obtain ⟨selection, afterSelection, selectionRun, continuation⟩ := MBody.evalWith_bind_ok afterNodeRun
  obtain ⟨_, selectionPrefix⟩ := member_prefix consumed _ _ selectionRun
  have legalSelection := allReplies_suffix (selectionPrefix ▸ legalNode)
  cases node with
  | Zero =>
    have selEq : Sum.inr (some 0#u32, src, cache) = selection :=
      Result.ok_injective (MBody.evalWith_lift_ok selectionRun).1
    rw [← selEq] at continuation
    have ret := Result.ok_injective (MBody.evalWith_lift_ok continuation).1
    cases ret
    refine ⟨.refl hw, fun r hr => ?_⟩
    cases hr
    refine ⟨fun vals _ lv hlv => ?_, fun _ lv hlv => ?_⟩
    · cases hlv with
      | zero hc => exact LvlEval.zero_of_wf hw
      | param hc => rw [hcellIdx] at hc; cases hc
      | succ hc _ => rw [hcellIdx] at hc; cases hc
      | max hc _ _ => rw [hcellIdx] at hc; cases hc
      | imax hc _ _ => rw [hcellIdx] at hc; cases hc
    · obtain ⟨raw, hraw, rfl⟩ := hlv
      cases hraw with
      | zero hc => exact hw.zero_denotes _
      | param hc _ => rw [hcellIdx] at hc; cases hc
      | succ hc _ => rw [hcellIdx] at hc; cases hc
      | max hc _ _ => rw [hcellIdx] at hc; cases hc
      | imax hc _ _ => rw [hcellIdx] at hc; cases hc
  | Param parameter =>
    have selEq : (do
        let found ← verified_level_subst.lookup ps us parameter
        match found with
        | none => Result.ok (Sum.inr (some idx, src, cache))
        | some _ => Result.ok (Sum.inr (found, src, cache))) = Result.ok selection :=
      (MBody.evalWith_lift_ok selectionRun).1
    obtain ⟨found, hlook, picked⟩ := bind_eq_ok selEq
    have hsel := lookup_spec hlen hlook
    cases found with
    | none =>
      have pick := Result.ok_injective picked
      rw [← pick] at continuation
      cases Result.ok_injective (MBody.evalWith_lift_ok continuation).1
      refine ⟨.refl hw, fun r hr => ?_⟩
      cases hr
      refine ⟨fun vals hvals lv hlv => ?_, fun {qs hqs hps σ} hargs lv hlv => ?_⟩
      · cases hlv with
        | param hc =>
          rw [hcellIdx] at hc
          cases Option.some.inj hc
          have hnone := (selected_lvlEval' hlen hvals).2 hsel.symm
          change LvlEval (arenaCell src) idx (fun φ => substOf ps.val vals φ parameter)
          rw [hnone]
          exact .param hcellIdx
        | zero hc => rw [hcellIdx] at hc; cases hc
        | succ hc _ => rw [hcellIdx] at hc; cases hc
        | max hc _ _ => rw [hcellIdx] at hc; cases hc
        | imax hc _ _ => rw [hcellIdx] at hc; cases hc
      · obtain ⟨raw, hraw, rfl⟩ := hlv
        cases hraw with
        | @param _ p i hc hp =>
          rw [hcellIdx] at hc
          cases Option.some.inj hc
          rw [← hp, selected_getElem hps hlen i] at hsel
          cases hsel
        | zero hc => rw [hcellIdx] at hc; cases hc
        | succ hc _ => rw [hcellIdx] at hc; cases hc
        | max hc _ _ => rw [hcellIdx] at hc; cases hc
        | imax hc _ _ => rw [hcellIdx] at hc; cases hc
    | some foundIdx =>
      have pick := Result.ok_injective picked
      rw [← pick] at continuation
      cases Result.ok_injective (MBody.evalWith_lift_ok continuation).1
      refine ⟨.refl hw, fun r hr => ?_⟩
      cases hr
      refine ⟨fun vals hvals lv hlv => ?_, fun {qs hqs hps σ} hargs lv hlv => ?_⟩
      · cases hlv with
        | param hc =>
          rw [hcellIdx] at hc
          cases Option.some.inj hc
          exact (selected_lvlEval' hlen hvals).1 foundIdx hsel.symm
        | zero hc => rw [hcellIdx] at hc; cases hc
        | succ hc _ => rw [hcellIdx] at hc; cases hc
        | max hc _ _ => rw [hcellIdx] at hc; cases hc
        | imax hc _ _ => rw [hcellIdx] at hc; cases hc
      · obtain ⟨raw, hraw, rfl⟩ := hlv
        cases hraw with
        | @param _ p i hc hp =>
          rw [hcellIdx] at hc
          cases Option.some.inj hc
          rw [← hp, selected_getElem hps hlen i] at hsel
          cases Option.some.inj hsel
          exact hargs i (by rw [← hlen]; exact i.isLt)
        | zero hc => rw [hcellIdx] at hc; cases hc
        | succ hc _ => rw [hcellIdx] at hc; cases hc
        | max hc _ _ => rw [hcellIdx] at hc; cases hc
        | imax hc _ _ => rw [hcellIdx] at hc; cases hc
  | Succ child =>
    obtain ⟨⟨childValue, arena, hints⟩, afterChild, childRun, afterChildRun⟩ := bind_call_ok selectionRun
    obtain ⟨⟨_, childPrefix⟩, childSpec⟩ := ih () (src, cache, child, ps, us) mid _ afterChild childRun
    have legalChild := allReplies_suffix (childPrefix ▸ legalNode)
    obtain ⟨childPost, childSem⟩ := childSpec hw hlen legalNode
    cases childValue with
    | none =>
      have selEq : Sum.inr (none, arena, hints) = selection :=
        Result.ok_injective (MBody.evalWith_lift_ok afterChildRun).1
      rw [← selEq] at continuation
      cases Result.ok_injective (MBody.evalWith_lift_ok continuation).1
      exact ⟨childPost, fun _ hr => by cases hr⟩
    | some val =>
      obtain ⟨⟨id, arena', hints'⟩, _, internRun, afterInternRun⟩ := bind_body_ok afterChildRun
      have selEq : Sum.inr (id, arena', hints') = selection :=
        Result.ok_injective (MBody.evalWith_lift_ok afterInternRun).1
      rw [← selEq] at continuation
      cases Result.ok_injective (MBody.evalWith_lift_ok continuation).1
      cases id with
      | none =>
        exact ⟨childPost.trans (intern_none_post childPost.wf legalChild internRun), fun _ hr => by cases hr⟩
      | some idVal =>
        obtain ⟨internPost, hcellNew, _⟩ := levelStepPost_of_intern childPost.wf legalChild internRun
        obtain ⟨childL, childU⟩ := childSem val rfl
        refine ⟨childPost.trans internPost, fun r hr => ?_⟩
        cases hr
        refine ⟨fun vals hvals lv hlv => ?_, fun {qs hqs hps σ} hargs lv hlv => ?_⟩
        · cases hlv with
          | succ hc hsub =>
            rw [hcellIdx] at hc; cases Option.some.inj hc
            exact .succ hcellNew ((childL vals hvals _ hsub).mono internPost.ext)
          | zero hc => rw [hcellIdx] at hc; cases hc
          | param hc => rw [hcellIdx] at hc; cases hc
          | max hc _ _ => rw [hcellIdx] at hc; cases hc
          | imax hc _ _ => rw [hcellIdx] at hc; cases hc
        · obtain ⟨raw, hraw, rfl⟩ := hlv
          cases hraw with
          | @succ _ _ u hc hsub =>
            rw [hcellIdx] at hc; cases Option.some.inj hc
            obtain ⟨ra, hra, heq⟩ := childU hargs _ ⟨u, hsub, rfl⟩
            refine ⟨.succ ra, .succ hcellNew (hra.mono internPost.ext), ?_⟩
            change (Level.succ (⟦u⟧ : Level ps.val.length)){σ} = Level.succ ⟦ra⟧
            rw [Level.inst_succ, heq]
          | zero hc => rw [hcellIdx] at hc; cases hc
          | param hc => rw [hcellIdx] at hc; cases hc
          | max hc _ _ => rw [hcellIdx] at hc; cases hc
          | imax hc _ _ => rw [hcellIdx] at hc; cases hc
  | Max left right =>
    have pick := Result.ok_injective (MBody.evalWith_lift_ok selectionRun).1
    rw [← pick] at continuation
    obtain ⟨⟨leftValue, arena, hints⟩, afterLeft, leftRun, afterLeftRun⟩ := bind_call_ok continuation
    obtain ⟨⟨_, leftPrefix⟩, leftSpec⟩ := ih () (src, cache, left, ps, us) afterSelection _ afterLeft leftRun
    have legalLeft := allReplies_suffix (leftPrefix ▸ legalSelection)
    obtain ⟨leftPost, leftSem⟩ := leftSpec hw hlen legalSelection
    cases leftValue with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok afterLeftRun).1
      exact ⟨leftPost, fun _ hr => by cases hr⟩
    | some a =>
      obtain ⟨⟨rightValue, arena', hints'⟩, afterRight, rightRun, afterRightRun⟩ := bind_call_ok afterLeftRun
      obtain ⟨⟨_, rightPrefix⟩, rightSpec⟩ := ih () (arena, hints, right, ps, us) afterLeft _ afterRight rightRun
      have legalRight := allReplies_suffix (rightPrefix ▸ legalLeft)
      obtain ⟨rightPost, rightSem⟩ := rightSpec leftPost.wf hlen legalLeft
      cases rightValue with
      | none =>
        cases Result.ok_injective (MBody.evalWith_lift_ok afterRightRun).1
        exact ⟨leftPost.trans rightPost, fun _ hr => by cases hr⟩
      | some b =>
        obtain ⟨maxPost, maxSem⟩ := verified_level_store_make_max_frameP rightPost.wf legalRight
          (MBody.evalWith_ofBody_ok afterRightRun)
        obtain ⟨leftL, leftU⟩ := leftSem a rfl
        obtain ⟨rightL, rightU⟩ := rightSem b rfl
        refine ⟨(leftPost.trans rightPost).trans maxPost, fun r hr => ?_⟩
        obtain ⟨maxL, maxU⟩ := maxSem r hr
        refine ⟨fun vals hvals lv hlv => ?_, fun hargs lv hlv => ?_⟩
        · cases hlv with
          | max hc hl hr' =>
            rw [hcellIdx] at hc; cases Option.some.inj hc
            have hA := (leftL vals hvals _ hl).mono rightPost.ext
            have hB := rightL vals (hvals.imp fun _ _ h => h.mono leftPost.ext) _ (hr'.mono leftPost.ext)
            exact maxL _ _ hA hB
          | zero hc => rw [hcellIdx] at hc; cases hc
          | param hc => rw [hcellIdx] at hc; cases hc
          | succ hc _ => rw [hcellIdx] at hc; cases hc
          | imax hc _ _ => rw [hcellIdx] at hc; cases hc
        · obtain ⟨raw, hraw, rfl⟩ := hlv
          cases hraw with
          | max hc hl hr' =>
            rw [hcellIdx] at hc; cases Option.some.inj hc
            have hA := (leftU hargs _ ⟨_, hl, rfl⟩).mono rightPost.ext
            have hB := rightU (fun i hi => (hargs i hi).mono leftPost.ext) _ ⟨_, hr'.mono leftPost.ext, rfl⟩
            exact maxU hA hB
          | zero hc => rw [hcellIdx] at hc; cases hc
          | param hc => rw [hcellIdx] at hc; cases hc
          | succ hc _ => rw [hcellIdx] at hc; cases hc
          | imax hc _ _ => rw [hcellIdx] at hc; cases hc
  | IMax left right =>
    have pick := Result.ok_injective (MBody.evalWith_lift_ok selectionRun).1
    rw [← pick] at continuation
    obtain ⟨⟨leftValue, arena, hints⟩, afterLeft, leftRun, afterLeftRun⟩ := bind_call_ok continuation
    obtain ⟨⟨_, leftPrefix⟩, leftSpec⟩ := ih () (src, cache, left, ps, us) afterSelection _ afterLeft leftRun
    have legalLeft := allReplies_suffix (leftPrefix ▸ legalSelection)
    obtain ⟨leftPost, leftSem⟩ := leftSpec hw hlen legalSelection
    cases leftValue with
    | none =>
      cases Result.ok_injective (MBody.evalWith_lift_ok afterLeftRun).1
      exact ⟨leftPost, fun _ hr => by cases hr⟩
    | some a =>
      obtain ⟨⟨rightValue, arena', hints'⟩, afterRight, rightRun, afterRightRun⟩ := bind_call_ok afterLeftRun
      obtain ⟨⟨_, rightPrefix⟩, rightSpec⟩ := ih () (arena, hints, right, ps, us) afterLeft _ afterRight rightRun
      have legalRight := allReplies_suffix (rightPrefix ▸ legalLeft)
      obtain ⟨rightPost, rightSem⟩ := rightSpec leftPost.wf hlen legalLeft
      cases rightValue with
      | none =>
        cases Result.ok_injective (MBody.evalWith_lift_ok afterRightRun).1
        exact ⟨leftPost.trans rightPost, fun _ hr => by cases hr⟩
      | some b =>
        obtain ⟨imaxPost, imaxSem⟩ := verified_level_store_make_imax_frameP rightPost.wf legalRight
          (MBody.evalWith_ofBody_ok afterRightRun)
        obtain ⟨leftL, leftU⟩ := leftSem a rfl
        obtain ⟨rightL, rightU⟩ := rightSem b rfl
        refine ⟨(leftPost.trans rightPost).trans imaxPost, fun r hr => ?_⟩
        obtain ⟨imaxL, imaxU⟩ := imaxSem r hr
        refine ⟨fun vals hvals lv hlv => ?_, fun hargs lv hlv => ?_⟩
        · cases hlv with
          | imax hc hl hr' =>
            rw [hcellIdx] at hc; cases Option.some.inj hc
            have hA := (leftL vals hvals _ hl).mono rightPost.ext
            have hB := rightL vals (hvals.imp fun _ _ h => h.mono leftPost.ext) _ (hr'.mono leftPost.ext)
            exact imaxL _ _ hA hB
          | zero hc => rw [hcellIdx] at hc; cases hc
          | param hc => rw [hcellIdx] at hc; cases hc
          | succ hc _ => rw [hcellIdx] at hc; cases hc
          | max hc _ _ => rw [hcellIdx] at hc; cases hc
        · obtain ⟨raw, hraw, rfl⟩ := hlv
          cases hraw with
          | imax hc hl hr' =>
            rw [hcellIdx] at hc; cases Option.some.inj hc
            have hA := (leftU hargs _ ⟨_, hl, rfl⟩).mono rightPost.ext
            have hB := rightU (fun i hi => (hargs i hi).mono leftPost.ext) _ ⟨_, hr'.mono leftPost.ext, rfl⟩
            exact imaxU hA hB
          | zero hc => rw [hcellIdx] at hc; cases hc
          | param hc => rw [hcellIdx] at hc; cases hc
          | succ hc _ => rw [hcellIdx] at hc; cases hc
          | max hc _ _ => rw [hcellIdx] at hc; cases hc

/-- `term.Universes.subst_level` without `LevelMapBaseOK`. -/
theorem term_universes_subst_level_frameP {self out : term.Universes} {l res : U32}
    {ps us : Slice U32} {vals : List Lvl} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF self.levels) (hvals : List.Forall₂ (LvlEval (arenaCell self.levels)) us.val vals)
    (hl : l.val < arenaLen self.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Universes.subst_level self l ps us).eval
      (Twin.Body.Kernel.term.Universes.subst_level self l ps us).entry q = .ok ((res, out), rest)) :
    LevelStepPost self.levels out.levels self.map out.map ∧
      LevelMapped (arenaCell out.levels) ps.val us.val vals l res := by
  rw [Twin.Body.Kernel.term.Universes.subst_level.eq_body] at run
  by_cases sameArity : ps.len = us.len
  · replace run := (body_dite_pos sameArity).symm.trans run
    have hlen : ps.val.length = us.val.length := by
      simpa [Slice.len] using congrArg UScalar.val sameArity
    obtain ⟨⟨opt, a', m'⟩, _, subRun, run⟩ := body_bind_ok run
    obtain ⟨fin, _⟩ := body_lift_ok run
    simp only [Aeneas.Std.uncurry_apply_pair] at fin
    cases opt with
    | none => simp [core.option.Option.expect, ofOption, bind_fail] at fin
    | some idx =>
      simp only [core.option.Option.expect, ofOption, bind_ok] at fin
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      obtain ⟨post, sem⟩ := verified_level_subst_substitute_frameP hw hlen legal subRun
      obtain ⟨semL, semU⟩ := sem idx rfl
      refine ⟨post, ?_, ?_⟩
      · obtain ⟨lv, hlv⟩ := lvlEval_exists hw _ l rfl hl
        exact ⟨lv, hlv.mono post.ext, semL vals hvals lv hlv⟩
      · refine ⟨self.levels, hw, fun i x hx => post.ext i x hx, hl, forall2_lvlEval_lt hw.mem hvals, ?_⟩
        intro qs hqs hps σ hargs lv hlv
        exact semU hargs lv hlv
  · replace run := (body_dite_neg sameArity).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨_, _, hfail⟩ := bind_eq_ok fin
    simp at hfail

/-- `term.Terms.subst_level` without `LevelMapBaseOK`. -/
theorem term_subst_level_frameP {t out : term.Terms} {l res : U32}
    {ps us : Slice U32} {vals : List Lvl} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF t.u.levels) (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hl : l.val < arenaLen t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_level t l ps us).eval
      (Twin.Body.Kernel.term.Terms.subst_level t l ps us).entry q = .ok ((res, out), rest)) :
    out = { t with u := out.u } ∧ LevelStepPost t.u.levels out.u.levels t.u.map out.u.map ∧
      LevelMapped (arenaCell out.u.levels) ps.val us.val vals l res := by
  unfold Twin.Body.Kernel.term.Terms.subst_level at run
  obtain ⟨⟨r, u'⟩, _, subRun, run⟩ := body_bind_ok run
  obtain ⟨fin, _⟩ := body_lift_ok run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨post, mapped⟩ := term_universes_subst_level_frameP hw hvals hl legal subRun
  exact ⟨rfl, post, mapped⟩

private theorem vec_push_val_inst {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- `term.Terms.instantiate_levels.subst_levels_loop` without `LevelMapBaseOK`. -/
theorem term_subst_levels_loop_frameP {ps us : Slice U32} {vals : List Lvl}
    {iter : core.slice.iter.Iter U32} {t : term.Terms} {out : alloc.vec.Vec U32}
    {res : term.Terms × alloc.vec.Vec U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF t.u.levels) (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hin : ∀ l ∈ iter.slice.val.drop iter.i, l.val < arenaLen t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop ps us iter t out).entry q =
        .ok (res, rest)) :
    res.1 = { t with u := res.1.u } ∧ LevelStepPost t.u.levels res.1.u.levels t.u.map res.1.u.map ∧
      ∃ outs, res.2.val = out.val ++ outs ∧
        List.Forall₂ (LevelMapped (arenaCell res.1.u.levels) ps.val us.val vals)
          (iter.slice.val.drop iter.i) outs := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels_loop.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter U32 × term.Terms × alloc.vec.Vec U32)
      (start : Cursor pureSignature) (r : term.Terms × alloc.vec.Vec U32) (finish : Cursor pureSignature) =>
      (∃ used, start = used ++ finish) ∧
        (LevelArenaWF p.2.2.2.1.u.levels →
          List.Forall₂ (LvlEval (arenaCell p.2.2.2.1.u.levels)) p.2.1.val vals →
          (∀ l ∈ p.2.2.1.slice.val.drop p.2.2.1.i, l.val < arenaLen p.2.2.2.1.u.levels) →
          AllReplies (LegalReply pureClosures o) start →
          r.1 = { p.2.2.2.1 with u := r.1.u } ∧
            LevelStepPost p.2.2.2.1.u.levels r.1.u.levels p.2.2.2.1.u.map r.1.u.map ∧
            ∃ outs, r.2.val = p.2.2.2.2.val ++ outs ∧
              List.Forall₂ (LevelMapped (arenaCell r.1.u.levels) p.1.val p.2.1.val vals)
                (p.2.2.1.slice.val.drop p.2.2.1.i) outs))
    _ ?_ () (ps, us, iter, t, out) q res rest run).2 hw hvals hin legal
  intro _ ⟨ps, us, iter, t, out⟩ calls ih start value finish run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro hw hvals hin legal
  dsimp only at run ⊢
  obtain ⟨⟨cur, iter'⟩, hnext, run⟩ := bind_lift_ok run
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i = iter.slice.val[iter.i]'hlt' :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons hlt'
    obtain ⟨⟨i, t1⟩, mid, hstep, run⟩ := bind_body_ok run
    obtain ⟨_, pre⟩ := body_prefix _ _ hstep
    obtain ⟨out1, hpush, run⟩ := bind_lift_ok run
    have hl0 : (iter.slice.val[iter.i]'hlt').val < arenaLen t.u.levels :=
      hin _ (by rw [hdrop]; exact List.mem_cons_self)
    obtain ⟨ht1, post1, hmap1⟩ := term_subst_level_frameP hw hvals hl0 legal hstep
    have hlenLe := arenaLen_le_of_extends hw.mem post1.wf.mem post1.ext
    obtain ⟨ht2, post2, outs, hout, hfor⟩ :=
      (ih () (ps, us, { iter with i := iter.i + 1 }, t1, out1) mid value finish (MBody.evalWith_call_ok run)).2
        post1.wf (hvals.imp fun _ _ h => h.mono post1.ext)
        (fun l hl => Nat.lt_of_lt_of_le (hin l (by rw [hdrop]; exact List.mem_cons_of_mem _ hl)) hlenLe)
        (allReplies_suffix (pre ▸ legal))
    refine ⟨by rw [ht2, ht1], post1.trans post2, i :: outs, ?_, ?_⟩
    · rw [hout, vec_push_val_inst hpush, List.append_assoc]; rfl
    · rw [hdrop]
      exact .cons (hmap1.mono post2.ext) hfor
  · rename_i hge
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    have hge' : iter.slice.val.length ≤ iter.i := by
      have : ¬(iter.i < iter.slice.val.length) := by simpa [Slice.len] using hge
      omega
    refine ⟨rfl, .refl hw, [], by simp, ?_⟩
    rw [List.drop_eq_nil_iff.mpr hge']; exact .nil

/-- `term.Terms.instantiate_levels.subst_levels` without `LevelMapBaseOK`. -/
theorem term_subst_levels_frameP {t t1 : term.Terms} {ls ps us : Slice U32} {vals : List Lvl}
    {ua : expr_ast.universe_args.UniverseArgs} {o : Option InputId} {q rest : Cursor pureSignature}
    (hw : LevelArenaWF t.u.levels) (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hin : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t ls ps us).entry q =
        .ok ((ua, t1), rest)) :
    t1 = { t with u := t1.u } ∧ LevelStepPost t.u.levels t1.u.levels t.u.map t1.u.map ∧
      List.Forall₂ (LevelMapped (arenaCell t1.u.levels) ps.val us.val vals) ls.val (UniverseArgs.toList ua) := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels.eq_body] at run
  obtain ⟨iter, hiter, run⟩ := body_bind_lift_ok run
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨⟨t2, out1⟩, _, hloop, run⟩ := body_bind_ok run
  obtain ⟨fin, _⟩ := body_lift_ok run
  obtain ⟨ua', hua, fin⟩ := bind_eq_ok fin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  obtain ⟨ht2, post, outs, hout, hfor⟩ := term_subst_levels_loop_frameP hw hvals (by simpa using hin) legal hloop
  have hout' : out1.val = outs := by simpa [alloc.vec.Vec.with_capacity] using hout
  have hua' : UniverseArgs.toList ua' = out1.val := by
    unfold expr_ast.universe_args.UniverseArgs.new at hua
    obtain ⟨b, hb, hua⟩ := bind_eq_ok hua
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hua
    · rename_i he
      cases Result.ok_injective hua
      simp at he
      simp [UniverseArgs.toList, he]
    · simp only [lift, bind_ok] at hua
      cases Result.ok_injective hua
      rfl
  refine ⟨ht2, post, ?_⟩
  rw [hua', hout']
  simpa using hfor

/-- Growth predicate for `instantiate_levels.go` preserving `TermsPrivExt` and `map.base.flat`. -/
structure InstPrivGrow (t t' : term.Terms) : Prop where
  xN : TermArenasExtend t.scope t'.scope
  xL : ArenaExtends t.u.levels t'.u.levels
  forkN : StorageForkKeep t.scope t'.scope
  forkL : ArenaForkKeep t.u.levels t'.u.levels
  baseLen : t'.scope.base_len = t.scope.base_len
  mapFlat : t'.u.map.base.flat = t.u.map.base.flat
  mapLeases : t'.u.map.leases = t.u.map.leases
  levelsLeases : t'.u.levels.leases = t.u.levels.leases
  levelsFlat : t'.u.levels.base.flat = t.u.levels.base.flat
  sameInst : t'.instantiated = t.instantiated
  sameParams : t'.instance_params = t.instance_params
  sameLevels : t'.instance_levels = t.instance_levels

theorem InstPrivGrow.refl (t : term.Terms) : InstPrivGrow t t :=
  ⟨.refl _, .refl _, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
    ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem InstPrivGrow.trans {a b c : term.Terms} (g1 : InstPrivGrow a b) (g2 : InstPrivGrow b c) :
    InstPrivGrow a c := by
  have fk : ∀ {α : Type} {x y z : verified_arena.Arena α}, ArenaForkKeep x y → ArenaForkKeep y z →
      ArenaForkKeep x z := fun h k => ⟨k.1.trans h.1, k.2.trans h.2⟩
  exact ⟨g1.xN.trans g2.xN, g1.xL.trans g2.xL,
    ⟨fk g1.forkN.packed g2.forkN.packed, fk g1.forkN.extra g2.forkN.extra,
     fk g1.forkN.level_args g2.forkN.level_args, fk g1.forkN.wide_masks g2.forkN.wide_masks,
     fk g1.forkN.nats g2.forkN.nats, fk g1.forkN.strs g2.forkN.strs,
     g2.forkN.freeBounds.trans g1.forkN.freeBounds⟩,
    fk g1.forkL g2.forkL,
    g2.baseLen.trans g1.baseLen, g2.mapFlat.trans g1.mapFlat, g2.mapLeases.trans g1.mapLeases,
    g2.levelsLeases.trans g1.levelsLeases, g2.levelsFlat.trans g1.levelsFlat,
    g2.sameInst.trans g1.sameInst, g2.sameParams.trans g1.sameParams, g2.sameLevels.trans g1.sameLevels⟩

private theorem instPrivGrow_of_u {t t' : term.Terms} (heq : t' = { t with u := t'.u })
    (post : LevelStepPost t.u.levels t'.u.levels t.u.map t'.u.map) :
    InstPrivGrow t t' := by
  have hsc : t'.scope = t.scope := by rw [heq]
  have hi : t'.instantiated = t.instantiated := by rw [heq]
  have hp : t'.instance_params = t.instance_params := by rw [heq]
  have hl : t'.instance_levels = t.instance_levels := by rw [heq]
  exact ⟨by rw [hsc]; exact .refl _, post.ext,
    by rw [hsc]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
    post.fork, by rw [hsc], post.mapFlat, post.mapLeases, post.leases, post.baseFlat, hi, hp, hl⟩

private theorem inst_get' {cache : InstMap} {e : U32} {o : Option U32}
    (h : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 cache e = Result.ok o) :
    o = cache.contents.lookup e := by
  unfold std.collections.hash.map.HashMap.get at h
  rw [KernelModel.search_spec _ _ id ⟨fun _ => rfl, Leap.Refinement.Models.eqSpec_u32⟩] at h
  simp only [bind_ok] at h
  rw [← Result.ok_injective h]
  rfl

private theorem terms_node_shape' {t t' : term.Terms} {n : expr_ast.Node} {i : U32}
    (h : term.Terms.node t n = Result.ok (i, t')) :
    t' = { t with scope := t'.scope } := by
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

private theorem extend_val' {v v' : alloc.vec.Vec U32} {sl : Slice U32}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU32 v sl = Result.ok v') :
    v'.val = v.val ++ sl.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', hs', h⟩ := bind_eq_ok h
    have := List.clone_spec (clone := core.clone.CloneU32.clone) (l := sl.val) (fun _ _ => rfl)
    rw [hs', WP.spec_ok] at this
    cases Result.ok_injective h
    simp only [this.1]
    exact alloc.vec.Vec.from_val _ _
  · simp at h

private theorem cache_empty' (t : term.Terms) (ps us : List U32) (vals : List Lvl) {c : InstMap}
    (h : c.contents = KernelModel.FiniteMap.empty) : CacheInst t ps us vals c := fun e r hl => by
  rw [h] at hl
  simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hl

private def InstGoPost (ps us : Slice U32) (vals : List Lvl)
    (t t' : term.Terms) (e outE : U32) (cache' : InstMap) : Prop :=
  InstPrivGrow t t' ∧ StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧
  CacheInst t' ps.val us.val vals cache' ∧
  ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
    RawTermDenotes (termCell t'.scope) outE raw' ∧
    RawLvlMap (LevelMapped (arenaCell t'.u.levels) ps.val us.val vals) raw raw'

private def InstGoSpec (vals : List Lvl) (o : Option InputId)
    (_ : Unit) (p : term.Terms × U32 × Slice U32 × Slice U32 × InstMap)
    (start : Cursor pureSignature) (out : U32 × term.Terms × InstMap) (finish : Cursor pureSignature) : Prop :=
  (∃ used, start = used ++ finish) ∧
    (StoreOK p.1.u.levels p.1.scope → LevelArenaWF p.1.u.levels →
      List.Forall₂ (LvlEval (arenaCell p.1.u.levels)) p.2.2.2.1.val vals →
      CacheInst p.1 p.2.2.1.val p.2.2.2.1.val vals p.2.2.2.2 →
      AllReplies (LegalReply pureClosures o) start →
      InstGoPost p.2.2.1 p.2.2.2.1 vals p.1 out.2.1 p.2.1 out.1 out.2.2)

private theorem term_instantiate_levels_go_const_nonempty {ps us : Slice U32} {vals : List Lvl}
    {t t' : term.Terms} {e cn : U32} {cache : InstMap} {ls : List U32}
    {us0 : expr_ast.universe_args.UniverseArgs} {p : scope_backend.PackedNode}
    {uargs : smallvec.SmallVec (Array U32 4#usize) U32} {sl : Slice U32}
    {ua' : expr_ast.universe_args.UniverseArgs}
    {o : Option InputId} {q rest1 rest : Cursor pureSignature}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache)
    (hin : ∀ l ∈ ls, l.val < arenaLen t.u.levels)
    (hsv : UniverseArgs.toList us0 = ls)
    (hpc : arenaCell t.scope.packed e.val = some p)
    (hcl : constLevels t.scope p = some ls)
    (readArgs : (Twin.Body.Kernel.scope_backend.Storage.const_universe_args t.scope e).eval
      (Twin.Body.Kernel.scope_backend.Storage.const_universe_args t.scope e).entry q =
        .ok (uargs, rest1))
    (hsl : smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref
      (ArrayT4.Insts.SmallvecArray U32) uargs = .ok sl)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (subRun : (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t sl ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.subst_levels t sl ps us).entry rest1 =
        .ok ((ua', t'), rest)) :
    InstPrivGrow t t' ∧ StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧
    CacheInst t' ps.val us.val vals cache ∧ ∃ R', RawOfNode (termCell t'.scope) (.Const cn ua') R' ∧
      RawLvlMap (LevelMapped (arenaCell t'.u.levels) ps.val us.val vals)
        (.const cn (UniverseArgs.toList us0)) R' := by
  have hread := Leap.Host.Transfer.scope_backend.Storage.const_universe_args_src
    hok.terms.store.packed hok.terms.store.level_args legal readArgs
  obtain ⟨_, preArgs⟩ := body_prefix _ _ readArgs
  have hargsv : uargs.data.val = ls := by
    unfold scope_backend.Storage.const_universe_args at hread
    simp only [lift, bind_ok] at hread
    obtain ⟨p', hp', hread⟩ := bind_eq_ok hread
    have hc' := hok.terms.store.packed.arenaCell_of_packed_uncached hp'
    rw [cast_usize_val, hpc] at hc'
    cases hc'
    exact const_universe_args_spec hok.terms.store.level_args hok.terms.store.levelArgsBound
      hcl hread
  have hslVal : sl.val = ls := by
    unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hsl
    cases Result.ok_injective hsl
    exact hargsv
  obtain ⟨ht', post, hfor⟩ := term_subst_levels_frameP hw hvals
    (fun l hl => hin l (by rw [hslVal] at hl; exact hl))
    (allReplies_suffix (preArgs ▸ legal)) subRun
  have g := instPrivGrow_of_u ht' post
  have hsc : t'.scope = t.scope := by rw [ht']
  have hok' : StoreOK t'.u.levels t'.scope := hsc ▸ hok.mono_levels post.ext post.wf.mem
  have hc' : CacheInst t' ps.val us.val vals cache := CacheInst.mono hc g.xN post.ext
  exact ⟨g, hok', post.wf, hc', .const cn (UniverseArgs.toList ua'), rfl,
    .const (by rw [hsv, ← hslVal]; exact hfor)⟩

private theorem term_instantiate_levels_go_commit_same {ps us : Slice U32} {vals : List Lvl}
    {t t1 : term.Terms} {e : U32} {cache1 cache2 : InstMap} {old : Option U32}
    {n2 : expr_ast.Node} {raw0 R' : RawTerm} {same : Bool}
    {o : Option InputId} {q midCmp : Cursor pureSignature}
    (hg1 : InstPrivGrow t t1) (hok1 : StoreOK t1.u.levels t1.scope) (hw1 : LevelArenaWF t1.u.levels)
    (hc1 : CacheInst t1 ps.val us.val vals cache1)
    (hraw0 : RawTermDenotes (termCell t.scope) e raw0)
    (hR' : RawOfNode (termCell t1.scope) n2 R')
    (hmR : RawLvlMap (LevelMapped (arenaCell t1.u.levels) ps.val us.val vals) raw0 R')
    (legal : AllReplies (LegalReply pureClosures o) q)
    (compare : (Twin.Body.Kernel.scope_backend.Storage.same_node t1.scope e n2).eval
      (Twin.Body.Kernel.scope_backend.Storage.same_node t1.scope e n2).entry q = .ok (same, midCmp))
    (equal : same = true)
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e e = .ok (old, cache2)) :
    InstGoPost ps us vals t t1 e e cache2 := by
  have hb := Leap.Host.Transfer.scope_backend.Storage.same_node_src
    hok1.terms.store.packed.base hok1.terms.store.extra.base hok1.terms.store.level_args.base
    hok1.terms.store.nats.base hok1.terms.store.strs.base legal compare
  have hfound : Found t1.scope n2 e := by
    unfold scope_backend.Storage.same_node at hb
    simp only [lift, bind_ok] at hb
    obtain ⟨p, hp, hb⟩ := bind_eq_ok hb
    have hc' := hok1.terms.store.packed.arenaCell_of_packed_uncached hp
    rw [cast_usize_val] at hc'
    obtain ⟨oldN, hpt, hsame⟩ := same_packed_true hok1.terms.store (equal ▸ hb)
    exact ⟨oldN, by rw [termCell_eq, hc', Option.bind_some]; exact hpt, hsame⟩
  have hre : RawTermDenotes (termCell t1.scope) e R' := found_raw hfound hR'
  refine ⟨hg1, hok1, hw1, hc1.insert hins (hraw0.mono hg1.xN.cells) hre hmR, fun raw hraw => ?_⟩
  rw [hraw.functional hraw0]
  exact ⟨R', hre, hmR⟩

private theorem term_instantiate_levels_go_commit_new {ps us : Slice U32} {vals : List Lvl}
    {t t1 t2 : term.Terms} {e r : U32} {cache1 cache2 : InstMap} {old : Option U32}
    {n2 : expr_ast.Node} {raw0 R' : RawTerm}
    (hg1 : InstPrivGrow t t1) (hok1 : StoreOK t1.u.levels t1.scope) (hw1 : LevelArenaWF t1.u.levels)
    (hc1 : CacheInst t1 ps.val us.val vals cache1)
    (hraw0 : RawTermDenotes (termCell t.scope) e raw0)
    (hR' : RawOfNode (termCell t1.scope) n2 R')
    (hmR : RawLvlMap (LevelMapped (arenaCell t1.u.levels) ps.val us.val vals) raw0 R')
    (hnode : term.Terms.node t1 n2 = .ok (r, t2))
    (hins : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher cache1 e r = .ok (old, cache2)) :
    InstGoPost ps us vals t t2 e r cache2 := by
  obtain ⟨hok2, hx2, hu2, hf2⟩ := terms_node_store_ok hok1 hnode
  have hr2 : RawTermDenotes (termCell t2.scope) r R' := found_raw hf2 (hR'.mono hx2.cells)
  have hshape := terms_node_shape' hnode
  have hg2 : InstPrivGrow t1 t2 := by
    have hbl : t2.scope.base_len = t1.scope.base_len := terms_node_base_len hnode
    have hgS := (term_node_arena_growth hnode).1
    have hsf : StorageForkKeep t1.scope t2.scope :=
      ⟨⟨hgS.packed.base, hgS.packed.privacy⟩, ⟨hgS.extra.base, hgS.extra.privacy⟩,
       ⟨hgS.level_args.base, hgS.level_args.privacy⟩, ⟨hgS.wide_masks.base, hgS.wide_masks.privacy⟩,
       ⟨hgS.nats.base, hgS.nats.privacy⟩, ⟨hgS.strs.base, hgS.strs.privacy⟩, hgS.freeBounds⟩
    exact ⟨hx2, by rw [hu2]; exact .refl _, hsf, by rw [hu2]; exact ⟨rfl, rfl⟩,
      hbl, by rw [hu2], by rw [hu2], by rw [hu2], by rw [hu2],
      by rw [hshape], by rw [hshape], by rw [hshape]⟩
  have hmR2 : RawLvlMap (LevelMapped (arenaCell t2.u.levels) ps.val us.val vals) raw0 R' := by
    rw [hu2]; exact hmR
  refine ⟨hg1.trans hg2, hok2, by rw [hu2]; exact hw1,
    (hc1.mono hx2 (by rw [hu2]; exact .refl _)).insert hins
      (hraw0.mono (hg1.trans hg2).xN.cells) hr2 hmR2, fun raw hraw => ?_⟩
  rw [hraw.functional hraw0]
  exact ⟨R', hr2, hmR2⟩

private theorem term_instantiate_levels_go_bin_combine {ps us : Slice U32} {vals : List Lvl}
    {t t1 t2 : term.Terms} {a b a' b' : U32} {ra rb : RawTerm}
    (g1 : InstPrivGrow t t1) (g2 : InstPrivGrow t1 t2)
    (r1 : ∀ raw, RawTermDenotes (termCell t.scope) a raw → ∃ raw',
      RawTermDenotes (termCell t1.scope) a' raw' ∧
      RawLvlMap (LevelMapped (arenaCell t1.u.levels) ps.val us.val vals) raw raw')
    (r2 : ∀ raw, RawTermDenotes (termCell t1.scope) b raw → ∃ raw',
      RawTermDenotes (termCell t2.scope) b' raw' ∧
      RawLvlMap (LevelMapped (arenaCell t2.u.levels) ps.val us.val vals) raw raw')
    (ha : RawTermDenotes (termCell t.scope) a ra) (hb : RawTermDenotes (termCell t.scope) b rb) :
    ∃ ra' rb', RawTermDenotes (termCell t2.scope) a' ra' ∧ RawTermDenotes (termCell t2.scope) b' rb' ∧
      RawLvlMap (LevelMapped (arenaCell t2.u.levels) ps.val us.val vals) ra ra' ∧
      RawLvlMap (LevelMapped (arenaCell t2.u.levels) ps.val us.val vals) rb rb' := by
  obtain ⟨ra', hra', hma⟩ := r1 ra ha
  obtain ⟨rb', hrb', hmb⟩ := r2 rb (hb.mono g1.xN.cells)
  exact ⟨ra', rb', hra'.mono g2.xN.cells, hrb', hma.mono (fun _ _ hs => hs.mono g2.xL), hmb⟩

private theorem term_instantiate_levels_go_bin_calls {ps us : Slice U32} {vals : List Lvl}
    {o : Option InputId} {t t1 t2 : term.Terms} {a b a' b' : U32} {cache c1 c2 : InstMap}
    {q mid1 mid2 : Cursor pureSignature} {ra rb : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache) (stepLegal : AllReplies (LegalReply pureClosures o) q)
    (hs1 : InstGoSpec vals o () (t, a, ps, us, cache) q (a', t1, c1) mid1)
    (hs2 : InstGoSpec vals o () (t1, b, ps, us, c1) mid1 (b', t2, c2) mid2)
    (ha : RawTermDenotes (termCell t.scope) a ra) (hb : RawTermDenotes (termCell t.scope) b rb) :
    InstPrivGrow t t2 ∧ StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧
    CacheInst t2 ps.val us.val vals c2 ∧
    ∃ ra' rb', RawTermDenotes (termCell t2.scope) a' ra' ∧ RawTermDenotes (termCell t2.scope) b' rb' ∧
      RawLvlMap (LevelMapped (arenaCell t2.u.levels) ps.val us.val vals) ra ra' ∧
      RawLvlMap (LevelMapped (arenaCell t2.u.levels) ps.val us.val vals) rb rb' := by
  obtain ⟨⟨_, pre1⟩, spec1⟩ := hs1
  obtain ⟨g1, ok1, w1, hc1, r1⟩ := spec1 hok hw hvals hc stepLegal
  obtain ⟨_, spec2⟩ := hs2
  obtain ⟨g2, ok2, w2, hc2, r2⟩ := spec2 ok1 w1
    (hvals.imp fun _ _ h => h.mono g1.xL) hc1 (allReplies_suffix (pre1 ▸ stepLegal))
  exact ⟨g1.trans g2, ok2, w2, hc2, term_instantiate_levels_go_bin_combine g1 g2 r1 r2 ha hb⟩

private theorem term_instantiate_levels_go_let_calls {ps us : Slice U32} {vals : List Lvl}
    {o : Option InputId} {t t1 t2 t3 : term.Terms} {a v b a' v' b' : U32}
    {cache c1 c2 c3 : InstMap} {q mid1 mid2 mid3 : Cursor pureSignature} {ra rv rb : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache) (stepLegal : AllReplies (LegalReply pureClosures o) q)
    (hs1 : InstGoSpec vals o () (t, a, ps, us, cache) q (a', t1, c1) mid1)
    (hs2 : InstGoSpec vals o () (t1, v, ps, us, c1) mid1 (v', t2, c2) mid2)
    (hs3 : InstGoSpec vals o () (t2, b, ps, us, c2) mid2 (b', t3, c3) mid3)
    (ha : RawTermDenotes (termCell t.scope) a ra)
    (hv' : RawTermDenotes (termCell t.scope) v rv)
    (hb : RawTermDenotes (termCell t.scope) b rb) :
    InstPrivGrow t t3 ∧ StoreOK t3.u.levels t3.scope ∧ LevelArenaWF t3.u.levels ∧
    CacheInst t3 ps.val us.val vals c3 ∧
    ∃ R', RawOfNode (termCell t3.scope) (.Let a' v' b') R' ∧
      RawLvlMap (LevelMapped (arenaCell t3.u.levels) ps.val us.val vals) (.letE ra rv rb) R' := by
  have ⟨⟨_, pre1⟩, _⟩ := hs1
  have ⟨⟨_, pre2⟩, _⟩ := hs2
  obtain ⟨g12, ok2, w2, hc2, ra', rv', hra', hrv', hma, hmv⟩ :=
    term_instantiate_levels_go_bin_calls hok hw hvals hc stepLegal hs1 hs2 ha hv'
  obtain ⟨_, spec3⟩ := hs3
  obtain ⟨g3, ok3, w3, hc3, r3⟩ := spec3 ok2 w2
    (hvals.imp fun _ _ h => h.mono g12.xL) hc2
    (allReplies_suffix (pre2 ▸ allReplies_suffix (pre1 ▸ stepLegal)))
  obtain ⟨rb', hrb', hmb⟩ := r3 rb (hb.mono g12.xN.cells)
  exact ⟨g12.trans g3, ok3, w3, hc3, .letE ra' rv' rb',
    ⟨ra', rv', rb', rfl, hra'.mono g3.xN.cells, hrv'.mono g3.xN.cells, hrb'⟩,
    .letE (hma.mono fun _ _ hs => hs.mono g3.xL) (hmv.mono fun _ _ hs => hs.mono g3.xL) hmb⟩

private theorem term_instantiate_levels_go_const_empty {ps us : Slice U32} {vals : List Lvl}
    {t : term.Terms} {cn : U32} {cache : InstMap}
    {us0 : expr_ast.universe_args.UniverseArgs} {ls1 : expr_ast.universe_args.UniverseArgs}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hc : CacheInst t ps.val us.val vals cache)
    (hsv : UniverseArgs.toList us0 = [])
    (hls1 : expr_ast.universe_args.UniverseArgs.new (alloc.vec.Vec.new U32) = .ok ls1) :
    InstPrivGrow t t ∧ StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧
    CacheInst t ps.val us.val vals cache ∧ ∃ R', RawOfNode (termCell t.scope) (.Const cn ls1) R' ∧
      RawLvlMap (LevelMapped (arenaCell t.u.levels) ps.val us.val vals)
        (.const cn (UniverseArgs.toList us0)) R' := by
  have hls1v : UniverseArgs.toList ls1 = [] := by
    unfold expr_ast.universe_args.UniverseArgs.new at hls1
    obtain ⟨b, hb, hls1⟩ := bind_eq_ok hls1
    unfold alloc.vec.Vec.is_empty at hb
    cases Result.ok_injective hb
    split at hls1
    · cases Result.ok_injective hls1; rfl
    · rename_i hne; simp [alloc.vec.Vec.new] at hne
  exact ⟨.refl t, hok, hw, hc, .const cn (UniverseArgs.toList ls1), rfl,
    .const (by rw [hsv, hls1v]; exact .nil)⟩

private theorem term_instantiate_levels_go_sort {ps us : Slice U32} {vals : List Lvl}
    {t t2 : term.Terms} {l l' : U32} {cache : InstMap}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache)
    (hin : l.val < arenaLen t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hsub : (Twin.Body.Kernel.term.Terms.subst_level t l ps us).eval
      (Twin.Body.Kernel.term.Terms.subst_level t l ps us).entry q = .ok ((l', t2), rest)) :
    InstPrivGrow t t2 ∧ StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧
    CacheInst t2 ps.val us.val vals cache ∧ ∃ R', RawOfNode (termCell t2.scope) (.Sort l') R' ∧
      RawLvlMap (LevelMapped (arenaCell t2.u.levels) ps.val us.val vals) (.sort l) R' := by
  obtain ⟨ht2, post, hmap⟩ := term_subst_level_frameP hw hvals hin legal hsub
  have g := instPrivGrow_of_u ht2 post
  have hsc : t2.scope = t.scope := by rw [ht2]
  have hok2 : StoreOK t2.u.levels t2.scope := hsc ▸ hok.mono_levels post.ext post.wf.mem
  have hc2 : CacheInst t2 ps.val us.val vals cache := CacheInst.mono hc g.xN post.ext
  exact ⟨g, hok2, post.wf, hc2, .sort l', rfl, .sort hmap⟩

private theorem term_instantiate_levels_go_decode {t : term.Terms} {e : U32} {nv : scope_backend.NodeView}
    {o : Option InputId} {q mid : Cursor pureSignature}
    (hok : StoreOK t.u.levels t.scope) (legal : AllReplies (LegalReply pureClosures o) q)
    (read : (Twin.Body.Kernel.scope_backend.Storage.view_node t.scope e).eval
      (Twin.Body.Kernel.scope_backend.Storage.view_node t.scope e).entry q = .ok (nv, mid)) :
    ∃ raw0 n, scope_backend.Storage.view_node t.scope e = .ok nv ∧
      RawTermDenotes (termCell t.scope) e raw0 ∧ termCell t.scope e.val = some n := by
  have hnv := Leap.Host.Transfer.scope_backend.Storage.view_node_src
    hok.terms.store.packed hok.terms.store.extra legal read
  have hlt : e.val < termLen t.scope := by
    unfold scope_backend.Storage.view_node at hnv
    simp only [lift, bind_ok] at hnv
    obtain ⟨p, hp, -⟩ := bind_eq_ok hnv
    have hc' := hok.terms.store.packed.arenaCell_of_packed_uncached hp
    rw [cast_usize_val] at hc'
    exact hok.terms.store.packed.some_lt hc'
  obtain ⟨raw0, hraw0⟩ := hok.terms.decodes e hlt
  obtain ⟨n, hcell⟩ : ∃ n, termCell t.scope e.val = some n := by
    cases hraw0 <;> exact ⟨_, ‹termCell t.scope e.val = some _›⟩
  exact ⟨raw0, n, hnv, hraw0, hcell⟩

private theorem term_instantiate_levels_go_proj_call {ps us : Slice U32} {vals : List Lvl}
    {o : Option InputId} {t t1 : term.Terms} {a a' : U32} {pn pi : U32}
    {cache c1 : InstMap} {q mid1 : Cursor pureSignature} {ra : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache) (stepLegal : AllReplies (LegalReply pureClosures o) q)
    (hs1 : InstGoSpec vals o () (t, a, ps, us, cache) q (a', t1, c1) mid1)
    (ha : RawTermDenotes (termCell t.scope) a ra) :
    InstPrivGrow t t1 ∧ StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
    CacheInst t1 ps.val us.val vals c1 ∧
    ∃ R', RawOfNode (termCell t1.scope) (.Proj pn pi a') R' ∧
      RawLvlMap (LevelMapped (arenaCell t1.u.levels) ps.val us.val vals) (.proj pn pi ra) R' := by
  obtain ⟨_, spec1⟩ := hs1
  obtain ⟨g1, ok1, w1, hc1, r1⟩ := spec1 hok hw hvals hc stepLegal
  obtain ⟨ra', hra', hma⟩ := r1 ra ha
  exact ⟨g1, ok1, w1, hc1, .proj pn pi ra', ⟨ra', rfl, hra'⟩, .proj hma⟩

private theorem term_instantiate_levels_go_neg_poly {ps us : Slice U32} {vals : List Lvl}
    {t : term.Terms} {e : U32} {cache : InstMap} {poly : Bool}
    {o : Option InputId} {q mid : Cursor pureSignature}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache) (legal : AllReplies (LegalReply pureClosures o) q)
    (isPoly : (Twin.Body.Kernel.scope_backend.Storage.polymorphic_at t.scope e).eval
      (Twin.Body.Kernel.scope_backend.Storage.polymorphic_at t.scope e).entry q = .ok (poly, mid))
    (polyNo : ¬poly = true) :
    InstGoPost ps us vals t t e e cache := by
  have hm := Leap.Host.Transfer.scope_backend.Storage.polymorphic_at_src hok.terms.store.packed legal isPoly
  refine ⟨.refl t, hok, hw, hc, fun raw hraw => ⟨raw, hraw, ?_⟩⟩
  exact RawLvlMap.refl_of (fun l hl => ⟨levelSubst_closed hl.1,
      levelInst_closed hw hl.2 (forall2_lvlEval_lt hw.mem hvals) hl.1⟩) raw
    (RawTerm.LevelsOK.and raw (polymorphic_at_closed hok.terms hm polyNo hraw)
      (raw_levels_in (fun e n hn => hok.terms.levelsIn e n hn) hraw))

private theorem term_instantiate_levels_go_cached {ps us : Slice U32} {vals : List Lvl}
    {t : term.Terms} {e r : U32} {cache : InstMap}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hc : CacheInst t ps.val us.val vals cache)
    (lookup : std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 cache e = .ok (some r)) :
    InstGoPost ps us vals t t e r cache := by
  have ho' := inst_get' lookup
  refine ⟨.refl t, hok, hw, hc, fun raw hraw => ?_⟩
  obtain ⟨raw0, raw0', h1, h2, h3⟩ := hc e r ho'.symm
  rw [hraw.functional h1]
  exact ⟨raw0', h2, h3⟩

private theorem term_instantiate_levels_go_inr {ps us : Slice U32} {vals : List Lvl}
    {t : term.Terms} {e : U32} {cache : InstMap} {raw0 : RawTerm}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hc : CacheInst t ps.val us.val vals cache)
    (hraw0 : RawTermDenotes (termCell t.scope) e raw0)
    (hmap : RawLvlMap (LevelMapped (arenaCell t.u.levels) ps.val us.val vals) raw0 raw0) :
    InstGoPost ps us vals t t e e cache := by
  refine ⟨.refl t, hok, hw, hc, fun raw hraw => ?_⟩
  rw [hraw.functional hraw0]
  exact ⟨raw0, hraw0, hmap⟩

-- Nine node cases of `instantiate_levels.go` carry `InstPrivGrow`, `StoreOK`, `CacheInst`, and `RawLvlMap`.
start_proof term_instantiate_levels_go_frameP_parts {ps us : Slice U32} {vals : List Lvl}
    {t : term.Terms} {e : U32} {cache : InstMap} {out : U32 × term.Terms × InstMap}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).entry q =
        .ok (out, rest)) :
    InstPrivGrow t out.2.1 ∧ StoreOK out.2.1.u.levels out.2.1.scope ∧ LevelArenaWF out.2.1.u.levels ∧
      CacheInst out.2.1 ps.val us.val vals out.2.2 ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
        RawTermDenotes (termCell out.2.1.scope) out.1 raw' ∧
        RawLvlMap (LevelMapped (arenaCell out.2.1.u.levels) ps.val us.val vals) raw raw' := by
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.go.eq_body] at run
  refine (Body.mutual_spec (spec := InstGoSpec vals o)
    _ ?_ () (t, e, ps, us, cache) q out rest run).2 hok hw hvals hc legal
  intro _ ⟨t, e, ps, us, cache⟩ calls ih start value finish run
  have consumed := fun i x q w mid call => (ih i x q w mid call).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hok hw hvals hc legal
  dsimp only at run ⊢
  obtain ⟨s, deref, run⟩ := bind_lift_ok run
  change Result.ok t.scope = Result.ok s at deref
  cases Result.ok_injective deref
  obtain ⟨poly, mid, isPoly, run⟩ := bind_body_ok run
  by_cases polyYes : poly = true
  swap
  · replace run := (evalWith_dite_neg polyYes).symm.trans run
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact term_instantiate_levels_go_neg_poly hok hw hvals hc legal isPoly polyYes
  replace run := (evalWith_dite_pos polyYes).symm.trans run
  obtain ⟨_, pre⟩ := body_prefix _ _ isPoly
  replace legal := allReplies_suffix (pre ▸ legal)
  obtain ⟨cached, lookup, run⟩ := bind_lift_ok run
  cases cached
  swap
  · rename_i r
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact term_instantiate_levels_go_cached hok hw hc lookup
  obtain ⟨s1, deref1, run⟩ := bind_lift_ok run
  change Result.ok t.scope = Result.ok s1 at deref1
  cases Result.ok_injective deref1
  obtain ⟨nv, mid, read, run⟩ := bind_body_ok run
  obtain ⟨raw0, n, hnv, hraw0, hcell⟩ := term_instantiate_levels_go_decode hok legal read
  obtain ⟨_, pre⟩ := body_prefix _ _ read
  replace legal := allReplies_suffix (pre ▸ legal)
  have hv := view_node_cell hok.terms.store.packed hok.terms.store.extra hnv hcell
  have hin := hok.terms.levelsIn e.val n hcell
  obtain ⟨sel, midSel, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, preSel⟩ := member_prefix consumed _ _ step
  have stepLegal := legal
  replace legal := allReplies_suffix (preSel ▸ legal)
  clear * - hok hw hvals hc ih hraw0 hcell hv hin step stepLegal run legal

resume_proof term_instantiate_levels_go_frameP_parts := by
  have selSpec : match sel with
    | .inr q =>
        q = (e, t, cache) ∧ RawLvlMap (LevelMapped (arenaCell t.u.levels) ps.val us.val vals) raw0 raw0
    | .inl (t1, cache1, n2) =>
        InstPrivGrow t t1 ∧ StoreOK t1.u.levels t1.scope ∧ LevelArenaWF t1.u.levels ∧
        CacheInst t1 ps.val us.val vals cache1 ∧ ∃ R', RawOfNode (termCell t1.scope) n2 R' ∧
          RawLvlMap (LevelMapped (arenaCell t1.u.levels) ps.val us.val vals) raw0 R' := by
    cases nv with
    | Bound j =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      have hn : n = .Bound j := hv; subst hn
      have hr0 : raw0 = .bound j.val := raw_inv hcell hraw0; subst hr0
      exact ⟨rfl, .bound⟩
    | Free j =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      have hn : n = .Free j := hv; subst hn
      have hr0 : raw0 = .free j := raw_inv hcell hraw0; subst hr0
      exact ⟨rfl, .free⟩
    | Nat =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      obtain ⟨k, rfl⟩ := hv
      have hr0 := raw_inv hcell hraw0; simp only [RawOfNode] at hr0; subst hr0
      exact ⟨rfl, .natLit⟩
    | Str =>
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      obtain ⟨k, rfl⟩ := hv
      have hr0 := raw_inv hcell hraw0; simp only [RawOfNode] at hr0; subst hr0
      exact ⟨rfl, .strLit⟩
    | «Sort» l =>
      have hn : n = .Sort l := hv; subst hn
      obtain ⟨⟨l', t2⟩, _, hsub, step⟩ := bind_body_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      have hr0 : raw0 = .sort l := raw_inv hcell hraw0; subst hr0
      exact term_instantiate_levels_go_sort hok hw hvals hc hin stepLegal hsub
    | Const cn empty =>
      obtain ⟨p, ls, us0, hpc, hcl, hua0, rfl, hemp⟩ := hv
      have hr0 : raw0 = .const cn (UniverseArgs.toList us0) := raw_inv hcell hraw0; subst hr0
      have hsv : UniverseArgs.toList us0 = ls := universeArgsOfList_toList hua0
      obtain ⟨⟨t2, ua⟩, _, argsRun, step⟩ := MBody.evalWith_bind_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      by_cases isEmpty : empty = true
      · replace argsRun := (evalWith_dite_pos isEmpty).symm.trans argsRun
        have hfin := (MBody.evalWith_lift_ok argsRun).1
        obtain ⟨ls1, hls1, hfin⟩ := bind_eq_ok hfin
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hfin)
        have hnil := hemp isEmpty
        subst hnil
        exact term_instantiate_levels_go_const_empty hok hw hc hsv hls1
      · replace argsRun := (evalWith_dite_neg isEmpty).symm.trans argsRun
        obtain ⟨s2, deref2, argsRun⟩ := bind_lift_ok argsRun
        change Result.ok t.scope = Result.ok s2 at deref2
        cases Result.ok_injective deref2
        obtain ⟨uargs, midArgs, readArgs, argsRun⟩ := bind_body_ok argsRun
        obtain ⟨sl, hsl, argsRun⟩ := bind_lift_ok argsRun
        obtain ⟨⟨ua', t'⟩, _, subRun, argsRun⟩ := bind_body_ok argsRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (MBody.evalWith_lift_ok argsRun).1)
        exact term_instantiate_levels_go_const_nonempty hok hw hvals hc
          (fun l hl => hin l (by rw [← hsv] at hl; exact hl)) hsv hpc hcl
          readArgs hsl stepLegal subRun
    | App a b =>
      have hn : n = .App a b := hv; subst hn
      obtain ⟨⟨a', t1, c1⟩, mid1, h1, step⟩ := bind_call_ok step
      obtain ⟨⟨b', t2, c2⟩, mid2, h2, step⟩ := bind_call_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
      obtain ⟨g, ok2, w2, hc2, ra', rb', hra', hrb', hma, hmb⟩ :=
        term_instantiate_levels_go_bin_calls hok hw hvals hc stepLegal
          (ih () (t, a, ps, us, cache) _ _ mid1 h1) (ih () (t1, b, ps, us, c1) mid1 _ mid2 h2) ha hb
      exact ⟨g, ok2, w2, hc2, .app ra' rb', ⟨ra', rb', rfl, hra', hrb'⟩, .app hma hmb⟩
    | Lam a b =>
      have hn : n = .Lam a b := hv; subst hn
      obtain ⟨⟨a', t1, c1⟩, mid1, h1, step⟩ := bind_call_ok step
      obtain ⟨⟨b', t2, c2⟩, mid2, h2, step⟩ := bind_call_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
      obtain ⟨g, ok2, w2, hc2, ra', rb', hra', hrb', hma, hmb⟩ :=
        term_instantiate_levels_go_bin_calls hok hw hvals hc stepLegal
          (ih () (t, a, ps, us, cache) _ _ mid1 h1) (ih () (t1, b, ps, us, c1) mid1 _ mid2 h2) ha hb
      exact ⟨g, ok2, w2, hc2, .lam ra' rb', ⟨ra', rb', rfl, hra', hrb'⟩, .lam hma hmb⟩
    | Pi a b =>
      have hn : n = .Pi a b := hv; subst hn
      obtain ⟨⟨a', t1, c1⟩, mid1, h1, step⟩ := bind_call_ok step
      obtain ⟨⟨b', t2, c2⟩, mid2, h2, step⟩ := bind_call_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      obtain ⟨ra, rb, rfl, ha, hb⟩ := raw_inv hcell hraw0
      obtain ⟨g, ok2, w2, hc2, ra', rb', hra', hrb', hma, hmb⟩ :=
        term_instantiate_levels_go_bin_calls hok hw hvals hc stepLegal
          (ih () (t, a, ps, us, cache) _ _ mid1 h1) (ih () (t1, b, ps, us, c1) mid1 _ mid2 h2) ha hb
      exact ⟨g, ok2, w2, hc2, .pi ra' rb', ⟨ra', rb', rfl, hra', hrb'⟩, .pi hma hmb⟩
    | Let a v b =>
      have hn : n = .Let a v b := hv; subst hn
      obtain ⟨⟨a', t1, c1⟩, mid1, h1, step⟩ := bind_call_ok step
      obtain ⟨⟨v', t2, c2⟩, mid2, h2, step⟩ := bind_call_ok step
      obtain ⟨⟨b', t3, c3⟩, mid3, h3, step⟩ := bind_call_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      obtain ⟨ra, rv, rb, rfl, ha, hv', hb⟩ := raw_inv hcell hraw0
      exact term_instantiate_levels_go_let_calls hok hw hvals hc stepLegal
        (ih () (t, a, ps, us, cache) _ _ mid1 h1)
        (ih () (t1, v, ps, us, c1) mid1 _ mid2 h2)
        (ih () (t2, b, ps, us, c2) mid2 _ mid3 h3) ha hv' hb
    | Proj pn pi a =>
      have hn : n = .Proj pn pi a := hv; subst hn
      obtain ⟨⟨a', t1, c1⟩, mid1, h1, step⟩ := bind_call_ok step
      cases Result.ok_injective (MBody.evalWith_lift_ok step).1
      obtain ⟨ra, rfl, ha⟩ := raw_inv hcell hraw0
      exact term_instantiate_levels_go_proj_call hok hw hvals hc stepLegal
        (ih () (t, a, ps, us, cache) _ _ mid1 h1) ha
  clear * - hok hw hc hraw0 selSpec run legal

resume_proof term_instantiate_levels_go_frameP_parts := by
  cases sel
  swap
  · rename_i q
    obtain ⟨rfl, hmap⟩ := selSpec
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact term_instantiate_levels_go_inr hok hw hc hraw0 hmap
  rename_i q
  obtain ⟨t1, cache1, n2⟩ := q
  obtain ⟨hg1, hok1, hw1, hc1, R', hR', hmR⟩ := selSpec
  obtain ⟨s3, deref3, run⟩ := bind_lift_ok run
  change Result.ok t1.scope = Result.ok s3 at deref3
  cases Result.ok_injective deref3
  obtain ⟨same, midCmp, compare, run⟩ := bind_body_ok run
  by_cases equal : same = true
  · replace run := (evalWith_dite_pos equal).symm.trans run
    have hfin := (MBody.evalWith_lift_ok run).1
    obtain ⟨⟨old, cache2⟩, hins, hfin⟩ := bind_eq_ok hfin
    cases Result.ok_injective hfin
    exact term_instantiate_levels_go_commit_same hg1 hok1 hw1 hc1 hraw0 hR' hmR legal compare equal hins
  clear * - hg1 hok1 hw1 hc1 hraw0 hR' hmR legal compare equal run

finish_proof term_instantiate_levels_go_frameP_parts := by
  replace run := (evalWith_dite_neg equal).symm.trans run
  obtain ⟨_, preCmp⟩ := body_prefix _ _ compare
  obtain ⟨⟨r, t2⟩, _, made, run⟩ := bind_body_ok run
  have hnode := Leap.Host.Transfer.term.Terms.node_src hok1.terms.store hw1.mem
    (allReplies_suffix (preCmp ▸ legal)) made
  have hfin := (MBody.evalWith_lift_ok run).1
  obtain ⟨⟨old, cache2⟩, hins, hfin⟩ := bind_eq_ok hfin
  cases Result.ok_injective hfin
  exact term_instantiate_levels_go_commit_new hg1 hok1 hw1 hc1 hraw0 hR' hmR hnode hins

/-- `term.Terms.instantiate_levels.go` without `LevelMapBaseOK`. -/
theorem term_instantiate_levels_go_frameP {ps us : Slice U32} {vals : List Lvl}
    {t : term.Terms} {e : U32} {cache : InstMap} {out : U32 × term.Terms × InstMap}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals)
    (hc : CacheInst t ps.val us.val vals cache)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels.go t e ps us cache).entry q =
        .ok (out, rest)) :
    InstPrivGrow t out.2.1 ∧ StoreOK out.2.1.u.levels out.2.1.scope ∧ LevelArenaWF out.2.1.u.levels ∧
      CacheInst out.2.1 ps.val us.val vals out.2.2 ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
        RawTermDenotes (termCell out.2.1.scope) out.1 raw' ∧
        RawLvlMap (LevelMapped (arenaCell out.2.1.u.levels) ps.val us.val vals) raw raw' :=
  term_instantiate_levels_go_frameP_parts hok hw hvals hc legal run

/-- `term.Terms.instantiate_levels` without `LevelMapBaseOK`. -/
theorem term_instantiate_levels_frameP {t t' : term.Terms} {e r : U32} {ps us : Slice U32}
    {vals : List Lvl} {o : Option InputId} {q rest : Cursor pureSignature}
    (hok : StoreOK t.u.levels t.scope) (hw : LevelArenaWF t.u.levels)
    (hvals : List.Forall₂ (LvlEval (arenaCell t.u.levels)) us.val vals) (hinst : InstOK t)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = .ok ((r, t'), rest)) :
    TermsPrivExt t t' ∧ t'.u.map.base.flat = t.u.map.base.flat ∧
      t'.u.map.leases = t.u.map.leases ∧ t'.u.levels.leases = t.u.levels.leases ∧
      t'.u.levels.base.flat = t.u.levels.base.flat ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
        RawTermDenotes (termCell t'.scope) r raw' ∧
        RawLvlMap (LevelMapped (arenaCell t'.u.levels) ps.val us.val vals) raw raw' := by
  have hid_refl : ∀ (hid : ∀ φ, substOf ps.val vals φ = φ)
      (hcell : ∀ i : Fin ps.val.length, ∃ hi : i.val < us.val.length,
        arenaCell t.u.levels (us.val[i.val]'hi).val = some (.Param ps.val[i])),
      TermsPrivExt t t ∧ t.u.map.base.flat = t.u.map.base.flat ∧
      t.u.map.leases = t.u.map.leases ∧ t.u.levels.leases = t.u.levels.leases ∧
      t.u.levels.base.flat = t.u.levels.base.flat ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
        RawTermDenotes (termCell t.scope) e raw' ∧
        RawLvlMap (LevelMapped (arenaCell t.u.levels) ps.val us.val vals) raw raw' := fun hid hcell =>
    ⟨TermsPrivExt.of_base hok hw hinst, rfl, rfl, rfl, rfl, fun raw hraw =>
      ⟨raw, hraw, RawLvlMap.refl_of (fun l hl => ⟨levelSubst_id hid hl.1.choose_spec,
          levelInst_refl hw hl.2 (forall2_lvlEval_lt hw.mem hvals) hcell⟩) raw
        (RawTerm.LevelsOK.and raw (raw_levels_eval hok hw hraw)
          (raw_levels_in (fun e n hn => hok.terms.levelsIn e n hn) hraw))⟩⟩
  rw [Twin.Body.Kernel.term.Terms.instantiate_levels.eq_body] at run
  obtain ⟨empty, hempty, run⟩ := body_bind_lift_ok run
  unfold core.slice.Slice.is_empty at hempty
  by_cases noParams : empty = true
  · replace run := (body_dite_pos noParams).symm.trans run
    obtain ⟨fin, _⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    have hnil : ps.val = [] := by
      have h := Result.ok_injective hempty
      rw [noParams] at h
      simpa [Slice.length] using h
    exact hid_refl (fun φ => by rw [hnil]; exact substOf_nil vals φ)
      (fun i => absurd (lt_of_lt_of_eq i.isLt (congrArg List.length hnil)) (by simp))
  · replace run := (body_dite_neg noParams).symm.trans run
    obtain ⟨s, deref, run⟩ := body_bind_lift_ok run
    change Result.ok t.scope = Result.ok s at deref
    cases Result.ok_injective deref
    obtain ⟨poly, mid, isPoly, run⟩ := body_bind_ok run
    have hm := Leap.Host.Transfer.scope_backend.Storage.polymorphic_at_src hok.terms.store.packed legal isPoly
    by_cases isPolyYes : poly = true
    · replace run := (body_dite_pos isPolyYes).symm.trans run
      obtain ⟨_, pre⟩ := body_prefix _ _ isPoly
      replace legal := allReplies_suffix (pre ▸ legal)
      obtain ⟨identical, midId, check, run⟩ := body_bind_ok run
      have hb1 := Leap.Host.Transfer.verified_level_subst.identity_src hw.mem.base legal check
      by_cases identity : identical = true
      · replace run := (body_dite_pos identity).symm.trans run
        obtain ⟨fin, _⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
        obtain ⟨hlen, hcell⟩ := identity_ok hw.mem (identity ▸ hb1)
        exact hid_refl (substOf_params (params_of_identity hlen hcell hvals))
          (fun i => ⟨by rw [← hlen]; exact i.isLt, hcell i.val _ i.isLt⟩)
      · replace run := (body_dite_neg identity).symm.trans run
        obtain ⟨_, preId⟩ := body_prefix _ _ check
        replace legal := allReplies_suffix (preId ▸ legal)
        obtain ⟨⟨memo, emptyMemo⟩, htake, run⟩ := body_bind_lift_ok run
        unfold core.mem.take at htake
        obtain ⟨hm1, _, htake⟩ := bind_eq_ok htake
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
        obtain ⟨b2, hb2, run⟩ := body_bind_lift_ok run
        have fresh : ∀ (c1 : InstMap) (v1 v3 : alloc.vec.Vec U32) (out : U32 × term.Terms × InstMap),
            c1.contents = KernelModel.FiniteMap.empty → v1.val = ps.val → v3.val = us.val →
            (Twin.Body.Kernel.term.Terms.instantiate_levels.go
              { t with instantiated := hm1, instance_params := v1, instance_levels := v3 } e ps us c1).eval
              (Twin.Body.Kernel.term.Terms.instantiate_levels.go
                { t with instantiated := hm1, instance_params := v1, instance_levels := v3 } e ps us c1).entry
              midId = .ok (out, rest) →
            TermsPrivExt t { out.2.1 with instantiated := out.2.2 } ∧
            { out.2.1 with instantiated := out.2.2 }.u.map.base.flat = t.u.map.base.flat ∧
            { out.2.1 with instantiated := out.2.2 }.u.map.leases = t.u.map.leases ∧
            { out.2.1 with instantiated := out.2.2 }.u.levels.leases = t.u.levels.leases ∧
            { out.2.1 with instantiated := out.2.2 }.u.levels.base.flat = t.u.levels.base.flat ∧
            ∀ raw, RawTermDenotes (termCell t.scope) e raw → ∃ raw',
              RawTermDenotes (termCell { out.2.1 with instantiated := out.2.2 }.scope) out.1 raw' ∧
              RawLvlMap (LevelMapped (arenaCell { out.2.1 with instantiated := out.2.2 }.u.levels)
                ps.val us.val vals) raw raw' := by
          intro c1 v1 v3 out hc1 hv1 hv3 hgo
          obtain ⟨hg, hok', hw', hc', hr'⟩ := term_instantiate_levels_go_frameP
            (t := { t with instantiated := hm1, instance_params := v1, instance_levels := v3 })
            hok hw hvals (cache_empty' _ _ _ _ hc1) legal hgo
          have hlev : out.2.1.instance_levels.val = us.val := by rw [hg.sameLevels]; exact hv3
          have hpar : out.2.1.instance_params.val = ps.val := by rw [hg.sameParams]; exact hv1
          have hinst' : InstOK { out.2.1 with instantiated := out.2.2 } := by
            refine ⟨vals, ?_, ?_⟩
            · change List.Forall₂ _ out.2.1.instance_levels.val vals
              rw [hlev]
              exact hvals.imp fun _ _ h => h.mono hg.xL
            · change CacheInst out.2.1 out.2.1.instance_params.val out.2.1.instance_levels.val vals out.2.2
              rw [hpar, hlev]
              exact hc'
          exact ⟨⟨hok', hw', hinst', hg.forkN, hg.forkL, hg.xN, hg.xL, hg.baseLen⟩,
            hg.mapFlat, hg.mapLeases, hg.levelsLeases, hg.levelsFlat, hr'⟩
        by_cases paramsChanged : b2 = true
        · replace run := (body_dite_pos paramsChanged).symm.trans run
          obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
          obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
          obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
          obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
          obtain ⟨v3, hv3, run⟩ := body_bind_lift_ok run
          obtain ⟨⟨res, self1, cache2⟩, _, hgo, run⟩ := body_bind_ok run
          obtain ⟨fin, rfl⟩ := body_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
          unfold std.collections.hash.map.HashMap.clear at hc1
          unfold alloc.vec.Vec.clear at hv hv2
          cases Result.ok_injective hc1; cases Result.ok_injective hv; cases Result.ok_injective hv2
          exact fresh _ v1 v3 _ rfl (by rw [extend_val' hv1]; rfl) (by rw [extend_val' hv3]; rfl) hgo
        · replace run := (body_dite_neg paramsChanged).symm.trans run
          obtain ⟨b3, hb3, run⟩ := body_bind_lift_ok run
          by_cases levelsChanged : b3 = true
          · replace run := (body_dite_pos levelsChanged).symm.trans run
            obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
            obtain ⟨v, hv, run⟩ := body_bind_lift_ok run
            obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
            obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
            obtain ⟨v3, hv3, run⟩ := body_bind_lift_ok run
            obtain ⟨⟨res, self1, cache2⟩, _, hgo, run⟩ := body_bind_ok run
            obtain ⟨fin, rfl⟩ := body_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            unfold std.collections.hash.map.HashMap.clear at hc1
            unfold alloc.vec.Vec.clear at hv hv2
            cases Result.ok_injective hc1; cases Result.ok_injective hv; cases Result.ok_injective hv2
            exact fresh _ v1 v3 _ rfl (by rw [extend_val' hv1]; rfl) (by rw [extend_val' hv3]; rfl) hgo
          · replace run := (body_dite_neg levelsChanged).symm.trans run
            obtain ⟨⟨res, self1, cache1⟩, _, hgo, run⟩ := body_bind_ok run
            obtain ⟨fin, rfl⟩ := body_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
            have hpar : t.instance_params.val = ps.val := by
              have := (vec_ne_u32 hb2).not.mp paramsChanged; simpa using this
            have hlev : t.instance_levels.val = us.val := by
              have := (vec_ne_u32 hb3).not.mp levelsChanged; simpa using this
            have hc0 : CacheInst { t with instantiated := hm1 } ps.val us.val vals t.instantiated := by
              obtain ⟨vals0, hv0, this⟩ := hinst
              have heq : vals0 = vals := forall2_lvl_functional (by rw [hlev] at hv0; exact hv0) hvals
              subst heq
              rw [hpar, hlev] at this
              exact this
            obtain ⟨hg, hok', hw', hc', hr'⟩ := term_instantiate_levels_go_frameP (t := { t with instantiated := hm1 }) hok hw hvals hc0 legal hgo
            have hinst' : InstOK { self1 with instantiated := cache1 } := by
              refine ⟨vals, ?_, ?_⟩
              · change List.Forall₂ _ self1.instance_levels.val vals
                rw [hg.sameLevels]
                change List.Forall₂ _ t.instance_levels.val vals
                rw [hlev]
                exact hvals.imp fun _ _ h => h.mono hg.xL
              · change CacheInst self1 self1.instance_params.val self1.instance_levels.val vals cache1
                rw [hg.sameParams, hg.sameLevels]
                change CacheInst self1 t.instance_params.val t.instance_levels.val vals cache1
                rw [hpar, hlev]
                exact hc'
            exact ⟨⟨hok', hw', hinst', hg.forkN, hg.forkL, hg.xN, hg.xL, hg.baseLen⟩,
              hg.mapFlat, hg.mapLeases, hg.levelsLeases, hg.levelsFlat, hr'⟩
    · replace run := (body_dite_neg isPolyYes).symm.trans run
      obtain ⟨fin, _⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      exact ⟨TermsPrivExt.of_base hok hw hinst, rfl, rfl, rfl, rfl, fun raw hraw =>
        ⟨raw, hraw, RawLvlMap.refl_of (fun l hl => ⟨levelSubst_closed hl.1,
            levelInst_closed hw hl.2 (forall2_lvlEval_lt hw.mem hvals) hl.1⟩) raw
          (RawTerm.LevelsOK.and raw (polymorphic_at_closed hok.terms hm isPolyYes hraw)
            (raw_levels_in (fun e n hn => hok.terms.levelsIn e n hn) hraw))⟩⟩

/-- `nbe.Engine.export_level` without `LevelMapBaseOK`. -/
theorem export_level_frameP {o : Option InputId} {q rest : Cursor pureSignature}
    {en : nbe.Engine} {l : U32} {out : U32 × nbe.Engine}
    (source : ArenaWF en.s.u.levels)
    (store : StoreOK en.t.u.levels en.t.scope) (levels : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.export_level en l).eval
      (Twin.Body.Kernel.nbe.Engine.export_level en l).entry q = .ok (out, rest)) :
    ∃ t, out.2 = { en with t := t } ∧ TermsPrivExt en.t t ∧ t.scope = en.t.scope ∧
      t.u.map.base.flat = en.t.u.map.base.flat ∧ t.u.map.leases = en.t.u.map.leases ∧
      t.u.levels.leases = en.t.u.levels.leases ∧ t.u.levels.base.flat = en.t.u.levels.base.flat ∧
      ∀ u, LvlEval (arenaCell en.s.u.levels) l u → LvlEval (arenaCell t.u.levels) out.1 u := by
  rw [Twin.Body.Kernel.nbe.Engine.export_level.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) (p : nbe.Engine × U32) (qc : Cursor pureSignature)
      (out : U32 × nbe.Engine) (tail : Cursor pureSignature) =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
        (ArenaWF p.1.s.u.levels → StoreOK p.1.t.u.levels p.1.t.scope →
          LevelArenaWF p.1.t.u.levels → InstOK p.1.t →
          AllReplies (LegalReply pureSessionProgram.closures o) qc →
          ∃ t, out.2 = { p.1 with t := t } ∧ TermsPrivExt p.1.t t ∧ t.scope = p.1.t.scope ∧
            t.u.map.base.flat = p.1.t.u.map.base.flat ∧ t.u.map.leases = p.1.t.u.map.leases ∧
            t.u.levels.leases = p.1.t.u.levels.leases ∧ t.u.levels.base.flat = p.1.t.u.levels.base.flat ∧
            ∀ u, LvlEval (arenaCell p.1.s.u.levels) p.2 u → LvlEval (arenaCell t.u.levels) out.1 u))
    _ ?_ () (en, l) q out rest run).2 source store levels inst legal
  intro _ ⟨en, l⟩ calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro source store levels inst legal
  obtain ⟨i, hi, run⟩ := bind_lift_ok run
  obtain ⟨node, mid, read, run⟩ := bind_body_ok run
  have hread := arena_index_transfer .Univ source.base legal read
  have hcellS : arenaCell en.s.u.levels l.val = some node := by
    have h := arenaCell_of_index (α := level_ast.Univ) hread
    simp only [lift] at hi
    cases Result.ok_injective hi
    simpa [U32.cast_Usize_val_eq] using h
  obtain ⟨_, cut⟩ := body_prefix _ _ read
  have legal := allReplies_suffix (cut ▸ legal)
  cases node with
  | Zero =>
    obtain ⟨⟨idx, t⟩, _, write, run⟩ := bind_body_ok run
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective fin
    obtain ⟨ext, hsc, hcellT, _, hmF, hmL, hlL, hlF⟩ := term_level_frameP store levels inst legal write
    refine ⟨t, rfl, ext, hsc, hmF, hmL, hlL, hlF, fun u hu => ?_⟩
    cases hu with
    | zero hc => exact .zero hcellT
    | param hc => rw [hcellS] at hc; cases hc
    | succ hc _ => rw [hcellS] at hc; cases hc
    | max hc _ _ => rw [hcellS] at hc; cases hc
    | imax hc _ _ => rw [hcellS] at hc; cases hc
  | Param p =>
    obtain ⟨⟨idx, t⟩, _, write, run⟩ := bind_body_ok run
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective fin
    obtain ⟨ext, hsc, hcellT, _, hmF, hmL, hlL, hlF⟩ := term_level_frameP store levels inst legal write
    refine ⟨t, rfl, ext, hsc, hmF, hmL, hlL, hlF, fun u hu => ?_⟩
    cases hu with
    | param hc => rw [hcellS] at hc; cases Option.some.inj hc; exact .param hcellT
    | zero hc => rw [hcellS] at hc; cases hc
    | succ hc _ => rw [hcellS] at hc; cases hc
    | max hc _ _ => rw [hcellS] at hc; cases hc
    | imax hc _ _ => rw [hcellS] at hc; cases hc
  | Succ n =>
    obtain ⟨⟨idx, en₁⟩, next, rec, run⟩ := bind_call_ok run
    obtain ⟨⟨_, cut⟩, spec1⟩ := ih () (en, n) mid (idx, en₁) next rec
    obtain ⟨t₁, shape, ext1, hsc1, hmF1, hmL1, hlL1, hlF1, ev1⟩ := spec1 source store levels inst legal
    have eq1 : en₁ = { en with t := t₁ } := shape
    subst en₁
    obtain ⟨⟨idx', t⟩, _, write, run⟩ := bind_body_ok run
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective fin
    obtain ⟨ext2, hsc2, hcellT, _, hmF2, hmL2, hlL2, hlF2⟩ :=
      term_level_frameP ext1.1 ext1.2.1 ext1.2.2.1 (allReplies_suffix (cut ▸ legal)) write
    refine ⟨t, rfl, ext1.trans ext2, hsc2.trans hsc1, hmF2.trans hmF1, hmL2.trans hmL1,
      hlL2.trans hlL1, hlF2.trans hlF1, fun u hu => ?_⟩
    cases hu with
    | succ hc hsub =>
      rw [hcellS] at hc; cases Option.some.inj hc
      exact .succ hcellT ((ev1 _ hsub).mono ext2.levelsExt)
    | zero hc => rw [hcellS] at hc; cases hc
    | param hc => rw [hcellS] at hc; cases hc
    | max hc _ _ => rw [hcellS] at hc; cases hc
    | imax hc _ _ => rw [hcellS] at hc; cases hc
  | Max a b =>
    obtain ⟨⟨idx, en₁⟩, next, rec1, run⟩ := bind_call_ok run
    obtain ⟨⟨_, cut1⟩, spec1⟩ := ih () (en, a) mid (idx, en₁) next rec1
    obtain ⟨t₁, shape1, ext1, hsc1, hmF1, hmL1, hlL1, hlF1, ev1⟩ := spec1 source store levels inst legal
    have eq1 : en₁ = { en with t := t₁ } := shape1
    subst en₁
    have legal := allReplies_suffix (cut1 ▸ legal)
    obtain ⟨⟨idx', en₂⟩, after, rec2, run⟩ := bind_call_ok run
    obtain ⟨⟨_, cut2⟩, spec2⟩ := ih () ({ en with t := t₁ }, b) next (idx', en₂) after rec2
    obtain ⟨t₂, shape2, ext2, hsc2, hmF2, hmL2, hlL2, hlF2, ev2⟩ :=
      spec2 source ext1.1 ext1.2.1 ext1.2.2.1 legal
    have eq2 : en₂ = { en with t := t₂ } := shape2
    subst en₂
    obtain ⟨⟨idx'', t⟩, _, write, run⟩ := bind_body_ok run
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective fin
    obtain ⟨ext3, hsc3, hcellT, _, hmF3, hmL3, hlL3, hlF3⟩ :=
      term_level_frameP ext2.1 ext2.2.1 ext2.2.2.1 (allReplies_suffix (cut2 ▸ legal)) write
    refine ⟨t, rfl, (ext1.trans ext2).trans ext3, hsc3.trans (hsc2.trans hsc1),
      hmF3.trans (hmF2.trans hmF1), hmL3.trans (hmL2.trans hmL1),
      hlL3.trans (hlL2.trans hlL1), hlF3.trans (hlF2.trans hlF1), fun u hu => ?_⟩
    cases hu with
    | max hc ha hb =>
      rw [hcellS] at hc; cases Option.some.inj hc
      exact .max hcellT (((ev1 _ ha).mono ext2.levelsExt).mono ext3.levelsExt) ((ev2 _ hb).mono ext3.levelsExt)
    | zero hc => rw [hcellS] at hc; cases hc
    | param hc => rw [hcellS] at hc; cases hc
    | succ hc _ => rw [hcellS] at hc; cases hc
    | imax hc _ _ => rw [hcellS] at hc; cases hc
  | IMax a b =>
    obtain ⟨⟨idx, en₁⟩, next, rec1, run⟩ := bind_call_ok run
    obtain ⟨⟨_, cut1⟩, spec1⟩ := ih () (en, a) mid (idx, en₁) next rec1
    obtain ⟨t₁, shape1, ext1, hsc1, hmF1, hmL1, hlL1, hlF1, ev1⟩ := spec1 source store levels inst legal
    have eq1 : en₁ = { en with t := t₁ } := shape1
    subst en₁
    have legal := allReplies_suffix (cut1 ▸ legal)
    obtain ⟨⟨idx', en₂⟩, after, rec2, run⟩ := bind_call_ok run
    obtain ⟨⟨_, cut2⟩, spec2⟩ := ih () ({ en with t := t₁ }, b) next (idx', en₂) after rec2
    obtain ⟨t₂, shape2, ext2, hsc2, hmF2, hmL2, hlL2, hlF2, ev2⟩ :=
      spec2 source ext1.1 ext1.2.1 ext1.2.2.1 legal
    have eq2 : en₂ = { en with t := t₂ } := shape2
    subst en₂
    obtain ⟨⟨idx'', t⟩, _, write, run⟩ := bind_body_ok run
    obtain ⟨fin, _⟩ := MBody.evalWith_lift_ok run
    cases Result.ok_injective fin
    obtain ⟨ext3, hsc3, hcellT, _, hmF3, hmL3, hlL3, hlF3⟩ :=
      term_level_frameP ext2.1 ext2.2.1 ext2.2.2.1 (allReplies_suffix (cut2 ▸ legal)) write
    refine ⟨t, rfl, (ext1.trans ext2).trans ext3, hsc3.trans (hsc2.trans hsc1),
      hmF3.trans (hmF2.trans hmF1), hmL3.trans (hmL2.trans hmL1),
      hlL3.trans (hlL2.trans hlL1), hlF3.trans (hlF2.trans hlF1), fun u hu => ?_⟩
    cases hu with
    | imax hc ha hb =>
      rw [hcellS] at hc; cases Option.some.inj hc
      exact .imax hcellT (((ev1 _ ha).mono ext2.levelsExt).mono ext3.levelsExt) ((ev2 _ hb).mono ext3.levelsExt)
    | zero hc => rw [hcellS] at hc; cases hc
    | param hc => rw [hcellS] at hc; cases hc
    | succ hc _ => rw [hcellS] at hc; cases hc
    | max hc _ _ => rw [hcellS] at hc; cases hc

/-- `nbe.Engine.quote`'s level-export loop without `LevelMapBaseOK`. -/
theorem quote_levels_loop_frameP {o : Option InputId} {q rest : Cursor pureSignature}
    {iter : core.ops.range.Range Usize} {v : nbe.V} {en : nbe.Engine} {hd : nbe.Head}
    {sp n : U32} {levels : nbe.List} {kind : nbe.Class} {sp₁ n₁ : U32} {levels₁ : nbe.List}
    {acc : alloc.vec.Vec U32} {env : env.Environment} {ctx : synthetic.Context}
    {out : nbe.Engine × alloc.vec.Vec U32}
    (source : ArenaWF en.s.u.levels)
    (store : StoreOK en.t.u.levels en.t.scope) (lvls : LevelArenaWF en.t.u.levels) (inst : InstOK en.t)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en hd sp n levels kind sp₁ n₁ levels₁ acc env ctx).eval
      (Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0
        iter v en hd sp n levels kind sp₁ n₁ levels₁ acc env ctx).entry q = .ok (out, rest)) :
    ∃ t, out.1 = { en with t := t } ∧ TermsPrivExt en.t t ∧ t.scope = en.t.scope ∧
      t.u.map.base.flat = en.t.u.map.base.flat ∧ t.u.map.leases = en.t.u.map.leases ∧
      t.u.levels.leases = en.t.u.levels.leases ∧ t.u.levels.base.flat = en.t.u.levels.base.flat := by
  rw [Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop0.eq_body] at run
  refine (Body.mutual_spec
    (spec := fun (_ : Unit) p qc (out : nbe.Engine × alloc.vec.Vec U32) tail =>
      (∃ pre : Cursor pureSignature, qc = pre ++ tail) ∧
      (ArenaWF p.2.2.1.s.u.levels → StoreOK p.2.2.1.t.u.levels p.2.2.1.t.scope →
        LevelArenaWF p.2.2.1.t.u.levels → InstOK p.2.2.1.t →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ t, out.1 = { p.2.2.1 with t := t } ∧ TermsPrivExt p.2.2.1.t t ∧ t.scope = p.2.2.1.t.scope ∧
          t.u.map.base.flat = p.2.2.1.t.u.map.base.flat ∧ t.u.map.leases = p.2.2.1.t.u.map.leases ∧
          t.u.levels.leases = p.2.2.1.t.u.levels.leases ∧ t.u.levels.base.flat = p.2.2.1.t.u.levels.base.flat))
    _ ?_ () _ q out rest run).2 source store lvls inst legal
  intro _ ⟨iter, v, en, hd, sp, n, levels, kind, sp₁, n₁, levels₁, acc, env, ctx⟩ calls ih q out rest run
  refine ⟨member_prefix (fun i x q w mid call => (ih i x q w mid call).1) _ _ run, ?_⟩
  intro source store lvls inst legal
  obtain ⟨⟨next, iter'⟩, _, run⟩ := bind_lift_ok run
  cases next with
  | none =>
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    exact ⟨en.t, by cases en; rfl, TermsPrivExt.of_base store lvls inst, rfl, rfl, rfl, rfl, rfl⟩
  | some index =>
    obtain ⟨lvl, _, run⟩ := bind_lift_ok run
    obtain ⟨⟨lvl', en₁⟩, mid, exportRun, run⟩ := bind_body_ok run
    obtain ⟨t₁, shape, ext1, hsc1, hmF1, hmL1, hlL1, hlF1, _⟩ :=
      export_level_frameP source store lvls inst legal exportRun
    obtain ⟨_, cut⟩ := body_prefix _ _ exportRun
    have eq1 : en₁ = { en with t := t₁ } := shape
    subst en₁
    obtain ⟨⟨_, restore⟩, _, run⟩ := bind_lift_ok run
    obtain ⟨t₂, shape2, ext2, hsc2, hmF2, hmL2, hlL2, hlF2⟩ :=
      (ih () (iter', v, _, hd, sp, n, levels, kind, sp₁, n₁, levels₁, restore lvl', env, ctx)
        mid out rest (MBody.evalWith_call_ok run)).2
        source ext1.1 ext1.2.1 ext1.2.2.1 (allReplies_suffix (cut ▸ legal))
    exact ⟨t₂, shape2, ext1.trans ext2, hsc2.trans hsc1, hmF2.trans hmF1, hmL2.trans hmL1,
      hlL2.trans hlL1, hlF2.trans hlF1⟩

/-- `nbe.diagnostic.diagnostic_expr_loop0_loop0` without `LevelMapBaseOK`. -/
theorem diag_levels_loop_frameP {o : Option InputId} {q rest : Cursor pureSignature}
    {iter : core.slice.iter.IterMut U32} {back : core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32}
    {engine : nbe.Engine} {i e len : U32} {vars : alloc.vec.Vec U32} {mentioned : Usize}
    {values : alloc.vec.Vec U32} {substIndex : U32} {params : alloc.sync.Arc (Slice U32)} {i₁ : U32}
    {sn : Slice scope_backend.PackedNode} {sx : Slice (Array U32 2#usize)} {sm : Slice env.DeclMeta}
    {ev : env.Environment} {ctx : synthetic.Context} {sn' : Slice scope_backend.PackedNode}
    {sx' : Slice (Array U32 2#usize)} {sm' : Slice env.DeclMeta} {ev' : env.Environment} {ctx' : synthetic.Context}
    {out : nbe.Engine × core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)}
    {us : List Lvl}
    (hus : List.Forall₂ (LvlEval (arenaCell engine.s.u.levels)) (iter.slice.val.drop iter.i) us)
    (store : StoreOK engine.t.u.levels engine.t.scope) (lvls : LevelArenaWF engine.t.u.levels)
    (inst : InstOK engine.t) (source : ArenaWF engine.s.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back engine i e len vars
        mentioned values substIndex params i₁ sn sx sm ev ctx sn' sx' sm' ev' ctx').eval
      (Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back engine i e len vars
        mentioned values substIndex params i₁ sn sx sm ev ctx sn' sx' sm' ev' ctx').entry q = .ok (out, rest)) :
    ∃ t' xs, out.1 = { engine with t := t' } ∧ TermsPrivExt engine.t t' ∧ t'.scope = engine.t.scope ∧
      t'.u.map.base.flat = engine.t.u.map.base.flat ∧ t'.u.map.leases = engine.t.u.map.leases ∧
      t'.u.levels.leases = engine.t.u.levels.leases ∧ t'.u.levels.base.flat = engine.t.u.levels.base.flat ∧
      List.Forall₂ (LvlEval (arenaCell t'.u.levels)) xs us ∧
      ∀ K : core.slice.iter.IterMut U32 → Prop,
        (∀ final : core.slice.iter.IterMut U32, final.slice.val.length = iter.slice.val.length →
          (∀ j (hj : j < xs.length), final.slice.val[iter.i + j]? = some xs[j]) → K (back final)) →
        K (out.2.2 out.2.1) := by
  rw [Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr_loop0_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) p (qc : Cursor pureSignature)
      (out : nbe.Engine × core.slice.iter.IterMut U32 × (core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32))
      (_ : Cursor pureSignature) =>
      ∀ us : List Lvl,
        List.Forall₂ (LvlEval (arenaCell p.2.2.1.s.u.levels)) (p.1.slice.val.drop p.1.i) us →
        StoreOK p.2.2.1.t.u.levels p.2.2.1.t.scope → LevelArenaWF p.2.2.1.t.u.levels →
        InstOK p.2.2.1.t → ArenaWF p.2.2.1.s.u.levels →
        AllReplies (LegalReply pureSessionProgram.closures o) qc →
        ∃ t' xs, out.1 = { p.2.2.1 with t := t' } ∧ TermsPrivExt p.2.2.1.t t' ∧ t'.scope = p.2.2.1.t.scope ∧
          t'.u.map.base.flat = p.2.2.1.t.u.map.base.flat ∧ t'.u.map.leases = p.2.2.1.t.u.map.leases ∧
          t'.u.levels.leases = p.2.2.1.t.u.levels.leases ∧ t'.u.levels.base.flat = p.2.2.1.t.u.levels.base.flat ∧
          List.Forall₂ (LvlEval (arenaCell t'.u.levels)) xs us ∧
          ∀ K : core.slice.iter.IterMut U32 → Prop,
            (∀ final : core.slice.iter.IterMut U32, final.slice.val.length = p.1.slice.val.length →
              (∀ j (hj : j < xs.length), final.slice.val[p.1.i + j]? = some xs[j]) → K (p.2.1 final)) →
            K (out.2.2 out.2.1))
    _ ?_ () _ q out rest run us hus store lvls inst source legal
  intro _ ⟨iter, back, engine, i, e, len, vars, mentioned, values, substIndex, params, i₁,
    sn, sx, sm, ev, ctx, sn', sx', sm', ev', ctx'⟩ calls ih q out rest run us hus store lvls inst source legal
  obtain ⟨⟨next, iter', restore⟩, step, run⟩ := bind_lift_ok run
  dsimp only at step
  unfold core.slice.iter.IteratorIterMut.next at step
  dsimp only at step
  split at step
  · rename_i hlt
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    obtain ⟨⟨l', e₁⟩, after, exp, run⟩ := bind_body_ok run
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [List.drop_eq_getElem_cons hlt'] at hus
    obtain ⟨u0, us', hu0, hus', rfl⟩ := List.forall₂_cons_left_iff.mp hus
    obtain ⟨t₁, shape1, ext1, hsc1, hmF1, hmL1, hlL1, hlF1, ev1⟩ :=
      export_level_frameP source store lvls inst legal exp
    obtain ⟨_, cut⟩ := body_prefix _ _ exp
    have eq1 : e₁ = { engine with t := t₁ } := shape1
    subst e₁
    obtain ⟨t', xs', hout, ext2, hsc2, hmF2, hmL2, hlL2, hlF2, hxs', hK⟩ :=
      ih () _ after out rest (MBody.evalWith_call_ok run) us' (by simpa using hus')
        ext1.1 ext1.2.1 ext1.2.2.1 source (allReplies_suffix (cut ▸ legal))
    refine ⟨t', l' :: xs', hout, ext1.trans ext2, hsc2.trans hsc1,
      hmF2.trans hmF1, hmL2.trans hmL1, hlL2.trans hlL1, hlF2.trans hlF1,
      .cons ((ev1 u0 hu0).mono ext2.levelsExt) hxs', fun K hk => hK K fun final hlen hfin => ?_⟩
    apply hk
    · simp [Slice.setAtNat, Slice.from_val, hlen]
    · intro j hj
      cases j with
      | zero =>
        simp only [Slice.setAtNat, Slice.from_val, Nat.add_zero, List.getElem_cons_zero]
        have hltF : iter.i < final.slice.val.length := by rw [hlen]; exact hlt'
        rw [List.getElem?_set_self hltF]
      | succ k =>
        have hklt : k < xs'.length := by simp at hj; omega
        simp only [Slice.setAtNat, Slice.from_val, List.getElem_cons_succ]
        rw [List.getElem?_set_ne (by omega)]
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfin k hklt
  · rename_i hge
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective step)
    cases Result.ok_injective (MBody.evalWith_lift_ok run).1
    have hge' : iter.slice.val.length ≤ iter.i := by
      have : ¬(iter.i < iter.slice.val.length) := by simpa [Slice.len] using hge
      omega
    rw [List.drop_eq_nil_iff.mpr hge'] at hus
    cases hus
    exact ⟨engine.t, [], rfl, TermsPrivExt.of_base store lvls inst, rfl, rfl, rfl, rfl, rfl, .nil,
      fun K hk => hk iter rfl (fun _ hj => by simp at hj)⟩

end Layered.Check

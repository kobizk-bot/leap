import Layered.Stateful.EvalPollSimBind
import Layered.Stateful.EvalPollSimExt
import Layered.Stateful.WorkerSubstituteP
import LeapRefinement.Transfer.Twin.DeclarationM4
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.UniverseSubstitute
import LeapRefinement.Transfer.Twin.FixedInputReplay
import LeapRefinement.Transfer.Twin.Error
import LeapRefinement.Transfer.Twin.Synthetic
import LeapRefinement.Transfer.Twin.InductiveFront
import LeapRefinement.Host.Transfer.Initialization
import LeapRefinement.Host.Twin.Bodies.L003_0
import LeapRefinement.Host.Twin.Bodies.L004_0
import LeapRefinement.Host.Twin.Bodies.L005_1
import LeapRefinement.Host.Twin.Bodies.L006_0
import LeapRefinement.Host.Twin.Bodies.L019_0
import LeapRefinement.Host.Twin.Bodies.L020_0

/-! Flat-base source replay for term substitution, diagnostic attachment,
`Checker.is_whnf`, and `inductive.unannotated` under `EvalTransferWF` / `TermsFlatWF`. -/

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Layered.Session Layered.Stateful Layered.Check

/-! ### 1. Flat-base replay of `instantiate_levels`, `subst_many`, and `subst` -/

private theorem bind_ok_and {α β : Type} {f : Result α} {g : α → Result β}
    {a : α} {b : β} {P : α → Prop} {Q : Prop}
    (h1 : f = Result.ok a ∧ P a) (h2 : P a → g a = Result.ok b ∧ Q) :
    (Aeneas.Std.bind f g) = Result.ok b ∧ Q := by
  rw [h1.1, bind_ok]; exact h2 h1.2

private theorem substitute_bind {A B : Type} {first : Result A} {next : A → Result B}
    {a : A} {b : B} {P : A → Prop} {Q : B → Prop}
    (source : first = Result.ok a ∧ P a)
    (finish : P a → next a = Result.ok b ∧ Q b) :
    Std.bind first next = Result.ok b ∧ Q b := by
  rw [source.1, bind_ok]
  exact finish source.2

/-- Flat-base replay of `term.Terms.instantiate_levels` with `TermsFlatWF`, `LevelMapFlatOK`, and `TermsPrefix`. -/
theorem terms_instantiate_levels_flat_src
    {t : term.Terms} {e : U32} {ps us : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermsFlatWF t) (hlm : Layered.Nbe.LevelMapFlatOK t.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels t e ps us).entry q = Result.ok (r, rest)) :
    t.instantiate_levels e ps us = Result.ok r ∧
      TermsFlatWF r.2 ∧ Layered.Nbe.LevelMapFlatOK r.2.u ∧ TermsPrefix t r.2 := by
  obtain ⟨src, storeWF, extS, lvlWF, hlm', extL⟩ :=
    Leap.Host.Transfer.term.Terms.instantiate_levels_src ht.storeWF ht.levelsWF hlm legal run
  exact ⟨src, ⟨storeWF, lvlWF⟩, hlm',
    ⟨Layered.Check.arenaVals_prefix_of_extends ht.storeWF.packed storeWF.packed extS.packed,
     Layered.Check.arenaVals_prefix_of_extends ht.storeWF.extra storeWF.extra extS.extra,
     Layered.Check.arenaVals_prefix_of_extends ht.storeWF.level_args storeWF.level_args extS.level_args,
     Layered.Check.arenaVals_prefix_of_extends ht.storeWF.wide_masks storeWF.wide_masks extS.wide_masks,
     Layered.Check.arenaVals_prefix_of_extends ht.storeWF.nats storeWF.nats extS.nats,
     Layered.Check.arenaVals_prefix_of_extends ht.storeWF.strs storeWF.strs extS.strs,
     Layered.Check.arenaVals_prefix_of_extends ht.levelsWF lvlWF extL⟩⟩

/-- Flat-base replay of `term.Terms.subst_many` with `TermsFlatWF`, unchanged `.u`, and `TermsPrefix`. -/
theorem terms_subst_many_flat_src
    {t : term.Terms} {e : U32} {values : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermsFlatWF t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many t e values).entry q = Result.ok (r, rest)) :
    t.subst_many e values = Result.ok r ∧
      TermsFlatWF r.2 ∧ r.2.u = t.u ∧ TermsPrefix t r.2 := by
  obtain ⟨src, storeWF, extS, hu⟩ :=
    Leap.Host.Transfer.term.Terms.subst_many_src ht.storeWF legal run
  exact ⟨src, ⟨storeWF, hu ▸ ht.levelsWF⟩, hu,
    termsPrefix_of_extend ht.storeWF storeWF extS hu⟩

/-- Flat-base replay of `term.Terms.subst` with `TermsFlatWF`, unchanged `.u`, and `TermsPrefix`. -/
theorem terms_subst_flat_src
    {t : term.Terms} {e value : U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermsFlatWF t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst t e value).eval
      (Twin.Body.Kernel.term.Terms.subst t e value).entry q = Result.ok (r, rest)) :
    t.subst e value = Result.ok r ∧
      TermsFlatWF r.2 ∧ r.2.u = t.u ∧ TermsPrefix t r.2 := by
  obtain ⟨src, storeWF, extS, hu⟩ :=
    Leap.Host.Transfer.term.Terms.subst_src ht.storeWF legal run
  exact ⟨src, ⟨storeWF, hu ▸ ht.levelsWF⟩, hu,
    termsPrefix_of_extend ht.storeWF storeWF extS hu⟩

/-! ### 2. Flat-base replay of `error.ErrorDiagnostic.attach` -/

section ErrorAttach

private abbrev ImporterFlatOK (src : term.Terms) (i : error.Importer) : Prop :=
  i.source = src ∧ TermsFlatWF i.target ∧ Layered.Nbe.LevelMapFlatOK i.target.u

private theorem importer_expr_loop0_loop0_flat_src
    {src : term.Terms} {iter : core.slice.iter.Iter U32}
    {i : error.Importer} {root : U32} {todo : alloc.vec.Vec (U32 × Bool)}
    {e : U32} {ready : Bool} {e1 : U32} {ready1 : Bool} {n n1 : U32}
    {us : expr_ast.universe_args.UniverseArgs} {out : alloc.vec.Vec U32}
    {sl : Slice U32} {t t1 : term.Terms}
    {r : error.Importer × alloc.vec.Vec U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Importer.expr_loop0_loop0 iter i root todo e ready e1 ready1 n n1 us out sl t t1).eval
      (Twin.Body.Kernel.error.Importer.expr_loop0_loop0 iter i root todo e ready e1 ready1 n n1 us out sl t t1).entry q = Result.ok (r, rest)) :
    error.Importer.expr_loop0_loop0 iter i root todo e ready e1 ready1 n n1 us out sl t t1 = Result.ok r ∧
      ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.Importer.expr_loop0_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : core.slice.iter.Iter U32 × error.Importer × U32 × alloc.vec.Vec (U32 × Bool) × U32 × Bool ×
        U32 × Bool × U32 × U32 × expr_ast.universe_args.UniverseArgs × alloc.vec.Vec U32 ×
        Slice U32 × term.Terms × term.Terms)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec U32) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.Importer.expr_loop0_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
          p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
          p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = Result.ok res ∧
          ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (iter, i, root, todo, e, ready, e1, ready1, n, n1, us, out, sl, t, t1) q r rest run).2 hi legal
  intro _ ⟨it, imp, root, todo, e, ready, e1, ready1, n, n1, us, acc, sl, t, t1⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.Importer.expr_loop0_loop0.eq_def]
  obtain ⟨⟨cur, it'⟩, hnext, run⟩ := bind_lift_ok run
  rw [hnext, bind_ok]
  cases cur with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some l =>
    obtain ⟨⟨lv, imp'⟩, mid, lrun, run⟩ := bind_body_ok run
    have lsrc := error.Importer.level_src (hi.1 ▸ hs) hi.2.1.levelsWF hi.2.2 legal lrun
    have lwf : ImporterFlatOK src imp' := by
      unfold error.Importer.level at lsrc
      obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
      obtain ⟨imp1, hloop, lsrc⟩ := bind_eq_ok lsrc
      obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
      cases Result.ok_injective lsrc
      have hgen : ∀ todo (x y : error.Importer),
          error.Importer.level_loop todo x = Result.ok y →
          ImporterFlatOK src x → ImporterFlatOK src y := by
        partial_induct error.Importer.level_loop
        intro _ ihL todo x y hlp hx
        obtain ⟨⟨e0, td⟩, _, hlp⟩ := bind_eq_ok hlp
        cases e0 with
        | none => cases Result.ok_injective hlp; exact hx
        | some p =>
          rcases p with ⟨l0, r0⟩
          obtain ⟨cached, _, hlp⟩ := bind_eq_ok hlp
          by_cases hc : cached = true
          · rw [ite_eq_left hc] at hlp; exact ihL td x y hlp hx
          · rw [ite_eq_right hc] at hlp
            obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
            obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
            by_cases hr : r0 = true
            · rw [ite_eq_left hr] at hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              obtain ⟨⟨_, u'⟩, hlv, hlp⟩ := bind_eq_ok hlp
              obtain ⟨⟨_, _⟩, _, hlp⟩ := bind_eq_ok hlp
              have hu := term.Universes.level_wf hx.2.1.levelsWF hx.2.2 hlv
              exact ihL _ _ y hlp ⟨hx.1, ⟨hx.2.1.storeWF, hu.1⟩, hu.2⟩
            · rw [ite_eq_right hr] at hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
              exact ihL _ x y hlp hx
      exact hgen _ imp imp' hloop hi
    obtain ⟨_, pre⟩ := body_prefix _ _ lrun
    obtain ⟨acc', hpush, run⟩ := bind_lift_ok run
    dsimp only at lsrc hpush ⊢
    change (do
      let (i1, i2) ← imp.level l
      let out1 ← acc.push i1
      error.Importer.expr_loop0_loop0 it' i2 root todo e ready e1 ready1 n n1 us out1 sl t t1) = Result.ok value ∧ _
    rw [lsrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hpush, bind_ok]
    exact (ih () (it', imp', root, todo, e, ready, e1, ready1, n, n1, us, acc', sl, t, t1) mid value finish
      (MBody.evalWith_call_ok run)).2 lwf (allReplies_suffix (pre ▸ legal))

private theorem importer_expr_loop0_flat_src
    {src : term.Terms} {todo : alloc.vec.Vec (U32 × Bool)} {i : error.Importer}
    {root : U32} {t : term.Terms} {out : error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Importer.expr_loop0 todo i root t).eval
      (Twin.Body.Kernel.error.Importer.expr_loop0 todo i root t).entry q = Result.ok (out, rest)) :
    error.Importer.expr_loop0 todo i root t = Result.ok out ∧ ImporterFlatOK src out := by
  rw [Twin.Body.Kernel.error.Importer.expr_loop0.eq_body] at run
  let spec (_ : Unit) (p : alloc.vec.Vec (U32 × Bool) × error.Importer × U32 × term.Terms)
      (start : Cursor pureSignature) (res : error.Importer) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.Importer.expr_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2 = Result.ok res ∧ ImporterFlatOK src res)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (todo, i, root, t) q out rest run).2 hi legal
  intro _ ⟨todo, imp, root, t⟩ calls ih start value finish run
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.Importer.expr_loop0.eq_def]
  obtain ⟨⟨entry, td⟩, hpop, run⟩ := bind_lift_ok run
  rw [hpop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases entry with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some p =>
    rcases p with ⟨e, ready⟩
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at run ⊢
    obtain ⟨cached, hchk, run⟩ := bind_lift_ok run
    rw [hchk, bind_ok]
    obtain ⟨next, mid, step, run⟩ := MBody.evalWith_bind_ok run
    obtain ⟨_, pre⟩ := member_prefix consumed _ _ step
    have stepLegal := legal
    replace legal := allReplies_suffix (pre ▸ legal)
    refine substitute_bind (a := next)
      (P := fun nx => match nx with
        | .inl (imp', _) => ImporterFlatOK src imp'
        | .inr (imp', _, _, _) => ImporterFlatOK src imp')
      (Q := fun v => ImporterFlatOK src v) ?_ (fun hok => ?_)
    · by_cases hc : cached = true
      · rw [ite_eq_left hc]
        have fin := (MBody.evalWith_lift_ok ((evalWith_dite_pos hc).symm.trans step)).1
        refine ⟨fin, ?_⟩
        cases Result.ok_injective fin
        exact hi
      · rw [ite_eq_right hc]
        replace step := (evalWith_dite_neg hc).symm.trans step
        obtain ⟨sc, hsc, step⟩ := bind_lift_ok step
        change Result.ok imp.source.scope = Result.ok sc at hsc
        cases Result.ok_injective hsc
        rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref imp.source = Result.ok imp.source.scope from rfl,
          bind_ok]
        obtain ⟨node, mid1, hup, step⟩ := bind_body_ok step
        have hupSrc := scope_backend.Storage.unpack_src
          (hi.1 ▸ hs).packed (hi.1 ▸ hs).extra (hi.1 ▸ hs).level_args (hi.1 ▸ hs).nats (hi.1 ▸ hs).strs
          stepLegal hup
        rw [hupSrc, bind_ok]
        obtain ⟨_, pre1⟩ := body_prefix _ _ hup
        replace stepLegal := allReplies_suffix (pre1 ▸ stepLegal)
        obtain ⟨sel, mid2, select, finishStep⟩ := MBody.evalWith_bind_ok step
        obtain ⟨_, pre2⟩ := member_prefix consumed _ _ select
        have finStep := (MBody.evalWith_lift_ok finishStep).1
        refine bind_ok_and (a := sel)
          (P := fun sl => match sl with
            | Sum.inl (imp', _) => ImporterFlatOK src imp'
            | Sum.inr (imp', _, _, _) => ImporterFlatOK src imp') ?_ (fun hselOK => ?_)
        · by_cases hr : ready = true
          · rw [ite_eq_left hr]
            replace select := (evalWith_dite_pos hr).symm.trans select
            obtain ⟨nr, mid3, rebuild, write⟩ := MBody.evalWith_bind_ok select
            obtain ⟨_, pre3⟩ := member_prefix consumed _ _ rebuild
            have writeLegal := allReplies_suffix (pre3 ▸ stepLegal)
            refine bind_ok_and (a := nr)
              (P := fun n => match n with
                | .inl (imp', _, _) => ImporterFlatOK src imp'
                | .inr (imp', _) => ImporterFlatOK src imp') ?_ (fun hnrOK => ?_)
            · cases node <;> dsimp only at rebuild ⊢
              case «Sort» l =>
                obtain ⟨⟨lv, imp'⟩, _, lrun, done⟩ := bind_body_ok rebuild
                have lsrc := error.Importer.level_src (hi.1 ▸ hsl) hi.2.1.levelsWF hi.2.2 stepLegal lrun
                rw [lsrc, bind_ok]
                have hdone := (MBody.evalWith_lift_ok done).1
                refine ⟨hdone, ?_⟩
                cases Result.ok_injective hdone
                unfold error.Importer.level at lsrc
                obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
                obtain ⟨imp1, hloop, lsrc⟩ := bind_eq_ok lsrc
                obtain ⟨_, _, lsrc⟩ := bind_eq_ok lsrc
                cases Result.ok_injective lsrc
                have hgen : ∀ todo (x y : error.Importer),
                    error.Importer.level_loop todo x = Result.ok y →
                    ImporterFlatOK src x → ImporterFlatOK src y := by
                  partial_induct error.Importer.level_loop
                  intro _ ihL todo x y hlp hx
                  obtain ⟨⟨e0, td0⟩, _, hlp⟩ := bind_eq_ok hlp
                  cases e0 with
                  | none => cases Result.ok_injective hlp; exact hx
                  | some p0 =>
                    rcases p0 with ⟨l0, r0⟩
                    obtain ⟨c0, _, hlp⟩ := bind_eq_ok hlp
                    by_cases hc0 : c0 = true
                    · rw [ite_eq_left hc0] at hlp; exact ihL td0 x y hlp hx
                    · rw [ite_eq_right hc0] at hlp
                      obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                      obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                      by_cases hr0 : r0 = true
                      · rw [ite_eq_left hr0] at hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨⟨_, u'⟩, hlv, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨⟨_, _⟩, _, hlp⟩ := bind_eq_ok hlp
                        have hu := term.Universes.level_wf hx.2.1.levelsWF hx.2.2 hlv
                        exact ihL _ _ y hlp ⟨hx.1, ⟨hx.2.1.storeWF, hu.1⟩, hu.2⟩
                      · rw [ite_eq_right hr0] at hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        obtain ⟨_, _, hlp⟩ := bind_eq_ok hlp
                        exact ihL _ x y hlp hx
                exact hgen _ imp imp' hloop hi
              case Const nm us =>
                obtain ⟨s1, hs1, rebuild⟩ := bind_lift_ok rebuild
                obtain ⟨s2, hs2, rebuild⟩ := bind_lift_ok rebuild
                cases Result.ok_injective (hs1.symm.trans hs2)
                obtain ⟨it, hit, rebuild⟩ := bind_lift_ok rebuild
                rw [hs1, bind_ok, bind_ok, hit, bind_ok]
                obtain ⟨⟨imp', args⟩, mid4, lrun, rebuild⟩ := bind_body_ok rebuild
                obtain ⟨lsrc, hi'⟩ := importer_expr_loop0_loop0_flat_src hsl hi stepLegal lrun
                rw [lsrc, bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                obtain ⟨_, pre4⟩ := body_prefix _ _ lrun
                obtain ⟨⟨id, t'⟩, _, crun, done⟩ := bind_body_ok rebuild
                obtain ⟨csrc, ht', hu', _⟩ := term_constant_flat_src hi'.2.1 (allReplies_suffix (pre4 ▸ stepLegal)) crun
                rw [csrc, bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                have hdone := (MBody.evalWith_lift_ok done).1
                refine ⟨hdone, ?_⟩
                obtain ⟨⟨_, _⟩, _, hdone⟩ := bind_eq_ok hdone
                cases Result.ok_injective hdone
                exact ⟨hi'.1, ht', hu'.symm ▸ hi'.2.2⟩
              all_goals
                have hdone := (MBody.evalWith_lift_ok rebuild).1
                refine ⟨hdone, ?_⟩
                repeat
                  first
                  | (cases Result.ok_injective hdone; exact hi)
                  | obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            · cases nr with
              | inl payload =>
                rcases payload with ⟨imp', td', nd⟩
                dsimp only at write hnrOK ⊢
                obtain ⟨⟨id, t'⟩, _, nrun, done⟩ := bind_body_ok write
                obtain ⟨nsrc, ht', hu', _⟩ := term_node_flat_src hnrOK.2.1 writeLegal nrun
                rw [nsrc, bind_ok]
                simp only [Aeneas.Std.uncurry_apply_pair]
                have hdone := (MBody.evalWith_lift_ok done).1
                refine ⟨hdone, ?_⟩
                obtain ⟨⟨_, _⟩, _, hdone⟩ := bind_eq_ok hdone
                cases Result.ok_injective hdone
                exact ⟨hnrOK.1, ht', hu'.symm ▸ hnrOK.2.2⟩
              | inr payload =>
                have hdone := (MBody.evalWith_lift_ok write).1
                refine ⟨hdone, ?_⟩
                cases Result.ok_injective hdone
                exact hnrOK
          · rw [ite_eq_right hr]
            replace select := (evalWith_dite_neg hr).symm.trans select
            have hdone := (MBody.evalWith_lift_ok select).1
            refine ⟨hdone, ?_⟩
            obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            obtain ⟨_, _, hdone⟩ := bind_eq_ok hdone
            cases Result.ok_injective hdone
            exact hi
        · cases sel with
          | inl p =>
            refine ⟨finStep, ?_⟩
            cases Result.ok_injective finStep
            exact hselOK
          | inr p =>
            refine ⟨finStep, ?_⟩
            cases Result.ok_injective finStep
            exact hselOK
    · cases next with
      | inl nx =>
        rcases nx with ⟨imp', td'⟩
        exact (ih () (td', imp', root, t) mid value finish (MBody.evalWith_call_ok run)).2 hok legal
      | inr nx =>
        rcases nx with ⟨imp', r', td', t'⟩
        exact (ih () (td', imp', r', t') mid value finish (MBody.evalWith_call_ok run)).2 hok legal

private theorem importer_expr_flat_src
    {src : term.Terms} {i : error.Importer} {root : U32} {r : U32 × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Importer.expr i root).eval
      (Twin.Body.Kernel.error.Importer.expr i root).entry q = Result.ok (r, rest)) :
    error.Importer.expr i root = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.Importer.expr.eq_body] at run
  unfold error.Importer.expr
  obtain ⟨sl, hsl1, run⟩ := body_bind_lift_ok run
  rw [hsl1, bind_ok]
  dsimp only
  obtain ⟨imp', _, lrun, run⟩ := body_bind_ok run
  obtain ⟨lsrc, hi'⟩ := importer_expr_loop0_flat_src hs hsl hi legal lrun
  erw [lsrc, bind_ok]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  cases Result.ok_injective fin
  exact hi'

private theorem local_decl_import_exprs_flat_src
    {src : term.Terms} {decl : error.LocalDeclaration} {i : error.Importer}
    {r : error.LocalDeclaration × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalDeclaration.import_exprs decl i).eval
      (Twin.Body.Kernel.error.LocalDeclaration.import_exprs decl i).entry q = Result.ok (r, rest)) :
    error.LocalDeclaration.import_exprs decl i = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.LocalDeclaration.import_exprs.eq_body] at run
  unfold error.LocalDeclaration.import_exprs
  obtain ⟨⟨ty, imp1⟩, _, tyRun, run⟩ := body_bind_ok run
  obtain ⟨tySrc, hi1⟩ := importer_expr_flat_src hs hsl hi legal tyRun
  rw [tySrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, pre1⟩ := body_prefix _ _ tyRun
  have legal1 := allReplies_suffix (pre1 ▸ legal)
  obtain ⟨⟨imp2, val⟩, _, valRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre2⟩ := body_prefix _ _ valRun
  have legal2 := allReplies_suffix (pre2 ▸ legal1)
  refine substitute_bind (a := (imp2, val)) (P := fun p => ImporterFlatOK src p.1)
    (Q := fun (res : error.LocalDeclaration × error.Importer) => ImporterFlatOK src res.2) ?_ (fun hi2 => ?_)
  · cases hdv : decl.value with
    | none =>
      rw [hdv] at valRun; dsimp only at valRun ⊢
      have hval := (body_lift_ok valRun).1
      refine ⟨hval, ?_⟩
      cases Result.ok_injective hval; exact hi1
    | some v =>
      rw [hdv] at valRun; dsimp only at valRun ⊢
      obtain ⟨⟨v1, imp2'⟩, _, vRun, vDone⟩ := body_bind_ok valRun
      obtain ⟨vSrc, hi2⟩ := importer_expr_flat_src hs hsl hi1 legal1 vRun
      erw [vSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have hval := (body_lift_ok vDone).1
      refine ⟨hval, ?_⟩
      cases Result.ok_injective hval; exact hi2
  · simp only [Aeneas.Std.uncurry_apply_pair] at hi2 ⊢
    cases hdb : decl.binder with
    | none =>
      rw [hdb] at run; dsimp only at run ⊢
      have fin := (body_lift_ok run).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin; exact hi2
    | some b =>
      rw [hdb] at run; dsimp only at run ⊢
      obtain ⟨⟨b1, imp3⟩, _, bRun, bDone⟩ := body_bind_ok run
      obtain ⟨bSrc, hi3⟩ := importer_expr_flat_src hs hsl hi2 legal2 bRun
      erw [bSrc, bind_ok]
      simp only [Aeneas.Std.uncurry_apply_pair]
      have fin := (body_lift_ok bDone).1
      refine ⟨fin, ?_⟩
      cases Result.ok_injective fin; exact hi3

private theorem local_context_import_loop0_flat_src
    {src : term.Terms} {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    {i : error.Importer} {locals : alloc.vec.Vec error.LocalDeclaration}
    {r : error.Importer × alloc.vec.Vec error.LocalDeclaration}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalContext.import_exprs_loop0 iter i locals).eval
      (Twin.Body.Kernel.error.LocalContext.import_exprs_loop0 iter i locals).entry q = Result.ok (r, rest)) :
    error.LocalContext.import_exprs_loop0 iter i locals = Result.ok r ∧ ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : alloc.vec.into_iter.IntoIter error.LocalDeclaration × error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.LocalContext.import_exprs_loop0 p.1 p.2.1 p.2.2 = Result.ok res ∧ ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (iter, i, locals) q r rest run).2 hi legal
  intro _ ⟨it, imp, acc⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.LocalContext.import_exprs_loop0.eq_def]
  obtain ⟨⟨cur, it'⟩, hnext, run⟩ := bind_lift_ok run
  rw [hnext, bind_ok]
  cases cur with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some decl =>
    obtain ⟨⟨d', imp'⟩, mid, dRun, run⟩ := bind_body_ok run
    obtain ⟨dSrc, hi'⟩ := local_decl_import_exprs_flat_src hs hsl hi legal dRun
    obtain ⟨_, pre⟩ := body_prefix _ _ dRun
    obtain ⟨acc', hpush, run⟩ := bind_lift_ok run
    dsimp only at dSrc hpush ⊢
    change (do
      let (d', imp') ← error.LocalDeclaration.import_exprs decl imp
      let acc' ← acc.push d'
      error.LocalContext.import_exprs_loop0 it' imp' acc') = Result.ok value ∧ _
    rw [dSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hpush, bind_ok]
    exact (ih () (it', imp', acc') mid value finish (MBody.evalWith_call_ok run)).2
      hi' (allReplies_suffix (pre ▸ legal))

private theorem local_context_import_loop1_flat_src
    {src : term.Terms} {iter : alloc.vec.into_iter.IntoIter error.LocalDeclaration}
    {i : error.Importer} {locals : alloc.vec.Vec error.LocalDeclaration}
    {r : error.Importer × alloc.vec.Vec error.LocalDeclaration}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalContext.import_exprs_loop1 iter i locals).eval
      (Twin.Body.Kernel.error.LocalContext.import_exprs_loop1 iter i locals).entry q = Result.ok (r, rest)) :
    error.LocalContext.import_exprs_loop1 iter i locals = Result.ok r ∧ ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs_loop1.eq_body] at run
  let spec (_ : Unit)
      (p : alloc.vec.into_iter.IntoIter error.LocalDeclaration × error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec error.LocalDeclaration)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.2.1 → AllReplies (LegalReply pureClosures own) start →
        error.LocalContext.import_exprs_loop1 p.1 p.2.1 p.2.2 = Result.ok res ∧ ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (iter, i, locals) q r rest run).2 hi legal
  intro _ ⟨it, imp, acc⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.LocalContext.import_exprs_loop1.eq_def]
  obtain ⟨⟨cur, it'⟩, hnext, run⟩ := bind_lift_ok run
  rw [hnext, bind_ok]
  cases cur with
  | none =>
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi
  | some decl =>
    obtain ⟨⟨d', imp'⟩, mid, dRun, run⟩ := bind_body_ok run
    obtain ⟨dSrc, hi'⟩ := local_decl_import_exprs_flat_src hs hsl hi legal dRun
    obtain ⟨_, pre⟩ := body_prefix _ _ dRun
    obtain ⟨acc', hpush, run⟩ := bind_lift_ok run
    dsimp only at dSrc hpush ⊢
    change (do
      let (d', imp') ← error.LocalDeclaration.import_exprs decl imp
      let acc' ← acc.push d'
      error.LocalContext.import_exprs_loop1 it' imp' acc') = Result.ok value ∧ _
    rw [dSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    rw [hpush, bind_ok]
    exact (ih () (it', imp', acc') mid value finish (MBody.evalWith_call_ok run)).2
      hi' (allReplies_suffix (pre ▸ legal))

private theorem local_context_import_exprs_flat_src
    {src : term.Terms} {ctx : error.LocalContext} {i : error.Importer}
    {r : error.LocalContext × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.LocalContext.import_exprs ctx i).eval
      (Twin.Body.Kernel.error.LocalContext.import_exprs ctx i).entry q = Result.ok (r, rest)) :
    error.LocalContext.import_exprs ctx i = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.LocalContext.import_exprs.eq_body] at run
  unfold error.LocalContext.import_exprs
  obtain ⟨it1, hit1, run⟩ := body_bind_lift_ok run
  rw [hit1, bind_ok]
  obtain ⟨⟨imp1, l1⟩, _, lRun1, run⟩ := body_bind_ok run
  obtain ⟨lSrc1, hi1⟩ := local_context_import_loop0_flat_src hs hsl hi legal lRun1
  rw [lSrc1, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, pre1⟩ := body_prefix _ _ lRun1
  have legal1 := allReplies_suffix (pre1 ▸ legal)
  obtain ⟨it2, hit2, run⟩ := body_bind_lift_ok run
  rw [hit2, bind_ok]
  obtain ⟨⟨imp2, l2⟩, _, lRun2, run⟩ := body_bind_ok run
  obtain ⟨lSrc2, hi2⟩ := local_context_import_loop1_flat_src hs hsl hi1 legal1 lRun2
  erw [lSrc2, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  cases Result.ok_injective fin
  exact hi2

set_option hygiene false in
local macro "attach_import_child " lem:ident : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, subRun, run⟩ := body_bind_ok run
  obtain ⟨subSrc, hi'⟩ := $lem hs hsl hi legal subRun
  erw [subSrc, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, pre⟩ := body_prefix _ _ subRun
  replace legal := allReplies_suffix (pre ▸ legal)
  replace hi := hi'
))

private theorem kernel_exception_import_exprs_flat_src
    {src : term.Terms} {exc : error.KernelException} {i : error.Importer}
    {r : error.KernelException × error.Importer}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.KernelException.import_exprs exc i).eval
      (Twin.Body.Kernel.error.KernelException.import_exprs exc i).entry q = Result.ok (r, rest)) :
    error.KernelException.import_exprs exc i = Result.ok r ∧ ImporterFlatOK src r.2 := by
  rw [Twin.Body.Kernel.error.KernelException.import_exprs.eq_body] at run
  unfold error.KernelException.import_exprs
  cases exc <;> dsimp only at run ⊢
  case' DeclTypeMismatch decl e =>
    cases decl <;> dsimp only at run ⊢
  all_goals
    try attach_import_child local_context_import_exprs_flat_src
    repeat attach_import_child importer_expr_flat_src
    have fin := (body_lift_ok run).1
    try dsimp! (config := {zeta := true, iota := true, proj := true}) only at fin ⊢
    refine ⟨fin, ?_⟩
    first | (cases Result.ok_injective fin; exact hi) | (simp at fin)

private theorem attach_loop0_flat_src
    {src : term.Terms} {i : error.Importer}
    {provs : alloc.vec.Vec declaration.Signature} {idx : Usize}
    {r : error.Importer × alloc.vec.Vec declaration.Signature × Usize}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hs : TermStoreWF src.scope) (hsl : ArenaWF src.u.levels) (hi : ImporterFlatOK src i)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Diagnostic.attach_loop0 i provs idx).eval
      (Twin.Body.Kernel.error.Diagnostic.attach_loop0 i provs idx).entry q = Result.ok (r, rest)) :
    error.Diagnostic.attach_loop0 i provs idx = Result.ok r ∧ ImporterFlatOK src r.1 := by
  rw [Twin.Body.Kernel.error.Diagnostic.attach_loop0.eq_body] at run
  let spec (_ : Unit) (p : error.Importer × alloc.vec.Vec declaration.Signature × Usize)
      (start : Cursor pureSignature) (res : error.Importer × alloc.vec.Vec declaration.Signature × Usize)
      (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ImporterFlatOK src p.1 → AllReplies (LegalReply pureClosures own) start →
        error.Diagnostic.attach_loop0 p.1 p.2.1 p.2.2 = Result.ok res ∧ ImporterFlatOK src res.1)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (i, provs, idx) q r rest run).2 hi legal
  intro _ ⟨imp, provs, idx⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hi legal
  dsimp only at run ⊢
  rw [error.Diagnostic.attach_loop0.eq_def]
  by_cases hlt : idx < provs.len
  · rw [ite_eq_left hlt]
    replace run := (evalWith_dite_pos hlt).symm.trans run
    obtain ⟨s0, hs0, run⟩ := bind_lift_ok run
    rw [hs0, bind_ok]
    obtain ⟨⟨ty', imp'⟩, mid, eRun, run⟩ := bind_body_ok run
    obtain ⟨eSrc, hi'⟩ := importer_expr_flat_src hs hsl hi legal eRun
    rw [eSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre⟩ := body_prefix _ _ eRun
    obtain ⟨⟨s1, back⟩, hs1, run⟩ := bind_lift_ok run
    rw [hs1, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨idx', hidx, run⟩ := bind_lift_ok run
    rw [hidx, bind_ok]
    exact (ih () (imp', back { s1 with ty := ty' }, idx') mid value finish
      (MBody.evalWith_call_ok run)).2 hi' (allReplies_suffix (pre ▸ legal))
  · rw [ite_eq_right hlt]
    replace run := (evalWith_dite_neg hlt).symm.trans run
    have fin := (MBody.evalWith_lift_ok run).1
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    exact hi

private theorem attach_closure_call_mut_src
    {ev : env.Environment} {idx : Usize} {r : alloc.sync.Arc Str × env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hn : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut ev idx).eval
      (Twin.Body.Kernel.error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut ev idx).entry q =
        Result.ok (r, rest)) :
    error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut ev idx = Result.ok r ∧
      r.2 = ev := by
  rw [Twin.Body.Kernel.error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut.eq_body] at run
  unfold error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr.call_mut
  obtain ⟨nm, hnm, run⟩ := body_bind_lift_ok run
  rw [hnm, bind_ok]
  change Result.ok ev.names = Result.ok nm at hnm
  cases Result.ok_injective hnm
  obtain ⟨s, _, irun, run⟩ := body_bind_ok run
  have isrc : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names idx = Result.ok s :=
    arena_index_transfer .ArcStr hn.base legal irun
  rw [isrc, bind_ok]
  have fin := (body_lift_ok run).1
  refine ⟨fin, ?_⟩
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  cases Result.ok_injective fin
  rfl

private theorem attach_names_iterToList_src
    {it : core.iter.adapters.map.Map (core.ops.range.Range Usize) error.Diagnostic.attach.closure}
    {acc out : List (alloc.sync.Arc Str)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hn : ArenaWF it.f.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1119723768.LeapRefinement.Host.Twin.Bodies.L019_0 it acc).eval
      (Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1119723768.LeapRefinement.Host.Twin.Bodies.L019_0 it acc).entry q =
        Result.ok (out, rest)) :
    alloc.vec.FromIteratorVec.iterToList
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr)
      it acc = Result.ok out := by
  rw [Twin.Body.Aeneas.Std.alloc.vec.FromIteratorVec.iterToList.i1119723768.LeapRefinement.Host.Twin.Bodies.L019_0.eq_body] at run
  let inst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
    error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr
  let spec (_ : Unit)
      (p : core.iter.adapters.map.Map (core.ops.range.Range Usize) error.Diagnostic.attach.closure × List (alloc.sync.Arc Str))
      (start : Cursor pureSignature) (res : List (alloc.sync.Arc Str)) (finish : Cursor pureSignature) :=
    (∃ used, start = used ++ finish) ∧
      (ArenaWF p.1.f.names → AllReplies (LegalReply pureClosures own) start →
        alloc.vec.FromIteratorVec.iterToList inst p.1 p.2 = Result.ok res)
  apply (Body.mutual_spec (spec := spec) _ ?_ () (it, acc) q out rest run).2 hn legal
  intro _ ⟨it, acc⟩ calls ih start value finish run
  refine ⟨member_prefix (fun j x q w mid c => (ih j x q w mid c).1) _ _ run, ?_⟩
  intro hn legal
  dsimp only at run ⊢
  rw [alloc.vec.FromIteratorVec.iterToList.eq_def]
  obtain ⟨⟨mo, itNext⟩, mid1, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨⟨ro, rng'⟩, hrng, step⟩ := bind_lift_ok step
  have hmap : inst.next it = Result.ok (mo, itNext) ∧ itNext.f = it.f ∧
      AllReplies (LegalReply pureClosures own) mid1 := by
    dsimp only [inst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator]
    unfold core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next StdModel.mapIterator StdModel.mapNext
    dsimp only
    rw [hrng, bind_ok]
    dsimp! (config := {zeta := true, iota := true, proj := true}) only
    cases ro with
    | none =>
      dsimp only at step ⊢
      obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok step
      refine ⟨fin, ?_, legal⟩
      cases Result.ok_injective fin
      rfl
    | some idx =>
      dsimp only at step ⊢
      obtain ⟨⟨y, f'⟩, mid2, crun, done⟩ := bind_body_ok step
      obtain ⟨csrc, hf'⟩ := attach_closure_call_mut_src hn legal crun
      rw [csrc, bind_ok]
      obtain ⟨_, pre⟩ := body_prefix _ _ crun
      obtain ⟨fin, rfl⟩ := MBody.evalWith_lift_ok done
      refine ⟨fin, ?_, allReplies_suffix (pre ▸ legal)⟩
      cases Result.ok_injective fin
      exact hf'
  rw [hmap.1, bind_ok]
  cases mo with
  | none =>
    exact (MBody.evalWith_lift_ok run).1
  | some y =>
    exact (ih () (itNext, y :: acc) mid1 value finish (MBody.evalWith_call_ok run)).2
      (hmap.2.1.symm ▸ hn) hmap.2.2

private theorem diagnostic_attach_flat_src
    {d d' : error.Diagnostic} {t : term.Terms} {ev : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope) (hl : ArenaWF t.u.levels) (hn : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.Diagnostic.attach d t ev).eval
      (Twin.Body.Kernel.error.Diagnostic.attach d t ev).entry q = Result.ok (d', rest)) :
    error.Diagnostic.attach d t ev = Result.ok d' := by
  rw [Twin.Body.Kernel.error.Diagnostic.attach.eq_body] at run
  unfold error.Diagnostic.attach
  by_cases hsome : core.option.Option.is_some d.storage = true
  · rw [ite_eq_left hsome]
    exact (body_lift_ok ((body_dite_pos hsome).symm.trans run)).1
  · rw [ite_eq_right hsome]
    replace run := (body_dite_neg hsome).symm.trans run
    obtain ⟨tNew, _, newRun, run⟩ := body_bind_ok run
    have newSrc := Leap.Host.Transfer.terms_new_src legal newRun
    rw [newSrc, bind_ok]
    obtain ⟨_, pre0⟩ := body_prefix _ _ newRun
    replace legal := allReplies_suffix (pre0 ▸ legal)
    have hNewPhys := terms_new_phys_ok (names := ev.names) newSrc
    have hNewFlat : TermsFlatWF tNew ∧ Layered.Nbe.LevelMapFlatOK tNew.u := by
      refine ⟨⟨hNewPhys.1.store.terms.store, hNewPhys.1.levels.mem⟩, ?_⟩
      intro fm hfm
      dsimp only [alloc.sync.Arc.deref] at hfm
      rw [Layered.Session.terms_new_map_flat newSrc] at hfm
      cases hfm
    obtain ⟨hm, hhm, run⟩ := body_bind_lift_ok run
    obtain ⟨hm1, hhm1, run⟩ := body_bind_lift_ok run
    obtain ⟨ke, hke, run⟩ := body_bind_lift_ok run
    have hhmEq := Result.ok_injective (hhm.symm.trans hhm1)
    subst hhmEq
    rw [hhm, bind_ok, bind_ok, hke, bind_ok]
    obtain ⟨⟨exc1, imp1⟩, _, impRun, run⟩ := body_bind_ok run
    have hi0 : ImporterFlatOK t { source := t, target := tNew, exprs := hm, levels := hm } :=
      ⟨rfl, hNewFlat.1, hNewFlat.2⟩
    obtain ⟨impSrc, hi1⟩ := kernel_exception_import_exprs_flat_src ht hl hi0 legal impRun
    rw [impSrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre1⟩ := body_prefix _ _ impRun
    replace legal := allReplies_suffix (pre1 ▸ legal)
    obtain ⟨provs, hprovs, run⟩ := body_bind_lift_ok run
    rw [hprovs, bind_ok]
    obtain ⟨⟨imp2, provs1, idx1⟩, _, l0Run, run⟩ := body_bind_ok run
    obtain ⟨l0Src, _⟩ := attach_loop0_flat_src ht hl hi1 legal l0Run
    rw [l0Src, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre2⟩ := body_prefix _ _ l0Run
    replace legal := allReplies_suffix (pre2 ▸ legal)
    obtain ⟨leg, hleg, run⟩ := body_bind_lift_ok run
    rw [hleg, bind_ok]
    obtain ⟨⟨pres, leg1⟩, _, presRun, run⟩ := body_bind_ok run
    obtain ⟨_, pre3⟩ := body_prefix _ _ presRun
    refine (substitute_bind (a := (pres, leg1)) (P := fun _ => True) (Q := fun _ => True) ?_ (fun _ => ?_)).1
    · cases hp : d.presentation with
      | Text s =>
        rw [hp] at presRun; dsimp only at presRun ⊢
        exact ⟨(body_lift_ok presRun).1, trivial⟩
      | Application app arg dom aty i1 =>
        rw [hp] at presRun; dsimp only at presRun ⊢
        obtain ⟨y, hy, presRun⟩ := body_bind_lift_ok presRun
        rw [hy, bind_ok]
        obtain ⟨leg2, _, l1Run, presRun⟩ := body_bind_ok presRun
        have l1Src := error.Diagnostic.attach_loop1_src ht.packed.base ht.extra.base
          ht.level_args.base ht.nats.base ht.strs.base legal l1Run
        rw [l1Src, bind_ok]
        exact ⟨(body_lift_ok presRun).1, trivial⟩
    · replace legal := allReplies_suffix (pre3 ▸ legal)
      simp only [Aeneas.Std.uncurry_apply_pair]
      obtain ⟨a, ha, run⟩ := body_bind_lift_ok run
      obtain ⟨len1, hlen1, run⟩ := body_bind_lift_ok run
      obtain ⟨m, hm2, run⟩ := body_bind_lift_ok run
      rw [ha, bind_ok, hlen1, bind_ok]
      change Result.ok { iter := { start := 0#usize, «end» := len1 }, f := ev } = Result.ok m at hm2
      cases Result.ok_injective hm2
      rw [show core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr
        { start := 0#usize, «end» := len1 } ev =
        Result.ok { iter := { start := 0#usize, «end» := len1 }, f := ev } from rfl, bind_ok]
      obtain ⟨v, _, colRun, run⟩ := body_bind_ok run
      have hcol : core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
            error.Diagnostic.attach.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArcStr)
          (core.iter.traits.collect.FromIteratorVec (alloc.sync.Arc Str))
          { iter := { start := 0#usize, «end» := len1 }, f := ev } = Result.ok v := by
        unfold core.iter.traits.iterator.Iterator.collect.default
          core.iter.traits.collect.FromIteratorVec
          alloc.vec.FromIteratorVec.from_iter
          core.iter.traits.collect.IntoIterator.Blanket
          core.iter.traits.collect.IntoIterator.Blanket.into_iter
        dsimp only
        obtain ⟨w, hw, colRun⟩ := body_bind_lift_ok colRun
        change Result.ok { iter := { start := 0#usize, «end» := len1 }, f := ev } = Result.ok w at hw
        cases Result.ok_injective hw
        obtain ⟨xs, _, ilRun, colRun⟩ := body_bind_ok colRun
        have ilSrc := attach_names_iterToList_src hn legal ilRun
        rw [bind_ok, ilSrc, bind_ok]
        exact (body_lift_ok colRun).1
      rw [hcol, bind_ok]
      exact ⟨(body_lift_ok run).1, trivial⟩

/-- Flat-base replay of `error.ErrorDiagnostic.attach`. -/
theorem error_attach_flat_src
    {err err' : error_ast.Error error.Diagnostic} {t : term.Terms} {ev : env.Environment}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope) (hl : ArenaWF t.u.levels) (hn : ArenaWF ev.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.error.ErrorDiagnostic.attach err t ev).eval
      (Twin.Body.Kernel.error.ErrorDiagnostic.attach err t ev).entry q = Result.ok (err', rest)) :
    error.ErrorDiagnostic.attach err t ev = Result.ok err' := by
  rw [Twin.Body.Kernel.error.ErrorDiagnostic.attach.eq_body] at run
  unfold error.ErrorDiagnostic.attach
  obtain ⟨⟨d, back⟩, hd, run⟩ := body_bind_lift_ok run
  rw [hd, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨d', _, aRun, run⟩ := body_bind_ok run
  rw [diagnostic_attach_flat_src ht hl hn legal aRun, bind_ok]
  exact (body_lift_ok run).1

end ErrorAttach

/-! ### 4. Flat-base replay of `check.Checker.is_whnf` and `inductive.unannotated` -/

/-- Flat-base replay of `check.Checker.is_whnf` under `EvalTransferWF`. -/
theorem checker_is_whnf_flat_src
    {ck : check.Checker} {e : U32} {b : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.is_whnf ck e).eval
      (Twin.Body.Kernel.check.Checker.is_whnf ck e).entry q = Result.ok (b, rest)) :
    check.Checker.is_whnf ck e = Result.ok b := by
  rw [Twin.Body.Kernel.check.Checker.is_whnf.eq_body] at run
  unfold check.Checker.is_whnf
  obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
  change Result.ok ck.en.t.scope = Result.ok s at hs
  cases Result.ok_injective hs
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref ck.en.t = Result.ok ck.en.t.scope from rfl, bind_ok]
  obtain ⟨nv, _, vRun, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.view_node_src hwf.storeWF.packed hwf.storeWF.extra legal vRun, bind_ok]
  obtain ⟨_, pre1⟩ := body_prefix _ _ vRun
  replace legal := allReplies_suffix (pre1 ▸ legal)
  cases nv <;> dsimp only at run ⊢
  all_goals try exact (body_lift_ok run).1
  all_goals
    obtain ⟨⟨hd, ar⟩, _, haRun, run⟩ := body_bind_ok run
    rw [term.Terms.head_arity_src hwf.storeWF.packed.base hwf.storeWF.extra.base legal haRun, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, pre2⟩ := body_prefix _ _ haRun
    replace legal := allReplies_suffix (pre2 ▸ legal)
    obtain ⟨s2, hs2, run⟩ := body_bind_lift_ok run
    change Result.ok ck.en.t.scope = Result.ok s2 at hs2
    cases Result.ok_injective hs2
    simp only [bind_ok]
    obtain ⟨nv1, _, v1Run, run⟩ := body_bind_ok run
    rw [scope_backend.Storage.view_node_src hwf.storeWF.packed hwf.storeWF.extra legal v1Run, bind_ok]
    obtain ⟨_, pre3⟩ := body_prefix _ _ v1Run
    replace legal := allReplies_suffix (pre3 ▸ legal)
    cases nv1 <;> dsimp only at run ⊢
    case Const n _ =>
      obtain ⟨s3, hs3, run⟩ := body_bind_lift_ok run
      rw [hs3, bind_ok]
      cases s3 with
      | inr b0 => exact (body_lift_ok run).1
      | inl _ =>
      obtain ⟨hidden, hiddenAt, run⟩ := body_bind_lift_ok run
      rw [hiddenAt, bind_ok]
      obtain ⟨native, nativeAt, run⟩ := body_bind_lift_ok run
      rw [nativeAt, bind_ok]
      cases native with
      | inr _ => exact (body_lift_ok run).1
      | inl _ =>
      obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
      rw [hm, bind_ok]
      obtain ⟨o, _, gRun, run⟩ := body_bind_ok run
      have hm' : env.Environment.impl.decls ck.en.env = Result.ok m := hm
      have hfm : ∀ fm, m.flat = some fm →
          FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
        unfold env.Environment.impl.decls at hm'
        cases Result.ok_injective hm'
        exact hwf.declsFlat
      have gSrc := mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm legal gRun
      rw [gSrc, bind_ok]
      exact (body_lift_ok run).1
    all_goals
      exact (body_lift_ok run).1

private abbrev UnannotatedLoopIn :=
  term.Terms × env.Environment × synthetic.Context × nbe.Store × alloc.vec.Vec U32 ×
  alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) × table.Table nbe.V ×
  table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known × limits.Config × Option Bool ×
  Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
  Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool × Option nbe.Failure ×
  inductive.Gadgets × U32 × inductive.Gadgets × U32

private theorem inductive_unannotated_loop_flat_src
    (t : term.Terms) (e : env.Environment) (c : synthetic.Context) (s : nbe.Store)
    (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V) (v3 : alloc.vec.Vec (Option nbe.V))
    (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool) (b1 : Bool) (n : nbe.Native)
    (o1 : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission)
    (b3 : Bool) (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o2 : Option U32)
    (b4 : Bool) (o3 : Option nbe.Failure) (g : inductive.Gadgets) (ty : U32)
    (gadgets : inductive.Gadgets) (e1 : U32) {out : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1
      i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1).eval
      (Twin.Body.Kernel.inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1
        i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1).entry q = Result.ok (out, rest)) :
    inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1
      i1 i2 i3 b2 a b3 i4 v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 = Result.ok out := by
  rw [Twin.Body.Kernel.inductive.unannotated_loop.eq_body] at run
  let spec (_ : Unit) (p : UnannotatedLoopIn) (start : Cursor pureSignature) (res : U32) (finish : Cursor pureSignature) :=
    let (t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4,
      v4, threshold, region, fps, keys, closures, o2, b4, o3, g, ty, gadgets, e1) := p
    (∃ used, start = used ++ finish) ∧
      (TermStoreWF t.scope → AllReplies (LegalReply pureClosures own) start →
        inductive.unannotated_loop t e c s v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4
          v4 threshold region fps keys closures o2 b4 o3 g ty gadgets e1 = Result.ok res)
  apply (Body.mutual_spec (spec := spec) _ ?_ ()
    (t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2, b4, o3, g, ty, gadgets, e1)
    q out rest run).2 ht legal
  intro _ p calls ih start value finish run
  rcases p with ⟨t, e, c, s, v, v1, v2, t1, t2, v3, i, b, k, cf, o, b1, n, o1, i1, i2, i3, b2, a, b3, i4, v4, threshold, region, fps, keys, closures, o2, b4, o3, g, ty, gadgets, e1⟩
  have consumed := fun j x q w mid c => (ih j x q w mid c).1
  refine ⟨member_prefix consumed _ _ run, ?_⟩
  intro ht legal
  dsimp only at run ⊢
  rw [inductive.unannotated_loop.eq_def]
  obtain ⟨sc, hsc, run⟩ := bind_lift_ok run
  change Result.ok t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
  rw [show term.Terms.Insts.CoreOpsDerefDerefStorage.deref t = Result.ok t.scope from rfl, bind_ok]
  obtain ⟨nv, _, vRun, run⟩ := bind_body_ok run
  rw [scope_backend.Storage.view_node_src ht.packed ht.extra legal vRun, bind_ok]
  obtain ⟨_, pre0⟩ := body_prefix _ _ vRun
  replace legal := allReplies_suffix (pre0 ▸ legal)
  obtain ⟨s2, mid2, step, run⟩ := MBody.evalWith_bind_ok run
  obtain ⟨_, pre2⟩ := member_prefix consumed _ _ step
  have stepLegal := legal
  replace legal := allReplies_suffix (pre2 ▸ legal)
  refine (substitute_bind (a := s2) (P := fun x => ∀ t3, x = Sum.inr t3 → t3.1 = t)
      (Q := fun _ => True) ?_ (fun hs2 => ?_)).1
  · cases nv with
    | App f a1 =>
      dsimp only at step ⊢
      obtain ⟨sc1, hsc1, step⟩ := bind_lift_ok step
      change Result.ok t.scope = Result.ok sc1 at hsc1; cases Result.ok_injective hsc1
      simp only [bind_ok]
      obtain ⟨nv1, _, v1Run, step⟩ := bind_body_ok step
      rw [scope_backend.Storage.view_node_src ht.packed ht.extra stepLegal v1Run, bind_ok]
      obtain ⟨_, pre3⟩ := body_prefix _ _ v1Run
      replace stepLegal := allReplies_suffix (pre3 ▸ stepLegal)
      obtain ⟨s4, _, step4, step⟩ := MBody.evalWith_bind_ok step
      refine (fun {α β : Type} {f : Result α} {g : α → Result β} {a : α} {b : β} {Q : Prop}
          (h1 : f = Result.ok a) (h2 : g a = Result.ok b ∧ Q) =>
          show (Aeneas.Std.bind f g) = Result.ok b ∧ Q by rw [h1, bind_ok]; exact h2)
        (a := s4) ?_ ?_
      · cases nv1 with
        | Const n1 _ =>
          dsimp only at step4 ⊢
          exact (MBody.evalWith_lift_ok step4).1
        | App g1 b5 =>
          dsimp only at step4 ⊢
          obtain ⟨sc2, hsc2, step4⟩ := bind_lift_ok step4
          change Result.ok t.scope = Result.ok sc2 at hsc2; cases Result.ok_injective hsc2
          obtain ⟨nv2, _, v2Run, step4⟩ := bind_body_ok step4
          rw [scope_backend.Storage.view_node_src ht.packed ht.extra stepLegal v2Run, bind_ok]
          exact (MBody.evalWith_lift_ok step4).1
        | _ =>
          dsimp only at step4 ⊢
          exact (MBody.evalWith_lift_ok step4).1
      · have fin := (MBody.evalWith_lift_ok step).1
        refine ⟨fin, fun t3 h3 => ?_⟩
        subst h3
        obtain ⟨s5, hs5, hfin⟩ := bind_eq_ok fin
        cases s5 with
        | inl _ => cases Result.ok_injective hfin
        | inr p5 =>
          cases Result.ok_injective hfin
          cases s4 with
          | inl p4 => cases Result.ok_injective hs5; rfl
          | inr _ => cases Result.ok_injective hs5
    | _ =>
      dsimp only at step ⊢
      have fin := (MBody.evalWith_lift_ok step).1
      exact ⟨fin, fun t3 h3 => by subst h3; cases Result.ok_injective fin⟩
  · cases s2 with
    | inl _ => exact ⟨(MBody.evalWith_lift_ok run).1, trivial⟩
    | inr t3 =>
      exact ⟨(ih () t3 mid2 value finish (MBody.evalWith_call_ok run)).2 ((hs2 t3 rfl).symm ▸ ht) legal, trivial⟩

/-- Flat-base replay of `inductive.unannotated` under `EvalTransferWF`. -/
theorem inductive_unannotated_flat_src
    {ck : check.Checker} {ty : U32} {r : U32 × check.Checker}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hwf : EvalTransferWF ck.en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.unannotated ck ty).eval
      (Twin.Body.Kernel.inductive.unannotated ck ty).entry q = Result.ok (r, rest)) :
    inductive.unannotated ck ty = Result.ok r ∧ r.2.en = ck.en := by
  rw [Twin.Body.Kernel.inductive.unannotated.eq_body] at run
  unfold inductive.unannotated
  obtain ⟨⟨g, gadgets⟩, _, gRun, run⟩ := body_bind_ok run
  obtain ⟨_, pre⟩ := body_prefix _ _ gRun
  obtain ⟨eOut, _, lRun, run⟩ := body_bind_ok run
  have hl := inductive_unannotated_loop_flat_src _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hwf.storeWF (allReplies_suffix (pre ▸ legal)) lRun
  have fin := (body_lift_ok run).1
  cases hck : ck.gadgets with
  | some g1 =>
    rw [hck] at gRun; dsimp only at gRun ⊢
    have hg := (body_lift_ok gRun).1
    erw [hg, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [hl, bind_ok]
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    rfl
  | none =>
    rw [hck] at gRun; dsimp only at gRun ⊢
    obtain ⟨g1, _, fRun, gRun⟩ := body_bind_ok gRun
    have hf := inductive.Gadgets.find_src hwf.storeWF.packed hwf.storeWF.extra hwf.termLevelsWF hwf.declsFlat hwf.nameMapFlat legal fRun
    erw [hf, bind_ok]
    have hg := (body_lift_ok gRun).1
    erw [hg, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    erw [hl, bind_ok]
    refine ⟨fin, ?_⟩
    cases Result.ok_injective fin
    rfl

end Layered.Stateful.EvalPollSim

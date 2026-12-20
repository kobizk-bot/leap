import Layered.Check.EnvTransaction
import Layered.Check.InputBuilders
import Layered.Check.NativeMatches
import Layered.Check.TermArenasEq
import Layered.Check.FlushBinds
import Layered.Terms.Rewind
import Layered.Stateful.Phys

/-!
# Input Transactions (`parse/transaction.rs`)

`Terms::rewind` (`term.rs:181-191`) to the mark of an earlier `Terms` whose arenas are prefixes of
the current ones gives back exactly those arenas, with the free-name cache restricted to them and
the other caches emptied, so the term-store invariants of the earlier `Terms` hold again.
`Input::checkpoint`, `Input::commit_checkpoint` and `Input::rollback` are described by their frames:
the flush, the terms' freeze and mark, the environment's and the module views' transaction calls. A
rollback with no batch in flight gives back the checkpoint input's static world and invariants.

The checkpoint identities come from `CHECKPOINTS` and `next_checkpoint`, which the extraction turns
into closed pure externals (`generated/Kernel/FunsExternal.lean`). In the extracted model two
`checkpoint()` calls therefore draw the same owner, and `owns_checkpoint` cannot tell an outer
checkpoint's token from an inner one's. A law asking for distinct identities would contradict this
model, since `next_checkpoint` is a pure function of a constant. The theorems here take the token a caller
passes as given and claim nothing about rejecting stale tokens: that needs an extraction in which the
checkpoint counter is state.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check


private theorem arenaReads_of_vals {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a b : verified_arena.Arena α} (hwa : ArenaWF a) (hwb : ArenaWF b)
    (hv : arenaVals b = arenaVals a) : Layered.Stateful.ArenaReads a b := by
  refine ⟨fun _ => hwb, funext fun k => ?_, ?_⟩
  · rw [arenaCell_eq_vals hwb, arenaCell_eq_vals hwa, hv]
  · rw [← arenaVals_length hwb, ← arenaVals_length hwa, hv]

/-- `Terms::rewind` to the checkpoint of a `Terms` whose arenas are prefixes of the current ones restores
its arenas and its term-store invariants, with emptied instantiation memos. -/
theorem terms_rewind_restores {t0 t t' : term.Terms} {cp : term.TermsCheckpoint}
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (hpre : TermsPrefix t0 t) (hbl : t.scope.base_len.val ≤ termLen t0.scope)
    (hcp : term.Terms.checkpoint t0 = Result.ok cp)
    (h : term.Terms.rewind t cp = Result.ok t') :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasEq t'.scope t0.scope ∧ arenaVals t'.u.levels = arenaVals t0.u.levels := by
  have hw0 := hok0.terms.store
  unfold term.Terms.checkpoint at hcp
  obtain ⟨sc, hsc, hcp⟩ := bind_eq_ok hcp
  obtain ⟨il, hil, hcp⟩ := bind_eq_ok hcp
  cases Result.ok_injective hcp
  unfold scope_backend.Storage.checkpoint at hsc
  obtain ⟨i0, hi0, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i1, hi1, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i2, hi2, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i3, hi3, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i4, hi4, hsc⟩ := bind_eq_ok hsc
  obtain ⟨i5, hi5, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  unfold term.Terms.rewind at h
  obtain ⟨t1, ht1, hc1⟩ := bind_eq_ok h
  obtain ⟨u', hu', hc2⟩ := bind_eq_ok hc1
  cases Result.ok_injective hc2
  unfold term.Terms.rewind_nodes at ht1
  obtain ⟨hm, hhm, ht1⟩ := bind_eq_ok ht1
  obtain ⟨vp, -, ht1⟩ := bind_eq_ok ht1
  obtain ⟨vl, hvl, ht1⟩ := bind_eq_ok ht1
  obtain ⟨⟨b, s'⟩, hs', ht2⟩ := bind_eq_ok ht1
  obtain ⟨uMb, hmb, ht3⟩ := bind_eq_ok ht2
  cases uMb
  have hbt : b = true := by
    cases b
    · simp [massert] at hmb
    · rfl
  subst hbt
  cases Result.ok_injective ht3
  unfold term.Universes.rewind at hu'
  obtain ⟨⟨bl, al, im⟩, hlr, hu1⟩ := bind_eq_ok hu'
  obtain ⟨uMl, hml, hu2⟩ := bind_eq_ok hu1
  cases uMl
  have hblt : bl = true := by
    cases bl
    · simp [massert] at hml
    · rfl
  subst hblt
  cases Result.ok_injective hu2
  unfold verified_level_store.rewind at hlr
  obtain ⟨⟨o, src1⟩, hdr, hlr⟩ := bind_eq_ok hlr
  rcases o with _ | removed
  · cases (Prod.mk.inj (Result.ok_injective hlr)).1
  obtain ⟨_, _, hlr⟩ := bind_eq_ok hlr
  obtain ⟨-, hq⟩ := Prod.mk.inj (Result.ok_injective hlr)
  obtain ⟨hsrc, -⟩ := Prod.mk.inj hq
  subst hsrc
  obtain ⟨hwL', hvL'⟩ := Layered.Terms.arena_drain_vals hlw.mem hdr
  have hilv : il.val = (arenaVals t0.u.levels).length := by
    rw [arena_len_of_bounded hlw0.mem.bounded hil, arenaVals_length hlw0.mem]
  have hvEq : arenaVals src1 = arenaVals t0.u.levels := by
    rw [hvL', hilv]
    obtain ⟨suf, hsuf⟩ := hpre.levels
    rw [← hsuf, List.take_left]
  have hLr : Layered.Stateful.ArenaReads t0.u.levels src1 :=
    arenaReads_of_vals hlw0.mem hwL' hvEq
  obtain ⟨hst', -, hEq⟩ := Layered.Stateful.storeOK_rewind hok0 hok
    hpre.packed hpre.extra hpre.level_args hpre.wide_masks hpre.nats hpre.strs
    (arena_len_of_bounded hw0.packed.bounded hi0)
    (arena_len_of_bounded hw0.extra.bounded hi1)
    (arena_len_of_bounded hw0.level_args.bounded hi2)
    (arena_len_of_bounded hw0.wide_masks.bounded hi3)
    (arena_len_of_bounded hw0.nats.bounded hi4)
    (arena_len_of_bounded hw0.strs.bounded hi5) hbl hLr hs'
  refine ⟨hst', hlw0.of_same hLr, ⟨[], ?_, fun e r hlk => ?_⟩, hEq, hvEq⟩
  · have hveq : vl = alloc.vec.Vec.new U32 := (Result.ok_injective hvl).symm
    rw [hveq]
    exact .nil
  · rw [← Result.ok_injective hhm] at hlk
    simp [KernelModel.FiniteMap.lookup, KernelModel.FiniteMap.empty] at hlk


theorem arenaVals_eq_of_cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hc : ∀ k, arenaCell b k = arenaCell a k) : arenaVals b = arenaVals a :=
  List.ext_getElem? fun k => by rw [← arenaCell_eq_vals hwb, ← arenaCell_eq_vals hwa, hc]

/-- `Result::map_err` on an `Ok` verdict returns it and leaves the closure's terms untouched. -/
def MapErrOkLaw : Prop :=
  ∀ t, core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 (.Ok ()) t =
    Result.ok (.Ok (), t)

theorem mapErrOkLaw : MapErrOkLaw := fun t => by
  simp [core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1, bind_ok]

theorem settle_batch_loop_empty (b : parse.Batch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (inp : parse.Input) (seen : alloc.vec.Vec Bool)
      (covered : Usize) (coverage : Bool) (earliest panic1 : Option (Usize × (error_ast.Error error.Diagnostic))) out,
      parse.Input.settle_batch_loop iter inp b seen covered coverage earliest panic1 = Result.ok out → iter.val = [] →
        out = (inp, seen, covered, coverage, earliest, panic1) := by
  intro iter inp seen covered coverage earliest panic1 out h hemp
  rw [parse.Input.settle_batch_loop.eq_def] at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next hnext with ⟨rfl, -⟩ | ⟨_, _, hcontra⟩
  · exact (Result.ok_injective h).symm
  · rw [hemp] at hcontra; cases hcontra

/-- `Input::flush` (`parse.rs`) on a drained input keeps its terms, environment, views and transaction. -/
theorem flush_idle
    {inp inp' : parse.Input} (hj : inp.jobs.val = [])
    (h : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
    inp'.t = inp.t ∧ inp'.env = inp.env ∧ inp'.jobs.val = [] ∧
      inp'.views = inp.views ∧ inp'.transaction = inp.transaction ∧ inp'.transaction_failed = false := by
  obtain ⟨htf, bb, sb, -, -, hchk, -⟩ := flush_success_binds h
  unfold parse.Input.check_queued_with_order at hchk
  obtain ⟨b, hb, hchk⟩ := bind_eq_ok hchk
  have hbTrue : b = true := by
    simp only [alloc.vec.Vec.is_empty, hj, List.isEmpty_nil] at hb
    exact (Result.ok_injective hb).symm
  subst hbTrue
  simp only [↓reduceIte] at hchk
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hchk)
  exact ⟨rfl, rfl, hj, rfl, rfl, htf⟩


private theorem terms_freeze_arenas_base {t t' : term.Terms}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels)
    (h : term.Terms.freeze t = Result.ok t') :
    TermArenasEq t'.scope t.scope ∧ arenaVals t'.u.levels = arenaVals t.u.levels ∧
      t'.scope.base_len = t.scope.base_len := by
  unfold term.Terms.freeze at h
  obtain ⟨⟨b, s'⟩, hs, hc1⟩ := bind_eq_ok h
  obtain ⟨uMb, hmb, hc2⟩ := bind_eq_ok hc1
  cases uMb
  have hbt : b = true := by cases b <;> [simp [massert] at hmb; rfl]
  subst hbt
  obtain ⟨u', hu, hc3⟩ := bind_eq_ok hc2
  cases Result.ok_injective hc3
  unfold term.Universes.freeze at hu
  obtain ⟨⟨bl, al⟩, hal, hu1⟩ := bind_eq_ok hu
  obtain ⟨uMl, hml, hu2⟩ := bind_eq_ok hu1
  cases uMl
  have hblt : bl = true := by cases bl <;> [simp [massert] at hml; rfl]
  subst hblt
  obtain ⟨⟨bi, _⟩, -, hu3⟩ := bind_eq_ok hu2
  obtain ⟨uMi, -, hu4⟩ := bind_eq_ok hu3
  cases Result.ok_injective hu4
  obtain ⟨hwL', -, hcL'⟩ := arena_freeze_wf hlw.mem hal
  have hvL : arenaVals al = arenaVals t.u.levels :=
    arenaVals_eq_of_cells hlw.mem hwL' (fun k => congrFun hcL' k)
  unfold scope_backend.Storage.freeze at hs
  obtain ⟨b0, -, hs⟩ := bind_eq_ok hs
  cases b0
  case true => rw [ite_eq_left rfl] at hs; cases (Prod.mk.inj (Result.ok_injective hs)).1
  rw [ite_eq_right Bool.false_ne_true] at hs
  obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
  cases b1
  case true => rw [ite_eq_left rfl] at hs; cases (Prod.mk.inj (Result.ok_injective hs)).1
  rw [ite_eq_right Bool.false_ne_true] at hs
  obtain ⟨b2, -, hs⟩ := bind_eq_ok hs
  cases b2
  case true => rw [ite_eq_left rfl] at hs; cases (Prod.mk.inj (Result.ok_injective hs)).1
  rw [ite_eq_right Bool.false_ne_true] at hs
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  obtain ⟨⟨fb, ft, ftb, hs1Eq⟩, -, -⟩ := Layered.Terms.flush_free_tail_spec hok.terms hs1
  obtain ⟨⟨b3, a⟩, ha0, hs⟩ := bind_eq_ok hs
  simp only [Aeneas.Std.uncurry_apply_pair] at hs
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, th, ok1⟩, hch, hs⟩ := bind_eq_ok hs
  simp only [Aeneas.Std.uncurry_apply_pair] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
  have hfr : verified_arena.Arena.freeze s1.packed = Result.ok (true, a) ∧
      verified_arena.Arena.freeze s1.extra = Result.ok (true, a1) ∧
      verified_arena.Arena.freeze s1.level_args = Result.ok (true, a2) ∧
      verified_arena.Arena.freeze s1.wide_masks = Result.ok (true, a3) ∧
      verified_arena.Arena.freeze s1.nats = Result.ok (true, a4) ∧
      verified_arena.Arena.freeze s1.strs = Result.ok (true, a5) := by
    cases b3
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨b4, a7⟩, h1, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    cases b4
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨b5, a8⟩, h2, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    cases b5
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨b6, a9⟩, h3, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    cases b6
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨b7, a10⟩, h4, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    cases b7
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨b8, a11⟩, h5, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    cases b8
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨b9, a12⟩, -, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    cases b9
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨b10, i⟩, -, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    cases b10
    case false =>
      rw [ite_eq_right Bool.false_ne_true] at hch
      cases (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective hch)).2).2).2).2).2).2).2
    rw [ite_eq_left rfl] at hch
    obtain ⟨⟨ok2, i1⟩, -, hch⟩ := bind_eq_ok hch
    simp only [Aeneas.Std.uncurry_apply_pair] at hch
    have hinj := Result.ok_injective hch
    obtain ⟨e1, hinj⟩ := Prod.mk.inj hinj
    obtain ⟨e2, hinj⟩ := Prod.mk.inj hinj
    obtain ⟨e3, hinj⟩ := Prod.mk.inj hinj
    obtain ⟨e4, hinj⟩ := Prod.mk.inj hinj
    obtain ⟨e5, -⟩ := Prod.mk.inj hinj
    subst e1 e2 e3 e4 e5
    exact ⟨ha0, h1, h2, h3, h4, h5⟩
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hfr
  rw [hs1Eq] at f0 f1 f2 f3 f4 f5
  have hw := hok.terms.store
  obtain ⟨w0, -, c0⟩ := arena_freeze_wf hw.packed f0
  obtain ⟨w1, -, c1⟩ := arena_freeze_wf hw.extra f1
  obtain ⟨w2, -, c2⟩ := arena_freeze_wf hw.level_args f2
  obtain ⟨w3, -, c3⟩ := arena_freeze_wf hw.wide_masks f3
  obtain ⟨w4, -, c4⟩ := arena_freeze_wf hw.nats f4
  obtain ⟨w5, -, c5⟩ := arena_freeze_wf hw.strs f5
  refine ⟨⟨arenaVals_eq_of_cells hw.packed w0 (fun k => congrFun c0 k),
    arenaVals_eq_of_cells hw.extra w1 (fun k => congrFun c1 k),
    arenaVals_eq_of_cells hw.level_args w2 (fun k => congrFun c2 k),
    arenaVals_eq_of_cells hw.wide_masks w3 (fun k => congrFun c3 k),
    arenaVals_eq_of_cells hw.nats w4 (fun k => congrFun c4 k),
    arenaVals_eq_of_cells hw.strs w5 (fun k => congrFun c5 k)⟩, hvL, ?_⟩
  change s1.base_len = t.scope.base_len
  rw [hs1Eq]

private theorem clear_checking_stores_fields {a b : parse.Input}
    (h : parse.transaction.Input.clear_checking_stores a = Result.ok b) :
    b.t = a.t ∧ b.env = a.env ∧ b.views = a.views ∧ b.jobs = a.jobs := by
  unfold parse.transaction.Input.clear_checking_stores at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem forget_fingerprints_fields {a b : parse.Input}
    (h : declaration.identical.Input.forget_fingerprints a = Result.ok b) :
    b.t = a.t ∧ b.env = a.env ∧ b.views = a.views ∧ b.jobs = a.jobs := by
  unfold declaration.identical.Input.forget_fingerprints at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `Input::rollback` (`parse/transaction.rs:579-613`) with no batch in flight, to a checkpoint
whose terms `t0` and environment `e0` the current ones extend, restores `t0`'s arenas and term-store
invariants and an environment that agrees with `e0`, closing the checkpoint. -/
theorem input_rollback_restores {inp inp' : parse.Input}
    {cp : parse.transaction.Checkpoint} {t0 : term.Terms} {e0 : env.Environment}
    {snaps : List env.Environment}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hok0 : StoreOK t0.u.levels t0.scope) (hlw0 : LevelArenaWF t0.u.levels)
    (hpre : TermsPrefix t0 inp.t) (hbl : inp.t.scope.base_len.val ≤ termLen t0.scope)
    (hcp : term.Terms.checkpoint t0 = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hwfN : ArenaWF inp.env.names)
    (hwfK : ArenaWF inp.env.name_keys) (hn : cp.names.val = (arenaVals e0.names).length)
    (hnk : cp.names.val = (arenaVals e0.name_keys).length)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      TermArenasEq inp'.t.scope t0.scope ∧
      arenaVals inp'.t.u.levels = arenaVals t0.u.levels ∧
      EnvJournaled inp'.env snaps ∧ EnvAgrees inp'.env e0 ∧ ArenaWF inp'.env.names ∧
      ArenaWF inp'.env.name_keys ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false ∧
      inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views := by
  unfold parse.transaction.Input.rollback at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hvNil : v.val = [] := by
      have : v = alloc.vec.Vec.new parse.Job := (Result.ok_injective hv).symm
      rw [this]; rfl
    obtain ⟨self1, hccs, h⟩ := bind_eq_ok h
    obtain ⟨ht1, hev1, hvw1, hj1⟩ := clear_checking_stores_fields hccs
    obtain ⟨tf, hfr, h⟩ := bind_eq_ok h
    obtain ⟨t1, hrw, h⟩ := bind_eq_ok h
    obtain ⟨self2, hff, h⟩ := bind_eq_ok h
    obtain ⟨ht2, hev2, hvw2, hj2⟩ := forget_fingerprints_fields hff
    obtain ⟨e, herb, h⟩ := bind_eq_ok h
    iterate 10 obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨mv, hmv, h⟩ := bind_eq_ok h
    obtain ⟨self3, hrc, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hrcf := (refresh_context_progress hrc).1
    have htf : term.Terms.freeze inp.t = Result.ok tf := ht1 ▸ hfr
    obtain ⟨hokf, hlwf, -, -, -, -, -, -, -, -⟩ := terms_freeze_ok hok hlw hinst htf
    obtain ⟨haeqf, hlvalsf, hbasef⟩ := terms_freeze_arenas_base hok hlw htf
    have hpref : TermsPrefix t0 tf :=
      ⟨haeqf.packed ▸ hpre.packed, haeqf.extra ▸ hpre.extra,
       haeqf.level_args ▸ hpre.level_args, haeqf.wide_masks ▸ hpre.wide_masks,
       haeqf.nats ▸ hpre.nats, haeqf.strs ▸ hpre.strs, hlvalsf ▸ hpre.levels⟩
    have hblf : tf.scope.base_len.val ≤ termLen t0.scope := by rw [hbasef]; exact hbl
    obtain ⟨hok1, hlw1, hinst1, haeq1, hlvals1⟩ :=
      terms_rewind_restores hok0 hlw0 hokf hlwf hpref hblf hcp hrw
    have hev2Eq : self2.env = inp.env := hev2.trans hev1
    have ht2Eq : self2.t = t1 := ht2
    have hvw2Eq : self2.views = inp.views := hvw2.trans hvw1
    have hj2Eq : self2.jobs = v := hj2.trans hj1
    obtain ⟨hje, hage, hwfNe, hwfKe, hcce⟩ :=
      env_rollback_journaled (hev2Eq ▸ hj) (hev2Eq ▸ hwfN) (hev2Eq ▸ hwfK) hn hnk herb
    have hst : self3.t = t1 := by rw [hrcf, ht2Eq]
    have hse : self3.env = e := by rw [hrcf]
    have hsv : self3.views = mv := by rw [hrcf]
    have hsj : self3.jobs = v := by rw [hrcf, hj2Eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩
    · simpa [hst] using hok1
    · simpa [hst] using hlw1
    · simpa [hst] using hinst1
    · simpa [hst] using haeq1
    · simpa [hst] using hlvals1
    · simpa [hse] using hje
    · simpa [hse] using hage
    · simpa [hse] using hwfNe
    · simpa [hse] using hwfKe
    · simpa [hse] using hcce
    · simpa [hsj] using hvNil
    · simpa [hst, hse, hsv, hvw2Eq, ht2Eq] using hmv


theorem EnvAgrees.refl (ev : env.Environment) : EnvAgrees ev ev :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem EnvAgrees.symm {ev e : env.Environment} (h : EnvAgrees ev e) : EnvAgrees e ev :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm⟩

theorem EnvAgrees.trans {a b c : env.Environment} (h : EnvAgrees a b) (h' : EnvAgrees b c) : EnvAgrees a c :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  ⟨h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4, h5.trans g5, h6.trans g6, h7.trans g7, h8.trans g8⟩

theorem terms_checkpoint_spec {t : term.Terms} {cp : term.TermsCheckpoint}
    (hn : TermStoreWF t.scope) (hl : ArenaWF t.u.levels)
    (h : term.Terms.checkpoint t = Result.ok cp) :
    cp.storage.packed.val = termLen t.scope ∧ cp.storage.extra.val = arenaLen t.scope.extra ∧
      cp.storage.level_args.val = arenaLen t.scope.level_args ∧
      cp.storage.wide_masks.val = arenaLen t.scope.wide_masks ∧ cp.storage.nats.val = arenaLen t.scope.nats ∧
      cp.storage.strs.val = arenaLen t.scope.strs ∧ cp.levels.val = arenaLen t.u.levels := by
  unfold term.Terms.checkpoint at h
  obtain ⟨sc, hs, h⟩ := bind_eq_ok h
  obtain ⟨levelCount, levels, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.Storage.checkpoint at hs
  obtain ⟨_, packed, hs⟩ := bind_eq_ok hs
  obtain ⟨_, extra, hs⟩ := bind_eq_ok hs
  obtain ⟨_, levelArgs, hs⟩ := bind_eq_ok hs
  obtain ⟨_, wideMasks, hs⟩ := bind_eq_ok hs
  obtain ⟨_, nats, hs⟩ := bind_eq_ok hs
  obtain ⟨_, strs, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  exact ⟨arena_len_of_bounded hn.packed.bounded packed, arena_len_of_bounded hn.extra.bounded extra,
    arena_len_of_bounded hn.level_args.bounded levelArgs, arena_len_of_bounded hn.wide_masks.bounded wideMasks,
    arena_len_of_bounded hn.nats.bounded nats, arena_len_of_bounded hn.strs.bounded strs,
    arena_len_of_bounded hl.bounded levels⟩

/-! ### Module views across transactions -/

/-- Clearing local view maps writes only those maps and the view generation. -/
theorem clear_view_fields {before after : parse.views.ModuleViews}
    (call : before.clear_view = Result.ok after) :
    after = { before with «local» := after.local, minted := after.minted, generation := after.generation } := by
  unfold parse.views.ModuleViews.clear_view at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    rfl
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · iterate 4 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      rfl

/-- Clearing local view maps retains the active view. -/
theorem clear_view_current {v v' : parse.views.ModuleViews}
    (call : v.clear_view = Result.ok v') : v'.current = v.current := by
  have current := congrArg parse.views.ModuleViews.current (clear_view_fields call)
  exact current

/-- `ModuleViews::begin` keeps the current view and records it in the mark. -/
theorem views_begin_current {v v' : parse.views.ModuleViews} {mk : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.begin v = Result.ok (mk, v')) : mk.current = v.current ∧ v'.current = v.current := by
  unfold parse.views.ModuleViews.begin at h
  simp only [lift, bind_ok] at h
  iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-- `ModuleViews::commit` outside a view stays outside one. -/
theorem views_commit_current {v v' : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (h : parse.views.ModuleViews.commit v mark = Result.ok v') (hv : v.current = none) : v'.current = none := by
  unfold parse.views.ModuleViews.commit at h
  iterate 6 obtain ⟨_, -, h⟩ := bind_eq_ok h
  have hs : core.option.Option.is_some v.current = false := by rw [hv]; rfl
  by_cases hc : core.option.Option.is_none mark.current = true
  · simp only [hc, hs, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hv
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact hv

/-- A commit to a mark taken outside a view leaves no current view. -/
theorem views_commit_mark_inactive {v v' : parse.views.ModuleViews} {mark : parse.views.ViewsMark}
    (commit : parse.views.ModuleViews.commit v mark = Result.ok v')
    (inactive : mark.current = none) : v'.current = none := by
  cases current : v.current with
  | none => exact views_commit_current commit current
  | some _ =>
    unfold parse.views.ModuleViews.commit at commit
    iterate 6 obtain ⟨_, _, commit⟩ := bind_eq_ok commit
    simp only [inactive, current, core.option.Option.is_none, core.option.Option.is_some,
      Option.isNone_none, Option.isSome_some, ↓reduceIte] at commit
    iterate 2 obtain ⟨_, _, commit⟩ := bind_eq_ok commit
    exact clear_view_current commit



/-- Allocation records the observed owner, the settled input's enclosing
transaction and the marks at the journal begins. -/
theorem checkpoint_after_flush_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    {owner : Option U64}
    (h : parse.transaction.Input.checkpoint_after_flush inp owner = Result.ok (.Ok cp, inp')) :
    owner = some cp.owner ∧ term.Terms.freeze inp.t = Result.ok inp'.t ∧
      env.Environment.begin_transaction inp.env = Result.ok (.Ok cp.names, inp'.env) ∧
      term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
      parse.views.ModuleViews.begin inp.views = Result.ok (cp.views, inp'.views) ∧
      cp.parent = inp.transaction ∧ inp'.transaction = some cp.owner ∧
      inp'.transaction_failed = inp.transaction_failed ∧ inp'.jobs = inp.jobs := by
  unfold parse.transaction.Input.checkpoint_after_flush at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | Err e =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok val =>
    have hown : owner = some val := by
      cases owner with
      | none => simp [core.option.Option.ok_or] at hr
      | some w =>
        simp [core.option.Option.ok_or] at hr
        exact congrArg some hr
    obtain ⟨t, hfr, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, e⟩, hbeg, h⟩ := bind_eq_ok h
    cases r1 with
    | Err e1 => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok val1 =>
      obtain ⟨im, -, h⟩ := bind_eq_ok h
      obtain ⟨im1, -, h⟩ := bind_eq_ok h
      obtain ⟨im2, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨views, mv⟩, hvb, h⟩ := bind_eq_ok h
      obtain ⟨⟨parent, o⟩, hrep, h⟩ := bind_eq_ok h
      obtain ⟨tc, htc, h⟩ := bind_eq_ok h
      obtain ⟨i, -, h⟩ := bind_eq_ok h
      have hrep' : parent = inp.transaction ∧ o = some val := by
        simp [core.option.Option.replace] at hrep
        exact ⟨hrep.1.symm, hrep.2.symm⟩
      obtain ⟨hcp, hinp'⟩ := Prod.mk.inj (Result.ok_injective h)
      cases core.result.Result.Ok.inj hcp
      cases hinp'
      exact ⟨hown, hfr, hbeg, htc, hvb, hrep'.1, hrep'.2, rfl, rfl⟩

/-- `Input::checkpoint` (`parse/transaction.rs:508-533`) flushes, freezes the terms, begins the
environment's transaction and the module views' journal, and records the terms' mark, the name-arena
length and the enclosing transaction. -/
theorem input_checkpoint_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.checkpoint inp = Result.ok (.Ok cp, inp')) :
    ∃ inp1, parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      term.Terms.freeze inp1.t = Result.ok inp'.t ∧
      env.Environment.begin_transaction inp1.env = Result.ok (.Ok cp.names, inp'.env) ∧
      term.Terms.checkpoint inp'.t = Result.ok cp.terms ∧
      parse.views.ModuleViews.begin inp1.views = Result.ok (cp.views, inp'.views) ∧
      cp.parent = inp1.transaction ∧ inp'.transaction = some cp.owner ∧
      inp'.transaction_failed = inp1.transaction_failed ∧ inp'.jobs = inp1.jobs := by
  unfold parse.transaction.Input.checkpoint at h
  obtain ⟨⟨r, inp1⟩, hfl, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨o, -, h⟩ := bind_eq_ok h
    obtain ⟨-, hfr, hbeg, htc, hvb, hpar, htr, htf, hj⟩ := checkpoint_after_flush_frame h
    exact ⟨inp1, hfl, hfr, hbeg, htc, hvb, hpar, htr, htf, hj⟩

private theorem clear_dependencies_fields {a b : parse.Input}
    (h : parse.Input.clear_dependencies a = Result.ok b) :
    b.t = a.t ∧ b.env = a.env ∧ b.views = a.views ∧ b.jobs = a.jobs := by
  unfold parse.Input.clear_dependencies at h
  iterate 2 obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Remembering whether a closed view had a mask only reads the input. -/
theorem commitVisibility {s t : parse.Input} {closes hadMask : Bool}
    (h : (if closes then Result.ok (s, core.option.Option.is_some s.views.current_opaque)
          else Result.ok (s, false)) = .ok (t, hadMask)) : s = t := by
  split at h <;> exact (Prod.mk.inj (Result.ok_injective h)).1

/-- The outermost commit releases the visibility journal. Nested checkpoints retain
the journal for their parent. -/
def finishViewCommit (mv : parse.views.ModuleViews) (parent : Option U64) : parse.views.ModuleViews :=
  { mv with unexposed_undo := if parent.isNone then alloc.vec.Vec.new U32 else mv.unexposed_undo }

/-- `Input::commit_checkpoint` (`parse/transaction.rs:546-571`) flushes, restores the partial
definitions exactly when it closes a module, commits the environment's transaction and the module
views' journal, and reopens the enclosing transaction. -/
theorem input_commit_frame {inp inp' : parse.Input} {cp : parse.transaction.Checkpoint}
    (h : parse.transaction.Input.commit_checkpoint inp cp = Result.ok (.Ok (), inp')) :
    ∃ (inp1 inp2 : parse.Input) (closes : Bool), parse.Input.flush inp = Result.ok (.Ok (), inp1) ∧
      (closes = true ↔ core.option.Option.is_none cp.views.current = true ∧ inp.views.current.isSome = true) ∧
      (closes = true → parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2) ∧
      (closes = false → inp2 = inp1) ∧
      env.Environment.commit_transaction inp2.env = Result.ok inp'.env ∧
      (∃ mv, parse.views.ModuleViews.commit inp2.views cp.views = Result.ok mv ∧
        inp'.views = finishViewCommit mv cp.parent) ∧
      inp'.t = inp2.t ∧ inp'.jobs = inp2.jobs ∧ inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  unfold parse.transaction.Input.commit_checkpoint at h
  obtain ⟨r, -, h⟩ := bind_eq_ok h
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    obtain ⟨closes, hcl, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, _⟩, vis, h⟩ := bind_eq_ok h
    cases commitVisibility vis
    have hclIff : closes = true ↔ core.option.Option.is_none cp.views.current = true ∧ inp.views.current.isSome = true := by
      cases hb : core.option.Option.is_none cp.views.current with
      | true =>
        simp only [hb, ↓reduceIte, parse.views.Input.in_module] at hcl
        cases Result.ok_injective hcl
        simp [core.option.Option.is_some]
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcl
        cases Result.ok_injective hcl
        simp
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr p =>
      cases Result.ok_injective h
      split at hs
      · obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
        split at hs
        · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
          cases (Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs))).1
        · cases Result.ok_injective hs
      · cases Result.ok_injective hs
    | inl u =>
      cases u
      obtain ⟨⟨r1, inp1⟩, hfl, h⟩ := bind_eq_ok h
      cases r1 with
      | Err e1 => cases (Prod.mk.inj (Result.ok_injective h)).1
      | Ok u =>
        cases u
        obtain ⟨inp2, hrest, h⟩ := bind_eq_ok h
        have hrestTrue : closes = true → parse.views.Input.restore_partial_definitions inp1 = Result.ok inp2 := by
          intro hc; rw [hc] at hrest; simpa only [↓reduceIte] using hrest
        have hrestFalse : closes = false → inp2 = inp1 := by
          intro hc; rw [hc] at hrest; simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          exact (Result.ok_injective hrest).symm
        obtain ⟨e, he, h⟩ := bind_eq_ok h
        obtain ⟨im, -, h⟩ := bind_eq_ok h
        obtain ⟨im1, -, h⟩ := bind_eq_ok h
        obtain ⟨im2, -, h⟩ := bind_eq_ok h
        obtain ⟨mv, hmv, h⟩ := bind_eq_ok h
        obtain ⟨inp3, hinp3, h⟩ := bind_eq_ok h
        have h3 : inp3.t = inp2.t ∧ inp3.env = e ∧ inp3.views = mv ∧ inp3.jobs = inp2.jobs := by
          split at hinp3
          · obtain ⟨inp4, hcd, hrc⟩ := bind_eq_ok hinp3
            have hrf := (refresh_context_progress hrc).1
            obtain ⟨h4t, h4e, h4v, h4j⟩ := clear_dependencies_fields hcd
            exact ⟨by rw [hrf]; exact h4t, by rw [hrf]; exact h4e, by rw [hrf]; exact h4v, by rw [hrf]; exact h4j⟩
          · cases Result.ok_injective hinp3
            exact ⟨rfl, rfl, rfl, rfl⟩
        have hfin : inp'.t = inp3.t ∧ inp'.env = inp3.env ∧ inp'.views = finishViewCommit inp3.views cp.parent ∧
            inp'.jobs = inp3.jobs ∧
            inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
          dsimp only at h
          cases parent : cp.parent with
          | none =>
            simp only [parent, core.option.Option.is_none, Option.isNone_none, ↓reduceIte,
              parse.views.ModuleViews.clear_unexposed_undo, alloc.vec.Vec.clear, bind_ok] at h
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some owner =>
            simp only [parent, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨inp1, inp2, closes, hfl, hclIff, hrestTrue, hrestFalse,
          hfin.2.1 ▸ h3.2.1 ▸ he, ⟨mv, hmv, hfin.2.2.1.trans (congrArg (finishViewCommit · cp.parent) h3.2.2.1)⟩,
          hfin.1.trans h3.1, hfin.2.2.2.1.trans h3.2.2.2, hfin.2.2.2.2.1, hfin.2.2.2.2.2⟩


/-! ### Agreeing inputs read the same world -/

private theorem try_get_eq_ok_arenaCell {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a : verified_arena.Arena α} (hw : ArenaWF a) (i : Usize) :
    verified_arena.Arena.try_get Leap.EndStatement.ArenaRecord.record a i = Result.ok (arenaCell a i.val) := by
  by_cases hlt : i.val < arenaLen a
  · obtain ⟨x, hx⟩ := hw.cells i.val hlt
    rw [hx]
    have himax : i.val ≤ Usize.max := by scalar_tac
    have hltBits : i.val < 2 ^ UScalarTy.Usize.numBits := by
      have : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
        simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
        have : 0 < 2 ^ System.Platform.numBits := by positivity
        omega
      omega
    have hof : Usize.ofNatCore i.val hltBits = i := UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq hltBits)
    unfold arenaCell at hx
    simp only [himax, ↓reduceDIte] at hx
    split at hx
    · next hex =>
      rw [← hof]
      have hspec := Classical.choose_spec hex
      rwa [hx] at hspec
    · cases hx
  · have hge : arenaLen a ≤ i.val := Nat.le_of_not_lt hlt
    rw [hw.past i.val hge]
    have hm : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    have hlenA : arenaLen a = a.base.len.val + a.tail.val.length := rfl
    have hvl := hw.base.valuesLe
    have hsub : ∀ n : Usize, n.val ≤ i.val →
        (core.num.Usize.wrapping_sub i n).val = i.val - n.val := by
      intro n hn
      have hi' : i.val ≤ Usize.max := by scalar_tac
      have hn' : n.val ≤ Usize.max := by scalar_tac
      rw [core.num.Usize.wrapping_sub_val_eq,
        show i.val + (UScalar.size .Usize - n.val) = (i.val - n.val) + UScalar.size .Usize by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    unfold verified_arena.Arena.try_get storage.Base.get_with_tail
    simp only [alloc.sync.Arc.deref, lift, bind_ok, Leap.Refinement.Models.slice_get_usize_spec,
      alloc.vec.Vec.deref, Slice.from_val,
      List.getElem?_eq_none (show a.base.values.val.length ≤ i.val by omega),
      hsub a.base.len (by omega),
      List.getElem?_eq_none (show a.tail.val.length ≤ i.val - a.base.len.val by omega)]
    unfold storage.Base.get_packed
    cases hf : a.base.flat with
    | none => simp [core.option.Option.as_ref]
    | some fl =>
      obtain ⟨-, hsl, htl, -⟩ := hw.base.flatOK fl hf
      have hgeFl : fl.sealed_len ≤ i := by rw [UScalar.le_equiv]; omega
      simp only [core.option.Option.as_ref, bind_ok, ge_iff_le, hgeFl, ↓reduceIte, lift,
        alloc.vec.Vec.deref, Slice.from_val, Leap.Refinement.Models.slice_get_usize_spec]
      have hw2 : (Usize.wrapping_sub i fl.sealed_len).val = i.val - fl.sealed_len.val :=
        hsub fl.sealed_len (by omega)
      rw [List.getElem?_eq_none (by omega)]

theorem arenaCell_agree {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hv : arenaVals b = arenaVals a) : arenaCell b = arenaCell a :=
  funext fun k => by rw [arenaCell_eq_vals hwb, arenaCell_eq_vals hwa, hv]

theorem arena_index_agree {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hv : arenaVals b = arenaVals a) (i : Usize) :
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record b i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record a i := by
  have hb := try_get_eq_ok_arenaCell hwb i
  have ha := try_get_eq_ok_arenaCell hwa i
  unfold verified_arena.Arena.try_get at hb ha
  unfold verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index verified_arena.Arena.get
  simp only [alloc.sync.Arc.deref, lift, bind_ok] at hb ha ⊢
  rw [hb, ha, arenaCell_agree hwa hwb hv]

theorem arenaLen_agree {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hwa : ArenaWF a)
    (hwb : ArenaWF b) (hv : arenaVals b = arenaVals a) : arenaLen b = arenaLen a := by
  rw [← arenaVals_length hwb, ← arenaVals_length hwa, hv]

theorem lookupDeclInMap_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (n : U32) :
    lookupDeclInMap ev'.decls n = lookupDeclInMap ev.decls n :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket U32) (fun _ => rfl) lawfulEq_u32
    (congrArg Prod.fst hE.1) hE.2.1 n

theorem nameGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (q : Str) :
    nameGet ev' q = nameGet ev q :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.BorrowArc Str) (fun _ => rfl) lawfulEq_str
    (congrArg Prod.fst hE.2.2.1) hE.2.2.2.1 q

theorem internGet_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (k : env.NameKey) :
    internGet ev' k = internGet ev k :=
  map_get_snap _ _ _ _ _ _ (B := core.borrow.Borrow.Blanket env.NameKey) (fun _ => rfl) lawfulEq_nameKey
    (congrArg Prod.fst hE.2.2.2.2.1) hE.2.2.2.2.2.1 k

theorem resolve_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev) (ctx : synthetic.Context) (text : Str) :
    synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  have := nameGet_agree hE text
  unfold nameGet at this
  unfold synthetic.resolve
  simp only [env.Environment.impl.name_map, bind_ok]
  rw [this]

/-- Agreeing environments have the same rows when the second has no checking cache or the first's. -/
theorem EnvRows.agree {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (h : EnvRows ev rows)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache) :
    EnvRows ev' rows where
  map n := by rw [lookupDeclInMap_agree hE]; exact h.map n
  names := h.names
  dense c ds e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.dense c ds (hc ▸ e)
  metaAbsent c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaAbsent c ms (hc ▸ e)
  metaClass c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaClass c ms (hc ▸ e)
  metaNonrec c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaNonrec c ms (hc ▸ e)
  metaPresent c ms e := by
    rcases hc with hc | hc
    · rw [hc] at e; cases e
    · exact h.metaPresent c ms (hc ▸ e)

/-- The environment invariant holds again over agreeing terms and an agreeing environment that has no
checking cache or the same one. -/
theorem EnvOK.agree {t t' : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context}
    {rows : U32 → Option env.Decl} (h : EnvOK t ev ctx rows)
    (hcN : termCell t'.scope = termCell t.scope) (hlL : arenaLen t'.u.levels = arenaLen t.u.levels)
    (hE : EnvAgrees ev' ev) (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache)
    (hwN' : ArenaWF ev'.names) : EnvOK t' ev' ctx rows where
  table := h.table.agree hE hc
  tyClosed n d hd := by unfold TermClosed; rw [hcN]; exact h.tyClosed n d hd
  valueClosed n d v hs hd hk := by unfold ValueClosed; rw [hcN]; exact h.valueClosed n d v hs hd hk
  rhsClosed n d np ni nm nmin rules k ind r hd hk hr := by
    unfold TermClosed; rw [hcN]; exact h.rhsClosed n d np ni nm nmin rules k ind r hd hk hr
  resLevel n d np ni ctors rec refl nst all res idx hd hk := by
    rw [hlL]; exact h.resLevel n d np ni ctors rec refl nst all res idx hd hk
  ctorFields := h.ctorFields
  reservedSafe n d text hd hn ht := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1] at hn
    exact h.reservedSafe n d text hd hn ht
  reservedNamed text n ht hr := by
    rw [arenaCell_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.reservedNamed text n ht (by rw [← resolve_agree hE]; exact hr)
  rowsNamed n d hd := by
    rw [arenaLen_agree h.namesWF hwN' hE.2.2.2.2.2.2.1]
    exact h.rowsNamed n d hd
  namesWF := hwN'
  declsFlat := fun fm hfm => h.declsFlat fm (hE.2.1 ▸ hfm)
  nameMapFlat := fun fm hfm => h.nameMapFlat fm (hE.2.2.2.1 ▸ hfm)
  quotKind := h.quotKind

theorem keyDisplay_agree {ev ev' : env.Environment} (hw : ArenaWF ev.names)
    (hw' : ArenaWF ev'.names) (hv : arenaVals ev'.names = arenaVals ev.names) (k : env.NameKey) :
    keyDisplay ev' k = keyDisplay ev k := by
  have hidx : ∀ i,
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev'.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names i :=
    fun i => arena_index_agree hw hw' hv i
  cases k with
  | Root => rfl
  | Str pre part =>
    unfold keyDisplay env.format_str_display
    by_cases h0 : pre = 0#u32
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, lift, bind_ok, hidx]
  | Num pre i1 =>
    unfold keyDisplay env.format_num_display
    simp only [hidx]

/-- The name tables stay consistent in an agreeing environment. -/
theorem NameTablesOK.agree {ev ev' : env.Environment} (h : NameTablesOK ev) (hE : EnvAgrees ev' ev)
    (hwN' : ArenaWF ev'.names) (hwK' : ArenaWF ev'.name_keys) : NameTablesOK ev' := by
  obtain ⟨hwN, hwK, hlen, hk0, hn0, hname, hintern, hkeys, hdisp⟩ := h
  have hcN := arenaCell_agree hwN hwN' hE.2.2.2.2.2.2.1
  have hcK := arenaCell_agree hwK hwK' hE.2.2.2.2.2.2.2
  refine ⟨hwN', hwK', ?_, ?_, ?_, fun q n hq => ?_, fun k n hk => ?_, fun i k hk => ?_, fun i k hi hk => ?_⟩
  · rw [arenaLen_agree hwN hwN' hE.2.2.2.2.2.2.1, arenaLen_agree hwK hwK' hE.2.2.2.2.2.2.2, hlen]
  · rw [hcK]; exact hk0
  · rw [hcN]; exact hn0
  · rw [nameGet_agree hE] at hq; rw [hcN]; exact hname q n hq
  · rw [internGet_agree hE] at hk; rw [hcK]; exact hintern k n hk
  · rw [hcK] at hk
    obtain ⟨n, hn, hg⟩ := hkeys i k hk
    exact ⟨n, hn, by rw [internGet_agree hE]; exact hg⟩
  · rw [hcK] at hk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi hk
    exact ⟨d, by rw [keyDisplay_agree hwN hwN' hE.2.2.2.2.2.2.1]; exact hd, by rw [hcN]; exact hc⟩

private theorem nativeMatchOfArenaAgreement {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {n : U32}
    (terms : TermArenasExtend t.scope t'.scope)
    (levels : ArenaExtends t.u.levels t'.u.levels)
    (agree : EnvAgrees ev' ev)
    (names : ArenaWF ev.names) (names' : ArenaWF ev'.names)
    (keys : ArenaWF ev.name_keys) (keys' : ArenaWF ev'.name_keys)
    (receipt : NativeMatch t ev ctx n) :
    NativeMatch t' ev' ctx n := by
  apply NativeMatch.mono terms levels ?_ ?_ ?_ ?_ receipt
  · intro i x read
    rwa [arena_index_agree keys keys' agree.2.2.2.2.2.2.2 i]
  · intro i x read
    rwa [arena_index_agree names names' agree.2.2.2.2.2.2.1 i]
  · intro text m read
    rwa [resolve_agree agree ctx text]
  · intro m d read
    rwa [lookupDeclInMap_agree agree m]

private theorem nativeMatchArenaAgreement {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {n : U32}
    (store : TermStoreWF t.scope) (store' : TermStoreWF t'.scope)
    (terms : TermArenasEq t'.scope t.scope)
    (levels : arenaCell t'.u.levels = arenaCell t.u.levels) (agree : EnvAgrees ev' ev)
    (names : ArenaWF ev.names) (names' : ArenaWF ev'.names)
    (keys : ArenaWF ev.name_keys) (keys' : ArenaWF ev'.name_keys) :
    (NativeMatch t' ev' ctx n ↔ NativeMatch t ev ctx n) :=
  ⟨nativeMatchOfArenaAgreement (terms.extends store' store) (fun _ _ read => levels ▸ read)
      agree.symm names' names keys' keys,
    nativeMatchOfArenaAgreement (terms.symm.extends store store') (fun _ _ read => levels.symm ▸ read)
      agree names names' keys keys'⟩




theorem declRead_iff (x : Result (core.result.Result env.Decl (error_ast.Error error.Diagnostic))) (d : env.Decl) :
    (do
      let r ← x
      match r with
      | core.result.Result.Ok val => Result.ok (core.result.Result.Ok (E := nbe.Failure) val)
      | core.result.Result.Err e => do
        let e1 ← nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.«from» e
        Result.ok (core.result.Result.Err (T := env.Decl) e1)) = Result.ok (core.result.Result.Ok d) ↔
      x = Result.ok (.Ok d) := by
  constructor
  · intro h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    cases r with
    | Ok v =>
      cases Result.ok_injective h
      exact hr
    | Err e =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
  · intro h
    rw [h]
    simp only [bind_ok]

theorem bind_ok_of {α β : Type} {x : Result α} {f : α → Result β} {a : α} {y : β}
    (hx : x = Result.ok a) (hf : f a = Result.ok y) : (do let a ← x; f a) = Result.ok y := by
  subst hx
  simpa using hf

/-- `bind_ok_of` with a fact about the intermediate value handed to the continuation. -/
theorem bind_ok_step {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β} {P : α → Prop}
    (read : x = Result.ok a ∧ P a) (rest : P a → f a = Result.ok b) :
    Aeneas.Std.bind x f = Result.ok b :=
  bind_ok_of read.1 (rest read.2)

/-- `bind_ok_step` carrying a fact about the final value as well. -/
theorem bind_ok_path {α β : Type} {x : Result α} {f : α → Result β} {a : α} {b : β}
    {P : α → Prop} {Q : β → Prop}
    (read : x = Result.ok a ∧ P a) (tail : P a → f a = Result.ok b ∧ Q b) :
    Aeneas.Std.bind x f = Result.ok b ∧ Q b :=
  ⟨bind_ok_of read.1 (tail read.2).1, (tail read.2).2⟩

open Classical in
theorem dite_exists_congr {α β : Type} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) (f : α → β) :
    (if h : ∃ a, P a then some (f h.choose) else none) = (if h : ∃ a, Q a then some (f h.choose) else none) := by
  have : P = Q := funext fun a => propext (h a)
  subst this
  rfl

private noncomputable def staticWorldName (ev : env.Environment) (n : U32) : Result Str := do
  let a ← env.Environment.impl.names ev
  let i ← lift (UScalar.cast .Usize n)
  let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
    alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
  Result.ok (alloc.sync.Arc.deref a1)

/-- Equal term and level arena values and an agreeing environment determine the same static world
when the target checking cache is empty or agrees with the source. -/
theorem staticWorld_agree {t t' : term.Terms} {ev ev' : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok : StoreOK t.u.levels t.scope) (hok' : StoreOK t'.u.levels t'.scope)
    (hterms : TermArenasEq t'.scope t.scope)
    (hcL : arenaCell t'.u.levels = arenaCell t.u.levels) (hE : EnvAgrees ev' ev)
    (hc : ev'.checking_cache = none ∨ ev'.checking_cache = ev.checking_cache) (hrows : EnvRows ev rows)
    (hwN : ArenaWF ev.names) (hwN' : ArenaWF ev'.names)
    (hwK : ArenaWF ev.name_keys) (hwK' : ArenaWF ev'.name_keys) :
    staticWorld t' ev' ctx kn = staticWorld t ev ctx kn := by
  classical
  have hcN := hterms.cells_eq hok'.terms.store hok.terms.store
  have getOpt (n : U32) : env.Environment.get_opt ev' n = env.Environment.get_opt ev n :=
    (env_get_opt_rows (hrows.agree hE hc) n).trans (env_get_opt_rows hrows n).symm
  have names (n : U32) : staticWorldName ev' n = staticWorldName ev n := by
    unfold staticWorldName env.Environment.impl.names
    simp only [lift, alloc.sync.Arc.deref, bind_ok]
    let i := UScalar.cast .Usize n
    have read := arena_index_agree hwN hwN' hE.2.2.2.2.2.2.1 i
    change verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev'.names i =
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names i at read
    rw [read]
  have receipt (n : U32) : NativeMatch t' ev' ctx n ↔ NativeMatch t ev ctx n :=
    nativeMatchArenaAgreement hok.terms.store hok'.terms.store hterms hcL hE hwN hwN' hwK hwK'
  unfold staticWorld
  rw [hcN, hcL]
  congr 1
  · funext n
    rw [getOpt n]
  · funext n
    change (if h : ∃ op s, staticWorldName ev' n = .ok s ∧ native.Op.of s = .ok (some op)
      then some h.choose else none) =
      (if h : ∃ op s, staticWorldName ev n = .ok s ∧ native.Op.of s = .ok (some op)
        then some h.choose else none)
    rw [names n]
  · funext n
    apply propext
    change ((∃ op s, staticWorldName ev' n = .ok s ∧ native.Op.of s = .ok (some op)) ∧ _) ↔
      ((∃ op s, staticWorldName ev n = .ok s ∧ native.Op.of s = .ok (some op)) ∧ _)
    rw [names n, receipt n]


private theorem known_new_agree {ev ev' : env.Environment} (hE : EnvAgrees ev' ev)
    (ctx : synthetic.Context) : nbe.Known.new ev' ctx = nbe.Known.new ev ctx := by
  unfold nbe.Known.new synthetic.known
  split
  · unfold nbe.Known.resolved
    have hcall : ∀ s : Str,
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev' s =
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev s := fun s => by
      have h := nameGet_agree hE s
      unfold nameGet at h
      unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
      simp only [env.Environment.impl.name_map, bind_ok]
      rw [h]
    simp only [hcall]
  · rfl

/-- `Input::rollback` with no batch in flight, to the checkpoint taken at `inpC`, gives back `inpC`'s
static world, environment invariant, name tables and term-store invariants, with the checkpoint closed
(`parse/transaction.rs:579-613`). The checkpoint's journal entry `e0` agrees with `inpC`'s environment,
as `env_begin_journaled` gives. -/
theorem input_rollback_world
    {inp inpC inp' : parse.Input} {cp : parse.transaction.Checkpoint} {e0 : env.Environment}
    {snaps : List env.Environment} {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hwfN : ArenaWF inp.env.names) (hwfK : ArenaWF inp.env.name_keys)
    (hokC : StoreOK inpC.t.u.levels inpC.t.scope) (hlwC : LevelArenaWF inpC.t.u.levels)
    (hEC : EnvOK inpC.t inpC.env ctx rows) (hNC : NameTablesOK inpC.env)
    (hCC : inpC.env.checking_cache = none)
    (hpre : TermsPrefix inpC.t inp.t) (hbl : inp.t.scope.base_len.val ≤ termLen inpC.t.scope)
    (hcp : term.Terms.checkpoint inpC.t = Result.ok cp.terms)
    (hj : EnvJournaled inp.env (snaps ++ [e0])) (hag0 : EnvAgrees inpC.env e0)
    (hn : cp.names.val = arenaLen inpC.env.names) (hKC : nbe.Known.new inpC.env ctx = Result.ok kn)
    (h : parse.transaction.Input.rollback inp cp = Result.ok (.Ok (), inp')) :
    staticWorld inp'.t inp'.env ctx kn = staticWorld inpC.t inpC.env ctx kn ∧
      nbe.Known.new inp'.env ctx = Result.ok kn ∧
      TermArenasEq inp'.t.scope inpC.t.scope ∧
      arenaVals inp'.t.u.levels = arenaVals inpC.t.u.levels ∧
      EnvAgrees inp'.env e0 ∧ EnvAgrees inp'.env inpC.env ∧
      inp'.jobs.val = [] ∧
      parse.views.ModuleViews.rollback inp.views inp'.t inp'.env cp.views = Result.ok inp'.views ∧
      EnvOK inp'.t inp'.env ctx rows ∧ NameTablesOK inp'.env ∧
      StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      EnvJournaled inp'.env snaps ∧ inp'.env.checking_cache = none ∧
      inp'.transaction = cp.parent ∧ inp'.transaction_failed = false := by
  have _ := hCC
  have hn0 : cp.names.val = (arenaVals e0.names).length := by
    rw [hn, ← arenaVals_length hNC.1, hag0.2.2.2.2.2.2.1]
  have hnk0 : cp.names.val = (arenaVals e0.name_keys).length := by
    rw [hn, hNC.2.2.1, ← arenaVals_length hNC.2.1, hag0.2.2.2.2.2.2.2]
  obtain ⟨hok', hlw', hinst', haeq', hlvals', hj', hag0', hwfN', hwfK', hcc', htx', htf', hjNil', hvw'⟩ :=
    input_rollback_restores hok hlw hinst hokC hlwC hpre hbl hcp hj hwfN hwfK hn0 hnk0 h
  have hagC : EnvAgrees inp'.env inpC.env := hag0'.trans hag0.symm
  have hcL : arenaCell inp'.t.u.levels = arenaCell inpC.t.u.levels :=
    arenaCell_agree hlwC.mem hlw'.mem hlvals'
  have hlL : arenaLen inp'.t.u.levels = arenaLen inpC.t.u.levels :=
    arenaLen_agree hlwC.mem hlw'.mem hlvals'
  have hcN : termCell inp'.t.scope = termCell inpC.t.scope :=
    haeq'.cells_eq hok'.terms.store hokC.terms.store
  exact ⟨staticWorld_agree hokC hok' haeq' hcL hagC (Or.inl hcc') hEC.table hNC.1 hwfN' hNC.2.1 hwfK',
    (known_new_agree hagC ctx).trans hKC,
    haeq', hlvals', hag0', hagC, hjNil', hvw',
    hEC.agree hcN hlL hagC (Or.inl hcc') hwfN',
    hNC.agree hagC hwfN' hwfK',
    hok', hlw', hinst', hj', hcc', htx', htf'⟩



/-! ### A nested transaction from a fresh input -/

/-- A run of the builder calls `Input::str_name`, `Input::num_name`, `Input::level` and `Input::node`
(`parse.rs`), each node built over well-formed children. -/
inductive BuilderRun : parse.Input → parse.Input → Prop
  | refl (inp : parse.Input) : BuilderRun inp inp
  | strName {inp inp1 inp' : parse.Input} {pre n : U32} {part : Str}
      (h : parse.Input.str_name inp pre part = Result.ok (n, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | numName {inp inp1 inp' : parse.Input} {pre n : U32} {part : num_bigint.biguint.BigUint}
      (h : parse.Input.num_name inp pre part = Result.ok (n, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | level {inp inp1 inp' : parse.Input} {lv : level_ast.Univ} {idx : U32}
      (h : parse.Input.level inp lv = Result.ok (idx, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'
  | node {inp inp1 inp' : parse.Input} {nd : expr_ast.Node} {idx : U32} {raw : RawTerm}
      (hraw : RawOfNode (termCell inp.t.scope) nd raw)
      (h : parse.Input.node inp nd = Result.ok (idx, inp1)) (r : BuilderRun inp1 inp') : BuilderRun inp inp'

private theorem record_new_name_compact_none {ev ev' : env.Environment} {n m : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str} {track : Bool}
    (hc : ev.compact_name_intern = none)
    (hrec : env.Environment.record_new_name ev n key display track = Result.ok (m, ev')) :
    ev'.compact_name_intern = none := by
  unfold env.Environment.record_new_name at hrec
  obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
  obtain ⟨s, hs, hrec⟩ := bind_eq_ok hrec
  cases s with
  | inr p =>
    cases Result.ok_injective hrec
    split at hs
    · cases Result.ok_injective hs
    · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      split at hs
      · cases Result.ok_injective hs
      · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
        cases Sum.inr.inj (Result.ok_injective hs)
        exact hc
  | inl _ =>
    obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
    obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
    obtain ⟨b, -, hrec⟩ := bind_eq_ok hrec
    split at hrec
    · obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
      obtain ⟨b1, -, hrec⟩ := bind_eq_ok hrec
      split at hrec
      · cases Result.ok_injective hrec; exact hc
      · obtain ⟨⟨m1, back⟩, hmut, hrec⟩ := bind_eq_ok hrec
        obtain ⟨m2, -, hrec⟩ := bind_eq_ok hrec
        cases Result.ok_injective hrec
        unfold env.Environment.name_map_mut at hmut
        obtain ⟨⟨_, _⟩, -, hmut⟩ := bind_eq_ok hmut
        simp only [Aeneas.Std.uncurry_apply_pair] at hmut
        obtain ⟨⟨_, _⟩, -, hmut⟩ := bind_eq_ok hmut
        cases Result.ok_injective hmut
        exact hc
    · obtain ⟨⟨o, back⟩, -, hrec⟩ := bind_eq_ok hrec
      cases o with
      | none =>
        obtain ⟨_, -, hrec⟩ := bind_eq_ok hrec
        obtain ⟨b1, -, hrec⟩ := bind_eq_ok hrec
        split at hrec
        · cases Result.ok_injective hrec; exact hc
        · obtain ⟨⟨m1, nback⟩, hmut, hrec⟩ := bind_eq_ok hrec
          obtain ⟨m2, -, hrec⟩ := bind_eq_ok hrec
          cases Result.ok_injective hrec
          unfold env.Environment.name_map_mut at hmut
          obtain ⟨⟨_, _⟩, -, hmut⟩ := bind_eq_ok hmut
          simp only [Aeneas.Std.uncurry_apply_pair] at hmut
          obtain ⟨⟨_, _⟩, -, hmut⟩ := bind_eq_ok hmut
          cases Result.ok_injective hmut
          exact hc
      | some map =>
        obtain ⟨⟨b1, _⟩, -, hrec⟩ := bind_eq_ok hrec
        simp only [Aeneas.Std.uncurry_apply_pair] at hrec
        split at hrec
        · obtain ⟨⟨_, _⟩, -, hrec⟩ := bind_eq_ok hrec
          cases Result.ok_injective hrec; exact hc
        · cases Result.ok_injective hrec; exact hc

private theorem intern_name_compact_none {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} {track : Bool}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    ev'.compact_name_intern = none := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, back⟩, -, h⟩ := bind_eq_ok h
  cases e with
  | Occupied found =>
    cases Result.ok_injective h
    exact hc
  | Vacant entry =>
    obtain ⟨⟨⟨key1, entry1⟩, wkb⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr t =>
      cases Result.ok_injective h
      cases key1 with
      | Root => cases Sum.inr.inj (Result.ok_injective hs); exact hc
      | Str _ _ => obtain ⟨_, -, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
      | Num _ _ => obtain ⟨_, -, hs⟩ := bind_eq_ok hs; cases Result.ok_injective hs
    | inl t =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, ev1⟩, hrec, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact record_new_name_compact_none (by exact hc) hrec

private theorem str_name_compact_none {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.compact_name_intern = none := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, hrun, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in at hrun
  simp only [hc, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hrun
  obtain ⟨_, -, hrun⟩ := bind_eq_ok hrun
  exact intern_name_compact_none rfl hrun

private theorem num_name_compact_none {ev ev' : env.Environment} {pre n : U32}
    {num : num_bigint.biguint.BigUint} (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre num = Result.ok (n, ev')) :
    ev'.compact_name_intern = none := by
  unfold env.Environment.num_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, hrun, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in at hrun
  simp only [hc, core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hrun
  exact intern_name_compact_none rfl hrun

/-- Builder calls keep the term-store, environment and name-table invariants and the environment's
journal, extend the term arenas and change nothing but the terms and the environment. -/
theorem builderRun_inv {rows : U32 → Option env.Decl} {inp inp' : parse.Input} {snaps : List env.Environment}
    (hr : BuilderRun inp inp') (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hnt : NameTablesOK inp.env)
    (hc : inp.env.compact_name_intern = none) (hj : EnvJournaled inp.env snaps) :
    StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
      EnvOK inp'.t inp'.env synthetic.Context.LIVE rows ∧ NameTablesOK inp'.env ∧
      inp'.env.compact_name_intern = none ∧ EnvJournaled inp'.env snaps ∧
      TermsPrefix inp.t inp'.t ∧
      inp' = { inp with t := inp'.t, env := inp'.env } := by
  induction hr with
  | refl inp =>
    exact ⟨hok, hlw, hinst, hE, hnt, hc, hj, TermsPrefix.refl _, rfl⟩
  | strName h rest ih =>
    obtain ⟨hcall, hfr⟩ := str_name_env h
    obtain ⟨_, _, _, _, _, _, hnt1, hE1, _⟩ := input_str_name_sound hnt hc hE h
    have hc1 := str_name_compact_none hc hcall
    have hj1 := str_name_journaled hj hnt.1 hnt.2.1 hcall
    have ht1 : _ = _ := congrArg parse.Input.t hfr
    obtain ⟨hok', hlw', hinst', hE', hnt', hc', hj', hpre', hfr'⟩ :=
      ih (ht1 ▸ hok) (ht1 ▸ hlw) (ht1 ▸ hinst) hE1 hnt1 hc1 hj1
    refine ⟨hok', hlw', hinst', hE', hnt', hc', hj', ht1 ▸ hpre', ?_⟩
    rw [hfr', hfr]
  | numName h rest ih =>
    obtain ⟨hcall, hfr⟩ := num_name_env h
    obtain ⟨_, _, _, _, _, _, hnt1, hE1, _⟩ := input_num_name_sound hnt hc hE h
    have hc1 := num_name_compact_none hc hcall
    have hj1 := num_name_journaled hj hnt.1 hnt.2.1 hcall
    have ht1 : _ = _ := congrArg parse.Input.t hfr
    obtain ⟨hok', hlw', hinst', hE', hnt', hc', hj', hpre', hfr'⟩ :=
      ih (ht1 ▸ hok) (ht1 ▸ hlw) (ht1 ▸ hinst) hE1 hnt1 hc1 hj1
    refine ⟨hok', hlw', hinst', hE', hnt', hc', hj', ht1 ▸ hpre', ?_⟩
    rw [hfr', hfr]
  | level h rest ih =>
    obtain ⟨hfr, htf, hok1, hlw1, hinst1, hlex, -, hE1⟩ := input_level_sound hok hlw hinst hE h
    have hev1 : _ = _ := congrArg parse.Input.env hfr
    have hsc1 : _ = _ := congrArg term.Terms.scope htf
    have hpre1 : TermsPrefix _ _ :=
      ⟨hsc1 ▸ List.prefix_refl _, hsc1 ▸ List.prefix_refl _,
       hsc1 ▸ List.prefix_refl _, hsc1 ▸ List.prefix_refl _,
       hsc1 ▸ List.prefix_refl _, hsc1 ▸ List.prefix_refl _,
       arenaVals_prefix_of_extends hlw.mem hlw1.mem hlex⟩
    obtain ⟨hok', hlw', hinst', hE', hnt', hc', hj', hpre', hfr'⟩ :=
      ih hok1 hlw1 hinst1 hE1 (hev1 ▸ hnt) (hev1 ▸ hc) (hev1 ▸ hj)
    refine ⟨hok', hlw', hinst', hE', hnt', hc', hj', hpre1.trans hpre', ?_⟩
    rw [hfr', hfr]
  | node hraw h rest ih =>
    obtain ⟨hfr, htf, hok1, hlw1, hinst1, htex, -, hE1⟩ := input_node_sound hok hlw hinst hE hraw h
    have hev1 : _ = _ := congrArg parse.Input.env hfr
    have hu1 : _ = _ := congrArg term.Terms.u htf
    have hpre1 : TermsPrefix _ _ :=
      ⟨arenaVals_prefix_of_extends hok.terms.store.packed hok1.terms.store.packed htex.packed,
       arenaVals_prefix_of_extends hok.terms.store.extra hok1.terms.store.extra htex.extra,
       arenaVals_prefix_of_extends hok.terms.store.level_args hok1.terms.store.level_args htex.level_args,
       arenaVals_prefix_of_extends hok.terms.store.wide_masks hok1.terms.store.wide_masks htex.wide_masks,
       arenaVals_prefix_of_extends hok.terms.store.nats hok1.terms.store.nats htex.nats,
       arenaVals_prefix_of_extends hok.terms.store.strs hok1.terms.store.strs htex.strs,
       hu1 ▸ List.prefix_refl _⟩
    obtain ⟨hok', hlw', hinst', hE', hnt', hc', hj', hpre', hfr'⟩ :=
      ih hok1 hlw1 hinst1 hE1 (hev1 ▸ hnt) (hev1 ▸ hc) (hev1 ▸ hj)
    refine ⟨hok', hlw', hinst', hE', hnt', hc', hj', hpre1.trans hpre', ?_⟩
    rw [hfr', hfr]


theorem input_new_env {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (h : parse.Input.new threads = Result.ok inp) : env.Environment.new = Result.ok inp.env := by
  unfold parse.Input.new at h
  obtain ⟨t, -, h1⟩ := bind_eq_ok h
  obtain ⟨e, he, h2⟩ := bind_eq_ok h1
  iterate 16 obtain ⟨_, -, h2⟩ := bind_eq_ok h2
  cases Result.ok_injective h2
  exact he

private theorem env_begin_compact_none {ev ev' : env.Environment} {n : Usize}
    (h : env.Environment.begin_transaction ev = Result.ok (.Ok n, ev')) :
    ev'.compact_name_intern = none := by
  unfold env.Environment.begin_transaction at h
  obtain ⟨u, hm, h⟩ := bind_eq_ok h
  cases u
  have hnone : ev.compact_name_intern = none := by
    cases hci : ev.compact_name_intern with
    | none => rfl
    | some _ => simp [hci, core.option.Option.is_none, massert] at hm
  obtain ⟨b1, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  iterate 10 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact hnone

private theorem env_commit_compact_none {ev ev' : env.Environment}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.commit_transaction ev = Result.ok ev') :
    ev'.compact_name_intern = none := by
  unfold env.Environment.commit_transaction at h
  iterate 9 obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact hc

private theorem input_new_base_len {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {inp : parse.Input} (h : parse.Input.new threads = Result.ok inp) :
    inp.t.scope.base_len = 0#usize := by
  unfold parse.Input.new at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  iterate 17 obtain ⟨_, -, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Terms.new term.Terms.Insts.CoreDefaultDefault.default at ht
  obtain ⟨sc, hsc, ht⟩ := bind_eq_ok ht
  iterate 4 obtain ⟨_, -, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  unfold scope_backend.Storage.Insts.CoreDefaultDefault.default at hsc
  iterate 12 obtain ⟨_, -, hsc⟩ := bind_eq_ok hsc
  cases Result.ok_injective hsc
  rfl

private theorem storage_node_base_len {sc s' : scope_backend.Storage} {node : expr_ast.Node}
    {leaf uh : Bool} {i : U32}
    (h : scope_backend.Storage.node sc node leaf uh = Result.ok (some i, s')) :
    s'.base_len = sc.base_len := by
  unfold scope_backend.Storage.node at h
  split at h
  · exact (Layered.Terms.free_variable_hints h).2
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨hash, -, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        cases Result.ok_injective h
        split at hsm
        · obtain ⟨_, -, hsm⟩ := bind_eq_ok hsm
          obtain ⟨o, -, hsm⟩ := bind_eq_ok hsm
          cases o with
          | none => cases Result.ok_injective hsm
          | some _ => cases Sum.inr.inj (Result.ok_injective hsm); rfl
        · cases Result.ok_injective hsm
      | inl _ =>
        dsimp only at h
        obtain ⟨⟨o, self1⟩, hti, h⟩ := bind_eq_ok h
        have hkh1 := Layered.Terms.try_push_inline_hints hti
        obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
        have htail : ∀ {self2 : scope_backend.Storage} {val : U32},
            self2.base_len = sc.base_len →
            (if uh = true then
              do
              let i1 ← lift (UScalar.cast .U32 hash)
              let th ← scope_backend.TermHints.insert self2.hints i1 val
              Result.ok (some val, { self2 with hints := th })
            else Result.ok (some val, self2)) = Result.ok (some i, s') →
            s'.base_len = sc.base_len := by
          intro self2 val hbl2 ht
          split at ht
          · simp only [lift, bind_ok] at ht
            obtain ⟨th, -, ht⟩ := bind_eq_ok ht
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
            exact hbl2
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective ht)
            exact hbl2
        cases o with
        | none =>
          obtain ⟨⟨o1, self2⟩, hslow, hs1⟩ := bind_eq_ok hs1
          cases o1 with
          | none =>
            cases Result.ok_injective hs1
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | some val =>
            cases Result.ok_injective hs1
            exact htail ((Layered.Terms.push_node_slow_hints hslow).2.trans hkh1.2) h
        | some res =>
          cases res with
          | none =>
            cases Result.ok_injective hs1
            cases (Prod.mk.inj (Result.ok_injective h)).1
          | some val =>
            cases Result.ok_injective hs1
            exact htail hkh1.2 h
    · cases (Prod.mk.inj (Result.ok_injective h)).1

private theorem input_node_base_len {inp inp' : parse.Input} {nd : expr_ast.Node} {idx : U32}
    (h : parse.Input.node inp nd = Result.ok (idx, inp')) :
    inp'.t.scope.base_len = inp.t.scope.base_len := by
  have htn : ∀ {t t' : term.Terms} {n : expr_ast.Node} {k : U32},
      term.Terms.node t n = Result.ok (k, t') → t'.scope.base_len = t.scope.base_len := by
    intro t t' n k h0
    unfold term.Terms.node at h0
    obtain ⟨⟨o, s'⟩, hc, h0⟩ := bind_eq_ok h0
    obtain ⟨k', hk', h0⟩ := bind_eq_ok h0
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h0)
    cases o with
    | none => simp [core.option.Option.expect] at hk'
    | some j =>
      unfold scope_backend.Storage.construct at hc
      obtain ⟨_, -, hc⟩ := bind_eq_ok hc
      obtain ⟨_, -, hc⟩ := bind_eq_ok hc
      split at hc
      · obtain ⟨_, -, hc⟩ := bind_eq_ok hc
        exact storage_node_base_len hc
      · cases Result.ok_injective hc
  unfold parse.Input.node at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inl p =>
    obtain ⟨node1, name1⟩ := p
    simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, t'⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact htn hnode
  | inr p =>
    cases Result.ok_injective h
    cases nd <;> try (cases Result.ok_injective hs)
    all_goals
      obtain ⟨⟨_, t'⟩, hnode, hs⟩ := bind_eq_ok hs
      cases Sum.inr.inj (Result.ok_injective hs)
      exact htn hnode

private theorem builderRun_base_len {a b : parse.Input} (h : BuilderRun a b) :
    b.t.scope.base_len = a.t.scope.base_len := by
  induction h with
  | refl => rfl
  | strName hs _ ih =>
    obtain ⟨-, hfr⟩ := str_name_env hs
    have ht : _ = _ := congrArg parse.Input.t hfr
    rw [ih, ht]
  | numName hs _ ih =>
    obtain ⟨-, hfr⟩ := num_name_env hs
    have ht : _ = _ := congrArg parse.Input.t hfr
    rw [ih, ht]
  | @level _ _ _ lv _ hs _ ih =>
    have htl : ∀ {t t' : term.Terms} {u : level_ast.Univ} {k : U32},
        term.Terms.level t u = Result.ok (k, t') → t'.scope.base_len = t.scope.base_len := by
      intro t t' u k h0
      unfold term.Terms.level at h0
      obtain ⟨⟨_, _⟩, -, h0⟩ := bind_eq_ok h0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h0)
      rfl
    unfold parse.Input.level at hs
    cases lv with
    | Param _ =>
      simp only [lift, bind_ok] at hs
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, t1⟩, hl, hs⟩ := bind_eq_ok hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      exact ih.trans (htl hl)
    | Zero | Succ _ | Max _ _ | IMax _ _ =>
      obtain ⟨⟨_, t1⟩, hl, hs⟩ := bind_eq_ok hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hs)
      exact ih.trans (htl hl)
  | node _ hs _ ih =>
    rw [ih, input_node_base_len hs]

private theorem termsPrefix_of_eq {t1 t2 : term.Terms}
    (ha : TermArenasEq t2.scope t1.scope) (hl : arenaVals t2.u.levels = arenaVals t1.u.levels) :
    TermsPrefix t1 t2 :=
  ⟨ha.packed ▸ List.prefix_refl _, ha.extra ▸ List.prefix_refl _,
   ha.level_args ▸ List.prefix_refl _, ha.wide_masks ▸ List.prefix_refl _,
   ha.nats ▸ List.prefix_refl _, ha.strs ▸ List.prefix_refl _, hl ▸ List.prefix_refl _⟩

/-- A nested transaction over a fresh input, on the path with no batch in flight
(`parse.rs`, `parse/transaction.rs:508-613`): after `Input::new`, a checkpoint, builder calls, an inner
checkpoint, builder calls, the inner commit, builder calls and the rollback of the outer checkpoint, the
input reads the static world it read right after the outer checkpoint, keeps its invariants and is
outside any transaction again. -/
theorem nested_transaction_trace
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {i0 i1 i2 i3 i4 i5 i6 i7 : parse.Input} {cp cq : parse.transaction.Checkpoint} {kn0 kn : nbe.Known}
    (hnew : parse.Input.new threads = Result.ok i0) (hkn0 : nbe.Known.new i0.env i0.context = Result.ok kn0)
    (hc1 : parse.transaction.Input.checkpoint i0 = Result.ok (.Ok cp, i1)) (hb1 : BuilderRun i1 i2)
    (hc2 : parse.transaction.Input.checkpoint i2 = Result.ok (.Ok cq, i3)) (hb2 : BuilderRun i3 i4)
    (hcm : parse.transaction.Input.commit_checkpoint i4 cq = Result.ok (.Ok (), i5)) (hb3 : BuilderRun i5 i6)
    (hrb : parse.transaction.Input.rollback i6 cp = Result.ok (.Ok (), i7))
    (hkn : nbe.Known.new i1.env synthetic.Context.LIVE = Result.ok kn) :
    staticWorld i7.t i7.env synthetic.Context.LIVE kn = staticWorld i1.t i1.env synthetic.Context.LIVE kn ∧
      nbe.Known.new i7.env synthetic.Context.LIVE = Result.ok kn ∧
      EnvOK i7.t i7.env synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK i7.env ∧
      StoreOK i7.t.u.levels i7.t.scope ∧ LevelArenaWF i7.t.u.levels ∧ InstOK i7.t ∧
      EnvJournaled i7.env List.nil ∧ i7.transaction = none ∧ i7.transaction_failed = false ∧
      i7.jobs.val = [] := by
  -- Step 0: fresh input i0
  obtain ⟨hj0, -, -, htx0, hvw0, -, -, -, -, hok0, hlw0, hinst0, -, hE0, -, hN0, -⟩ :=
    input_new_entry_sound (K := fun _ => True) hnew hkn0
  have hev0 := input_new_env hnew
  have hJ0 : EnvJournaled i0.env List.nil := env_new_journaled hev0
  have hbl0 : i0.t.scope.base_len = 0#usize := input_new_base_len hnew
  -- Step 1: outer checkpoint i0 → i1
  obtain ⟨m1, hfl1, hfr1, hbeg1, htc1, hvb1, hpar1, -, -, hj1Eq⟩ := input_checkpoint_frame hc1
  obtain ⟨hm1t, hm1e, hm1j, hm1v, hm1tx, -⟩ := flush_idle hj0 hfl1
  obtain ⟨hok1, hlw1, hinst1, -, -, -, -, -, -, -⟩ :=
    terms_freeze_ok (hm1t ▸ hok0) (hm1t ▸ hlw0) (hm1t ▸ hinst0) hfr1
  obtain ⟨haeq1, hlvals1, hbl1Eq⟩ := terms_freeze_arenas_base (hm1t ▸ hok0) (hm1t ▸ hlw0) hfr1
  obtain ⟨hJ1, hag1, hcpn1, hwfN1, hwfK1, hcc1⟩ :=
    env_begin_journaled (hm1e ▸ hJ0) (hm1e ▸ hN0.1) (hm1e ▸ hN0.2.1) hbeg1
  have hC1 : i1.env.compact_name_intern = none := env_begin_compact_none hbeg1
  obtain ⟨-, hvw1⟩ := views_begin_current (hm1v ▸ hvb1)
  have hvw1None : i1.views.current = none := hvw1.trans hvw0
  have hj1Nil : i1.jobs.val = [] := by rw [hj1Eq, hm1j]
  have hpar1None : cp.parent = none := hpar1.trans (hm1tx.trans htx0)
  have hbl1 : i1.t.scope.base_len = 0#usize := hbl1Eq.trans (by rw [hm1t, hbl0])
  have hE1 : EnvOK i1.t i1.env synthetic.Context.LIVE (fun _ => none) :=
    (hm1t ▸ hm1e ▸ hE0).agree (haeq1.cells_eq hok1.terms.store (hm1t ▸ hok0).terms.store)
      (arenaLen_agree (hm1t ▸ hlw0).mem hlw1.mem hlvals1) hag1 (Or.inl hcc1) hwfN1
  have hN1 : NameTablesOK i1.env := (hm1e ▸ hN0).agree hag1 hwfN1 hwfK1
  have hcpn1' : cp.names.val = arenaLen i1.env.names :=
    hcpn1.trans (arenaLen_agree (hm1e ▸ hN0.1) hwfN1 hag1.2.2.2.2.2.2.1).symm
  -- Step 2: builder run i1 → i2
  obtain ⟨hok2, hlw2, hinst2, hE2, hN2, hC2, hJ2, hpre12, hfr12⟩ :=
    builderRun_inv hb1 hok1 hlw1 hinst1 hE1 hN1 hC1 hJ1
  have hj2Nil : i2.jobs.val = [] := by rw [congrArg parse.Input.jobs hfr12, hj1Nil]
  have hvw2None : i2.views.current = none := by rw [congrArg parse.Input.views hfr12, hvw1None]
  have hbl2 : i2.t.scope.base_len = 0#usize := (builderRun_base_len hb1).trans hbl1
  -- Step 3: inner checkpoint i2 → i3
  obtain ⟨m3, hfl3, hfr3, hbeg3, -, hvb3, -, -, -, hj3Eq⟩ := input_checkpoint_frame hc2
  obtain ⟨hm3t, hm3e, hm3j, hm3v, -, -⟩ := flush_idle hj2Nil hfl3
  obtain ⟨hok3, hlw3, hinst3, -, -, -, -, -, -, -⟩ :=
    terms_freeze_ok (hm3t ▸ hok2) (hm3t ▸ hlw2) (hm3t ▸ hinst2) hfr3
  obtain ⟨haeq3, hlvals3, hbl3Eq⟩ := terms_freeze_arenas_base (hm3t ▸ hok2) (hm3t ▸ hlw2) hfr3
  obtain ⟨hJ3, hag3, -, hwfN3, hwfK3, hcc3⟩ :=
    env_begin_journaled (hm3e ▸ hJ2) (hm3e ▸ hN2.1) (hm3e ▸ hN2.2.1) hbeg3
  have hC3 : i3.env.compact_name_intern = none := env_begin_compact_none hbeg3
  obtain ⟨-, hvw3⟩ := views_begin_current (hm3v ▸ hvb3)
  have hvw3None : i3.views.current = none := hvw3.trans hvw2None
  have hj3Nil : i3.jobs.val = [] := by rw [hj3Eq, hm3j]
  have hbl3 : i3.t.scope.base_len = 0#usize := hbl3Eq.trans (by rw [hm3t, hbl2])
  have hE3 : EnvOK i3.t i3.env synthetic.Context.LIVE (fun _ => none) :=
    (hm3t ▸ hm3e ▸ hE2).agree (haeq3.cells_eq hok3.terms.store (hm3t ▸ hok2).terms.store)
      (arenaLen_agree (hm3t ▸ hlw2).mem hlw3.mem hlvals3) hag3 (Or.inl hcc3) hwfN3
  have hN3 : NameTablesOK i3.env := (hm3e ▸ hN2).agree hag3 hwfN3 hwfK3
  have hpre13 : TermsPrefix i1.t i3.t :=
    hpre12.trans (hm3t ▸ termsPrefix_of_eq haeq3 hlvals3)
  -- Step 4: builder run i3 → i4
  obtain ⟨hok4, hlw4, hinst4, hE4, hN4, hC4, hJ4, hpre34, hfr34⟩ :=
    builderRun_inv hb2 hok3 hlw3 hinst3 hE3 hN3 hC3 hJ3
  have hj4Nil : i4.jobs.val = [] := by rw [congrArg parse.Input.jobs hfr34, hj3Nil]
  have hvw4None : i4.views.current = none := by rw [congrArg parse.Input.views hfr34, hvw3None]
  have hbl4 : i4.t.scope.base_len = 0#usize := (builderRun_base_len hb2).trans hbl3
  -- Step 5: inner commit i4 → i5
  obtain ⟨m5, m5', closes, hfl5, hcl, -, hclF, hcm5, -, ht5Eq, -, -, -⟩ :=
    input_commit_frame hcm
  obtain ⟨hm5t, hm5e, -, -, -, -⟩ := flush_idle hj4Nil hfl5
  have hclFalse : closes = false := by
    cases closes with
    | false => rfl
    | true =>
      obtain ⟨-, hsome⟩ := hcl.mp rfl
      simp [hvw4None] at hsome
  have hm5'Eq : m5' = m5 := hclF hclFalse
  subst hm5'Eq
  have ht5 : i5.t = i4.t := ht5Eq.trans hm5t
  obtain ⟨hJ5, hag5, hns5, hks5, hcc5⟩ := env_commit_journaled (hm5e ▸ hJ4) hcm5
  have hC5 : i5.env.compact_name_intern = none := env_commit_compact_none (hm5e ▸ hC4) hcm5
  have hE5 : EnvOK i5.t i5.env synthetic.Context.LIVE (fun _ => none) :=
    (ht5 ▸ hm5e ▸ hE4).agree rfl rfl hag5 (Or.inr hcc5) (hns5 ▸ hm5e ▸ hN4.1)
  have hN5 : NameTablesOK i5.env := (hm5e ▸ hN4).agree hag5 (hns5 ▸ hm5e ▸ hN4.1) (hks5 ▸ hm5e ▸ hN4.2.1)
  have hbl5 : i5.t.scope.base_len = 0#usize := by rw [ht5, hbl4]
  have hpre15 : TermsPrefix i1.t i5.t := by rw [ht5]; exact hpre13.trans hpre34
  -- Step 6: builder run i5 → i6
  obtain ⟨hok6, hlw6, hinst6, -, hN6, -, hJ6, hpre56, -⟩ :=
    builderRun_inv hb3 (ht5 ▸ hok4) (ht5 ▸ hlw4) (ht5 ▸ hinst4) hE5 hN5 hC5 hJ5
  have hbl6 : i6.t.scope.base_len.val ≤ termLen i1.t.scope := by
    rw [(builderRun_base_len hb3).trans hbl5]; exact Nat.zero_le _
  have hpre16 : TermsPrefix i1.t i6.t := hpre15.trans hpre56
  -- Step 7: outer rollback i6 → i7
  obtain ⟨hsw7, hkn7, -, -, -, -, hj7Nil, -, hE7, hN7, hok7, hlw7, hinst7, hJ7, -, htx7, htf7⟩ :=
    input_rollback_world hok6 hlw6 hinst6 hN6.1 hN6.2.1 hok1 hlw1 hE1 hN1 hcc1
      hpre16 hbl6 htc1 hJ6 hag1 hcpn1' hkn hrb
  exact ⟨hsw7, hkn7, hE7, hN7, hok7, hlw7, hinst7, hJ7, htx7.trans hpar1None, htf7, hj7Nil⟩


end Layered.Check

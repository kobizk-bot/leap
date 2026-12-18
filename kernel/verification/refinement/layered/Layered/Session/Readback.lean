import Layered.Session.FailureOK
import Layered.Check.Ctors
import Layered.Check.Bind
import Layered.Check.SubstMeta
import Layered.Check.BaseLen

/-!
# Reading a refusal back

`nbe::diagnostic::build_diagnostic` (`diagnostic.rs:184-282`) turns a pending diagnostic's kind into a message: it
quotes the recorded values, evaluates and quotes the recorded types, and reads recorded source terms back in their
environments (`diagnostic_expr`, `diagnostic.rs:130-166`): each variable the term mentions is quoted from the
environment, the others become `Sort 0`, and the term is instantiated at the environment's universe substitution and
substituted with those values. Run over a payload that reads at the engine's state (`KindAt`), it extends the engine
(`ReadbackPost`), and a refusal it returns carries a payload of its own (`FailureAt`). `exception` and `verdict` read a
refusal back by running it at each recorded state.

Every step of the readback keeps the checker locals and the private term arenas, and the metadata arena only grows (`ReadbackPost`). So a metadata overlay the engine carries stays in the arena it overlays, and the frames hold over any overlay.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Layered.Nbe Layered.Nbe.Physical
open Leap.EndStatement (arenaLen arenaCell termCell)

namespace Layered.Session

variable {rows : U32 → Option env.Decl} {A : Bool}

theorem slice_to_vec_u32 {s : Slice U32} {v : alloc.vec.Vec U32}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = Result.ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨s', hs, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  have hsp := Slice.clone_spec (s := s) (clone := core.clone.CloneU32.clone) (fun _ _ => rfl)
  rw [hs, WP.spec_ok] at hsp
  exact (congrArg Slice.val hsp).symm

/-! ### The universe substitution of a recorded environment -/

/-- The level loop of `diagnostic_expr` (`diagnostic.rs:148-150`) exports each level of a substitution into the
terms, in place: each exported level has the value of the level it replaces. -/
theorem diag_levels_frame (i e len : U32) (vars : alloc.vec.Vec U32) (mentioned : Usize)
    (values : alloc.vec.Vec U32) (subst : U32) (params : alloc.sync.Arc (Slice U32)) (i1 : U32)
    (s : Slice scope_backend.PackedNode) (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta)
    (e1 : env.Environment) (c : synthetic.Context) (s3 : Slice scope_backend.PackedNode)
    (s4 : Slice (Array U32 2#usize)) (s5 : Slice env.DeclMeta) (e2 : env.Environment) (c1 : synthetic.Context) :
    ∀ (iter : core.slice.iter.IterMut U32) (back : core.slice.iter.IterMut U32 → core.slice.iter.IterMut U32)
      (engine : nbe.Engine) out,
      nbe.diagnostic.diagnostic_expr_loop0_loop0 iter back engine i e len vars mentioned values subst params i1
        s s1 s2 e1 c s3 s4 s5 e2 c1 = Result.ok out →
      ∀ us : List Lvl, List.Forall₂ (LvlEval (arenaCell engine.s.u.levels)) (iter.slice.val.drop iter.i) us →
      StoreOK engine.t.u.levels engine.t.scope → LevelArenaWF engine.t.u.levels → InstOK engine.t →
      ArenaWF engine.s.u.levels →
      ∃ t' xs, out.1 = { engine with t := t' } ∧ LevelSteps engine.t t' ∧
        List.Forall₂ (LvlEval (arenaCell t'.u.levels)) xs us ∧
        ∀ K : core.slice.iter.IterMut U32 → Prop,
          (∀ final : core.slice.iter.IterMut U32, final.slice.val.length = iter.slice.val.length →
            (∀ j (hj : j < xs.length), final.slice.val[iter.i + j]? = some xs[j]) → K (back final)) →
          K (out.2.2 out.2.1) := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0_loop0
  intro loop ih iter back engine out h us hus hok hlw hinst hsw
  unfold core.slice.iter.IteratorIterMut.next at h
  dsimp only at h
  split at h
  · rename_i hlt
    simp only [bind_ok] at h
    dsimp! (config := {zeta := true, iota := true, proj := true}) only at h
    obtain ⟨⟨level1, engine1⟩, hex, h⟩ := bind_eq_ok h
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    rw [List.drop_eq_getElem_cons hlt'] at hus
    obtain ⟨u0, us', hu0, hus', rfl⟩ := List.forall₂_cons_left_iff.mp hus
    have hfr := export_level_frame _ _ _ hex
    obtain ⟨t1, ht1, hls1⟩ := hfr
    obtain ⟨-, hlw1, hxL1, hev1⟩ := export_level_eval _ _ _ hex u0 hlw hsw hu0
    simp only at ht1 hlw1 hxL1 hev1
    subst ht1
    obtain ⟨-, hok1, -, hinst1, -⟩ := hls1.ok hok hlw hinst
    obtain ⟨t', xs', hout, hls', hxs', hK⟩ := ih _ _ _ out h us' (by simpa using hus') hok1 hlw1 hinst1 hsw
    obtain ⟨-, -, -, -, hxL'⟩ := hls'.ok hok1 hlw1 hinst1
    refine ⟨t', level1 :: xs', by rw [hout], hls1.trans hls', .cons (LvlEval.mono (fun _ _ hc => hxL' _ _ hc) hev1) hxs',
      fun K hk => hK K fun final hlen hfin => ?_⟩
    apply hk
    · simp [Slice.setAtNat, Slice.from_val, hlen]
    · intro j hj
      cases j with
      | zero =>
        simp only [Slice.setAtNat, Slice.from_val, Nat.add_zero, List.getElem_cons_zero]
        rw [List.getElem?_set_self (by rw [hlen]; exact hlt')]
      | succ j =>
        simp only [Slice.setAtNat, Slice.from_val, List.getElem_cons_succ]
        rw [List.getElem?_set_ne (by omega)]
        have := hfin j (by simpa using hj)
        rwa [show iter.i + 1 + j = iter.i + (j + 1) by omega] at this
  · rename_i hge
    simp only [bind_ok] at h
    cases Result.ok_injective h
    have hnil : iter.slice.val.drop iter.i = [] := List.drop_eq_nil_of_le (by simpa [Slice.len] using hge)
    rw [hnil] at hus
    cases hus
    exact ⟨engine.t, [], rfl, .refl, .nil, fun K hk => hk iter rfl (fun j hj => absurd hj (Nat.not_lt_zero _))⟩
/-! ### Term writes of the readback -/

/-- What reading a refusal back keeps, with native authorization. -/
abbrev ReadbackPost (rows : U32 → Option env.Decl) := ReadbackPostIn true rows

theorem _root_.Layered.Check.OuterOKIn.atState {A : Bool} {en : nbe.Engine} (st : nbe.diagnostic.DiagnosticState)
    (ho : OuterOKIn A rows en) : OuterOKIn A rows (ctl st en) :=
  { ho with nat := by cases A <;> exact ho.nat }

theorem _root_.Layered.Check.ReadbackPostIn.atState {A : Bool} {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    (st : nbe.diagnostic.DiagnosticState) (h : ReadbackPostIn A rows G Δ en en' G') :
    ReadbackPostIn A rows G Δ (ctl st en) (ctl st en') G' :=
  ⟨Inv.atState st h.inv, h.outer.atState st, h.ext, h.ghost, h.xN, h.xL, h.env, h.context, h.known, h.sameLocals,
    rfl, h.wx, h.generation, h.native, h.verdictKnown, h.grow, h.map⟩

/-- Growth of the term arenas between stores that keep their invariants and the store's base length, as private
growth. -/
theorem PrivGrow.of_growth {a b : term.Terms} (hg : TermArenaGrowth a b) (ha : StoreOK a.u.levels a.scope)
    (hla : LevelArenaWF a.u.levels) (hb : StoreOK b.u.levels b.scope) (hlb : LevelArenaWF b.u.levels)
    (hib : InstOK b) (hbl : b.scope.base_len = a.scope.base_len) : PrivGrow a b :=
  have wa := ha.terms.store
  have wb := hb.terms.store
  have keep : ∀ {α : Type} {x y : verified_arena.Arena α}, ArenaGrowth x y → ArenaForkKeep x y :=
    fun g => ⟨g.base, g.privacy⟩
  ⟨hb, hlb, hib,
    ⟨keep hg.scope.packed, keep hg.scope.extra, keep hg.scope.level_args, keep hg.scope.wide_masks,
      keep hg.scope.nats, keep hg.scope.strs, hg.scope.freeBounds⟩,
    keep hg.levels,
    ⟨hg.scope.packed.cells wa.packed wb.packed, hg.scope.extra.cells wa.extra wb.extra,
      hg.scope.level_args.cells wa.level_args wb.level_args, hg.scope.wide_masks.cells wa.wide_masks wb.wide_masks,
      hg.scope.nats.cells wa.nats wb.nats, hg.scope.strs.cells wa.strs wb.strs⟩,
    hg.levels.cells hla.mem hlb.mem, hbl⟩

/-- `quote` on a value that reads in the current frame, as a readback step with its refusal receipt. -/
theorem quote_readback {A : Bool} {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hr : ReadsVal (EngineRd en) v a) (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (h : nbe.Engine.quote en v = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧
      QuoteCleanIn A en' G' Δ (fun W S F => CleanVal W S F a) r ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f :=
  let ⟨G', hp, hout, hcl, _, hf⟩ := quote_invIn A hinv ho hr hb ha h
  ⟨G', hp, hout, hcl, hf⟩

/-- Terms read back below an engine's node arena decode there. -/
theorem decode_all {en : nbe.Engine} (ho : OuterOKIn A rows en) :
    ∀ xs : List U32, (∀ x ∈ xs, x.val < termLen en.t.scope) →
      ∃ args, List.Forall₂ (RawTermDenotes (termCell en.t.scope)) xs args
  | [], _ => ⟨[], .nil⟩
  | x :: xs, h => by
    obtain ⟨r, hr⟩ := ho.decodes (h x (by simp))
    obtain ⟨rs, hrs⟩ := decode_all ho xs (fun y hy => h y (by simp [hy]))
    exact ⟨r :: rs, .cons hr hrs⟩

/-- What a run of the readback loop returns, against the engine it started from: a term read back, or a refusal
carrying its payload. -/
def DiagOut (A : Bool) (rows : U32 → Option env.Decl) (G0 : Ghost) (Δ : Ctx) (en0 : nbe.Engine) :
    (U32 × nbe.Engine) ⊕ (core.result.Result U32 nbe.Fail × nbe.Engine) → Prop
  | .inl (x, en') => ∃ G', ReadbackPostIn A rows G0 Δ en0 en' G' ∧ x.val < termLen en'.t.scope
  | .inr (r, en') => ∃ G', ReadbackPostIn A rows G0 Δ en0 en' G' ∧
      (∀ x, r = .Ok x → x.val < termLen en'.t.scope) ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f

theorem DiagOut.pre {G0 G : Ghost} {Δ : Ctx} {en0 en : nbe.Engine} (hq : ReadbackPostIn A rows G0 Δ en0 en G) :
    ∀ {out}, DiagOut A rows G Δ en out → DiagOut A rows G0 Δ en0 out
  | .inl _, ⟨G', h, hl⟩ => ⟨G', hq.trans h, hl⟩
  | .inr _, ⟨G', h, hl, hf⟩ => ⟨G', hq.trans h, hl, hf⟩

/-! ### A recorded source term -/

/-- The loop of `diagnostic_expr` (`diagnostic.rs:139-165`) over the environment's variables, innermost first: a
mentioned variable is quoted from the environment, any other becomes `Sort 0`; at the end the term is instantiated
at the environment's universe substitution and substituted with the collected values. -/
theorem diag_loop_frame {Δ : Ctx} (i e1 len : U32) (vars : alloc.vec.Vec U32)
    (s : Slice scope_backend.PackedNode) (s1 : Slice (Array U32 2#usize)) (s2 : Slice env.DeclMeta)
    (ev : env.Environment) (c : synthetic.Context) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (en : nbe.Engine) (mentioned : Usize)
      (values : alloc.vec.Vec U32) out,
      nbe.diagnostic.diagnostic_expr_loop0 iter en i e1 len vars mentioned values s s1 s2 ev c = Result.ok out →
      ∀ G, Inv (worldIn A en) G Δ en → OuterOKIn A rows en → EnvAt G Δ (EngineRd en) en.d i →
        e1.val < termLen en.t.scope → (∀ x ∈ values.val, x.val < termLen en.t.scope) →
        DiagOut A rows G Δ en (Sum.map id (fun p => (p.1, p.2.1)) out) := by
  partial_induct nbe.diagnostic.diagnostic_expr_loop0
  intro loop ih iter en mentioned values out h G hinv ho henv he1 hvals
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    obtain ⟨⟨e3, e4⟩, hsub, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, t⟩, hsm, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have key : ∃ G3, ReadbackPostIn A rows G Δ en e3 G3 ∧ ∃ te, RawTermDenotes (termCell e3.t.scope) e4 te := by
      split at hsub
      · cases Result.ok_injective hsub
        exact ⟨G, ReadbackPostIn.refl hinv ho, ho.decodes he1⟩
      · rename_i hne
        obtain ⟨σ, hrep, -, -⟩ := henv
        obtain ⟨n, hn, hso, -⟩ := hrep.nodeOpt
        have hndv : en.s.envs.val[i.val]? = some nd := by
          have := vec_index_usize_eq hnd
          simp only [lift] at hi1
          cases Result.ok_injective hi1
          rwa [cast_u32_usize_val] at this
        have hnn : n = Rd.EnvCore.ofNode nd := by
          simp only [Rd.envAt] at hn
          rw [hndv] at hn
          exact (Option.some.inj hn).symm
        subst hnn
        rcases hso with ⟨hnone, -⟩ | ⟨-, sb, us, hsb, ⟨ls, hls, hus⟩, -⟩
        · exact absurd hnone hne
        obtain ⟨i3, hi3, hsub⟩ := bind_eq_ok hsub
        obtain ⟨sb1, hsb1, hsub⟩ := bind_eq_ok hsub
        obtain ⟨params, -, hsub⟩ := bind_eq_ok hsub
        obtain ⟨vw, hvw, hsub⟩ := bind_eq_ok hsub
        obtain ⟨i4, hi4, hsub⟩ := bind_eq_ok hsub
        obtain ⟨sb2, hsb2, hsub⟩ := bind_eq_ok hsub
        obtain ⟨s4, hs4, hsub⟩ := bind_eq_ok hsub
        obtain ⟨levels, hlev, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨iter2, ib⟩, hii, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨e5, im, back⟩, hloop, hsub⟩ := bind_eq_ok hsub
        obtain ⟨s5, -, hsub⟩ := bind_eq_ok hsub
        obtain ⟨⟨e6, t6⟩, hins, hsub⟩ := bind_eq_ok hsub
        cases Result.ok_injective hsub
        cases view_eq hvw
        simp only [Rd.EnvCore.ofNode, EngineRd] at hsb hls hus
        have hsb1' : sb1 = sb := by
          have := vec_index_usize_eq hsb1
          simp only [lift] at hi3
          cases Result.ok_injective hi3
          rw [cast_u32_usize_val] at this
          exact Option.some.inj (this.symm.trans hsb)
        have hsb2' : sb2 = sb := by
          have := vec_index_usize_eq hsb2
          simp only [lift] at hi4
          cases Result.ok_injective hi4
          rw [cast_u32_usize_val] at this
          exact Option.some.inj (this.symm.trans hsb)
        subst hsb1' hsb2'
        have hs4' : s4 = ls := by
          unfold nbe.View.levels at hs4
          simp only [lift, bind_ok] at hs4
          have := vec_index_usize_eq hs4
          rw [cast_u32_usize_val] at this
          exact Option.some.inj (this.symm.trans hls)
        subst hs4'
        have hlv : levels.val = s4.val := slice_to_vec_u32 hlev
        simp only [MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
          core.slice.Slice.iter_mut, bind_ok] at hii
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hii)
        have hus' : List.Forall₂ (LvlEval (arenaCell en.s.u.levels)) levels.val us := by
          rw [hlv]; exact hus
        obtain ⟨t', xs, he5, hls5, hxs, hK⟩ := diag_levels_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop us
          (by simp only [List.drop_zero]; exact hus') ho.store ho.levels ho.inst hinv.levels.mem
        simp only at he5
        subst he5
        have hlen : xs.length = s4.val.length := by rw [hxs.length_eq, ← hus.length_eq]
        have hs6 : (back im).slice.val = xs := hK (fun it => it.slice.val = xs) fun final hfl hfin => by
          apply List.ext_getElem?
          intro j
          have hfl' : (final.slice.val).length = xs.length := by rw [hlen, ← hlv]; exact hfl
          by_cases hj : j < xs.length
          · rw [List.getElem?_eq_getElem hj]
            simpa using hfin j hj
          · have h1 : xs.length ≤ j := by omega
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none h1]
        obtain ⟨hinv5, ho5, hX5, hsc5, hxL5⟩ := hinv.level_stepIn (fun _ => nativeAuthorizedFrame) ho hls5
        have hq5 : ReadbackPostIn A rows G Δ en { en with t := t' } G := ReadbackPostIn.of_levels hinv ho hls5
        obtain ⟨hxN6, hxL6, hok6, hlw6, hinst6, hraw6⟩ :=
          instantiate_levels_ok ho5.store ho5.levels (vals := us)
            (by
              have h' : ((⟨(back im).slice⟩ : alloc.vec.Vec U32) : List U32) = xs := hs6
              simpa [alloc.vec.Vec.deref, h'] using hxs) ho5.inst hins
        have hq6 := ReadbackPostIn.of_write (en := { en with t := t' }) hinv5 ho5
          (PrivGrow.of_growth (terms_instantiate_levels_growth hins) ho5.store ho5.levels hok6 hlw6 hinst6
            (terms_instantiate_levels_base_len hins))
          fun hA => instantiate_levels_mapKeep hins
        obtain ⟨te, hte⟩ := ho.decodes he1
        obtain ⟨raw', hraw'⟩ := hraw6 te (by simpa [hsc5] using hte)
        exact ⟨G, hq5.trans hq6, raw', hraw'.1⟩
    obtain ⟨G3, hq3, te, hte⟩ := key
    obtain ⟨args, hargs⟩ := decode_all hq3.outer (alloc.vec.Vec.deref values).val (fun x hx => hq3.lt ho (hvals x (by simpa [alloc.vec.Vec.deref] using hx)))
    obtain ⟨hso, hok', hx, hr⟩ := terms_subst_many_ok hq3.outer.store hte hargs hsm
    have hu : t.u = e3.t.u := by rw [hso]
    have hsg := terms_subst_many_growth hq3.outer.store hte hargs hsm
    have hq4 := ReadbackPostIn.of_write hq3.inv hq3.outer
      (PrivGrow.of_growth ⟨hsg, by rw [hu]; exact ArenaGrowth.refl _⟩ hq3.outer.store hq3.outer.levels hok'
        (by rw [hu]; exact hq3.outer.levels) (hq3.outer.inst.scope_grow hso hx) (terms_subst_many_base_len hsm))
      fun _ => MapKeep.of_u hu
    obtain ⟨_, hc⟩ := rawTermDenotes_cell hr
    exact ⟨G3, hq3.trans hq4, termCell_some_lt hq4.outer.store.terms.store.packed hc⟩
  | some i1 =>
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    have hc : (∃ r, s2 = Sum.inl r) ∨
        (∃ engine m it v1 G1, s2 = Sum.inr (Sum.inl (engine, m, it, v1)) ∧ ReadbackPostIn A rows G Δ en engine G1 ∧
          v1.val < termLen engine.t.scope) ∨
        (∃ p, s2 = Sum.inr (Sum.inr p) ∧ DiagOut A rows G Δ en (Sum.inr (p.1, p.2.1))) := by
      split at hs2
      · obtain ⟨i2, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨i3, -, hs2⟩ := bind_eq_ok hs2
        split at hs2
        · obtain ⟨m1, -, hs2⟩ := bind_eq_ok hs2
          obtain ⟨⟨r, engine0⟩, hlk, hs2⟩ := bind_eq_ok hs2
          obtain ⟨σ, hrep, hσB, hσA⟩ := henv
          unfold nbe.Engine.lookup at hlk
          obtain ⟨vw, hvw, hlk⟩ := bind_eq_ok hlk
          obtain ⟨r0, hr, hlk⟩ := bind_eq_ok hlk
          cases r0 with
          | Ok val =>
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
            obtain ⟨⟨r1, engine⟩, hquote, hs2⟩ := bind_eq_ok hs2
            obtain ⟨hcell, a, hca, hra⟩ := view_lookup_spec hvw hinv.cache.envChain hrep hr
            obtain ⟨G1, hp1, hout1, -, hf1⟩ := quote_readback hinv ho hra (CEnv.Below.cell hσB hca)
              (hinv.envOrigin i σ i1.val val hrep hcell Δ hσA) hquote
            cases r1 with
            | Ok val1 =>
              cases Result.ok_injective hs2
              exact .inr (.inl ⟨engine, m1, iter1, val1, G1, rfl, hp1, hout1 val1 rfl⟩)
            | Err f1 =>
              cases Result.ok_injective hs2
              exact .inr (.inr ⟨(.Err f1, engine, iter1, fun r2 => r2), rfl, G1, hp1, fun _ hx => (by cases hx),
                fun f hf => (by cases hf; exact hf1 f1 rfl)⟩)
          | Err err =>
            obtain ⟨⟨f, en1⟩, hf, hlk⟩ := bind_eq_ok hlk
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
            cases Result.ok_injective hs2
            have hpe := EnginePost.of_fail_lookup hinv hf
            exact .inr (.inr ⟨(.Err f, en1, iter1, fun r1 => r1), rfl, G, ReadbackPostIn.of_engine ho hpe,
              fun _ hx => (by cases hx),
              fun f' hf' => (by cases hf'; exact FailureAt.of_engineIn ho hpe (FailureIn.of_plain (fail_lookup_plain hf)))⟩)
        · cases Result.ok_injective hs2
          exact .inl ⟨_, rfl⟩
      · cases Result.ok_injective hs2
        exact .inl ⟨_, rfl⟩
    have hpush : ∀ {values1 : alloc.vec.Vec U32} {x : U32} {N : Nat},
        alloc.vec.Vec.push values x = Result.ok values1 → (∀ y ∈ values.val, y.val < N) → x.val < N →
        ∀ y ∈ values1.val, y.val < N := by
      intro values1 x N hp hv hx y hy
      rw [vec_push_val hp] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hv y hy
      · obtain rfl := List.mem_singleton.mp hy
        exact hx
    rcases hc with ⟨r, rfl⟩ | ⟨engine, m, it, v1, G1, rfl, hp1, hv1⟩ | ⟨p, rfl, hp⟩
    · obtain ⟨⟨term1, t1⟩, hnode, hs3⟩ := bind_eq_ok hs3
      cases Result.ok_injective hs3
      obtain ⟨hpn, hlt, -⟩ := ReadbackPostIn.node hinv ho (n := .«Sort» 0#u32) rfl
        (fun _ hv => by cases hv) hnode
      obtain ⟨values1, hpv, h⟩ := bind_eq_ok h
      exact DiagOut.pre hpn (ih _ _ _ _ out h G hpn.inv hpn.outer
        (by rw [hpn.d]; exact EnvAt.mono hpn.ext hpn.ghost henv) (hpn.lt ho he1)
        (hpush hpv (fun y hy => hpn.lt ho (hvals y hy)) hlt))
    · cases Result.ok_injective hs3
      obtain ⟨values1, hpv, h⟩ := bind_eq_ok h
      exact DiagOut.pre hp1 (ih _ _ _ _ out h G1 hp1.inv hp1.outer
        (by rw [hp1.d]; exact EnvAt.mono hp1.ext hp1.ghost henv) (hp1.lt ho he1)
        (hpush hpv (fun y hy => hp1.lt ho (hvals y hy)) hv1))
    · cases Result.ok_injective hs3
      cases Result.ok_injective h
      exact hp

/-- `diagnostic_expr` (`diagnostic.rs:130-166`) on a term of the terms in an environment that reads at the engine's
depth. -/
theorem diagnostic_expr_frame {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {env1 : nbe.EnvId} {e : U32} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (henv : EnvAt G Δ (EngineRd en) en.d env1) (he : e.val < termLen en.t.scope)
    (h : nbe.diagnostic.diagnostic_expr en env1 e = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ (∀ x, r = .Ok x → x.val < termLen en'.t.scope) ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  unfold nbe.diagnostic.diagnostic_expr at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨engine1, hex, h⟩ := bind_eq_ok h
  have hq1 : ReadbackPostIn A rows G Δ en engine1 G := ReadbackPostIn.of_engine ho (exact_vars_spec hinv hex).1
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨⟨f, engine2⟩, hf, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hpe := EnginePost.of_fail hq1.inv hf
    obtain ⟨f0, hf0, rfl⟩ := fail_engine_eq hf
    exact ⟨G, hq1.trans (ReadbackPostIn.of_engine hq1.outer hpe), fun _ hx => (by cases hx), fun f' hf' => (by
      cases hf'; exact FailureAt.of_engineIn hq1.outer hpe
        (FailureIn.of_plain (EngineFailurePlain.of_some rfl (failure_of_str hf0))))⟩
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨iter, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hloop, h⟩ := bind_eq_ok h
    have hd := diag_loop_frame _ _ _ _ _ _ _ _ _ iter engine1 _ _ s1 hloop G hq1.inv hq1.outer
      (by rw [hq1.d]; exact EnvAt.mono hq1.ext hq1.ghost henv) (hq1.lt ho he)
      (by simp [alloc.vec.Vec.with_capacity])
    rcases s1 with ⟨x, e1⟩ | ⟨r1, e1, _, _⟩
    · cases Result.ok_injective h
      obtain ⟨G', hq', hlt⟩ := hd
      exact ⟨G', hq1.trans hq', fun x' hx => (by cases hx; exact hlt), fun _ hf => (by cases hf)⟩
    · cases Result.ok_injective h
      obtain ⟨G', hq', hl, hf⟩ := hd
      exact ⟨G', hq1.trans hq', hl, hf⟩

/-- The prefix walk of a mismatch (`diagnostic.rs:193-197`) stays among the terms' nodes: an application's
function is a node of the terms, and any other node is kept. -/
theorem build_loop_lt {en : nbe.Engine} (ho : OuterOKIn A rows en) :
    ∀ (iter : core.ops.range.Range Usize) (p q : U32), nbe.diagnostic.build_diagnostic_loop iter en p = Result.ok q →
      p.val < termLen en.t.scope → q.val < termLen en.t.scope := by
  partial_induct nbe.diagnostic.build_diagnostic_loop
  intro loop ih iter p q h hp
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hp
  | some _ =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
    obtain ⟨nd, hnd, -, hApp, -⟩ := view_node_world ho.world hvw hnv
    rw [worldIn_node] at hnd
    have hc : termCell en.t.scope p.val = some nd := hnd
    cases nv with
    | App f a =>
      cases hApp f a rfl
      obtain ⟨raw, hraw⟩ := ho.decodes hp
      obtain ⟨rf, ra, -, hrf, -⟩ := raw_inv hc hraw
      obtain ⟨_, hcf⟩ := rawTermDenotes_cell hrf
      exact ih _ _ _ h (termCell_some_lt ho.store.terms.store.packed hcf)
    | _ => exact ih _ _ _ h hp

/-! ### Building the message -/

theorem valAt_post {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    (hp : ReadbackPostIn A rows G Δ en en' G') (h : ValAt G Δ (EngineRd en) en.d v) : ValAt G' Δ (EngineRd en') en'.d v := by
  rw [hp.d]; exact ValAt.mono hp.ext hp.ghost h

theorem envAt_post {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {env1 : nbe.EnvId}
    (hp : ReadbackPostIn A rows G Δ en en' G') (h : EnvAt G Δ (EngineRd en) en.d env1) :
    EnvAt G' Δ (EngineRd en') en'.d env1 := by
  rw [hp.d]; exact EnvAt.mono hp.ext hp.ghost h

theorem tyAt_post {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {t : nbe.Ty}
    (hp : ReadbackPostIn A rows G Δ en en' G') (h : TyAt G Δ (EngineRd en) en.d t) : TyAt G' Δ (EngineRd en') en'.d t := by
  rw [hp.d]; exact TyAt.mono hp.ext hp.ghost h

theorem tyOrigin_allows {W : World} {Δ : Ctx} {H : Handles} {t : nbe.Ty} (h : tyAllows H Δ t) :
    (tyOrigin W Δ H t).Allows Δ := by
  cases t with
  | Value v => exact h
  | Term env1 e => exact evalOrigin_allows_of_env h

/-- Quoting a recorded value. -/
theorem quote_valIn {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hv : ValAt G Δ (EngineRd en) en.d v) (h : nbe.Engine.quote en v = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ QuoteOut r en' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  obtain ⟨a, hr, hb, ha⟩ := hv
  obtain ⟨G', hp, hout, -, hf⟩ := quote_readback hinv ho hr hb ha h
  exact ⟨G', hp, hout, hf⟩
/-- Evaluating a recorded type. -/
theorem ty_value_step {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {t : nbe.Ty}
    {r : core.result.Result nbe.V nbe.Fail} (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (ht : TyAt G Δ (EngineRd en) en.d t) (h : nbe.Engine.ty_value en t = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ (∀ v, r = .Ok v → ValAt G' Δ (EngineRd en') en'.d v) ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  have hrep : ∃ tc, TyRep (EngineRd en) t tc ∧ tc.Below en.d.val ∧ tyAllows G.handles Δ t := by
    cases t with
    | Value v => obtain ⟨a, hr, hb, ha⟩ := ht; exact ⟨.val a, .val hr, hb, ha⟩
    | Term env1 e => obtain ⟨σ, hr, hb, ha⟩ := ht; exact ⟨.term σ e, .term hr, hb, ha⟩
  obtain ⟨tc, hr, hb, ha⟩ := hrep
  obtain ⟨G', hp, hok, hf⟩ := ty_value_receipt hinv hr hb ha h
  refine ⟨G', ReadbackPostIn.of_engine ho hp, fun v hv => ?_, fun f hf' => FailureAt.of_engineIn ho hp (hf f hf')⟩
  obtain ⟨b, hrb, hsc, hus⟩ := hok v hv
  exact ⟨b, hrb, by rw [hp.sameD]; exact hsc _ hb, hus Δ (tyOrigin_allows ha)⟩
/-- `diagnostic_term` (`diagnostic.rs:168-182`) on a recorded expression. -/
theorem diagnostic_term_frame {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {x : nbe.diagnostic.DiagnosticExpr} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hx : ExprAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d x)
    (h : nbe.diagnostic.diagnostic_term en x = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ (∀ y, r = .Ok y → y.val < termLen en'.t.scope) ∧
      ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  unfold nbe.diagnostic.diagnostic_term at h
  cases x with
  | Value v => exact quote_valIn hinv ho hx h
  | Source env1 e => exact diagnostic_expr_frame hinv ho hx.1 hx.2 h
  | Application f a =>
    obtain ⟨⟨r1, engine1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hout1, hf1⟩ := quote_valIn hinv ho hx.1 hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hy => (by cases hy), hf1⟩
    | Ok val =>
      obtain ⟨⟨r2, engine2⟩, hq2, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hout2, hf2⟩ := quote_valIn hp1.inv hp1.outer (valAt_post hp1 hx.2) hq2
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact ⟨G2, hp1.trans hp2, fun _ hy => (by cases hy), hf2⟩
      | Ok val1 =>
        obtain ⟨⟨i, t⟩, happ, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        unfold term.Terms.app at happ
        obtain ⟨rv, hrv⟩ := hp2.outer.decodes (hp2.lt hp1.outer (hout1 val rfl))
        obtain ⟨rv1, hrv1⟩ := hp2.outer.decodes (hout2 val1 rfl)
        obtain ⟨hp3, hlt, -⟩ := ReadbackPostIn.node hp2.inv hp2.outer (n := .App val val1)
          ⟨rv, rv1, rfl, hrv, hrv1⟩ (fun _ hv => by cases hv) happ
        exact ⟨G2, (hp1.trans hp2).trans hp3, fun y hy => (by cases hy; exact hlt), fun _ hf => (by cases hf)⟩
  | Projection v n i =>
    obtain ⟨⟨r1, engine1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, hout1, hf1⟩ := quote_valIn hinv ho hx hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hy => (by cases hy), hf1⟩
    | Ok val =>
      obtain ⟨⟨i', t⟩, hnode, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨rv, hrv⟩ := hp1.outer.decodes (hout1 val rfl)
      obtain ⟨hp2, hlt, -⟩ := ReadbackPostIn.node hp1.inv hp1.outer (n := .Proj n i val)
        ⟨rv, rfl, hrv⟩ (fun _ hv => by cases hv) hnode
      exact ⟨G1, hp1.trans hp2, fun y hy => (by cases hy; exact hlt), fun _ hf => (by cases hf)⟩
/-- `build_diagnostic` (`diagnostic.rs:184-282`) on a kind whose payload reads at the engine's state. -/
theorem build_frame {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine}
    {kind : nbe.diagnostic.DiagnosticKind} {r : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en)
    (hk : KindAt G Δ (EngineRd en) (fun e => e.val < termLen en.t.scope) en.d kind)
    (h : nbe.diagnostic.build_diagnostic en kind = Result.ok (r, en')) :
    ∃ G', ReadbackPostIn A rows G Δ en en' G' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f := by
  unfold nbe.diagnostic.build_diagnostic at h
  obtain ⟨lctx, -, h⟩ := bind_eq_ok h
  cases kind with
  | Mismatch m =>
    obtain ⟨hdom, hat, hty, henv, he⟩ := hk
    obtain ⟨⟨r1, e1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, -, hf1⟩ := quote_valIn hinv ho hdom hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hf => (by cases hf; exact hf1 _ rfl)⟩
    | Ok val =>
      obtain ⟨⟨r2, e2⟩, hq2, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, -, hf2⟩ := quote_valIn hp1.inv hp1.outer (valAt_post hp1 hat) hq2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact ⟨G2, hp12, fun _ hf => (by cases hf; exact hf2 _ rfl)⟩
      | Ok val1 =>
        obtain ⟨⟨r3, e3⟩, hq3, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, hv3, hf3⟩ := ty_value_step hp2.inv hp2.outer (tyAt_post hp12 hty) hq3
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err _ => cases Result.ok_injective h; exact ⟨G3, hp13, fun _ hf => (by cases hf; exact hf3 _ rfl)⟩
        | Ok val2 =>
          obtain ⟨⟨r4, e4⟩, hq4, h⟩ := bind_eq_ok h
          obtain ⟨G4, hp4, -, hf4⟩ := quote_valIn hp3.inv hp3.outer (hv3 val2 rfl) hq4
          have hp14 := hp13.trans hp4
          cases r4 with
          | Err _ => cases Result.ok_injective h; exact ⟨G4, hp14, fun _ hf => (by cases hf; exact hf4 _ rfl)⟩
          | Ok val3 =>
            obtain ⟨pfx, hpfx, h⟩ := bind_eq_ok h
            obtain ⟨⟨r5, e5⟩, hq5, h⟩ := bind_eq_ok h
            have hpl := build_loop_lt hp4.outer _ _ _ hpfx (hp14.lt ho he)
            obtain ⟨G5, hp5, -, hf5⟩ := diagnostic_expr_frame hp4.inv hp4.outer (envAt_post hp14 henv) hpl hq5
            cases r5 with
            | Err _ =>
              cases Result.ok_injective h
              exact ⟨G5, hp14.trans hp5, fun _ hf => (by cases hf; exact hf5 _ rfl)⟩
            | Ok val4 =>
              obtain ⟨_, -, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨G5, hp14.trans hp5, fun _ hf => (by cases hf)⟩
  | FunExpected x e1 | TypeExpected x | InvalidProj x e1 =>
    obtain ⟨⟨r1, engine1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, -, hf1⟩ := diagnostic_term_frame hinv ho hk hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hf => (by cases hf; exact hf1 _ rfl)⟩
    | Ok val =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G1, hp1, fun _ hf => (by cases hf)⟩
  | ExprTypeMismatch a b | LetTypeMismatch _ a b =>
    obtain ⟨⟨r1, engine1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, -, hf1⟩ := quote_valIn hinv ho hk.1 hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hf => (by cases hf; exact hf1 _ rfl)⟩
    | Ok val =>
      obtain ⟨⟨r2, engine2⟩, hq2, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, -, hf2⟩ := quote_valIn hp1.inv hp1.outer (valAt_post hp1 hk.2) hq2
      cases r2 with
      | Err _ =>
        cases Result.ok_injective h
        exact ⟨G2, hp1.trans hp2, fun _ hf => (by cases hf; exact hf2 _ rfl)⟩
      | Ok val1 =>
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨G2, hp1.trans hp2, fun _ hf => (by cases hf)⟩
  | AppTypeMismatch x ty v =>
    obtain ⟨hx, hty, hv⟩ := hk
    obtain ⟨⟨r1, engine1⟩, hq1, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1, -, hf1⟩ := diagnostic_term_frame hinv ho hx hq1
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact ⟨G1, hp1, fun _ hf => (by cases hf; exact hf1 _ rfl)⟩
    | Ok val =>
      obtain ⟨⟨r2, engine2⟩, hq2, h⟩ := bind_eq_ok h
      obtain ⟨G2, hp2, hv2, hf2⟩ := ty_value_step hp1.inv hp1.outer (tyAt_post hp1 hty) hq2
      have hp12 := hp1.trans hp2
      cases r2 with
      | Err _ => cases Result.ok_injective h; exact ⟨G2, hp12, fun _ hf => (by cases hf; exact hf2 _ rfl)⟩
      | Ok val1 =>
        obtain ⟨⟨r3, engine3⟩, hq3, h⟩ := bind_eq_ok h
        obtain ⟨G3, hp3, -, hf3⟩ := quote_valIn hp2.inv hp2.outer (hv2 val1 rfl) hq3
        have hp13 := hp12.trans hp3
        cases r3 with
        | Err _ => cases Result.ok_injective h; exact ⟨G3, hp13, fun _ hf => (by cases hf; exact hf3 _ rfl)⟩
        | Ok val2 =>
          obtain ⟨⟨r4, engine4⟩, hq4, h⟩ := bind_eq_ok h
          obtain ⟨G4, hp4, -, hf4⟩ := quote_valIn hp3.inv hp3.outer (valAt_post hp13 hv) hq4
          cases r4 with
          | Err _ =>
            cases Result.ok_injective h
            exact ⟨G4, hp13.trans hp4, fun _ hf => (by cases hf; exact hf4 _ rfl)⟩
          | Ok val3 =>
            obtain ⟨_, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact ⟨G4, hp13.trans hp4, fun _ hf => (by cases hf)⟩

/-! ### Reading a refusal back -/

/-- The binder loop of `exception` (`diagnostic.rs:296-325`): at each recorded binder it restores the binder's
state; while the message builds it quotes the domain there, and once a refusal has replaced the message it records
the binder on that refusal. -/
theorem exception_binders_frame {Δ : Ctx}
    {en : nbe.Engine} (ds saved : nbe.diagnostic.DiagnosticState) (e : env.Environment) (c : synthetic.Context)
    (sn : Slice scope_backend.PackedNode) (sx : Slice (Array U32 2#usize)) (sm : Slice env.DeclMeta)
    (e1 : env.Environment) (c1 : synthetic.Context) (sn2 : Slice scope_backend.PackedNode)
    (sx2 : Slice (Array U32 2#usize)) (sm2 : Slice env.DeclMeta) (e2 : env.Environment) (c2 : synthetic.Context) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (nbe.diagnostic.DiagnosticState × nbe.V × Option U32))
      (engine : nbe.Engine) (result : core.result.Result (error_ast.Error error.Diagnostic) nbe.Fail) out,
      nbe.diagnostic.exception_loop0_loop0 iter engine ds saved result e c sn sx sm e1 c1 sn2 sx2 sm2 e2 c2 =
        Result.ok out →
      ∀ G0 G, ReadbackPostIn A rows G0 Δ en (ctl (stateOf en) engine) G →
        (∀ b ∈ iter.val, ValAt G Δ (EngineRd engine) b.1.d b.2.1) →
        (∀ f, result = .Err f → FailureAt G Δ engine f) →
        ∃ G', ReadbackPostIn A rows G0 Δ en (ctl (stateOf en) out.1) G' ∧
          ∀ f, out.2 = .Err f → FailureAt G' Δ out.1 f := by
  partial_induct nbe.diagnostic.exception_loop0_loop0
  intro loop ih iter engine result out h G0 G hqp hbs hres
  obtain ⟨⟨o, iter1⟩, hn, h⟩ := bind_eq_ok h
  rcases intoIter_next hn with ⟨rfl, -⟩ | ⟨⟨st, dom, binder⟩, rfl, he⟩
  · cases Result.ok_injective h
    exact ⟨G, hqp, hres⟩
  · simp only at h
    obtain ⟨engine1, hr1, h⟩ := bind_eq_ok h
    cases restore_eq hr1
    have hb0 : ValAt G Δ (EngineRd engine) st.d dom := hbs (st, dom, binder) (by rw [he]; exact .head _)
    have hinvS : Inv (worldIn A (ctl st engine)) G Δ (ctl st engine) := by
      have := Inv.atState (en := ctl (stateOf en) engine) st hqp.inv
      exact this
    have hoS : OuterOKIn A rows (ctl st engine) := by
      have := OuterOKIn.atState (en := ctl (stateOf en) engine) st hqp.outer
      exact this
    obtain ⟨⟨e3, result1⟩, hstep, hrec⟩ := bind_eq_ok h
    have key : ∃ G1, ReadbackPostIn A rows G Δ (ctl st engine) e3 G1 ∧
        ∀ f, result1 = .Err f → FailureAt G1 Δ e3 f := by
      cases result with
      | Ok error1 =>
        obtain ⟨⟨o1, back⟩, -, hstep⟩ := bind_eq_ok hstep
        simp only [Aeneas.Std.uncurry_apply_pair] at hstep
        split at hstep
        · obtain ⟨⟨r1, engine3⟩, hquote, hstep⟩ := bind_eq_ok hstep
          obtain ⟨a, hra, hba, hal⟩ := hb0
          obtain ⟨G1, hp, -, -, hf⟩ := quote_readback hinvS hoS hra hba hal hquote
          cases r1 with
          | Ok ty =>
            iterate 3 obtain ⟨_, _, hstep⟩ := bind_eq_ok hstep
            cases Result.ok_injective hstep
            exact ⟨G1, hp, fun f hf' => by cases hf'⟩
          | Err failure =>
            cases Result.ok_injective hstep
            exact ⟨G1, hp, fun f hf' => hf _ rfl⟩
        · cases Result.ok_injective hstep
          exact ⟨G, ReadbackPostIn.refl hinvS hoS, fun f hf' => by cases hf'⟩
      | Err failure =>
        obtain ⟨⟨u, engine3⟩, hbf, hstep⟩ := bind_eq_ok hstep
        have hf1 := binder_failure_failureOK (en := ctl st engine) (hres failure rfl) hb0 hbf
        obtain ⟨o3, rfl⟩ := binder_failure_engine_eq hbf
        have hp3 := ReadbackPostIn.of_engine hoS (EnginePost.of_failure (o := o3) hinvS)
        cases binder with
        | none =>
          cases Result.ok_injective hstep
          exact ⟨G, hp3, fun f hf' => hf1⟩
        | some binder1 =>
          obtain ⟨⟨u2, engine4⟩, hsb, hstep⟩ := bind_eq_ok hstep
          cases Result.ok_injective hstep
          have hf2 := source_binder_failureOK hf1 hsb
          obtain ⟨o4, rfl⟩ := source_binder_engine_eq hsb
          exact ⟨G, hp3.trans (ReadbackPostIn.of_engine hp3.outer (EnginePost.of_failure (o := o4) hp3.inv)),
            fun f hf' => hf2⟩
    obtain ⟨G1, hp, hf1⟩ := key
    have hqp1 : ReadbackPostIn A rows G0 Δ en (ctl (stateOf en) e3) G1 := by
      have := ReadbackPostIn.atState (en := ctl st engine) (stateOf en) hp
      exact hqp.trans this
    exact ih _ e3 result1 out hrec G0 G1 hqp1
      (fun b hb => ValAt.mono hp.ext hp.ghost (hbs b (by rw [he]; exact .tail _ hb))) hf1

/-- `exception` (`diagnostic.rs:285-334`) on a refusal whose payload reads where it was recorded: it builds the
message at the recorded state, records the binders, restores the engine's own state, and starts over on a
replacement refusal. The engine it returns extends the one it was given. -/
theorem exception_frame {Δ : Ctx} :
    ∀ (e : nbe.Engine) (f : nbe.Failure) (e1 : env.Environment) (c : synthetic.Context) out,
      nbe.diagnostic.exception_loop0 e f e1 c = Result.ok out →
      ∀ G, Inv (worldIn A e) G Δ e → OuterOKIn A rows e →
        FailureOK G Δ (EngineRd e) (fun x => x.val < termLen e.t.scope) f →
        ∃ G', ReadbackPostIn A rows G Δ e out.2 G' := by
  partial_induct nbe.diagnostic.exception_loop0
  intro loop ih e f e1 c out h G hinv ho hf
  obtain ⟨sres, hsres, h⟩ := bind_eq_ok h
  cases f with
  | Error err =>
    cases Result.ok_injective hsres
    cases Result.ok_injective h
    exact ⟨G, .refl hinv ho⟩
  | Diagnostic p =>
    simp only at hsres
    obtain ⟨saved, hsv, hsres⟩ := bind_eq_ok hsres
    cases state_eq hsv
    obtain ⟨engine, hre, hsres⟩ := bind_eq_ok hsres
    cases restore_eq hre
    obtain ⟨⟨result, engine1⟩, hb, hsres⟩ := bind_eq_ok hsres
    obtain ⟨G1, hp1, hr1⟩ := build_frame (Inv.atState p.state hinv) (OuterOKIn.atState p.state ho) hf.1 hb
    obtain ⟨iter, hit, hsres⟩ := bind_eq_ok hsres
    have hiv : iter.val = p.binders.val := by
      unfold alloc.vec.IntoIteratorVec.into_iter at hit
      cases Result.ok_injective hit
      rfl
    obtain ⟨⟨e2, result1⟩, hloop, hsres⟩ := bind_eq_ok hsres
    obtain ⟨engine2, hre2, hsres⟩ := bind_eq_ok hsres
    cases restore_eq hre2
    have hqp1 : ReadbackPostIn A rows G Δ e (ctl (stateOf e) engine1) G1 := by
      have := ReadbackPostIn.atState (en := ctl p.state e) (stateOf e) hp1
      exact this
    obtain ⟨G2, hqp2, hf2⟩ := exception_binders_frame (en := e) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hloop G G1 hqp1
      (fun b hb => ValAt.mono hp1.ext hp1.ghost (hf.2 b (by rw [← hiv]; exact hb))) hr1
    cases result1 with
    | Ok error1 =>
      cases Result.ok_injective hsres
      cases Result.ok_injective h
      exact ⟨G2, hqp2⟩
    | Err u =>
      obtain ⟨⟨failure1, engine4⟩, htf, hsres⟩ := bind_eq_ok hsres
      cases Result.ok_injective hsres
      obtain ⟨hsome, rfl⟩ := take_failure_ok htf
      have hq := hqp2.trans (ReadbackPostIn.of_engine hqp2.outer (EnginePost.of_failure (o := none) hqp2.inv))
      obtain ⟨G3, hqp3⟩ := ih _ _ _ _ _ h G2 hq.inv hq.outer (hf2 u rfl failure1 hsome)
      exact ⟨G3, hq.trans hqp3⟩

/-- `verdict` (`diagnostic.rs`) on a refusal: with a native verdict already wanted it returns the engine as it is;
otherwise it reads the refusal back. Either way the engine it returns extends the one it was given. -/
theorem verdict_frameIn {G : Ghost} {Δ : Ctx}
    {en en' : nbe.Engine} {T : Type} {f : nbe.Fail} {r : core.result.Result T (error_ast.Error error.Diagnostic)}
    (hinv : Inv (worldIn A en) G Δ en) (ho : OuterOKIn A rows en) (hf : FailureAt G Δ en f)
    (h : nbe.diagnostic.verdict en (.Err f) = Result.ok (r, en')) : ∃ G', ReadbackPostIn A rows G Δ en en' G' := by
  unfold nbe.diagnostic.verdict at h
  obtain ⟨⟨failure, engine1⟩, htf, h⟩ := bind_eq_ok h
  obtain ⟨hsome, rfl⟩ := take_failure_ok htf
  have hp0 := ReadbackPostIn.of_engine ho (EnginePost.of_failure (o := none) hinv)
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨G, hp0⟩
  · obtain ⟨⟨error1, engine2⟩, hex, h⟩ := bind_eq_ok h
    unfold nbe.diagnostic.exception at hex
    obtain ⟨G', hp⟩ := exception_frame _ failure _ _ _ hex G hp0.inv hp0.outer (hf failure hsome)
    obtain ⟨⟨o1, back⟩, -, h⟩ := bind_eq_ok h
    cases o1 with
    | none =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G', hp0.trans hp⟩
    | some lctx =>
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨G', hp0.trans hp⟩

/-- `quote` on a recorded value, with native authorization. -/
theorem quote_val {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 nbe.Fail} (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hv : ValAt G Δ (EngineRd en) en.d v) (h : nbe.Engine.quote en v = Result.ok (r, en')) :
    ∃ G', ReadbackPost rows G Δ en en' G' ∧ QuoteOut r en' ∧ ∀ f, r = .Err f → FailureAt G' Δ en' f :=
  quote_valIn (A := true) hinv (ho.toIn true) hv h
end Layered.Session

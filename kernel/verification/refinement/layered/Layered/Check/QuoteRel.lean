import Layered.Check.ConeTaint
import Layered.Check.InferHeads

/-!
# Operational Read-Back Relation (`Quotes`) and Cone Preservation for `Checker::whnf`

This module defines the operational read-back relation `Quotes W T Δ v e` between a semantic value
`v : CVal` and the syntax handle `e : U32` emitted by `nbe.Engine.quote`, proves it by fixpoint
induction over `Proof.Quote`, and combines it with `ConeTaint` (`derives_goodVal` and
`derives_infer_full_termAllowed`) to prove cone preservation (`checker_whnf_cone` and
`checker_pi_cone`) even when pending safe definitions unfold unsafe recursors during `whnf`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement hiding World
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Operational read-back relation `Quotes` -/

/-- Operational read-back relation: `e` is a syntax DAG produced by `Engine::quote` on `v` in
world `W`, local table `T`, and context `Δ`. -/
private inductive Quotes (W : World) (T : LocalTable) (Δ : Ctx) : CVal → U32 → Prop where
  | sort {u e l} : W.node e = some (.«Sort» l) → Quotes W T Δ (.sort u) e
  | nat {k n e} : W.node e = some (.Nat n) → Quotes W T Δ (.nat k) e
  | str {e₀ e s} : W.node e = some (.Str s) → Quotes W T Δ (.str e₀) e
  | var {lvl ty e i} : W.node e = some (.Bound i) → Quotes W T Δ (.neutral (.rigid lvl ty) List.nil) e
  | loc {lid idx ty val e} : W.node e = some (.Free idx) →
      Quotes W T Δ (.neutral (.loc lid idx ty val) List.nil) e
  | const {n us c e ls} : W.node e = some (.Const n ls) →
      Quotes W T Δ (.neutral (.const n us c) List.nil) e
  | proj {n i recv e er} : W.node e = some (.Proj n i er) → Quotes W T Δ recv er →
      Quotes W T Δ (.neutral (.proj n i.val recv) List.nil) e
  | stuck {fn e} : StuckHead fn → Quotes W T Δ fn e →
      Quotes W T Δ (.neutral (.stuck fn) List.nil) e
  | letVal {v ty args r e} :
      Replays W T Δ (.applySpine v args r) →
      Quotes W T Δ r e →
      Quotes W T Δ (.neutral (.letVal v ty) args) e
  | app {h args a e ef ea} : (∀ v ty, h ≠ .letVal v ty) → W.node e = some (.App ef ea) →
      Quotes W T Δ (.neutral h args) ef → Quotes W T Δ a ea →
      Quotes W T Δ (.neutral h (args ++ [a])) e
  | lam {d σ b D k r e ed eb} :
      Replays W T Δ (.dom (.lam d σ b) D) →
      Replays W T Δ (.apply (.lam d σ b) (.rigidVar k D) r) →
      W.node e = some (.Lam ed eb) →
      Quotes W T Δ D ed → Quotes W T Δ r eb →
      Quotes W T Δ (.lam d σ b) e
  | pi {p D k r e ed eb} : IsPi p →
      Replays W T Δ (.dom p D) →
      Replays W T Δ (.inst p (.rigidVar k D) r) →
      W.node e = some (.Pi ed eb) →
      Quotes W T Δ D ed → Quotes W T Δ r eb →
      Quotes W T Δ p e

/-- `Quotes` is monotone in world extension and local-table growth. -/
private theorem Quotes.mono {W W' : World} {T T' : LocalTable} {Δ : Ctx} {v : CVal} {e : U32}
    (hX : WorldExtends W W') (hT : LocalTable.Grows T T') (hq : Quotes W T Δ v e) :
    Quotes W' T' Δ v e := by
  induction hq with
  | sort hn => exact .sort (hX.node _ _ hn)
  | nat hn => exact .nat (hX.node _ _ hn)
  | str hn => exact .str (hX.node _ _ hn)
  | var hn => exact .var (hX.node _ _ hn)
  | loc hn => exact .loc (hX.node _ _ hn)
  | const hn => exact .const (hX.node _ _ hn)
  | proj hn _ ih => exact .proj (hX.node _ _ hn) ih
  | stuck hst _ ih => exact .stuck hst ih
  | letVal hap _ ih => exact .letVal (hap.mono hX hT) ih
  | app hnl hn _ _ ihf iha => exact .app hnl (hX.node _ _ hn) ihf iha
  | lam hd hap hn _ _ ihd ihr =>
    exact .lam (hd.mono hX hT) (hap.mono hX hT) (hX.node _ _ hn) ihd ihr
  | pi hpi hd hin hn _ _ ihd ihr =>
    exact .pi hpi (hd.mono hX hT) (hin.mono hX hT) (hX.node _ _ hn) ihd ihr

/-- No quoted neutral value with a non-`letVal` head has a `.Lam` root node. -/
private theorem quotes_neutral_not_lam {W : World} {T : LocalTable} {Δ : Ctx} {h : CHead} {args : List CVal}
    {e : U32} (hnl : ∀ v ty, h ≠ .letVal v ty) (hq : Quotes W T Δ (.neutral h args) e) :
    ∀ d b, W.node e ≠ some (.Lam d b) := by
  cases hq with
  | var hn => intro _ _ h; rw [hn] at h; cases h
  | loc hn => intro _ _ h; rw [hn] at h; cases h
  | const hn => intro _ _ h; rw [hn] at h; cases h
  | proj hn _ => intro _ _ h; rw [hn] at h; cases h
  | stuck hst hqf =>
    cases hqf with
    | sort hn | nat hn | str hn | pi _ _ _ hn _ _ => intro _ _ h; rw [hn] at h; cases h
    | var _ | loc _ | const _ | proj _ _ | stuck _ _ | letVal _ _ | app _ _ _ _ | lam _ _ _ _ _ => cases hst
  | letVal _ _ => exact absurd rfl (hnl _ _)
  | app _ hn _ _ => intro _ _ h; rw [hn] at h; cases h
  | pi hpi _ _ _ _ _ => cases hpi

/-- Every term produced by `Quotes` is let-free and beta-normal at `.App` nodes (`NoLet`). -/
private theorem Quotes.noLet {W : World} {T : LocalTable} {Δ : Ctx} {v : CVal} {e : U32}
    (hq : Quotes W T Δ v e) : NoLet W.node e := by
  induction hq with
  | sort hn => exact .sort hn
  | nat hn => exact .nat hn
  | str hn => exact .str hn
  | var hn => exact .bound hn
  | loc hn => exact .free hn
  | const hn => exact .const hn
  | proj hn _ ih => exact .proj hn ih
  | stuck _ _ ih => exact ih
  | letVal _ _ ih => exact ih
  | app hnl hn hqf _ ihf iha => exact .app hn (quotes_neutral_not_lam hnl hqf) ihf iha
  | lam _ _ hn _ _ ihd ihr => exact .lam hn ihd ihr
  | pi _ _ _ hn _ _ ihd ihr => exact .pi hn ihd ihr

/-- Quoting a neutral constant application always exposes the constant head in `CTermConsts`. -/
private theorem quotes_neutral_const_mem {W : World} {T : LocalTable} {Δ : Ctx} {n : U32} {us : List Lvl}
    {c : nbe.Class} : ∀ {args : List CVal} {e : U32},
    Quotes W T Δ (.neutral (.const n us c) args) e → CTermConsts W.node e n := by
  intro args e hq
  generalize hv : CVal.neutral (.const n us c) args = v at hq
  induction hq generalizing args with
  | const hn => cases hv; exact .const hn
  | app _ hn _ _ ihf _ =>
    cases hv
    exact .appL hn (ihf rfl)
  | pi hpi _ _ _ _ _ => rw [← hv] at hpi; cases hpi
  | _ => cases hv

private theorem derives_eval_tainted_head {W : World} {Δ : Ctx} :
    ∀ {e : U32} {xlen : Nat} {oa : List U32} {fv : U32} {xa : List U32} {σ : CEnv} {v : CVal},
      TaintedIHNode W e xlen oa fv xa →
      Derives W Δ (.eval σ e v) →
      match xlen with
      | 0 => ∃ target us c args, ¬ SafeDecl W target ∧ v = .neutral (.const target us c) args
      | k + 1 => ∃ d σ' b, v = .lam d σ' b ∧ TaintedIHNode W b k oa fv xa := by
  intro e xlen oa fv xa σ v ht hev
  cases xlen with
  | zero =>
    obtain ⟨body, hd, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
      hl, hp, hhd, huns, htd, htk, _⟩ := ht
    cases hl
    have work : ∀ {xs : List U32} {u : U32} {w : CVal},
        PhysApps W.node hd xs u → Derives W Δ (.eval σ u w) →
        ∃ ls c args, W.ClassFits target c ∧ w = .neutral (.const target ls c) args := by
      intro xs
      induction xs using List.reverseRecOn with
      | nil =>
        intro u w hp' hev'
        generalize hxs : (List.nil : List U32) = xs0 at hp'
        cases hp' with
        | nil =>
          cases hev' with
          | const hn _ hfit hwEq =>
            rw [hhd] at hn; cases hn
            exact ⟨_, _, List.nil, hfit, hwEq⟩
          | bound hn _ | free hn _ _ | sort hn _ _ | nat hn | str hn | lam hn _ _ | pi hn _ _ | app hn _ _ _ | letE hn _ _ | proj hn _ _ =>
            rw [hhd] at hn; cases hn
        | snoc _ _ =>
          exfalso; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hxs.symm
      | append_singleton ys y ih =>
        intro u w hp' hev'
        obtain ⟨u', hp'', happ⟩ := physApps_snoc_inv hp'
        cases hev' with
        | app hn hevf _ hap =>
          rw [happ] at hn; cases hn
          obtain ⟨ls, c, args, hfit, rfl⟩ := ih hp'' hevf
          cases hap with
          | neutralApp _ => exact ⟨ls, c, args ++ [_], hfit, rfl⟩
          | stuckApp hst => cases hst
        | bound hn _ | free hn _ _ | sort hn _ _ | const hn _ _ _ | nat hn | str hn | lam hn _ _ | pi hn _ _ | letE hn _ _ | proj hn _ _ =>
          rw [happ] at hn; cases hn
    obtain ⟨ls, c, args, _, rfl⟩ := work hp hev
    exact ⟨target, ls, c, args, huns, rfl⟩
  | succ k =>
    obtain ⟨body, hd, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
      hl, hp, hhd, huns, htd, htk, h1, h2, h3, h4, h5, h6⟩ := ht
    cases hl with
    | succ hlam hl' =>
      cases hev with
      | lam hn _ _ =>
        rw [hlam] at hn; cases hn
        exact ⟨_, _, _, rfl, body, hd, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin,
          trules, tk, tind, hl', hp, hhd, huns, htd, htk, h1, h2,
          (fun a ha => let ⟨j, hnj, hj⟩ := h3 a ha; ⟨j, hnj, by omega⟩),
          h4, (let ⟨fj, hnf, hfj⟩ := h5; ⟨fj, hnf, by omega⟩), h6⟩
      | bound hn _ | free hn _ _ | sort hn _ _ | const hn _ _ _ | nat hn | str hn | pi hn _ _ | app hn _ _ _ | letE hn _ _ | proj hn _ _ =>
        rw [hlam] at hn; cases hn

/-- Quoting any tainted IH lambda always emits a syntax tree containing an unsafe constant head. -/
private theorem quotes_tainted_lam_unsafe {W : World} {T : LocalTable} {Δ : Ctx} :
    ∀ {k : Nat} {d : U32} {σ : CEnv} {b : U32} {oa : List U32} {fv : U32} {xa : List U32} {e : U32},
      TaintedIHNode W b k oa fv xa →
      Quotes W T Δ (.lam d σ b) e →
      ∃ c, CTermConsts W.node e c ∧ ¬ SafeDecl W c := by
  intro k
  induction k with
  | zero =>
    intro d σ b oa fv xa e ht hq
    cases hq with
    | lam _ hap hn _ hqb =>
      have hapD := Replays.derives_current hap
      cases hapD with
      | beta hev =>
        obtain ⟨target, us, c, args, huns, rfl⟩ := derives_eval_tainted_head ht hev
        exact ⟨target, .lamBody hn (quotes_neutral_const_mem hqb), huns⟩
      | stuckApp hs => cases hs
    | pi hpi _ _ _ _ _ => cases hpi
  | succ k ih =>
    intro d σ b oa fv xa e ht hq
    cases hq with
    | lam _ hap hn _ hqb =>
      have hapD := Replays.derives_current hap
      cases hapD with
      | beta hev =>
        obtain ⟨d', σ', b', rfl, ht'⟩ := derives_eval_tainted_head ht hev
        obtain ⟨c, hc, huns⟩ := ih ht' hqb
        exact ⟨c, .lamBody hn hc, huns⟩
      | stuckApp hs => cases hs
    | pi hpi _ _ _ _ _ => cases hpi

/-- If `Quotes W T Δ v e` holds for a `GoodVal` value `v` and every constant head of `e` is safe
in `W`, then `e` satisfies `Allowed W K P_proj AllowNat AllowStr F e`. -/
private theorem allowed_of_pi {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop}
    {F : Nat → Prop} {e ed eb : U32} (hn : W.node e = some (.Pi ed eb))
    (hcad : Allowed W K P_proj AllowNat AllowStr F ed)
    (hcab : Allowed W K P_proj AllowNat AllowStr F eb) :
    Allowed W K P_proj AllowNat AllowStr F e :=
  ⟨⟨fun c hc => by
      cases hc with
      | piDom hn' hc' => rw [hn] at hn'; cases hn'; exact hcad.1.1 c hc'
      | piBody hn' hc' => rw [hn] at hn'; cases hn'; exact hcab.1.1 c hc'
      | _ => simp_all,
    fun i hi => by
      cases hi with
      | piDom hn' hi' => rw [hn] at hn'; cases hn'; exact hcad.1.2.1 i hi'
      | piBody hn' hi' => rw [hn] at hn'; cases hn'; exact hcab.1.2.1 i hi'
      | _ => simp_all,
    fun ht => by
      cases ht with
      | piDom hn' ht' => rw [hn] at hn'; cases hn'; exact hcad.1.2.2.1 ht'
      | piBody hn' ht' => rw [hn] at hn'; cases hn'; exact hcab.1.2.2.1 ht'
      | _ => simp_all,
    fun hs => by
      cases hs with
      | piDom hn' hs' => rw [hn] at hn'; cases hn'; exact hcad.1.2.2.2 hs'
      | piBody hn' hs' => rw [hn] at hn'; cases hn'; exact hcab.1.2.2.2 hs'
      | _ => simp_all⟩, fun c hc => by
      cases hc with
      | piDom hn' hc' => rw [hn] at hn'; cases hn'; exact hcad.2 c hc'
      | piBody hn' hc' => rw [hn] at hn'; cases hn'; exact hcab.2 c hc'
      | _ => simp_all⟩

private theorem allowed_of_lam {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop}
    {F : Nat → Prop} {e ed eb : U32} (hn : W.node e = some (.Lam ed eb))
    (hcad : Allowed W K P_proj AllowNat AllowStr F ed)
    (hcab : Allowed W K P_proj AllowNat AllowStr F eb) :
    Allowed W K P_proj AllowNat AllowStr F e :=
  ⟨⟨fun c hc => by
      cases hc with
      | lamDom hn' hc' => rw [hn] at hn'; cases hn'; exact hcad.1.1 c hc'
      | lamBody hn' hc' => rw [hn] at hn'; cases hn'; exact hcab.1.1 c hc'
      | _ => simp_all,
    fun i hi => by
      cases hi with
      | lamDom hn' hi' => rw [hn] at hn'; cases hn'; exact hcad.1.2.1 i hi'
      | lamBody hn' hi' => rw [hn] at hn'; cases hn'; exact hcab.1.2.1 i hi'
      | _ => simp_all,
    fun ht => by
      cases ht with
      | lamDom hn' ht' => rw [hn] at hn'; cases hn'; exact hcad.1.2.2.1 ht'
      | lamBody hn' ht' => rw [hn] at hn'; cases hn'; exact hcab.1.2.2.1 ht'
      | _ => simp_all,
    fun hs => by
      cases hs with
      | lamDom hn' hs' => rw [hn] at hn'; cases hn'; exact hcad.1.2.2.2 hs'
      | lamBody hn' hs' => rw [hn] at hn'; cases hn'; exact hcab.1.2.2.2 hs'
      | _ => simp_all⟩, fun c hc => by
      cases hc with
      | lamDom hn' hc' => rw [hn] at hn'; cases hn'; exact hcad.2 c hc'
      | lamBody hn' hc' => rw [hn] at hn'; cases hn'; exact hcab.2 c hc'
      | _ => simp_all⟩

private theorem quotes_allowed {W : World} {T : LocalTable} {Δ : Ctx} {K P_proj : U32 → Prop}
    {AllowNat AllowStr : Prop} {F : Nat → Prop}
    (hW : ConeEvalWorld W K P_proj AllowNat AllowStr) (hLoc : LocalsAllowedFor W T Δ.context K P_proj AllowNat AllowStr F) :
    ∀ {v : CVal} {e : U32},
      GoodVal W K P_proj AllowNat AllowStr F v →
      Quotes W T Δ v e →
      (∀ c, CTermConsts W.node e c → SafeDecl W c) →
      Allowed W K P_proj AllowNat AllowStr F e := by
  intro v e hv hq hsafe
  induction hq with
  | sort hn =>
    exact ⟨⟨fun c hc => by cases hc <;> simp_all, fun i hi => by cases hi <;> simp_all,
      fun ht => by cases ht <;> simp_all, fun hs => by cases hs <;> simp_all⟩, fun c hc => by cases hc <;> simp_all⟩
  | nat hn =>
    exact ⟨⟨fun c hc => by cases hc <;> simp_all, fun i hi => by cases hi <;> simp_all,
      fun _ => hv, fun hs => by cases hs <;> simp_all⟩, fun c hc => by cases hc <;> simp_all⟩
  | str hn =>
    exact ⟨⟨fun c hc => by cases hc <;> simp_all, fun i hi => by cases hi <;> simp_all,
      fun ht => by cases ht <;> simp_all, fun _ => hv⟩, fun c hc => by cases hc <;> simp_all⟩
  | var hn =>
    exact ⟨⟨fun c hc => by cases hc <;> simp_all, fun i hi => by cases hi <;> simp_all,
      fun ht => by cases ht <;> simp_all, fun hs => by cases hs <;> simp_all⟩, fun c hc => by cases hc <;> simp_all⟩
  | loc hn =>
    exact ⟨⟨fun c hc => by cases hc <;> simp_all,
      fun i hi => by
        cases hi with
        | free hn' => rw [hn] at hn'; cases hn'; exact hv.1.1
        | _ => simp_all,
      fun ht => by cases ht <;> simp_all, fun hs => by cases hs <;> simp_all⟩, fun c hc => by cases hc <;> simp_all⟩
  | const hn =>
    exact ⟨⟨fun c hc => by
        cases hc with
        | const hn' => rw [hn] at hn'; cases hn'; exact hv.1
        | _ => simp_all,
      fun i hi => by cases hi <;> simp_all,
      fun ht => by cases ht <;> simp_all, fun hs => by cases hs <;> simp_all⟩, fun c hc => by
        cases hc with
        | const hn' => rw [hn] at hn'; cases hn'; exact .inl hv.1
        | _ => simp_all⟩
  | proj hn _ ih =>
    have hr := ih hv.1.2 (fun c hc => hsafe c (.projRecv hn hc))
    exact ⟨⟨fun c hc => by
        cases hc with
        | projRecv hn' hc' => rw [hn] at hn'; cases hn'; exact hr.1.1 c hc'
        | _ => simp_all,
      fun i hi => by
        cases hi with
        | projRecv hn' hi' => rw [hn] at hn'; cases hn'; exact hr.1.2.1 i hi'
        | _ => simp_all,
      fun ht => by
        cases ht with
        | projRecv hn' ht' => rw [hn] at hn'; cases hn'; exact hr.1.2.2.1 ht'
        | _ => simp_all,
      fun hs => by
        cases hs with
        | projRecv hn' hs' => rw [hn] at hn'; cases hn'; exact hr.1.2.2.2 hs'
        | _ => simp_all⟩, fun c hc => by
        cases hc with
        | projOwner hn' => rw [hn] at hn'; cases hn'; exact hv.1.1
        | projRecv hn' hc' => rw [hn] at hn'; cases hn'; exact hr.2 c hc'
        | _ => simp_all⟩
  | stuck _ _ ih => exact ih hv.1 hsafe
  | letVal hap _ ih =>
    exact ih ((derives_goodVal hW (Replays.derives_current hap) hLoc).1 hv.1.1 hv.2) hsafe
  | @app h args a e ef ea hnl hn hqf _ ihf iha =>
    have hfg : GoodVal W K P_proj AllowNat AllowStr F (.neutral h args) ∧ GoodVal W K P_proj AllowNat AllowStr F a := by
      cases h with
      | const n us c =>
        have hns : SafeDecl W n := hsafe n (.appL hn (quotes_neutral_const_mem hqf))
        have hsp := goodVal_of_safe_const hv hns
        have hsp' := goodSpine_iff.mp hsp
        refine ⟨⟨hv.1, goodRecSpine_iff.mpr fun i x hx _ =>
            hsp' x (List.mem_append_left _ (List.mem_of_getElem? hx))⟩,
          hsp' a (List.mem_append_right _ List.mem_cons_self)⟩
      | letVal _ _ => exact absurd rfl (hnl _ _)
      | rigid _ _ | loc _ _ _ _ | proj _ _ _ | stuck _ =>
        have hsp' := goodSpine_iff.mp hv.2
        exact ⟨⟨hv.1, goodSpine_iff.mpr fun x hx => hsp' x (List.mem_append_left _ hx)⟩,
          hsp' a (List.mem_append_right _ List.mem_cons_self)⟩
    have hcaf := ihf hfg.1 (fun c hc => hsafe c (.appL hn hc))
    have hcaa := iha hfg.2 (fun c hc => hsafe c (.appR hn hc))
    exact ⟨⟨fun c hc => by
        cases hc with
        | appL hn' hc' => rw [hn] at hn'; cases hn'; exact hcaf.1.1 c hc'
        | appR hn' hc' => rw [hn] at hn'; cases hn'; exact hcaa.1.1 c hc'
        | _ => simp_all,
      fun i hi => by
        cases hi with
        | appL hn' hi' => rw [hn] at hn'; cases hn'; exact hcaf.1.2.1 i hi'
        | appR hn' hi' => rw [hn] at hn'; cases hn'; exact hcaa.1.2.1 i hi'
        | _ => simp_all,
      fun ht => by
        cases ht with
        | appL hn' ht' => rw [hn] at hn'; cases hn'; exact hcaf.1.2.2.1 ht'
        | appR hn' ht' => rw [hn] at hn'; cases hn'; exact hcaa.1.2.2.1 ht'
        | _ => simp_all,
      fun hs => by
        cases hs with
        | appL hn' hs' => rw [hn] at hn'; cases hn'; exact hcaf.1.2.2.2 hs'
        | appR hn' hs' => rw [hn] at hn'; cases hn'; exact hcaa.1.2.2.2 hs'
        | _ => simp_all⟩, fun c hc => by
        cases hc with
        | appL hn' hc' => rw [hn] at hn'; cases hn'; exact hcaf.2 c hc'
        | appR hn' hc' => rw [hn] at hn'; cases hn'; exact hcaa.2 c hc'
        | _ => simp_all⟩
  | @lam d σ b D k r e ed eb hdom hap hn hqd hqb ihd ihb =>
    have hclean : ¬ ∃ k oa fv xa, TaintedIHNode W b k oa fv xa := by
      rintro ⟨k', oa, fv, xa, ht⟩
      obtain ⟨c, hc, huns⟩ := quotes_tainted_lam_unsafe ht (.lam hdom hap hn hqd hqb)
      exact huns (hsafe c hc)
    have hD : GoodVal W K P_proj AllowNat AllowStr F D :=
      derives_goodVal hW (Replays.derives_current hdom) hLoc hv (fun _ _ _ heq => by cases heq; exact hclean)
    have hr : GoodVal W K P_proj AllowNat AllowStr F r :=
      (derives_goodVal hW (Replays.derives_current hap) hLoc).1 hv ⟨hD, trivial⟩
    have hcad := ihd hD (fun c hc => hsafe c (.lamDom hn hc))
    have hcab := ihb hr (fun c hc => hsafe c (.lamBody hn hc))
    exact allowed_of_lam hn hcad hcab
  | @pi p D k r e ed eb hpi hdom hinst hn hqd hqb ihd ihb =>
    have hD : GoodVal W K P_proj AllowNat AllowStr F D :=
      derives_goodVal hW (Replays.derives_current hdom) hLoc hv (fun _ _ _ heq => by rw [heq] at hpi; cases hpi)
    have hr : GoodVal W K P_proj AllowNat AllowStr F r :=
      derives_goodVal hW (Replays.derives_current hinst) hLoc hv ⟨hD, trivial⟩
    have hcad := ihd hD (fun c hc => hsafe c (.piDom hn hc))
    have hcab := ihb hr (fun c hc => hsafe c (.piBody hn hc))
    exact allowed_of_pi hn hcad hcab

/-! ### `Engine::quote` satisfies `Quotes` -/

section QuoteProof

variable {rows : U32 → Option env.Decl}

private theorem quotes_of_found {en : nbe.Engine} {G : Ghost} {Δ : Ctx} {v : CVal}
    {n : expr_ast.Node} {i : U32} (hfd : Found en.t.scope n i)
    (h : ∀ old, (engineWorld en).node i = some old → NodeSame old n →
      Quotes (engineWorld en) G.locals Δ v i) :
    Quotes (engineWorld en) G.locals Δ v i := by
  obtain ⟨old, hc, hs⟩ := hfd
  exact h old hc hs

/-- Contract predicates for `Proof.Quote.induct` proving `Quotes`. -/
private def QuoteRelSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn en v = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ e, r = .Ok e → Quotes (engineWorld en') G'.locals Δ a e

private def QuoteRelCallSpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine.quote.closure → nbe.Engine → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) :
    Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a → a.Below en.d.val →
    (G.handles.val v).Allows Δ →
    fn v en = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ e, r = .Ok e → Quotes (engineWorld en') G'.locals Δ a e

private def QuoteRelBodySpec (rows : U32 → Option env.Decl)
    (fn : nbe.Engine → nbe.V → nbe.V → Result ((core.result.Result U32 nbe.Fail) × nbe.Engine)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v x : nbe.V} {a b : CVal}
    {r : core.result.Result U32 nbe.Fail},
    Inv (engineWorld en) G Δ en → OuterOK rows en → ReadsVal (EngineRd en) v a →
    ((∃ d σ body, a = .lam d σ body) ∨ IsPi a) →
    ReadsVal (EngineRd en) x b → a.Below en.d.val → b.Below en.d.val →
    (G.handles.val v).Allows Δ → (G.handles.val x).Allows Δ →
    fn en v x = Result.ok (r, en') →
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ e, r = .Ok e →
        (∃ d σ body rb, a = .lam d σ body ∧
          Replays (engineWorld en') G'.locals Δ (.apply a b rb) ∧
          Quotes (engineWorld en') G'.locals Δ rb e) ∨
        (IsPi a ∧ ∃ rb, Replays (engineWorld en') G'.locals Δ (.inst a b rb) ∧
          Quotes (engineWorld en') G'.locals Δ rb e)

private def QuoteRelLoopSpec (rows : U32 → Option env.Decl)
    (fn : core.ops.range.Range Usize → nbe.Engine → U32 → U32 →
      Result ((nbe.Engine × U32) ⊕ QuoteReply)) : Prop :=
  ∀ {G : Ghost} {Δ : Ctx} {iter : core.ops.range.Range Usize} {en : nbe.Engine}
    {e start : U32} {ch : CHead} {es : List CVal}
    {out : (nbe.Engine × U32) ⊕ QuoteReply},
    Inv (engineWorld en) G Δ en → OuterOK rows en → e.val < termLen en.t.scope →
    (∀ x ty, ch ≠ .letVal x ty) →
    iter.«end».val = es.length → iter.start.val ≤ es.length →
    Quotes (engineWorld en) G.locals Δ (.neutral ch (es.take iter.start.val)) e →
    (∀ j, iter.start.val ≤ j → j < iter.«end».val →
      ∃ w a, en.s.spine_args.val[start.val + j]? = some w ∧
        ReadsVal (EngineRd en) w a ∧ a.Below en.d.val ∧ (G.handles.val w).Allows Δ ∧
        es[j]? = some a) →
    fn iter en e start = Result.ok out →
    match out with
    | .inl (en', e') =>
        ∃ G', QuotePost rows G Δ en en' G' ∧ e'.val < termLen en'.t.scope ∧
          Quotes (engineWorld en') G'.locals Δ (.neutral ch es) e'
    | .inr (r, en') =>
        ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
          ∀ e', r = .Ok e' → Quotes (engineWorld en') G'.locals Δ (.neutral ch es) e'

private structure QuoteRelContract (rows : U32 → Option env.Decl) (fs : Proof.Quote.Functions) : Prop where
  quote : QuoteRelSpec rows (Proof.Quote.quote fs)
  call : QuoteRelCallSpec rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once fs)
  body : QuoteRelBodySpec rows (Proof.Quote.quote_body fs)
  loop : QuoteRelLoopSpec rows
    (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1 fs)

private theorem quoteRelSpec_adm : Lean.Order.admissible (QuoteRelSpec rows) := by
  unfold QuoteRelSpec; admissible_call_eq_ok

private theorem quoteRelCallSpec_adm : Lean.Order.admissible (QuoteRelCallSpec rows) := by
  unfold QuoteRelCallSpec; admissible_call_eq_ok

private theorem quoteRelBodySpec_adm : Lean.Order.admissible (QuoteRelBodySpec rows) := by
  unfold QuoteRelBodySpec; admissible_call_eq_ok

private theorem quoteRelLoopSpec_adm : Lean.Order.admissible (QuoteRelLoopSpec rows) := by
  unfold QuoteRelLoopSpec; admissible_call_eq_ok

private theorem quoteRelContract_admissible :
    Lean.Order.admissible (QuoteRelContract rows) :=
  fun c hch hmem =>
  { quote := Proof.Quote.quote.admissible _ quoteRelSpec_adm c hch (fun _ h => (hmem _ h).quote)
    call := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.admissible
      _ quoteRelCallSpec_adm c hch (fun _ h => (hmem _ h).call)
    body := Proof.Quote.quote_body.admissible _ quoteRelBodySpec_adm c hch (fun _ h => (hmem _ h).body)
    loop := Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.admissible
      _ quoteRelLoopSpec_adm c hch (fun _ h => (hmem _ h).loop) }

private theorem quoteRel_fn_step (fs : Proof.Quote.Functions) (hc : QuoteRelContract rows fs) :
    QuoteRelSpec rows (Proof.Quote.quote (Proof.Quote.body fs)) := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  change nbe.Engine.guarded
    ⟨Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once fs⟩
    en v = Result.ok (r, en') at h
  unfold nbe.Engine.guarded at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨fail, next⟩, hfail, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨_, rfl, e, rfl⟩ := fail_depth_limit_engine_eq hfail
    have hp := ReadbackPostIn.of_engine ((ho.toIn true).with_depths en.d i1)
      (EnginePost.of_failure (o := some (.Error e)) (hinv.with_depths en.d i1))
    exact ⟨G, (hp.redepth (en := en) (z := i1) rfl rfl).toQuotePost,
      (fun _ he => by cases he), fun _ he => by cases he⟩
  · obtain ⟨⟨r1, self1⟩, hcall, h⟩ := bind_eq_ok h
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨G', hp, hout, hq⟩ := hc.call (hinv.with_depths en.d i) (ho.with_depths en.d i) hr hb ha hcall
    exact ⟨G', hp.redepth (en := en) (z := i1) rfl hp.d, hout, hq⟩

private theorem quoteRel_loop_step (fs : Proof.Quote.Functions) (hc : QuoteRelContract rows fs) :
    QuoteRelLoopSpec rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1
        (Proof.Quote.body fs)) := by
  intro G Δ iter en e start ch es out hinv ho he hnl hend hle hq hargs h
  dsimp only [Proof.Quote.body,
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1] at h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases range_next_cases hnext with ⟨hge, rfl, rfl⟩ | ⟨hlt, rfl, hs1, he1⟩
  · cases Result.ok_injective h
    have heq : iter.start.val = es.length := by omega
    rw [heq, List.take_length] at hq
    exact ⟨G, QuotePost.refl hinv ho, he, hq⟩
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨w, hw, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, en1⟩, hq1, h⟩ := bind_eq_ok h
    have hi1v : i1.val = start.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_usize_val start
    obtain ⟨w0, a0, hw0, hr0, hb0, ha0, hget0⟩ := hargs iter.start.val (Nat.le_refl _) hlt
    have hi2v : i2.val = start.val + iter.start.val := by
      have hsum := usize_wrapping_add_index_val (slots := en.s.spine_args) hi2
        (by simpa only [hi1v] using hw0)
      simpa only [hi1v] using hsum
    have hww : w0 = w := by
      have := vec_index hw
      rw [hi2v] at this
      exact Option.some.inj (hw0.symm.trans this)
    subst hww
    obtain ⟨G1, hp1, hout1, hqa0⟩ := hc.quote hinv ho hr0 hb0 ha0 hq1
    cases r with
    | Err _ =>
      cases Result.ok_injective h
      exact ⟨G1, hp1, hout1, fun _ he => by cases he⟩
    | Ok val =>
      obtain ⟨⟨e2, t⟩, happ, h⟩ := bind_eq_ok h
      unfold term.Terms.app at happ
      have he1' := hp1.lt ho he
      have hval := hout1 val rfl
      obtain ⟨rf, hrf⟩ := hp1.outer.decodes he1'
      obtain ⟨ra, hra⟩ := hp1.outer.decodes hval
      obtain ⟨hp2In, he2, hfd2⟩ := ReadbackPostIn.node (A := true) hp1.inv (hp1.outer.toIn true)
        (n := .App e val) ⟨rf, ra, rfl, hrf, hra⟩ (fun _ hv => by cases hv) happ
      have hp2 := hp2In.toQuotePost
      have hp12 := hp1.trans hp2
      have hqStep : Quotes (engineWorld { en1 with t }) G1.locals Δ
          (.neutral ch (es.take iter1.start.val)) e2 := by
        have htake : es.take iter1.start.val = es.take iter.start.val ++ [a0] := by
          rw [hs1, List.take_add_one, hget0]; simp
        rw [htake]
        exact quotes_of_found hfd2 fun old hc' hsame => by
          cases old <;> simp only [NodeSame] at hsame
          obtain ⟨hEq1, hEq2⟩ := hsame
          exact .app hnl (hEq1 ▸ hEq2 ▸ hc') (hq.mono hp12.wx hp12.ghost.locals)
            ((hqa0 val rfl).mono hp2.wx hp2.ghost.locals)
      have hrec := hc.loop hp12.inv hp12.outer he2 hnl (by rw [he1]; exact hend) (by rw [hs1]; omega) hqStep
        (fun j hj1 hj2 => by
          rw [hs1] at hj1; rw [he1] at hj2
          obtain ⟨wj, aj, hwj, hrj, hbj, haj, hgetj⟩ := hargs j (by omega) hj2
          exact ⟨wj, aj, hp12.ext.spine_args _ _ hwj, hrj.mono hp12.ext,
            by rw [hp12.d]; exact hbj, by rw [hp12.ghost.valOrigin hrj]; exact haj, hgetj⟩) h
      cases out with
      | inl q =>
        obtain ⟨G2, hp3, hlt3, hq3⟩ := hrec
        exact ⟨G2, hp12.trans hp3, hlt3, hq3⟩
      | inr q =>
        obtain ⟨G2, hp3, hout3, hq3⟩ := hrec
        exact ⟨G2, hp12.trans hp3, hout3, hq3⟩

private theorem quoteRel_body_step (fs : Proof.Quote.Functions) (hc : QuoteRelContract rows fs) :
    QuoteRelBodySpec rows (Proof.Quote.quote_body (Proof.Quote.body fs)) := by
  intro G Δ en en' v x a b r hinv ho hrv hshape hrx hbv hbx hav hax h
  dsimp only [Proof.Quote.body, Proof.Quote.quote_body] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
  obtain ⟨_, _, _, hsv⟩ := view_val_spec hvw hxv
  have hj := LocalOrigin.join_allows hav hax
  split at h
  · obtain ⟨⟨r0, en1⟩, hap, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ := engine_apply_sound (engineWorld en) hinv hrv hrx hbv hbx hav hax hap
    have hp1 := QuotePost.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ he => by cases he⟩
    | Ok val =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hq2⟩ := hc.quote hp1.inv hp1.outer hvr
        (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩) (hus Δ hj) h
      refine ⟨G2, hp1.trans hp2, hout2, fun e he => ?_⟩
      cases hrv with
      | lam hv _ =>
        exact .inl ⟨_, _, _, vr, rfl,
          (Evidence.replays hev hj).mono (hp1.trans hp2).wx hp2.ghost.locals, hq2 e he⟩
      | neutral hv _ _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
        rw [hsv] at hv; cases hv
        simp only at hbb; cases Result.ok_injective hbb; cases ‹false = true›
  · rename_i hnb
    have hpi : IsPi a := by
      rcases hshape with ⟨d, σ, bd, rfl⟩ | hpi
      · exfalso
        cases hrv with
        | lam hv _ =>
          rw [hsv] at hv; cases hv; simp only at hbb; cases Result.ok_injective hbb; exact hnb rfl
      · exact hpi
    obtain ⟨⟨r0, en1⟩, hin, h⟩ := bind_eq_ok h
    obtain ⟨G1, hp1e, hout⟩ :=
      engine_instantiate_sound (engineWorld en) hinv hrv hpi hrx hbv hbx hav hax hin
    have hp1 := QuotePost.of_engine ho hp1e
    cases r0 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G1, hp1, (fun _ he => by cases he), fun _ he => by cases he⟩
    | Ok val =>
      obtain ⟨τ, hτr, hsc, hus, hev⟩ := hout
      obtain ⟨G2, hp2, hout2, hq2⟩ := hc.quote hp1.inv hp1.outer hτr
        (by rw [hp1.d]; exact hsc _ ⟨hbv, hbx⟩) (hus Δ hj) h
      exact ⟨G2, hp1.trans hp2, hout2, fun e he =>
        .inr ⟨hpi, τ, (Evidence.replays hev hj).mono (hp1.trans hp2).wx hp2.ghost.locals, hq2 e he⟩⟩

private theorem quoteRel_binder_step (fs : Proof.Quote.Functions) (hc : QuoteRelContract rows fs)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hr : ReadsVal (EngineRd en) v a)
    (hshape : (∃ d σ body, a = .lam d σ body) ∨ IsPi a)
    (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (h : quoteBinderRun fs en v = Result.ok (r, en')) :
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ e, r = .Ok e → Quotes (engineWorld en') G'.locals Δ a e := by
  unfold quoteBinderRun at h
  obtain ⟨⟨r0, en1⟩, hld, h⟩ := bind_eq_ok h
  obtain ⟨G1, hp1e, hdom⟩ := engine_lam_domain_sound (engineWorld en) hinv hr hshape hb ha hld
  have hp1 := QuotePost.of_engine ho hp1e
  cases r0 with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G1, hp1, (fun _ he => by cases he), fun _ he => by cases he⟩
  | Ok val =>
    obtain ⟨D, hDr, hDsc, hDus, hDev⟩ := hdom
    have hDb : D.Below en1.d.val := by rw [hp1.d]; exact hDsc _ hb
    have hDa : (G1.handles.val val).Allows Δ := hDus Δ ha
    obtain ⟨⟨r1, en2⟩, hqd, h⟩ := bind_eq_ok h
    obtain ⟨G2, hp2, hout2, hqD⟩ := hc.quote hp1.inv hp1.outer hDr hDb hDa hqd
    cases r1 with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G2, hp1.trans hp2, hout2, fun _ he => by cases he⟩
    | Ok val1 =>
      obtain ⟨⟨x, en3⟩, hfr, h⟩ := bind_eq_ok h
      obtain ⟨G3, hp3e, hxr, hxo⟩ := Inv.of_fresh hp2.inv (hDr.mono hp2.ext) hfr
      have hp3 := QuotePost.of_engine hp2.outer hp3e
      have hp12 := hp1.trans hp2
      have hp123 := hp12.trans hp3
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      obtain ⟨⟨res, en4⟩, hqb, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hd2 : en2.d = en.d := hp12.d
      have hiv : i.val = en.d.val + 1 := by
        rw [← Result.ok_injective hi]
        change (en3.d.wrapping_add 1#u32).val = _
        rw [hp3.d, Leap.Refinement.Models.u32_wrapping_add_val _ _ (fresh_level_succ_fits hfr), hd2, show (1#u32).val = 1 from rfl]
      have hxb : (CVal.rigidVar en2.d.val D).Below i.val :=
        .neutral (.rigid (by rw [hd2]; omega) (hDsc _ (CVal.Below.mono (by omega) hb))) (fun _ hm => nomatch hm)
      have hva : (G3.handles.val v).Allows Δ := by rw [hp123.ghost.valOrigin hr]; exact ha
      have hxa : (G3.handles.val x).Allows Δ := by rw [hxo, hp2.ghost.valOrigin hDr]; exact hDa
      obtain ⟨G4, hp4, hout4, hqB⟩ := hc.body (hp3.inv.with_depths i en3.depth) (hp3.outer.with_depths i en3.depth)
        (hr.mono hp123.ext) hshape hxr (CVal.Below.mono (by change en.d.val ≤ i.val; omega) hb) hxb hva hxa hqb
      have hi1v : i1 = en3.d := by
        apply UScalar.eq_of_val_eq
        have h4 : en4.d = i := hp4.d
        rw [u32_sub_one_val hi1 (by rw [h4]; omega), h4, hiv, hp3.d, hd2]
        omega
      have hseg := hp4.redepth (en := en3) (z := en4.depth) rfl hi1v
      have hp1234 := hp123.trans hseg
      cases res with
      | Err _ =>
        obtain ⟨⟨f, en5⟩, hbf, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hp5 := QuotePost.of_engine hseg.outer (EnginePost.of_binder_failure hseg.inv hbf)
        exact ⟨G4, hp1234.trans hp5, (fun _ he => by cases he), fun _ he => by cases he⟩
      | Ok body =>
        obtain ⟨vw2, hvw2, h⟩ := bind_eq_ok h
        obtain ⟨xv2, hxv2, h⟩ := bind_eq_ok h
        obtain ⟨bb, hbb, h⟩ := bind_eq_ok h
        obtain ⟨_, _, _, hsv2⟩ := view_val_spec hvw2 hxv2
        have hlt1 := hseg.lt hp3.outer (hp3.lt hp2.outer (hout2 val1 rfl))
        have hlt2 := hout4 body rfl
        obtain ⟨rd, hrd⟩ := hseg.outer.decodes hlt1
        obtain ⟨rbd, hrbd⟩ := hseg.outer.decodes hlt2
        have hdomRep : Replays (engineWorld en4) G4.locals Δ (.dom a D) :=
          (Evidence.replays hDev ha).mono hp1234.wx ((hp2.trans (hp3.trans hseg)).ghost.locals)
        have hqD4 : Quotes (engineWorld en4) G4.locals Δ D val1 :=
          (hqD val1 rfl).mono (hp3.trans hseg).wx (hp3.trans hseg).ghost.locals
        split at h
        · obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5In, hlt5, hfd5⟩ := ReadbackPostIn.node (A := true) hseg.inv (hseg.outer.toIn true)
            (n := .Lam val1 body) ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          have hp5 := hp5In.toQuotePost
          refine ⟨G4, hp1234.trans hp5, fun e he => by cases he; exact hlt5, fun e he => ?_⟩
          cases he
          rcases hqB body rfl with ⟨d0, σ0, b0, rb, rfl, hap, hqrb⟩ | ⟨hpi, _⟩
          · exact quotes_of_found hfd5 fun old hc' hsame => by
              cases old <;> simp only [NodeSame] at hsame
              obtain ⟨rfl, rfl⟩ := hsame
              exact .lam (hdomRep.mono hp5.wx hp5.ghost.locals)
                (hap.mono hp5.wx hp5.ghost.locals) hc'
                (hqD4.mono hp5.wx hp5.ghost.locals) (hqrb.mono hp5.wx hp5.ghost.locals)
          · exfalso
            have hr4 : ReadsVal (EngineRd { en4 with d := i1 }) v a := hr.mono hp1234.ext
            cases hr4 with
            | lam hv _ => cases hpi
            | pi hv _ | lamType hv _ _ =>
              rw [hsv2] at hv; cases hv; simp only at hbb; cases Result.ok_injective hbb; cases ‹false = true›
            | neutral hv _ _ | sort hv _ | nat hv _ | str hv | unused hv =>
              cases hpi
        · rename_i hnb
          obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨hp5In, hlt5, hfd5⟩ := ReadbackPostIn.node (A := true) hseg.inv (hseg.outer.toIn true)
            (n := .Pi val1 body) ⟨rd, rbd, rfl, hrd, hrbd⟩ (fun _ hv => by cases hv) hn
          have hp5 := hp5In.toQuotePost
          refine ⟨G4, hp1234.trans hp5, fun e he => by cases he; exact hlt5, fun e he => ?_⟩
          cases he
          rcases hqB body rfl with ⟨d0, σ0, b0, _, rfl, _, _⟩ | ⟨hpi, rb, hin, hqrb⟩
          · exfalso
            have hr4 : ReadsVal (EngineRd { en4 with d := i1 }) v (.lam d0 σ0 b0) := hr.mono hp1234.ext
            cases hr4 with
            | lam hv _ =>
              rw [hsv2] at hv; cases hv; simp only at hbb; cases Result.ok_injective hbb; exact hnb rfl
          · exact quotes_of_found hfd5 fun old hc' hsame => by
              cases old <;> simp only [NodeSame] at hsame
              obtain ⟨rfl, rfl⟩ := hsame
              exact .pi hpi (hdomRep.mono hp5.wx hp5.ghost.locals)
                (hin.mono hp5.wx hp5.ghost.locals) hc'
                (hqD4.mono hp5.wx hp5.ghost.locals) (hqrb.mono hp5.wx hp5.ghost.locals)

private def QuoteRelHeadPost (rows : U32 → Option env.Decl) (G : Ghost) (Δ : Ctx)
    (en : nbe.Engine) (ch : CHead) (es : List CVal) (sp : U32) (s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply) : Prop :=
  (∃ G1 E hd' e1, s = .inl (E, hd', sp, e1) ∧ QuotePost rows G Δ en E G1 ∧
    e1.val < termLen E.t.scope ∧ (∀ x ty, ch ≠ .letVal x ty) ∧ Quotes (engineWorld E) G1.locals Δ (.neutral ch List.nil) e1) ∨
  (∃ G1 p, s = .inr p ∧ QuotePost rows G Δ en p.2 G1 ∧ QuoteOut p.1 p.2 ∧
    ∀ e, p.1 = .Ok e → Quotes (engineWorld p.2) G1.locals Δ (.neutral ch es) e)

private theorem quoteRel_head_step (fs : Proof.Quote.Functions) (hc : QuoteRelContract rows fs)
    {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {v : nbe.V} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {es : List CVal} {s : (nbe.Engine × nbe.Head × U32 × U32) ⊕ QuoteReply}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hhr : Reads (EngineRd en) .head hd ch)
    (hspr : Reads (EngineRd en) .spine sp es) (hbh : ch.Below en.d.val) (hbel : ∀ x ∈ es, x.Below en.d.val)
    (ha : (G.handles.val v).Allows Δ)
    (hs : quoteHeadRun fs en v hd sp = Result.ok s) : QuoteRelHeadPost rows G Δ en ch es sp s := by
  unfold quoteHeadRun at hs
  cases hd with
  | Var level ty =>
    dsimp only at hs
    split at hs
    · obtain ⟨⟨f, en1⟩, hf, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨hpIn, _⟩ := quote_fail_str_post (A := true) hinv (ho.toIn true) hf
      exact .inr ⟨G, _, rfl, hpIn.toQuotePost, (fun _ he => by cases he), fun _ he => by cases he⟩
    · obtain ⟨i, _, hs⟩ := bind_eq_ok hs
      obtain ⟨i1, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨hpIn, hlt, hfd⟩ := ReadbackPostIn.node (A := true) hinv (ho.toIn true)
        (n := .Bound i1) (r := .bound i1.val) rfl (fun _ hv => by cases hv) hn
      cases hhr with
      | rigid _ =>
        refine .inl ⟨G, _, _, _, rfl, hpIn.toQuotePost, hlt, (fun _ _ h => by cases h),
          quotes_of_found hfd fun old hc' hsame => ?_⟩
        cases old <;> simp only [NodeSame] at hsame
        exact .var hc'
  | Local id =>
    dsimp only at hs
    obtain ⟨i, hi, hs⟩ := bind_eq_ok hs
    obtain ⟨li, hli, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    have hiv : i.val = id.val := by
      simp only [lift] at hi; cases Result.ok_injective hi; exact cast_usize_val id
    have hli' : en.s.locals.val[id.val]? = some li := by rw [← hiv]; exact vec_index hli
    obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
    have hne := hinv.locals_ne_of_local hsv hsph hli' ha
    obtain ⟨hpIn, hlt, hfd⟩ := ReadbackPostIn.node (A := true) hinv (ho.toIn true)
      (n := .Free li.index) (r := .free li.index) rfl (fun _ _ => hne) hn
    cases hhr with
    | loc hli2 _ =>
      have hliEq := Option.some.inj (hli'.symm.trans hli2)
      subst hliEq
      refine .inl ⟨G, _, _, _, rfl, hpIn.toQuotePost, hlt, (fun _ _ h => by cases h),
        quotes_of_found hfd fun old hc' hsame => ?_⟩
      cases old <;> simp only [NodeSame] at hsame
      subst hsame
      exact .loc hc'
  | Let val0 ty0 =>
    dsimp only at hs
    obtain ⟨⟨r1, en1⟩, hap, hs⟩ := bind_eq_ok hs
    obtain ⟨xv, tv, rfl, hxv, _⟩ : ∃ xv tv, ch = .letVal xv tv ∧ ReadsVal (EngineRd en) val0 xv ∧ ReadsVal (EngineRd en) ty0 tv := by
      cases hhr with | letVal hv ht => exact ⟨_, _, rfl, hv, ht⟩
    have hbx : xv.Below en.d.val := by cases hbh with | letVal hx _ => exact hx
    obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
    obtain ⟨hGv, husable, hheadCh⟩ := hinv.neuOrigin v (.Let val0 ty0) sp vs hsv hsph
    have hheadA : (headOrigin G (EngineRd en) (.Let val0 ty0)).Allows Δ := by
      rw [hGv] at ha; exact LocalOrigin.join_allows_left ha
    have hvalA : (G.handles.val val0).Allows Δ := hheadCh.1 Δ hheadA
    have hvsA : ∀ u ∈ vs, (G.handles.val u).Allows Δ := fun u hu => husable u hu Δ ha
    have hj : ((G.handles.val val0).join (LocalOrigin.joinList (vs.map G.handles.val))).Allows Δ :=
      (LocalOrigin.joinList_allows_refines hvalA (fun o' ho' => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho'; exact hvsA u hu)).1
    obtain ⟨G1, hp1e, hout⟩ := engine_apply_spine_sound (engineWorld en) hinv hxv hspr hsph hbx hbel hvalA hvsA hap
    have hp1 := (ReadbackPostIn.of_engine (ho.toIn true) hp1e).toQuotePost
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs
      exact .inr ⟨G1, _, rfl, hp1, (fun _ he => by cases he), fun _ he => by cases he⟩
    | Ok applied =>
      obtain ⟨vr, hvr, hsc, hus, hev⟩ := hout
      obtain ⟨p, hq, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨G2, hp2, hout2, hqr⟩ := hc.quote hp1.inv hp1.outer hvr
        (by rw [hp1.d]; exact hsc _ ⟨hbx, hbel⟩) (hus Δ hj) hq
      refine .inr ⟨G2, p, rfl, hp1.trans hp2, hout2, fun e he => ?_⟩
      exact .letVal ((Evidence.replays hev hj).mono (hp1.trans hp2).wx hp2.ghost.locals) (hqr e he)
  | Proj n i s1 =>
    dsimp only at hs
    obtain ⟨⟨r1, en1⟩, hq1, hs⟩ := bind_eq_ok hs
    obtain ⟨r0, rfl, hrs⟩ : ∃ r0, ch = .proj n i.val r0 ∧ ReadsVal (EngineRd en) s1 r0 := by
      cases hhr with | proj hrs => exact ⟨_, rfl, hrs⟩
    have hbs : r0.Below en.d.val := by cases hbh with | proj h0 => exact h0
    have has : (G.handles.val s1).Allows Δ := by
      obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
      obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Proj n i s1) sp vs hsv hsph
      rw [hGv] at ha
      exact LocalOrigin.join_allows_left ha
    obtain ⟨G1, hp1, hout1, hqr⟩ := hc.quote hinv ho hrs hbs has hq1
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs
      exact .inr ⟨G1, _, rfl, hp1, hout1, fun _ he => by cases he⟩
    | Ok val =>
      obtain ⟨⟨e, t⟩, hn, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨rr, hrr⟩ := hp1.outer.decodes (hout1 val rfl)
      obtain ⟨hp2In, hlt, hfd⟩ := ReadbackPostIn.node (A := true) hp1.inv (hp1.outer.toIn true)
        (n := .Proj n i val) ⟨rr, rfl, hrr⟩ (fun _ hv => by cases hv) hn
      have hp2 := hp2In.toQuotePost
      refine .inl ⟨G1, _, _, _, rfl, hp1.trans hp2, hlt, (fun _ _ h => by cases h),
        quotes_of_found hfd fun old hc' hsame => ?_⟩
      cases old <;> simp only [NodeSame] at hsame
      obtain ⟨hEq1, hEq2, hEq3⟩ := hsame
      exact .proj (hEq1 ▸ hEq2 ▸ hEq3 ▸ hc') ((hqr val rfl).mono hp2.wx hp2.ghost.locals)
  | Stuck f =>
    dsimp only at hs
    obtain ⟨⟨r1, en1⟩, hq1, hs⟩ := bind_eq_ok hs
    obtain ⟨f0, rfl, hrf, hst⟩ : ∃ f0, ch = .stuck f0 ∧ ReadsVal (EngineRd en) f f0 ∧ StuckHead f0 := by
      cases hhr with | stuck hrf hst => exact ⟨_, rfl, hrf, hst⟩
    have hbf : f0.Below en.d.val := by cases hbh with | stuck h0 => exact h0
    have haf : (G.handles.val f).Allows Δ := by
      obtain ⟨vs, hsph, _⟩ := SpineHandles.of_reads hspr
      obtain ⟨hGv, _⟩ := hinv.neuOrigin v (.Stuck f) sp vs hsv hsph
      rw [hGv] at ha
      exact LocalOrigin.join_allows_left ha
    obtain ⟨G1, hp1, hout1, hqr⟩ := hc.quote hinv ho hrf hbf haf hq1
    cases r1 with
    | Err _ =>
      cases Result.ok_injective hs
      exact .inr ⟨G1, _, rfl, hp1, hout1, fun _ he => by cases he⟩
    | Ok val =>
      cases Result.ok_injective hs
      exact .inl ⟨G1, en1, _, val, rfl, hp1, hout1 val rfl, (fun _ _ h => by cases h), .stuck hst (hqr val rfl)⟩
  | Const n l c1 =>
    dsimp only at hs
    obtain ⟨_, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, _, hs⟩ := bind_eq_ok hs
    obtain ⟨levels, _, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨e, levels1⟩, hl0, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨e1, t⟩, hcst, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨t1, ht1, hls⟩ := quote_loop0_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl0
    simp only at ht1; subst ht1
    have hp1In := ReadbackPostIn.of_levels (A := true) hinv (ho.toIn true) hls
    unfold term.Terms.constant at hcst
    obtain ⟨ua, _, hcst⟩ := bind_eq_ok hcst
    obtain ⟨hp2In, hlt, hfd⟩ := ReadbackPostIn.node (A := true) hp1In.inv hp1In.outer
      (n := .Const n ua) rfl (fun _ hv => by cases hv) hcst
    cases hhr with
    | const _ =>
      refine .inl ⟨G, _, _, _, rfl, (hp1In.trans hp2In).toQuotePost, hlt, (fun _ _ h => by cases h),
        quotes_of_found hfd fun old hc' hsame => ?_⟩
      cases old <;> simp only [NodeSame] at hsame
      obtain ⟨rfl, _⟩ := hsame
      exact .const hc'

private theorem quoteRel_neutral_step (fs : Proof.Quote.Functions) (hc : QuoteRelContract rows fs)
    {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {hd : nbe.Head} {sp : U32}
    {ch : CHead} {es : List CVal} {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en)
    (hsv : (EngineRd en).slotVal v = some (.Neutral hd sp)) (hhr : Reads (EngineRd en) .head hd ch)
    (hspr : Reads (EngineRd en) .spine sp es) (hb : (CVal.neutral ch es).Below en.d.val)
    (ha : (G.handles.val v).Allows Δ) (h : quoteNeutralRun fs en v hd sp = Result.ok (r, en')) :
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ e, r = .Ok e → Quotes (engineWorld en') G'.locals Δ (.neutral ch es) e := by
  obtain ⟨hbh, hbel⟩ : ch.Below en.d.val ∧ ∀ x ∈ es, x.Below en.d.val := by
    cases hb with | neutral hh hargs => exact ⟨hh, hargs⟩
  unfold quoteNeutralRun at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  rcases quoteRel_head_step fs hc hinv ho hsv hhr hspr hbh hbel ha hs with
    ⟨G1, E, hd', e1, rfl, hp1, he1, hnl, hq1⟩ | ⟨G1, p, rfl, hp1, hout1, hqr⟩
  · simp only at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨s2, hloop, h⟩ := bind_eq_ok h
    have hiv : i.val = sp.val := by
      simp only [lift] at hi; cases Result.ok_injective hi; exact cast_usize_val sp
    have hs1' : E.s.spines.val[sp.val]? = some s1 := by rw [← hiv]; exact vec_index hs1
    have hi1v : i1.val = s1.len.val := by
      simp only [lift] at hi1; cases Result.ok_injective hi1; exact cast_usize_val s1.len
    have hlenEs : s1.len.val = es.length := by
      cases hspr with
      | @spine _ node vs _ hnd hvlen hlen _ _ =>
        have hns : s1 = node := Option.some.inj (hs1'.symm.trans (hp1.ext.spines _ _ hnd))
        subst hns; omega
    have hpre : ∀ j, j < s1.len.val → ∃ w a, E.s.spine_args.val[s1.start.val + j]? = some w ∧
        ReadsVal (EngineRd E) w a ∧ a.Below E.d.val ∧ (G1.handles.val w).Allows Δ ∧ es[j]? = some a := by
      cases hspr with
      | @spine _ node vs _ hnd hvlen hlen hargs hreads =>
        have hns : s1 = node := Option.some.inj (hs1'.symm.trans (hp1.ext.spines _ _ hnd))
        subst hns
        obtain ⟨_, husable, _⟩ := hinv.neuOrigin v hd sp vs hsv ⟨s1, hnd, hvlen, hargs⟩
        intro j hj
        have hjv : j < vs.length := by rw [hvlen]; exact hj
        exact ⟨vs[j], es[j]'(hlen ▸ hjv), hp1.ext.spine_args _ _ (hargs j hjv), (hreads j hjv).mono hp1.ext,
          by rw [hp1.d]; exact hbel _ (List.getElem_mem _),
          by rw [hp1.ghost.valOrigin (hreads j hjv)]; exact husable _ (List.getElem_mem _) Δ ha,
          List.getElem?_eq_getElem (hlen ▸ hjv)⟩
    have hrec := hc.loop hp1.inv hp1.outer he1 hnl (by rw [hi1v, hlenEs]) (Nat.zero_le _)
      (by simpa using hq1) (fun j _ hj => hpre j (by rw [← hi1v]; exact hj)) hloop
    cases s2 with
    | inl q =>
      obtain ⟨E2, e3⟩ := q
      simp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨G2, hp2, hlt2, hq2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, (fun e he => by cases he; exact hlt2), fun e he => by cases he; exact hq2⟩
    | inr q =>
      simp only at h
      cases Result.ok_injective h
      obtain ⟨G2, hp2, hout2, hq2⟩ := hrec
      exact ⟨G2, hp1.trans hp2, hout2, hq2⟩
  · simp only at h
    cases Result.ok_injective h
    exact ⟨G1, hp1, hout1, hqr⟩

private theorem quoteRel_call_step (fs : Proof.Quote.Functions) (hc : QuoteRelContract rows fs) :
    QuoteRelCallSpec rows
      (Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once
        (Proof.Quote.body fs)) := by
  intro G Δ en en' v a r hinv ho hr hb ha h
  dsimp only [Proof.Quote.body,
    Proof.Quote.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once] at h
  obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
  obtain ⟨xv, hxv, h⟩ := bind_eq_ok h
  obtain ⟨-, -, -, hsv⟩ := view_val_spec hvw hxv
  clear hxv hvw
  cases xv
  case Neutral hd sp =>
    obtain ⟨ch, es, rfl, hhr, hspr⟩ := reads_neutral_inv hr hsv
    exact quoteRel_neutral_step fs hc hinv ho hsv hhr hspr hb ha h
  case «Sort» l =>
    obtain ⟨⟨l1, en1⟩, hex, h⟩ := bind_eq_ok h
    obtain ⟨⟨i, t⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨t1, ht1, hls⟩ := export_level_frame _ _ _ hex
    simp only at ht1; subst ht1
    have hp1In := ReadbackPostIn.of_levels (A := true) hinv (ho.toIn true) hls
    obtain ⟨hp2In, hlt, hfd⟩ := ReadbackPostIn.node (A := true) hp1In.inv hp1In.outer
      (n := .«Sort» l1) rfl (fun _ hv => by cases hv) hn
    cases hr with
    | sort _ _ =>
      refine ⟨G, (hp1In.trans hp2In).toQuotePost, fun e he => by cases he; exact hlt, fun e he => ?_⟩
      cases he
      exact quotes_of_found hfd fun old hc' hsame => by
        cases old <;> simp only [NodeSame] at hsame; exact .sort hc'
    | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | nat hv _ | str hv | unused hv =>
      rw [hsv] at hv; cases hv
  case Nat i =>
    obtain ⟨i1, _, h⟩ := bind_eq_ok h
    obtain ⟨a0, _, h⟩ := bind_eq_ok h
    obtain ⟨a1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i2, t⟩, hn, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hpIn, hlt, hfd⟩ := ReadbackPostIn.node (A := true) hinv (ho.toIn true)
      (n := .Nat a1) rfl (fun _ hv => by cases hv) hn
    cases hr with
    | nat _ _ =>
      refine ⟨G, hpIn.toQuotePost, fun e he => by cases he; exact hlt, fun e he => ?_⟩
      cases he
      exact quotes_of_found hfd fun old hc' hsame => by
        cases old <;> simp only [NodeSame] at hsame; exact .nat hc'
    | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | str hv | unused hv =>
      rw [hsv] at hv; cases hv
  case Str e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨s, hs⟩ := hinv.extra.valsStr v e hsv
    cases hr with
    | str hv =>
      rw [hsv] at hv; cases hv
      refine ⟨G, QuotePost.refl hinv ho, fun e' he => ?_, fun e' he => ?_⟩
      · cases he; exact termCell_some_lt ho.store.terms.store.packed hs
      · cases he; exact .str hs
    | neutral hv _ _ | lam hv _ | pi hv _ | lamType hv _ _ | sort hv _ | nat hv _ | unused hv =>
      rw [hsv] at hv; cases hv
  case Unused =>
    obtain ⟨⟨f, en1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hpIn, _⟩ := quote_fail_str_post (A := true) hinv (ho.toIn true) hf
    exact ⟨G, hpIn.toQuotePost, (fun _ he => by cases he), fun _ he => by cases he⟩
  all_goals
    have hshape := reads_shape_of_slot hr hsv (fun _ _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    exact quoteRel_binder_step fs hc hinv ho hr hshape hb ha h

private theorem quoteRel_contract : QuoteRelContract rows Proof.Quote.functions :=
  Proof.Quote.induct _ quoteRelContract_admissible fun fs hc =>
    ⟨quoteRel_fn_step fs hc, quoteRel_call_step fs hc, quoteRel_body_step fs hc, quoteRel_loop_step fs hc⟩

/-- `Engine::quote` produces a term satisfying the operational `Quotes` relation with the quoted value. -/
private theorem quote_quotes {G : Ghost} {Δ : Ctx} {en en' : nbe.Engine} {v : nbe.V} {a : CVal}
    {r : core.result.Result U32 nbe.Fail}
    (hinv : Inv (engineWorld en) G Δ en) (ho : OuterOK rows en) (hr : ReadsVal (EngineRd en) v a)
    (hb : a.Below en.d.val) (ha : (G.handles.val v).Allows Δ)
    (h : nbe.Engine.quote en v = Result.ok (r, en')) :
    ∃ G', QuotePost rows G Δ en en' G' ∧ QuoteOut r en' ∧
      ∀ e, r = .Ok e → Quotes (engineWorld en') G'.locals Δ a e :=
  (Proof.Quote.quote.eq_functions ▸ quoteRel_contract (rows := rows).quote) hinv ho hr hb ha h

/-- `Checker::reduce` either returns the input unchanged or returns a term related by `eval`,
`whnf`, and `Quotes` to the input. -/
private theorem reduce_quotes {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.reduce ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧
      (w = e ∨ ∃ v1 v2,
        Replays (engineWorld ck'.en) G'.locals Δ (.eval CEnv.empty e v1) ∧
        Replays (engineWorld ck'.en) G'.locals Δ (.whnf v1 v2) ∧
        Quotes (engineWorld ck'.en) G'.locals Δ v2 w) := by
  unfold check.Checker.reduce at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hr
    exact ⟨G, QuotePost.refl hinv ho, rfl, he, .inl rfl⟩
  · obtain ⟨⟨r0, en1⟩, hev, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ => have := (Prod.mk.inj (Result.ok_injective h)).1; cases this
    | Ok val =>
      obtain ⟨G1, a, hp1, hr1, hb1, ha1, hre⟩ := eval_term_ok (engineWorld ck.en) hinv hev
      have hq1 := QuotePost.of_engine ho hp1
      obtain ⟨⟨r1, en2⟩, hwh, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => have := (Prod.mk.inj (Result.ok_injective h)).1; cases this
      | Ok val1 =>
        unfold nbe.Engine.weak_head at hwh
        obtain ⟨⟨r2, en2'⟩, hw2, hwh⟩ := bind_eq_ok hwh
        cases r2 with
        | Err err => obtain ⟨_, hx⟩ := verdict_err (f := err) hwh; cases hx
        | Ok val2 =>
          obtain ⟨hr, rfl⟩ := verdict_ok hwh; cases hr
          obtain ⟨G2, hp2, hout2⟩ := engine_whnf_sound (engineWorld en1) hq1.inv hr1 (hb1 _) ha1 hw2
          have hq2 := QuotePost.of_engine hq1.outer hp2
          obtain ⟨⟨r3, en3⟩, hrb, h⟩ := bind_eq_ok h
          obtain ⟨hr3, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          unfold nbe.Engine.read_back at hrb
          obtain ⟨⟨r4, en4⟩, hq, hrb⟩ := bind_eq_ok hrb
          cases r4 with
          | Err err => obtain ⟨_, hx⟩ := verdict_err (f := err) hrb; rw [hx] at hr3; cases hr3
          | Ok val4 =>
            obtain ⟨hr4, rfl⟩ := verdict_ok hrb; rw [hr4] at hr3; cases hr3
            obtain ⟨bv, hbr, hbsc, hbus, hwev⟩ := hout2
            obtain ⟨G3, hq3, hout3, hqRel⟩ := quote_quotes hq2.inv hq2.outer hbr
              (by rw [hp2.sameD]; exact hbsc _ (hb1 _)) (hbus Δ ha1) hq
            have hq23 := hq2.trans hq3
            refine ⟨G3, hq1.trans hq23, rfl, hout3 _ rfl, .inr ⟨a, bv,
              hre.mono (hq1.trans hq23).wx hq23.ghost.locals,
              (Evidence.replays hwev ha1).mono hq23.wx hq3.ghost.locals, hqRel _ rfl⟩⟩

/-- `Checker::whnf` either returns `e` unchanged or returns a certified reduct `w` related to `e`
by `eval`, `whnf`, `Quotes`, and `WhnfCert`. -/
private theorem checker_whnf_quotes {G : Ghost} {Δ : Ctx} {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope) (h : check.Checker.whnf ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧
      (w = e ∨ (WhnfCert (engineWorld ck'.en) G'.locals Δ e w ∧ ∃ v1 v2,
        Replays (engineWorld ck'.en) G'.locals Δ (.eval CEnv.empty e v1) ∧
        Replays (engineWorld ck'.en) G'.locals Δ (.whnf v1 v2) ∧
        Quotes (engineWorld ck'.en) G'.locals Δ v2 w)) := by
  unfold check.Checker.whnf at h
  obtain ⟨⟨r0, ck1⟩, hred, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => have := (Prod.mk.inj (Result.ok_injective h)).1; cases this
  | Ok val =>
    obtain ⟨G1, hq1, hck1, hlt1, hrel1⟩ := reduce_quotes hinv ho he hred
    obtain ⟨⟨r1, ck2⟩, hcert, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => have := (Prod.mk.inj (Result.ok_injective h)).1; cases this
    | Ok u =>
      obtain ⟨hr, rfl⟩ := Prod.mk.inj (Result.ok_injective h); cases hr
      obtain ⟨G2, hq2, hck2, hc, -⟩ := certify_ok hq1.inv hq1.outer hcert
      refine ⟨G2, hq1.trans hq2, by rw [hck2, hck1], hq2.lt hq1.outer hlt1, ?_⟩
      rcases hc with rfl | hcertW
      · exact .inl rfl
      · rcases hrel1 with rfl | ⟨v1, v2, hev, hwh, hqr⟩
        · exact .inl rfl
        · exact .inr ⟨hcertW, v1, v2, hev.mono hq2.wx hq2.ghost.locals,
            hwh.mono hq2.wx hq2.ghost.locals, hqr.mono hq2.wx hq2.ghost.locals⟩

end QuoteProof

/-! ### Two-colored cone preservation for `Checker::whnf` and `Checker::pi` -/

/-- `Checker::whnf` in a safe frame preserves `TermAllowed W K AllowNat AllowStr F` in any `ConeWorld`
extending the output world whose `SafeDecl` matches safe declarations (even when pending safe
definitions unfold unsafe recursors during reduction). -/
theorem checker_whnf_cone {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope)
    (hu : Δ.unsafe_ = false)
    (h : check.Checker.whnf ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧
      ∀ {W : World} {T : LocalTable} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop},
        WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        ConeWorld W K AllowNat AllowStr → LocalsAllowed W T Δ.context K AllowNat AllowStr F →
        TermAllowed W K AllowNat AllowStr F e → TermAllowed W K AllowNat AllowStr F w := by
  obtain ⟨G', hq, hck, hlt, hres⟩ := checker_whnf_quotes hinv ho he h
  refine ⟨G', hq, hck, hlt, fun {W T K AllowNat AllowStr F} hX hT hW hLoc hta => ?_⟩
  rcases hres with rfl | ⟨hcert, v1, v2, hev, hwh, hqr⟩
  · exact hta
  · obtain ⟨_, _, τw, _, _, _, _, _, hinfW, _, _, _, _⟩ := hcert
    have hevM : Replays W T Δ (.eval CEnv.empty e v1) := hev.mono hX hT
    have hwhM : Replays W T Δ (.whnf v1 v2) := hwh.mono hX hT
    have hinfM : Replays W T Δ (.infer .full CEnv.empty w τw) := hinfW.mono hX hT
    have hev' := Replays.derives_current hevM
    have hwh' := Replays.derives_current hwhM
    have hqr' := hqr.mono hX hT
    have hinf' := Replays.derives_current hinfM
    have hsafeW : ∀ c, CTermConsts W.node w c → SafeDecl W c := by
      intro c hc
      obtain ⟨d, hd, hflags⟩ := full_infer_head_rows hinf' (cTermConsts_to_names hc)
      exact ⟨d, hd, hflags hu⟩
    have hv1 : GoodVal W K (fun _ => True) AllowNat AllowStr F v1 :=
      (derives_goodVal hW.toConeEvalWorld hev' hLoc).1 (Allowed.of_termAllowed hta) (goodEnvFor_empty W K (fun _ => True) AllowNat AllowStr F e)
    have hv2 : GoodVal W K (fun _ => True) AllowNat AllowStr F v2 := derives_goodVal hW.toConeEvalWorld hwh' hLoc hv1
    have hcaW : ConstAllowed W K AllowNat AllowStr F w := (quotes_allowed hW.toConeEvalWorld hLoc hv2 hqr' hsafeW).1
    exact (derives_infer_full_termAllowed hW hinf' hu hLoc hqr'.noLet hcaW (fun _ _ hc => by cases hc)).2

/-- `Checker::whnf` in a safe frame preserves `TermAllowed W K AllowNat AllowStr F` directly in any
`ConeEvalWorld W K (EvalAllowed W K AllowNat) AllowNat AllowStr` (without requiring declaration-type closure). -/
theorem checker_whnf_cone_eval {rows : U32 → Option env.Decl} {G : Ghost} {Δ : Ctx}
    {ck ck' : check.Checker} {e w : U32}
    (hinv : Inv (engineWorld ck.en) G Δ ck.en) (ho : OuterOK rows ck.en)
    (he : e.val < termLen ck.en.t.scope)
    (hu : Δ.unsafe_ = false)
    (h : check.Checker.whnf ck e = Result.ok (.Ok w, ck')) :
    ∃ G', QuotePost rows G Δ ck.en ck'.en G' ∧ ck' = { ck with en := ck'.en } ∧
      w.val < termLen ck'.en.t.scope ∧
      ∀ {W : World} {T : LocalTable} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop},
        WorldExtends (engineWorld ck'.en) W → LocalTable.Grows G'.locals T →
        ConeEvalWorld W K (EvalAllowed W K AllowNat) AllowNat AllowStr →
        LocalsAllowedFor W T Δ.context K (EvalAllowed W K AllowNat) AllowNat AllowStr F →
        TermAllowed W K AllowNat AllowStr F e → TermAllowed W K AllowNat AllowStr F w := by
  obtain ⟨G', hq, hck, hlt, hres⟩ := checker_whnf_quotes hinv ho he h
  refine ⟨G', hq, hck, hlt, fun {W T K AllowNat AllowStr F} hX hT hW hLoc hta => ?_⟩
  rcases hres with rfl | ⟨hcert, v1, v2, hev, hwh, hqr⟩
  · exact hta
  · obtain ⟨_, _, τw, _, _, _, _, _, hinfW, _, _, _, _⟩ := hcert
    have hev' := Replays.derives_current (hev.mono hX hT)
    have hwh' := Replays.derives_current (hwh.mono hX hT)
    have hqr' := hqr.mono hX hT
    have hinf' := Replays.derives_current (hinfW.mono hX hT)
    have hsafeW : ∀ c, CTermConsts W.node w c → SafeDecl W c := by
      intro c hc
      obtain ⟨d, hd, hflags⟩ := full_infer_head_rows hinf' (cTermConsts_to_names hc)
      exact ⟨d, hd, hflags hu⟩
    have hv1 : GoodVal W K (EvalAllowed W K AllowNat) AllowNat AllowStr F v1 :=
      (derives_goodVal hW hev' hLoc).1 (Allowed.of_termAllowed hta) (goodEnvFor_empty W K (EvalAllowed W K AllowNat) AllowNat AllowStr F e)
    have hv2 : GoodVal W K (EvalAllowed W K AllowNat) AllowNat AllowStr F v2 := derives_goodVal hW hwh' hLoc hv1
    exact (quotes_allowed hW hLoc hv2 hqr' hsafeW).to_termAllowed

end Layered.Check

import Layered.Nbe.Judgments

/-!
# Pure `ANY_SCOPE` Rescoping on `Derives`

Metalean-free proof that monomorphic `.infer .full` derivations transport across
`Ctx.rescope`, shared between the logical half (`Sound/PreLemmas.lean`) and the
physical half (`Physical/Infer.lean`).
-/

set_option autoImplicit false

open Aeneas

namespace Layered.Nbe

/-! ### 2. Pure `ANY_SCOPE` Scope-Independence (`ScopeIndependentInferProp`) -/

-- Every universe level occurring in a `CHead` / `CVal` is constant (`Lvl.AllowedIn []`),
-- and no closures occur.
mutual
  inductive CHeadMono : CHead → Prop where
    | rigid {lvl ty} : CValMono ty → CHeadMono (.rigid lvl ty)
    | loc {id idx ty val} : CValMono ty → CHeadMono (.loc id idx ty val)
    | const {n us cls} : (∀ u ∈ us, Lvl.AllowedIn [] u) → CHeadMono (.const n us cls)
    | proj {owner field recv} : CValMono recv → CHeadMono (.proj owner field recv)
    | stuck {fn} : CValMono fn → CHeadMono (.stuck fn)
    | letVal {v ty} : CValMono v → CValMono ty → CHeadMono (.letVal v ty)

  inductive CValMono : CVal → Prop where
    | neutral {h args} : CHeadMono h → (∀ (i : Nat) (hi : i < args.length), CValMono (args[i]'hi)) →
        CValMono (.neutral h args)
    | sort {u} : Lvl.AllowedIn [] u → CValMono (.sort u)
    | nat {n} : CValMono (.nat n)
    | str {e} : CValMono (.str e)
    | unused : CValMono .unused
end

private theorem Lvl.allowedIn_under_of_nil {u : Lvl} {σ : CEnv} {ps : List Std.U32}
    (h : Lvl.AllowedIn [] u) : Lvl.AllowedIn ps (u.under σ) := by
  intro φ₁ φ₂ _
  exact h (σ.subst φ₁) (σ.subst φ₂) (fun _ hm => by cases hm)

private theorem Lvl.allowedIn_of_nil {u : Lvl} {ps : List Std.U32}
    (h : Lvl.AllowedIn [] u) : Lvl.AllowedIn ps u := by
  intro φ₁ φ₂ _
  exact h φ₁ φ₂ (fun _ hm => by cases hm)

private theorem Lvl.allowedIn_zero : Lvl.AllowedIn [] Lvl.zero := fun _ _ _ => rfl

private theorem CValMono_of_named {W : World} {n us v}
    (h : W.Named n us v) (hus : ∀ u ∈ us, Lvl.AllowedIn [] u) : CValMono v := by
  rcases h with ⟨c, _, rfl⟩
  exact .neutral (.const hus) (fun _ hi => by cases hi)

private theorem CValMono_of_apply_neutral {W : World} {Δ f a r}
    (hf : CValMono f) (ha : CValMono a)
    (hneu : f.IsNeutral) (hd : Derives W Δ (.apply f a r)) : CValMono r := by
  cases hd with
  | beta _ => cases hneu
  | stuckApp hs => cases f <;> simp [StuckHead] at hs <;> simp [CVal.IsNeutral] at hneu
  | @neutralApp _ h args _ _ =>
    cases hf with
    | neutral hh hargs =>
      refine .neutral hh (fun i hi => ?_)
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < args.length
      · rw [List.getElem_append_left hlt]; exact hargs i hlt
      · have heq : i = args.length := by omega
        subst heq
        simpa using ha

private theorem CValMono_of_strList {W : World} {Δ check cs r}
    (h : Derives W Δ (.strList check cs r)) : CValMono r := by
  generalize hf : Form.strList check cs r = f at h
  induction h generalizing check cs r with
  | strNil _ _ _ _ _ hchN hniN happ _ _ _ =>
    cases hf
    have hniM : CValMono _ := CValMono_of_named hniN (fun u hu => by
      cases List.mem_singleton.mp hu; exact Lvl.allowedIn_zero)
    have hchM : CValMono _ := CValMono_of_named hchN (fun _ hu => by cases hu)
    rcases hniN with ⟨_, _, rfl⟩
    exact CValMono_of_apply_neutral hniM hchM trivial happ
  | @strCons Δ check c cs ch co cn chC coC cnC L C1 Ch P r T hL h1 h2 h3 h4 h5 h6 ha1 ha2 ha3 ha4 hvt
      ihL ih1 ih2 ih3 ih4 ihV =>
    cases hf
    have hcoM : CValMono coC := CValMono_of_named h5 (fun u hu => by
      cases List.mem_singleton.mp hu; exact Lvl.allowedIn_zero)
    have hchM : CValMono chC := CValMono_of_named h4 (fun _ hu => by cases hu)
    have hcnM : CValMono cnC := CValMono_of_named h6 (fun _ hu => by cases hu)
    rcases h5 with ⟨_, _, rfl⟩
    rcases h6 with ⟨_, _, rfl⟩
    have hC1M := CValMono_of_apply_neutral hcoM hchM trivial ha1
    have hChM := CValMono_of_apply_neutral hcnM .nat trivial ha2
    have hC1Neu : C1.IsNeutral := by
      cases ha1 with
      | stuckApp hs => cases hs
      | neutralApp _ => trivial
    have hPM := CValMono_of_apply_neutral hC1M hChM hC1Neu ha3
    have hPNeu : P.IsNeutral := by
      cases ha3 with
      | beta _ => cases hC1Neu
      | stuckApp hs => cases C1 <;> simp [StuckHead] at hs <;> simp [CVal.IsNeutral] at hC1Neu
      | neutralApp _ => trivial
    exact CValMono_of_apply_neutral hPM (ihL rfl) hPNeu ha4
  | _ => cases hf

private def TagRelMonoProp : (k : TagKind) → k.Code → k.Code → Prop
  | .val => fun (x y : CVal) => CValMono x → CValMono y
  | .head => fun (x y : CHead) => CHeadMono x → CHeadMono y
  | .spine => fun (x y : List CVal) => (∀ (i : Nat) (hi : i < x.length), CValMono (x[i]'hi)) →
      (∀ (i : Nat) (hi : i < y.length), CValMono (y[i]'hi))
  | .env => fun _ _ => True
  | .cells => fun _ _ => True

private theorem CValMono_of_tagRel {fits}
    {k : TagKind} {a b : k.Code} (h : TagRel fits k a b) : TagRelMonoProp k a b := by
  induction h with
  | neutral _ _ ihh ihs =>
    intro hm; cases hm with | neutral h1 h2 => exact .neutral (ihh h1) (ihs h2)
  | lam _ _ | pi _ _ | lamType _ _ _ _ => intro hm; cases hm
  | sort => intro hm; exact hm
  | nat => intro _; exact .nat
  | str => intro _; exact .str
  | unused => intro _; exact .unused
  | rigid _ iht => intro hm; cases hm with | rigid h => exact .rigid (iht h)
  | loc _ iht => intro hm; cases hm with | loc h => exact .loc (iht h)
  | const _ _ => intro hm; cases hm with | const h => exact .const h
  | proj _ ihr => intro hm; cases hm with | proj h => exact .proj (ihr h)
  | stuck _ ihf => intro hm; cases hm with | stuck h => exact .stuck (ihf h)
  | letVal _ _ ihv iht => intro hm; cases hm with | letVal hv ht => exact .letVal (ihv hv) (iht ht)
  | nil => intro _ _ hi; cases hi
  | cons _ _ iha ihr =>
    intro hm i hi
    cases i with
    | zero => exact iha (hm 0 (Nat.zero_lt_succ _))
    | succ j => exact ihr (fun k hk => hm (k + 1) (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hi)
  | env _ _ | cellsNil | none _ _ | some _ _ _ _ => trivial

/-- Inductive predicate characterizing which `Form`s transport across `Δ.rescope ps sc u p`:
all non-`.full` forms transport unconditionally; `.infer .full` transports when `Δ.unsafe_ = false`
and `TermMonomorphic W e`; `.vtype .full` / `.headTy .full` / `.spine .full` / `.stringType .full`
/ `.strList true` transport when `Δ.unsafe_ = false` and their inputs are `CValMono` (closure-free
and universe-parameter-free). -/
def RescopeOk (W : World) (Δ : Ctx) : Form → Prop
  | .infer .full _ e _ => Δ.unsafe_ = false ∧ TermMonomorphic W e
  | .vtype .full v _ => Δ.unsafe_ = false ∧ CValMono v
  | .headTy .full h _ => Δ.unsafe_ = false ∧ CHeadMono h
  | .projType .full _ _ _ _ _ => Δ.unsafe_ = false
  | .spine .full _ _ args _ => Δ.unsafe_ = false ∧ ∀ a ∈ args, CValMono a
  | .stringType .full _ _ => Δ.unsafe_ = false
  | .strList true _ _ => Δ.unsafe_ = false
  | .checkValue _ _ v t => Δ.unsafe_ = false ∧ TermMonomorphic W v ∧ TermMonomorphic W t
  | _ => True

theorem derives_rescope_aux {W : World} {Δ : Ctx} {f : Form}
    (h : Derives W Δ f) :
    ∀ ps sc u p, RescopeOk W Δ f → Derives W (Δ.rescope ps sc u p) f := by
  induction h with
  | bound h1 h2 => intro _ _ _ _ _; exact .bound h1 h2
  | free h1 h2 h3 => intro _ _ _ _ _; exact .free h1 h2 h3
  | sort h1 h2 h3 => intro _ _ _ _ _; exact .sort h1 h2 h3
  | const h1 h2 h3 h4 => intro _ _ _ _ _; exact .const h1 h2 h3 h4
  | nat h1 => intro _ _ _ _ _; exact .nat h1
  | str h1 => intro _ _ _ _ _; exact .str h1
  | lam h1 h2 h3 => intro _ _ _ _ _; exact .lam h1 h2 h3
  | pi h1 h2 h3 => intro _ _ _ _ _; exact .pi h1 h2 h3
  | app h1 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .app h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | letE h1 _ _ ih1 ih2 =>
    intro ps sc u p _; exact .letE h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | proj h1 _ _ ih1 ih2 =>
    intro ps sc u p _; exact .proj h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | beta _ ih => intro ps sc u p _; exact .beta (ih ps sc u p trivial)
  | stuckApp h1 => intro _ _ _ _ _; exact .stuckApp h1
  | neutralApp h1 => intro _ _ _ _ _; exact .neutralApp h1
  | applySpineNil => intro _ _ _ _ _; exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 =>
    intro ps sc u p _; exact .applySpineCons (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | ctorProjNever h1 h2 h3 h4 h5 => intro _ _ _ _ _; exact .ctorProjNever h1 h2 h3 h4 h5
  | ctorProjChecked h1 h2 h3 h4 hv hpt _ _ =>
    intro ps sc u p _
    exact .ctorProjChecked h1 h2 h3 h4 (by simpa [Ctx.rescope] using hv) (by simpa [Ctx.rescope] using hpt)
  | neutralProj h1 => intro _ _ _ _ _; exact .neutralProj h1
  | strProj _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .strProj (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | @strNil Δ check ch ni co cn ol chC niC r T h1 h2 h3 h4 h5 h6 h7 happ hvt ihA ihV =>
    intro ps sc u p hok
    refine @Derives.strNil W (Δ.rescope ps sc u p) check ch ni co cn ol chC niC r T
      h1 h2 h3 h4 h5 h6 h7 (ihA ps sc u p trivial) ?_
    intro hck; subst hck
    have hniM : CValMono niC := CValMono_of_named h7 (fun lv hlv => by
      cases List.mem_singleton.mp hlv; exact Lvl.allowedIn_zero)
    have hchM : CValMono chC := CValMono_of_named h6 (fun _ hlv => by cases hlv)
    rcases h7 with ⟨_, _, rfl⟩
    exact ihV rfl ps sc u p ⟨hok, CValMono_of_apply_neutral hniM hchM trivial happ⟩
  | @strCons Δ check c cs ch co cn chC coC cnC L C1 Ch P r T hL h1 h2 h3 h4 h5 h6 ha1 ha2 ha3 ha4 hvt
      ihL ih1 ih2 ih3 ih4 ihV =>
    intro ps sc u p hok
    have hL' : Derives W (Δ.rescope ps sc u p) (.strList check cs L) := by
      cases check
      · exact ihL ps sc u p trivial
      · exact ihL ps sc u p hok
    refine @Derives.strCons W (Δ.rescope ps sc u p) check c cs ch co cn chC coC cnC L C1 Ch P r T
      hL' h1 h2 h3 h4 h5 h6 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial) ?_
    intro hck; subst hck
    have hcoM : CValMono coC := CValMono_of_named h5 (fun lv hlv => by
      cases List.mem_singleton.mp hlv; exact Lvl.allowedIn_zero)
    have hchM : CValMono chC := CValMono_of_named h4 (fun _ hlv => by cases hlv)
    have hcnM : CValMono cnC := CValMono_of_named h6 (fun _ hlv => by cases hlv)
    rcases h5 with ⟨_, _, rfl⟩
    rcases h6 with ⟨_, _, rfl⟩
    have hC1M := CValMono_of_apply_neutral hcoM hchM trivial ha1
    have hChM := CValMono_of_apply_neutral hcnM .nat trivial ha2
    have hC1Neu : C1.IsNeutral := by cases ha1 with | stuckApp hs => cases hs | neutralApp _ => trivial
    have hPM := CValMono_of_apply_neutral hC1M hChM hC1Neu ha3
    have hPNeu : P.IsNeutral := by cases ha3 with | beta _ => cases hC1Neu | stuckApp hs => (cases C1 <;> simp [StuckHead] at hs <;> simp [CVal.IsNeutral] at hC1Neu) | neutralApp _ => trivial
    exact ihV rfl ps sc u p ⟨hok, CValMono_of_apply_neutral hPM (CValMono_of_strList hL) hPNeu ha4⟩
  | strCtor h1 _ h3 h4 _ ihL ihA =>
    intro ps sc u p _; exact .strCtor h1 (ihL ps sc u p trivial) h3 h4 (ihA ps sc u p trivial)
  | stringIO h1 h2 h3 => intro _ _ _ _ _; exact .stringIO h1 h2 h3
  | stringFullSchema h1 h2 h3 => intro _ _ _ _ _; exact .stringFullSchema h1 h2 h3
  | asNatLit _ ih => intro ps sc u p _; exact .asNatLit (ih ps sc u p trivial)
  | asNatZero _ h2 ih => intro ps sc u p _; exact .asNatZero (ih ps sc u p trivial) h2
  | asNatSucc _ h2 _ ih1 ih2 => intro ps sc u p _; exact .asNatSucc (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial)
  | whnfRefl => intro _ _ _ _ _; exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => intro ps sc u p _; exact .whnfStep (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | stepLocal _ _ h3 ih1 ih2 => intro ps sc u p _; exact .stepLocal (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3
  | stepLet _ ih => intro ps sc u p _; exact .stepLet (ih ps sc u p trivial)
  | stepProj _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .stepProj (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | stepSucc h1 h2 h3 h4 h5 _ ih =>
    intro ps sc u p _; exact .stepSucc h1 h2 h3 h4 h5 (ih ps sc u p trivial)
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    intro ps sc u p _; exact .stepNative h1 h2 h3 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h6
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    intro ps sc u p _; exact .stepDelta h1 h2 h3 h4 h5 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h14 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p _
    exact .stepIota h1 h2 h3 h4 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      (ih4 ps sc u p trivial) h9 h10 h11 h12 h13 (ih5 ps sc u p trivial) h14 (ih6 ps sc u p trivial) (ih7 ps sc u p trivial)
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .stepQuot h1 h2 h3 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h6
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial) h9
  | iotaPlain => intro _ _ _ _ _; exact .iotaPlain
  | iotaKLike _ ih => intro ps sc u p _; exact .iotaKLike (ih ps sc u p trivial)
  | etaSame => intro _ _ _ _ _; exact .etaSame
  | etaExpand h1 _ ih => intro ps sc u p _; exact .etaExpand h1 (ih ps sc u p trivial)
  | litSame => intro _ _ _ _ _; exact .litSame
  | litNat h1 => intro _ _ _ _ _; exact .litNat h1
  | litStr _ _ ih1 ih2 => intro ps sc u p _; exact .litStr (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | checkK => intro _ _ _ _ _; exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .checkPositive (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      h4 h5 h6 h7 (ih4 ps sc u p trivial) h9 (ih5 ps sc u p trivial)
  | checkFamily _ _ _ hv _ ih1 ih2 ih3 _ ih5 =>
    intro ps sc u p _
    exact .checkFamily (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      (by simpa [Ctx.rescope] using hv) (ih5 ps sc u p trivial)
  | quotPositive h1 h2 h3 _ ih => intro ps sc u p _; exact .quotPositive h1 h2 h3 (ih ps sc u p trivial)
  | quotFamily _ hv _ ih1 _ ih3 =>
    intro ps sc u p _
    exact .quotFamily (ih1 ps sc u p trivial) (by simpa [Ctx.rescope] using hv) (ih3 ps sc u p trivial)
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro ps sc u p _
    exact .kCtor (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3 h4 h5 h6 h7 h8
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
      (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
  | structEta h1 h2 hv _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ _ ihW ihE ihS ihF =>
    intro ps sc u p _
    exact .structEta h1 h2 (by simpa [Ctx.rescope] using hv) (ihW ps sc u p trivial)
      (ihE ps sc u p trivial) h6 h7 h8 h9 h10 h11 h12 h13 (ihS ps sc u p trivial) (ihF ps sc u p trivial)
  | etaNotProp _ ih => intro ps sc u p _; exact .etaNotProp (ih ps sc u p trivial)
  | etaProofOnly _ _ ih1 ih2 => intro ps sc u p _; exact .etaProofOnly (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | etaFieldsDone => intro _ _ _ _ _; exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .etaFieldsNext h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .proofOnly h1 h2 h3 h4 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | fieldsEnd _ h2 ih => intro ps sc u p _; exact .fieldsEnd (ih ps sc u p trivial) h2
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .fieldsStep (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      h5 h6 (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
  | instManyNil => intro _ _ _ _ _; exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .instManyCons (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .majorPremise (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h4 (ih4 ps sc u p trivial)
  | sameFamily _ _ h3 _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .sameFamily (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3 (ih3 ps sc u p trivial)
  | convArgsNil => intro _ _ _ _ _; exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convArgsCons (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (ih3 ps sc u p trivial)
  | convRefl => intro _ _ _ _ _; exact .convRefl
  | convCong _ ih => intro ps sc u p _; exact .convCong (ih ps sc u p trivial)
  | convStepL _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convStepL (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convStepR _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convStepR (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convWhnfL _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convWhnfL (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convWhnfR _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convWhnfR (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .convLam (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) h5 h6 h7 h8
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .convPi h1 h2 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) h7 h8 h9 h10
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .convPiUnused h1 h2 h3 h4 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial)
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | convNeutral h1 _ ih => intro ps sc u p _; exact .convNeutral h1 (ih ps sc u p trivial)
  | convProj _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convProj (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial)
      (ih3 ps sc u p trivial)
  | convStuck _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .convStuck (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial)
      (ih3 ps sc u p trivial)
  | convStrEq h1 h2 => intro _ _ _ _ _; exact .convStrEq h1 h2
  | convNatZero h1 h2 => intro _ _ _ _ _; exact .convNatZero h1 h2
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    intro ps sc u p _
    exact .convNatPred h1 h2 (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial)
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .convProof h1 h2 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      (fun hd => ih4 hd ps sc u p trivial) (fun hd => ih5 hd ps sc u p trivial)
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ hf1 hf2 _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 _ _ ih9 ih10 ih11 ih12 =>
    intro ps sc u p _
    exact .convEta (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
      (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
      h8 h9 h10 h11 h12 (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
      (by simpa [Ctx.rescope] using hf1) (by simpa [Ctx.rescope] using hf2)
      (fun hd => ih9 hd ps sc u p trivial) (fun hd => ih10 hd ps sc u p trivial)
      (fun hd => ih11 hd ps sc u p trivial) (fun hd => ih12 hd ps sc u p trivial)
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ hf1 hf2 _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 _ _ ih9 ih10 ih11 ih12 =>
    intro ps sc u p _
    exact .convEtaR (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h3
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
      (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
      h8 h9 h10 h11 h12 (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
      (by simpa [Ctx.rescope] using hf1) (by simpa [Ctx.rescope] using hf2)
      (fun hd => ih9 hd ps sc u p trivial) (fun hd => ih10 hd ps sc u p trivial)
      (fun hd => ih11 hd ps sc u p trivial) (fun hd => ih12 hd ps sc u p trivial)
  | convNatL h1 _ ih => intro ps sc u p _; exact .convNatL h1 (ih ps sc u p trivial)
  | convNatR h1 _ ih => intro ps sc u p _; exact .convNatR h1 (ih ps sc u p trivial)
  | convStrL _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .convStrL (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | convStrR _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .convStrR (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | convStructEta _ ih => intro ps sc u p _; exact .convStructEta (ih ps sc u p trivial)
  | convStructEtaR _ ih => intro ps sc u p _; exact .convStructEtaR (ih ps sc u p trivial)
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .convUnit h1 h2 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h5 h6 h7 h8 h9 h10 h11
      (ih3 ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) (fun hd => ih5 hd ps sc u p trivial)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .etaConv h1 h2 h3 h4 h5 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) (ih5 ps sc u p trivial)
  | etaConvFieldsNil => intro _ _ _ _ _; exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .etaConvFieldsCons (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (ih4 ps sc u p trivial)
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .etaConvPartial h1 h2 h3 h4 h5 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) (ih5 ps sc u p trivial)
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro ps sc u p _
    exact .etaConvUnderStep (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) h4 h5 h6 h7 h8
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial) (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    intro ps sc u p _; exact .etaConvUnderDone h1 h2 h3 h4 (ih1 ps sc u p trivial)
  | spinesNil => intro _ _ _ _ _; exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .spinesApp (ih1 ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (fun hd => ih3 hd ps sc u p trivial)
  | spinesProof _ h2 _ ih1 ih2 =>
    intro ps sc u p _; exact .spinesProof (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial)
  | spinesAbsent _ h2 h3 ih => intro ps sc u p _; exact .spinesAbsent (ih ps sc u p trivial) h2 h3
  | sigArg h1 _ _ ih1 ih2 => intro ps sc u p _; exact .sigArg h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    intro ps sc u p _; exact .teleHere (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .teleNext h1 (ih1 ps sc u p trivial) h3 (ih2 ps sc u p trivial) h5 h6
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
  | congRefl => intro _ _ _ _ _; exact .congRefl
  | congClosure h1 => intro _ _ _ _ _; exact .congClosure h1
  | congConv _ _ ih1 ih2 =>
    intro ps sc u p _
    exact .congConv (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial)
  | congOfBody _ ih => intro ps sc u p _; exact .congOfBody (ih ps sc u p trivial)
  | congNeutral h1 _ ih => intro ps sc u p _; exact .congNeutral h1 (ih ps sc u p trivial)
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .congPi (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) h5 h6 h7 h8
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | congArgsNil => intro _ _ _ _ _; exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .congArgsCons (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial) (ih3 ps sc u p trivial)
  | congBodyRefl => intro _ _ _ _ _; exact .congBodyRefl
  | congBodyClosure h1 => intro _ _ _ _ _; exact .congBodyClosure h1
  | congBodyNeutral h1 _ ih => intro ps sc u p _; exact .congBodyNeutral h1 (ih ps sc u p trivial)
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .congBodyProj (fun hd => ih1 hd ps sc u p trivial) (fun hd => ih2 hd ps sc u p trivial)
      (ih3 ps sc u p trivial)
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p _
    exact .congBodyLam (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial) h5 h6 h7 h8
      (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
      (fun hd => ih7 hd ps sc u p trivial) (fun hd => ih8 hd ps sc u p trivial)
  | congBodyPi _ ih => intro ps sc u p _; exact .congBodyPi (ih ps sc u p trivial)
  | domLam _ ih => intro ps sc u p _; exact .domLam (ih ps sc u p trivial)
  | domPi _ ih => intro ps sc u p _; exact .domPi (ih ps sc u p trivial)
  | domLamType => intro _ _ _ _ _; exact .domLamType
  | constType h1 h2 h3 _ ih => intro ps sc u p _; exact .constType h1 h2 h3 (ih ps sc u p trivial)
  | headRigid => intro _ _ _ _ _; exact .headRigid
  | headLoc => intro _ _ _ _ _; exact .headLoc
  | @headConst Δ g n us c d T h1 h2 hgate _ ih =>
    intro ps sc u p hok
    refine .headConst h1 h2 ?_ (ih ps sc u p trivial)
    intro hg; subst hg
    rcases hok with ⟨hu, hm⟩
    cases hm with
    | const hus =>
      exact ⟨fun _ => (hgate rfl).1 hu, fun lv hlv => Lvl.allowedIn_of_nil (hus lv hlv)⟩
  | @headProj Δ g owner field recv st τ _ _ ihV ihP =>
    intro ps sc u p hok
    cases g with
    | io => exact .headProj (ihV ps sc u p trivial) (ihP ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | proj hr => exact .headProj (ihV ps sc u p ⟨hu, hr⟩) (ihP ps sc u p hu)
  | @headStuck Δ g f τ _ ihV =>
    intro ps sc u p hok
    cases g with
    | io => exact .headStuck (ihV ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | stuck hf => exact .headStuck (ihV ps sc u p ⟨hu, hf⟩)
  | headLet => intro _ _ _ _ _; exact .headLet
  | inferBound h1 h2 _ ih => intro ps sc u p _; exact .inferBound h1 h2 (ih ps sc u p trivial)
  | inferFree h1 h2 h3 => intro _ _ _ _ _; exact .inferFree h1 h2 h3
  | @inferSort Δ g σ e j u0 h1 h2 hgate =>
    intro ps sc u p hok
    refine .inferSort h1 h2 ?_
    intro hg; subst hg
    rcases hok with ⟨_, hm⟩
    cases hm with
    | sort h1' h2' hall huses =>
      rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
      refine ⟨Lvl.allowedIn_under_of_nil hall, fun _ => ?_⟩
      have hmono : ∀ {l ps₁}, W.LevelUsesOnly l ps₁ → (∀ q ∈ ps₁, q ∈ ps) → W.LevelUsesOnly l ps := by
        intro l ps₁ h hsub
        induction h with
        | zero hz => exact .zero hz
        | param hp hm => exact .param hp (hsub _ hm)
        | succ hs _ ih => exact .succ hs (ih hsub)
        | max hm _ _ ih1 ih2 => exact .max hm (ih1 hsub) (ih2 hsub)
        | imax hm _ _ ih1 ih2 => exact .imax hm (ih1 hsub) (ih2 hsub)
      exact hmono huses (fun _ hx => by cases hx)
    | _ => simp_all
  | @inferConst Δ g σ e n us ls d T h1 h2 h3 h4 hgate _ ih =>
    intro ps sc u p hok
    refine .inferConst h1 h2 h3 h4 ?_ (ih ps sc u p trivial)
    intro hg; subst hg
    rcases hok with ⟨hu, hm⟩
    cases hm with
    | const h1' h2' hall huses =>
      rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
      refine ⟨fun _ => (hgate rfl).1 hu, fun lv hlv => ?_, fun _ j hj => ?_⟩
      · obtain ⟨lv0, hmem, rfl⟩ := List.mem_map.mp hlv
        exact Lvl.allowedIn_under_of_nil (hall lv0 hmem)
      · have hmono : ∀ {l ps₁}, W.LevelUsesOnly l ps₁ → (∀ q ∈ ps₁, q ∈ ps) → W.LevelUsesOnly l ps := by
          intro l ps₁ h hsub
          induction h with
          | zero hz => exact .zero hz
          | param hp hm => exact .param hp (hsub _ hm)
          | succ hs _ ih => exact .succ hs (ih hsub)
          | max hm _ _ ih1 ih2 => exact .max hm (ih1 hsub) (ih2 hsub)
          | imax hm _ _ ih1 ih2 => exact .imax hm (ih1 hsub) (ih2 hsub)
        exact hmono (huses j hj) (fun _ hx => by cases hx)
    | _ => simp_all
  | inferNat h1 h2 h3 => intro _ _ _ _ _; exact .inferNat h1 h2 h3
  | @inferStr Δ g σ e s τ h1 _ ih =>
    intro ps sc u p hok
    cases g with
    | io => exact .inferStr h1 (ih ps sc u p trivial)
    | full => exact .inferStr h1 (ih ps sc u p hok.1)
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .appIOUses h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h4
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .appIOAvoids h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) h4 h5 (ih3 ps sc u p trivial)
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | app h1' hmf hma =>
      rw [h1] at h1'; cases h1'
      exact .appFullUses h1 (ih1 ps sc u p ⟨hu, hmf⟩) (ih2 ps sc u p trivial) h4
        (ih3 ps sc u p trivial) (ih4 ps sc u p ⟨hu, hma⟩)
        (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
        (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
    | _ => simp_all
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | app h1' hmf hma =>
      rw [h1] at h1'; cases h1'
      exact .appFullAvoids h1 (ih1 ps sc u p ⟨hu, hmf⟩) (ih2 ps sc u p trivial) h4
        (ih3 ps sc u p trivial) (ih4 ps sc u p ⟨hu, hma⟩)
        (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial) h9
        (ih7 ps sc u p trivial)
    | _ => simp_all
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | app h1' hmf hma =>
      rw [h1] at h1'; cases h1'
      cases hmf with
      | lam h2' hmd hmb =>
        rw [h2] at h2'; cases h2'
        exact .appFullLamClosed h1 h2 (ih1 ps sc u p ⟨hu, hmd⟩) (ih2 ps sc u p trivial)
          (ih3 ps sc u p trivial) h6 h7 (ih4 ps sc u p ⟨hu, hmb⟩) (ih5 ps sc u p ⟨hu, hma⟩)
          (fun hd => ih6 hd ps sc u p trivial) (fun hd => ih7 hd ps sc u p trivial) h12
      | _ => simp_all
    | _ => simp_all
  | @inferAgree Δ g σ σ' e τ h1 h2 _ ih =>
    intro ps sc u p hok
    cases g <;> exact .inferAgree h1 h2 (ih ps sc u p hok)
  | lamIO h1 _ h3 h4 ih => intro ps sc u p _; exact .lamIO h1 (ih ps sc u p trivial) h3 h4
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | lam h1' hmd hmb =>
      rw [h1] at h1'; cases h1'
      exact .lamFull h1 (ih1 ps sc u p ⟨hu, hmd⟩) (ih2 ps sc u p trivial)
        (ih3 ps sc u p trivial) h5 h6 (ih4 ps sc u p ⟨hu, hmb⟩) h8 h9
    | _ => simp_all
  | @inferPi Δ g σ e dom body dt u₁ d k bt u₂ h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p hok
    cases g with
    | io =>
      exact .inferPi h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
        h5 h6 (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | pi h1' hmd hmb =>
        rw [h1] at h1'; cases h1'
        exact .inferPi h1 (ih1 ps sc u p ⟨hu, hmd⟩) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
          h5 h6 (ih4 ps sc u p ⟨hu, hmb⟩) (ih5 ps sc u p trivial)
      | _ => simp_all
  | letIO h1 _ _ ih1 ih2 => intro ps sc u p _; exact .letIO h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p ⟨hu, hm⟩
    cases hm with
    | letE h1' hmt hmv hmb =>
      rw [h1] at h1'; cases h1'
      exact .letFull h1 (ih1 ps sc u p ⟨hu, hmt⟩) (ih2 ps sc u p trivial)
        (ih3 ps sc u p ⟨hu, hmv⟩) (ih4 ps sc u p trivial)
        (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
        (ih7 ps sc u p trivial) (ih8 ps sc u p ⟨hu, hmb⟩)
    | _ => simp_all
  | @inferProj Δ g σ e n i s st sv τ h1 _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p hok
    cases g with
    | io => exact .inferProj h1 (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | proj h1' hms =>
        rw [h1] at h1'; cases h1'
        exact .inferProj h1 (ih1 ps sc u p ⟨hu, hms⟩) (ih2 ps sc u p trivial) (ih3 ps sc u p hu)
      | _ => simp_all
  | ioOfFull hf _ => intro ps sc u p _; exact .ioOfFull (by simpa [Ctx.rescope] using hf)
  | vSortIO => intro _ _ _ _ _; exact .vSortIO
  | vSortFull _ =>
    intro ps sc u p ⟨_, hm⟩
    cases hm with | sort hu => exact .vSortFull (Lvl.allowedIn_of_nil hu)
  | vNat h1 h2 => intro _ _ _ _ _; exact .vNat h1 h2
  | @vStr Δ g e τ _ ih =>
    intro ps sc u p hok
    cases g with
    | io => exact .vStr (ih ps sc u p trivial)
    | full => exact .vStr (ih ps sc u p hok.1)
  | vLamIO _ ih => intro ps sc u p _; exact .vLamIO (ih ps sc u p trivial)
  | vLamFull => intro _ _ _ _ ⟨_, hm⟩; cases hm
  | vPiIO h1 _ ih => intro ps sc u p _; exact .vPiIO h1 (ih ps sc u p trivial)
  | vPiFull => intro _ _ _ _ ⟨_, hm⟩; cases hm
  | vLamTypeFull => intro _ _ _ _ ⟨_, hm⟩; cases hm
  | @vNeutral Δ g h args T τ _ _ ihH ihS =>
    intro ps sc u p hok
    cases g with
    | io => exact .vNeutral (ihH ps sc u p trivial) (ihS ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      cases hm with
      | neutral hh hargs =>
        refine .vNeutral (ihH ps sc u p ⟨hu, hh⟩) (ihS ps sc u p ⟨hu, ?_⟩)
        intro a ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        exact hargs i hi
  | @vtypeVariant Δ g c c' τ htv _ ih =>
    intro ps sc u p hok
    cases g with
    | io => exact .vtypeVariant htv (ih ps sc u p trivial)
    | full =>
      rcases hok with ⟨hu, hm⟩
      exact .vtypeVariant htv (ih ps sc u p ⟨hu, CValMono_of_tagRel htv hm⟩)
  | vtypeIOOfFull hf _ => intro ps sc u p _; exact .vtypeIOOfFull (by simpa [Ctx.rescope] using hf)
  | spineNil => intro _ _ _ _ _; exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .spineAppIO (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p ⟨hu, hargs⟩
    exact .spineAppFull (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial)
      (ih3 ps sc u p ⟨hu, hargs _ List.mem_cons_self⟩)
      (fun hd => ih4 hd ps sc u p trivial) (fun hd => ih5 hd ps sc u p trivial)
      (ih6 ps sc u p trivial) (ih7 ps sc u p ⟨hu, fun b hb => hargs b (List.mem_cons_of_mem _ hb)⟩)
  | instPi _ ih => intro ps sc u p _; exact .instPi (ih ps sc u p trivial)
  | instLamType _ ih => intro ps sc u p _; exact .instLamType (ih ps sc u p trivial)
  | levelSort _ ih => intro ps sc u p _; exact .levelSort (ih ps sc u p trivial)
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro ps sc u p _
    exact .levelPi (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
      h5 h6 (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
  | levelNeutral _ _ _ ih1 ih2 ih3 =>
    intro ps sc u p _; exact .levelNeutral (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | propSort _ ih => intro ps sc u p _; exact .propSort (ih ps sc u p trivial)
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p _
    exact .propPi (ih1 ps sc u p trivial) h2 (ih2 ps sc u p trivial) h4 h5
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
  | propYes _ _ _ h4 ih1 ih2 ih3 =>
    intro ps sc u p _; exact .propYes (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h4
  | propNo _ _ _ h4 ih1 ih2 ih3 =>
    intro ps sc u p _; exact .propNo (ih1 ps sc u p trivial) (ih2 ps sc u p trivial) (ih3 ps sc u p trivial) h4
  | propGuardSkip => intro _ _ _ _ _; exact .propGuardSkip
  | propGuardCheck _ ih => intro ps sc u p _; exact .propGuardCheck (ih ps sc u p trivial)
  | projPropIO => intro _ _ _ _ _; exact .projPropIO
  | projPropDeclared h1 => intro _ _ _ _ _; exact .projPropDeclared h1
  | projPropCheck h1 _ ih => intro ps sc u p _; exact .projPropCheck h1 (ih ps sc u p trivial)
  | @projType Δ g s st n i τ ls cs sargs d params indices ctors rec refl nst all res idx
      ctor prop T0 T1 T2 P _ h2 hs h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro ps sc u p hok
    exact .projType (ih1 ps sc u p trivial) h2
      (fun hg _ => by cases g with | io => cases hg | full => exact hs rfl hok)
      h3 h4 h5 (ih2 ps sc u p trivial)
      (ih3 ps sc u p trivial) (ih4 ps sc u p trivial) (ih5 ps sc u p trivial)
      (ih6 ps sc u p trivial) h11 (ih7 ps sc u p trivial) (ih8 ps sc u p trivial)
  | projFieldsDone => intro _ _ _ _ _; exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro ps sc u p _
    exact .projFieldsUses h1 (ih1 ps sc u p trivial) h3
      (fun hp => ih2 hp ps sc u p trivial) (fun hp => ih3 hp ps sc u p trivial)
      (ih4 ps sc u p trivial) (ih5 ps sc u p trivial) (ih6 ps sc u p trivial)
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    intro ps sc u p _
    exact .projFieldsAvoids h1 (ih1 ps sc u p trivial) h3 h4 (ih2 ps sc u p trivial) (ih3 ps sc u p trivial)
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro ps sc u p ⟨hu, hmv, _⟩
    exact .checkValueBase (ih1 ps sc u p ⟨hu, hmv⟩) (ih2 ps sc u p trivial)
      (fun hd => ih3 hd ps sc u p trivial) (fun hd => ih4 hd ps sc u p trivial)
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    intro ps sc u p ⟨hu, hmv, hmt⟩
    cases hmv with
    | lam h1' _ hmb =>
      rw [h1] at h1'; cases h1'
      cases hmt with
      | pi h2' _ hmtb =>
        rw [h2] at h2'; cases h2'
        exact .checkValueLamSame h1 h2 (ih1 ps sc u p trivial) h4 h5 (ih2 ps sc u p ⟨hu, hmb, hmtb⟩)
      | _ => simp_all
    | _ => simp_all
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro ps sc u p ⟨hu, hmv, hmt⟩
    cases hmv with
    | lam h1' hma hmb =>
      rw [h1] at h1'; cases h1'
      cases hmt with
      | pi h2' _ hmtb =>
        rw [h2] at h2'; cases h2'
        exact .checkValueLamDiff h1 h2 h3 (ih1 ps sc u p ⟨hu, hma⟩) (ih2 ps sc u p trivial)
          (ih3 ps sc u p trivial) (ih4 ps sc u p trivial)
          (fun hd => ih5 hd ps sc u p trivial) (fun hd => ih6 hd ps sc u p trivial)
          h10 h11 (ih7 ps sc u p ⟨hu, hmb, hmtb⟩)
      | _ => simp_all
    | _ => simp_all


/-- Direct monomorphic rescoping corollary of `derives_rescope_aux` for `ANY_SCOPE` caching. -/
theorem scopeIndependentInfer_of_mono {W : World} {Δ : Ctx} {σ : CEnv} {e : Std.U32} {τ : CVal}
    (ps : List Std.U32) (sc : Nat) (u p : Bool)
    (hu : Δ.unsafe_ = false) (hmono : TermMonomorphic W e)
    (hd : Derives W Δ (.infer .full σ e τ)) :
    Derives W (Δ.rescope ps sc u p) (.infer .full σ e τ) :=
  derives_rescope_aux hd ps sc u p ⟨hu, hmono⟩

end Layered.Nbe

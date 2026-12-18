import Layered.Check.RecursorAssembly

/-!
# A Recursor Row's Binders Against the Public Recursor Telescope

The readings of a recursor row's binder lists live at binder counts `0 + c.length` of their stacks, the public
recursor telescope (`publicRecrTele`) at the signature's counts. The lemmas here relate the two group by group:
each is stated over free binder counts with an equation between them, so the casts vanish by substitution.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes listToFinFun
    publicRecrTele publicPrimaryCaseBinders publicAuxCaseBinders recrHeadSpecWithPerm)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv ctxEquiv_refl ctxEquiv_toLeft ctxEquiv_wf_left ctxEquiv_symm ctxEquiv_trans)

namespace Layered.Check

/-- A relative telescope moved to other binder counts. -/
def teleRecast {ζ : Sigs} {ℓ a a' b b' : Nat} (ha : a = a') (hb : b = b') (Δ : Metalean.Ctx ζ ℓ a b) :
    Metalean.Ctx ζ ℓ a' b' := ha ▸ hb ▸ Δ

theorem ctxRecast_append {ζ : Sigs} {ℓ n n' m m' : Nat} (h₁ : n = n') (h₂ : m = m')
    (Γ : Metalean.Ctx ζ ℓ 0 n) (Δ : Metalean.Ctx ζ ℓ n m) :
    ctxRecast rfl h₂ (Γ ++ Δ) = ctxRecast rfl h₁ Γ ++ teleRecast h₁ h₂ Δ := by
  subst h₁ h₂; rfl

theorem pi_ctxRecast {ζ : Sigs} {ℓ n n' : Nat} (h : n = n') (Γ : Metalean.Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) :
    (ctxRecast rfl h Γ).pi (exprRecast rfl h t) = Γ.pi t := by
  subst h; rfl

theorem pi_teleRecast {ζ : Sigs} {ℓ a a' b b' : Nat} (ha : a = a') (hb : b = b') (Δ : Metalean.Ctx ζ ℓ a b)
    (t : Expr ζ ℓ b) : (teleRecast ha hb Δ).pi (exprRecast rfl hb t) = exprRecast rfl ha (Δ.pi t) := by
  subst ha hb; rfl


/-- Π types over telescopes of the same length whose binder counts differ by an equation are convertible only binder
by binder. -/
theorem ctx_pi_inj_cast {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ m m' : Nat} (h : m = m')
    {Γ : Metalean.Ctx ζ ℓ 0 m} {P : Metalean.Ctx ζ ℓ 0 m'} {t : Expr ζ ℓ m} {B : Expr ζ ℓ m'}
    (hΓ : E[Γ] ⊢ ok) (hEq : E[.nil] ⊢ Γ.pi t ≡ P.pi B typ) :
    CtxEquiv E Γ (ctxRecast rfl h.symm P) ∧ E[Γ] ⊢ t ≡ exprRecast rfl h.symm B typ := by
  subst h; exact ctx_pi_inj hE hΓ hEq

/-- Relative form of `ctx_pi_inj_cast`: a Π over `Γ` extended by `Δ` convertible to a Π over `Γ` of a Π over `Δ'`
makes `Δ` and `Δ'` entrywise convertible over `Γ`. -/
theorem ctx_rel_pi_inj {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n m m' : Nat} (h : m = m')
    {Γ : Metalean.Ctx ζ ℓ 0 n} {Δ : Metalean.Ctx ζ ℓ n m} {Δ' : Metalean.Ctx ζ ℓ n m'}
    {t : Expr ζ ℓ m} {s : Expr ζ ℓ m'}
    (hok : E[Γ ++ Δ] ⊢ ok) (hEq : E[.nil] ⊢ (Γ ++ Δ).pi t ≡ Γ.pi (Δ'.pi s) typ) :
    CtxEquiv E (Γ ++ Δ) (Γ ++ teleRecast rfl h.symm Δ') ∧ E[Γ ++ Δ] ⊢ t ≡ exprRecast rfl h.symm s typ := by
  subst h
  rw [← ctx_pi_append] at hEq
  exact ctx_pi_inj hE hok hEq

/-- **A motive's type over the parameters.** A motive read over `Γ1` as the Π over index readings `ΔI` entrywise
convertible to the public indices `Idx`, and a major premise reading convertible to the public one, into the
elimination sort, is convertible to the public motive type. -/
theorem motive_base_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n np a ni : Nat} (hn : np = n)
    (ha : np + ni = a) {Γ1 : Metalean.Ctx ζ ℓ 0 n} {ΔI : Metalean.Ctx ζ ℓ n a}
    {Idx : Metalean.Ctx ζ ℓ np (np + ni)} (hok : E[Γ1 ++ ΔI] ⊢ ok)
    (hIdx : CtxEquiv E (Γ1 ++ ΔI) (Γ1 ++ teleRecast hn ha Idx))
    {Amaj : Expr ζ ℓ a} {C : Expr ζ ℓ (np + ni)} (hmaj : E[Γ1 ++ ΔI] ⊢ Amaj ≡ exprRecast rfl ha C typ)
    (l : Level ℓ) :
    E[Γ1] ⊢ (ΔI.snoc Amaj).pi (.sort l) ≡ exprRecast rfl hn ((Idx.snoc C).pi (.sort l)) typ := by
  subst hn ha
  have hrel : CtxEquiv E (Γ1 ++ ΔI.snoc Amaj) (Γ1 ++ Idx.snoc C) := .snoc hIdx hmaj
  have hokM : E[Γ1 ++ ΔI.snoc Amaj] ⊢ ok := by
    obtain ⟨u, hu⟩ := hmaj.left
    exact .snoc hok ⟨u, hu⟩
  exact relPi_congr hE (ΔI.snoc Amaj) (Idx.snoc C) hrel hokM (TypeEq.ofDefEq .sortDF)


/-- **A major premise's type.** The family's head applied to arguments listing the parameters and indices of a typed
family is convertible to the family at them. -/
theorem major_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices s) → Expr ζ ℓ n} {T : Expr ζ ℓ n}
    (hind : E[Γ] ⊢ .ind η s ls ps is : T) (args : List (Expr ζ ℓ n)) (hlen : args.length = ι.nparams + ι.nindices s)
    (hget : ∀ i : Fin (ι.nparams + ι.nindices s), args[i.val]'(by omega) = Fin.append ps is i) :
    E[Γ] ⊢ args.foldl .app (indHeadSpec E η s ls).term.wkClosed ≡ .ind η s ls ps is typ := by
  have h := indHead_apps_typeEq hE hΓ hind
  have happ : args.foldl .app (indHeadSpec E η s ls).term.wkClosed =
      (indHeadSpec E η s ls).term.wkClosed.apps (Fin.append ps is) := by
    rw [show args.foldl .app (indHeadSpec E η s ls).term.wkClosed =
      applyArgs (indHeadSpec E η s ls).term.wkClosed args from rfl, applyArgs_eq_apps _ args hlen]
    congr 1
    funext i
    exact hget i
  rw [happ]
  exact h


theorem subst_emb_eq_wkN {ζ : Sigs} {ℓ n k : Nat} (B : Expr ζ ℓ n) :
    B.subst (fun v : Var n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ (n + k))) = B.wkN k := by
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars]
  rfl

/-- **Stacked binders against `Ctx.ofTypes`.** Binders read over `Γ` and stacked on it, each weakened past the ones
before (`EmbTele`), are entrywise convertible to the telescope of the types `Bs` over a context `P` convertible to
`Γ`, when each reading is convertible to its type over `Γ`. -/
theorem embTele_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ P : Metalean.Ctx ζ ℓ 0 n}
    (hΓP : CtxEquiv E Γ P) :
    ∀ {As : List (Expr ζ ℓ n)} {m : Nat} {Δ : Metalean.Ctx ζ ℓ n m}, EmbTele As Δ →
      ∀ {K : Nat} (Bs : Fin K → Expr ζ ℓ n) (hK : As.length = K) (hm : n + K = m),
        E[P ++ Metalean.Ctx.ofTypes Bs] ⊢ ok →
        (∀ t : Fin K, E[Γ] ⊢ As[t.val]'(by omega) ≡ Bs t typ) →
        CtxEquiv E (Γ ++ Δ) (ctxRecast rfl hm (P ++ Metalean.Ctx.ofTypes Bs))
  | _, _, _, .nil, K, Bs, hK, hm, _, _ => by
    subst hK
    exact hΓP
  | _, _, _, @EmbTele.snoc _ _ _ As m Δ A hemb, K, Bs, hK, hm, hok, hAB => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by simp at hK; omega⟩
    have hK' : As.length = K' := by simp at hK; omega
    have hm' : n + K' = m := by omega
    subst hm'
    have hokP : E[P ++ Metalean.Ctx.ofTypes (fun i : Fin K' => Bs i.castSucc)] ⊢ ok := by
      cases hok with
      | snoc h _ => exact h
    have ih := embTele_ctxEquiv hΓP hemb (fun i : Fin K' => Bs i.castSucc) hK' rfl hokP
      (fun t => by
        have := hAB t.castSucc
        simp only [Fin.val_castSucc] at this
        rwa [List.getElem_append_left] at this)
    have hokΓΔ : E[Γ ++ Δ] ⊢ ok := ctxEquiv_wf_left ih hokP
    have hlast := hAB (Fin.last K')
    simp only [Fin.val_last] at hlast
    rw [List.getElem_append_right (by omega)] at hlast
    simp only [hK', Nat.sub_self, List.getElem_cons_zero] at hlast
    have hsub := TypeEq.substitution (substWF_append_weaken Γ Δ hokΓΔ) hlast
    rw [subst_emb_eq_rename (Tele.le Δ), subst_emb_eq_wkN] at hsub
    exact .snoc ih hsub


theorem teleRecast_trans {ζ : Sigs} {ℓ a a' a'' b b' b'' : Nat} (ha : a = a') (hb : b = b') (ha' : a' = a'')
    (hb' : b' = b'') (Δ : Metalean.Ctx ζ ℓ a b) :
    teleRecast ha' hb' (teleRecast ha hb Δ) = teleRecast (ha.trans ha') (hb.trans hb') Δ := by
  subst ha hb ha' hb'; rfl

/-- **A family's indices over the parameters.** Over parameters `Γ` convertible to the public parameters `Pc`, the
index locals a `MotiveCert` opens for a family whose type is convertible to `Π Pc, Π Idx, Sort lv` read as a
telescope entrywise convertible to `Idx`. -/
theorem family_indices_canon {L : LogicalWorld} {W : World} {T : LocalTable} {Δ₀ : Ctx}
    {gs : Option inductive.Gadgets} (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {np ni : Nat} {Pc : Metalean.Ctx L.ζ L.ps.length 0 np} {Idx : Metalean.Ctx L.ζ L.ps.length np (np + ni)}
    {lv : Level L.ps.length} {ty tyI eI : U32} {pqs qsI : List (U32 × RawTerm)} {R : RawTerm}
    {ty' : Expr L.ζ L.ps.length 0} (hn : np = 0 + ((pqs.map (·.1)).reverse).length)
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length)}
    (hinst : InstPis W T Δ₀ L.nodes ty pqs tyI) (hpeel : PiPeel W T Δ₀ L.nodes gs tyI qsI eI)
    (hR : RawTermDenotes L.nodes ty R)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty')
    (hlit : ∀ j < pqs.length + qsI.length, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hEq : L.E[.nil] ⊢ ty' ≡ (Pc ++ Idx).pi (.sort lv) typ) (hΓ : L.E[Γ] ⊢ ok)
    (hΓP : CtxEquiv L.E Γ (ctxRecast rfl hn Pc))
    (hpw : (pqs ++ qsI).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ qsI, ∃ a, RawTermDenotes L.nodes a q.2) (hlen : qsI.length = ni) :
    ∃ (cI : List U32)
      (ΔI : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length)
        (0 + ((pqs.map (·.1)).reverse).length + cI.length))
      (hb : np + ni = 0 + ((pqs.map (·.1)).reverse).length + cI.length),
      cI = (qsI.map (·.1)).reverse ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse) List.nil (varTele Γ) qsI cI ΔI
        (varTele (Γ ++ ΔI)) ∧
      (L.E[Γ ++ ΔI] ⊢ ok) ∧ (∀ q ∈ qsI, q.2.maxBound = 0) ∧
      CtxEquiv L.E (Γ ++ ΔI) (Γ ++ teleRecast hn hb Idx) := by
  have hEq' : L.E[.nil] ⊢ ty' ≡ (ctxRecast rfl hn Pc).pi (exprRecast rfl hn (Idx.pi (.sort lv))) typ := by
    rw [pi_ctxRecast, ← ctx_pi_append]; exact hEq
  obtain ⟨cI, ΔI, t', T', hcI, hbind, hok, hpi, hTB, hmb⟩ :=
    indices_read hG hinst hpeel hR hd hpt hlit hEq' hΓ hΓP hpw hloc
  have hlenI : cI.length = ni := by rw [hcI]; simp [hlen]
  have hb' : np + ni = 0 + ((pqs.map (·.1)).reverse).length + ni := by omega
  have hB : exprRecast rfl hn (Idx.pi (.sort lv)) =
      (teleRecast hn hb' Idx).pi (exprRecast rfl hb' (.sort lv)) := (pi_teleRecast hn hb' Idx _).symm
  have htot : L.E[.nil] ⊢ (Γ ++ ΔI).pi t' ≡ Γ.pi ((teleRecast hn hb' Idx).pi (exprRecast rfl hb' (.sort lv))) typ := by
    rw [← hB]
    exact hpi.trans (ctxEquiv_pi_typeEq L.hE hΓ (ctxEquiv_refl hΓ) hTB)
  have hcl : 0 + ((pqs.map (·.1)).reverse).length + cI.length = 0 + ((pqs.map (·.1)).reverse).length + ni := by
    omega
  obtain ⟨hctx, -⟩ := ctx_rel_pi_inj L.hE hcl hok htot
  rw [teleRecast_trans] at hctx
  exact ⟨cI, ΔI, hb'.trans hcl.symm, hcI, hbind, hok, hmb, hctx⟩


theorem extendFreeStack_reverse_getElem {k : Nat} (φ₀ : U32 → Option (Var k)) (xs : List U32) (hnd : xs.Nodup)
    (i : Nat) (hi : i < xs.length) :
    extendFreeStack φ₀ xs.reverse xs[i] = some ⟨k + i, by simp; omega⟩ := by
  have hr : xs[i] = xs.reverse[xs.length - 1 - i]'(by simp; omega) := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [hr, extendFreeStack_getElem φ₀ xs.reverse (List.nodup_reverse.mpr hnd) _ (by simp; omega)]
  congr 1
  apply Fin.ext
  simp only [List.length_reverse]
  omega

/-- Locals opened in order, stacked in two runs, read as the consecutive variables. -/
theorem extendFreeStack_two_runs (A B : List U32) (hnd : (A ++ B).Nodup) :
    List.Forall₂ (fun x v => extendFreeStack (extendFreeStack (k := 0) (fun _ => none) A.reverse) B.reverse x = some v)
      (A ++ B) (List.finRange (0 + A.reverse.length + B.reverse.length)) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_finRange]
  have hndA : A.Nodup := (List.nodup_append.mp hnd).1
  have hndB : B.Nodup := (List.nodup_append.mp hnd).2.1
  by_cases hi : i < A.length
  · rw [List.getElem_append_left hi]
    have hnot : A[i] ∉ B.reverse := by
      rw [List.mem_reverse]
      intro hm
      exact (List.nodup_append.mp hnd).2.2 _ (List.getElem_mem hi) _ hm rfl
    rw [extendFreeStack_not_mem _ _ _ hnot, extendFreeStack_reverse_getElem _ A hndA i hi]
    simp only [Option.map_some]
    congr 1
    apply Fin.ext
    simp
  · rw [List.getElem_append_right (by omega)]
    rw [extendFreeStack_reverse_getElem _ B hndB (i - A.length) (by simp at h1; omega)]
    congr 1
    apply Fin.ext
    simp only [List.length_reverse, Fin.val_cast]
    omega

private theorem maxBounds_join {a b k a' b' : Nat}
    (ha : a' ≤ max a k) (hb : b' ≤ max b k) :
    max a' b' ≤ max (max a b) k := by omega

private theorem maxBound_underBinder {a k a' : Nat} (ha : a' ≤ max a (k + 1)) :
    a' - 1 ≤ max (a - 1) k := by omega

theorem maxBound_close_le (v : U32) : ∀ (r : RawTerm) (d : Nat), (r.close v d).maxBound ≤ max r.maxBound (d + 1) := by
  intro r
  induction r with
  | bound k => intro d; exact Nat.le_max_left (k + 1) (d + 1)
  | free w =>
    intro d
    unfold RawTerm.close
    split <;> simp [RawTerm.maxBound]
  | sort l | const n us | natLit n | strLit s =>
    intro d
    simp [RawTerm.close, RawTerm.maxBound]
  | app f a ihf iha =>
    intro d
    exact maxBounds_join (ihf d) (iha d)
  | lam t b iht ihb | pi t b iht ihb =>
    intro d
    exact maxBounds_join (iht d) (maxBound_underBinder (ihb (d + 1)))
  | letE t x b iht ihx ihb =>
    intro d
    exact maxBounds_join (iht d) (maxBounds_join (ihx d) (maxBound_underBinder (ihb (d + 1))))
  | proj n f a ih =>
    intro d
    exact ih d

theorem maxBound_bindRaw (lam : Bool) :
    ∀ (xs : List (U32 × RawTerm)) (b : RawTerm), (∀ q ∈ xs, q.2.maxBound = 0) → b.maxBound = 0 →
      (bindRaw lam xs b).maxBound = 0
  | [], _, _, hb => hb
  | q :: xs, b, hq, hb => by
    have ih := maxBound_bindRaw lam xs b (fun q' h => hq q' (List.mem_cons_of_mem _ h)) hb
    have hc := maxBound_close_le q.1 (bindRaw lam xs b) 0
    have hq0 := hq q List.mem_cons_self
    change (binderRaw lam q.2 ((bindRaw lam xs b).close q.1 0)).maxBound = 0
    cases lam <;> simp only [binderRaw, RawTerm.maxBound] <;> omega

/-- **A major premise against the public one.** The family's head applied to the consecutive variables is
convertible to the public major premise type over any context typing the latter. -/
theorem major_canon_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ a : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    (hb : ι.nparams + ι.nindices s = a) {Γ : Metalean.Ctx ζ ℓ 0 a} (hΓ : E[Γ] ⊢ ok) {T : Expr ζ ℓ a}
    (hC : E[Γ] ⊢ exprRecast rfl hb (.ind η s ls (fun i => (Expr.var i).wkN (ι.nindices s))
      fun index => .var ⟨ι.nparams + index.val, by omega⟩) : T) :
    E[Γ] ⊢ ((List.finRange a).map Expr.var).foldl .app (indHeadSpec E η s ls).term.wkClosed ≡
      exprRecast rfl hb (.ind η s ls (fun i => (Expr.var i).wkN (ι.nindices s))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩) typ := by
  subst hb
  refine major_typeEq hE hΓ hC _ (by simp) (fun i => ?_)
  simp only [List.getElem_map, List.getElem_finRange]
  by_cases hi : i.val < ι.nparams
  · rw [fin_append_apply_lt _ _ i hi, Expr.wkN_eq_rename]
    rfl
  · rw [fin_append_apply_ge _ _ i (by omega)]
    congr 1
    apply Fin.ext
    simp only [Fin.val_cast]
    omega


theorem typing_recast' {ζ : Sigs} {E : Env ζ} {ℓ n n' : Nat} (h : n = n') {Γ : Metalean.Ctx ζ ℓ 0 n}
    {e T : Expr ζ ℓ n} (he : E[Γ] ⊢ e : T) : E[ctxRecast rfl h Γ] ⊢ exprRecast rfl h e : exprRecast rfl h T := by
  subst h; exact he

/-- **A family's motive over the parameters.** Over parameters `Γ` convertible to the public parameters `Pc`, the
motive local a `MotiveCert` opens for a family — the Π over its index locals and its major premise into the
elimination sort — reads as a type convertible to the public motive type `Π Idx, Π C, Sort u`. -/
theorem familyMotive_read {L : LogicalWorld} {W : World} {T : LocalTable} {Δ₀ : Ctx}
    {gs : Option inductive.Gadgets} (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {t : Fin ι.nsorts} {ls : Fin ι.nlevels → Level L.ps.length}
    {Pc : Metalean.Ctx L.ζ L.ps.length 0 ι.nparams}
    {Idx : Metalean.Ctx L.ζ L.ps.length ι.nparams (ι.nparams + ι.nindices t)}
    (hCanon : L.E[Pc ++ Idx.snoc (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
      fun index => .var ⟨ι.nparams + index.val, by omega⟩)] ⊢ ok)
    {lv : Level L.ps.length} {ty tyI eI : U32} {pqs qsI : List (U32 × RawTerm)} {R : RawTerm}
    {ty' : Expr L.ζ L.ps.length 0} (hn : ι.nparams = 0 + ((pqs.map (·.1)).reverse).length)
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length)}
    (hinst : InstPis W T Δ₀ L.nodes ty pqs tyI) (hpeel : PiPeel W T Δ₀ L.nodes gs tyI qsI eI)
    (hR : RawTermDenotes L.nodes ty R)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty')
    (hlit : ∀ j < pqs.length + qsI.length, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hEq : L.E[.nil] ⊢ ty' ≡ (Pc ++ Idx).pi (.sort lv) typ) (hΓ : L.E[Γ] ⊢ ok)
    (hΓP : CtxEquiv L.E Γ (ctxRecast rfl hn Pc)) {xM : U32} {nI : U32} {us : List U32}
    (hpw : (pqs ++ qsI ++ [(xM, majorRaw nI us pqs qsI)]).Pairwise (fun a b => a.1.val < b.1.val))
    (hloc : ∀ q ∈ qsI, ∃ a, RawTermDenotes L.nodes a q.2) (hlen : qsI.length = ι.nindices t)
    {occ : Occurrence} {lsL : List (Level L.ps.length)} (hres : L.B.resolve nI = some occ)
    (hco : L.B.coord occ = some (.ind η t)) (hus : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us lsL)
    (hlsF : listToFinFun lsL ι.nlevels = some ls) {tyM : U32}
    (hMR : RawTermDenotes L.nodes tyM (majorRaw nI us pqs qsI))
    {elim : U32} {u : Level L.ps.length} (hu : UnivDenotes L.srcLevels L.ps L.hnodup elim u) {aM : U32}
    (haM : RawTermDenotes L.nodes aM (motiveRaw qsI xM (majorRaw nI us pqs qsI) elim)) :
    ∃ A : Expr L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length),
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ)
        (extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse) aM A ∧
      ExprProjTeleOK L.E L.B L.nodes aM A ∧
      (motiveRaw qsI xM (majorRaw nI us pqs qsI) elim).maxBound = 0 ∧
      L.E[Γ] ⊢ A ≡ exprRecast rfl hn ((Idx.snoc (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩)).pi (.sort u)) typ := by
  have hpwPQ : (pqs ++ qsI).Pairwise (fun a b => a.1.val < b.1.val) :=
    List.Pairwise.sublist (List.sublist_append_left _ _) hpw
  obtain ⟨cI, ΔI, hb, hcI, hbind, hok, hmb, hctx⟩ :=
    family_indices_canon hG hn hinst hpeel hR hd hpt hlit hEq hΓ hΓP hpwPQ hloc hlen
  subst hcI
  have hndAB : (pqs.map (·.1) ++ qsI.map (·.1)).Nodup := by
    rw [← List.map_append]
    exact List.pairwise_map.mpr (hpwPQ.imp fun {a b} h e => by rw [e] at h; exact Nat.lt_irrefl _ h)
  have hden : denoteCoord L.E L.B (.ind η t) lsL = some (indHeadSpec L.E η t ls).term := by
    simp [denoteCoord, hlsF]
  have hMraw : majorRaw nI us pqs qsI =
      ((pqs.map (·.1) ++ qsI.map (·.1)).map RawTerm.free).foldl .app (.const nI us) := by
    unfold majorRaw
    rw [List.map_append, List.foldl_append, List.map_map, List.map_map]
    rfl
  have hxv := extendFreeStack_two_runs (pqs.map (·.1)) (qsI.map (·.1)) hndAB
  obtain ⟨hMD, hMP⟩ := major_read (Ξ := varTele (Γ ++ ΔI)) hres hco hus hden hxv (by rw [← hMraw]; exact hMR)
  have hPI : CtxEquiv L.E (Γ ++ ΔI) (ctxRecast rfl hb (Pc ++ Idx)) := by
    rw [ctxRecast_append hn hb]
    have hokR : L.E[Γ ++ teleRecast hn hb Idx] ⊢ ok := ctxEquiv_wf_left (ctxEquiv_symm hctx) hok
    exact ctxEquiv_trans hctx (ctxEquiv_append_right hΓP (teleWF_of_ok hokR))
  obtain ⟨uC, hCty⟩ : ∃ uC, L.E[Pc ++ Idx] ⊢ (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
      fun index => .var ⟨ι.nparams + index.val, by omega⟩) : .sort uC := by
    cases hCanon with
    | snoc _ h => exact h
  have hmaj := major_canon_typeEq L.hE hb hok (ctxEquiv_toLeft hPI (typing_recast' hb hCty))
  have hlt := (List.pairwise_append.mp hpw).2.2
  have hxS : xM ∉ (pqs.map (·.1)).reverse := by
    simp only [List.mem_reverse, List.mem_map]
    rintro ⟨q, hq, rfl⟩
    exact Nat.lt_irrefl _ (hlt q (List.mem_append_left _ hq) (q.1, majorRaw nI us pqs qsI) (by simp))
  have hxI : xM ∉ (qsI.map (·.1)).reverse := by
    simp only [List.mem_reverse, List.mem_map]
    rintro ⟨q, hq, rfl⟩
    exact Nat.lt_irrefl _ (hlt q (List.mem_append_right _ hq) (q.1, majorRaw nI us pqs qsI) (by simp))
  have hxφ : extendFreeStack (k := 0) (fun _ => none) (pqs.map (·.1)).reverse xM = none := by
    rw [extendFreeStack_not_mem _ _ _ hxS]; rfl
  obtain ⟨hAD, hAP⟩ := motive_read hbind hxφ hxI hMR hMD hMP hu haM
  have hmbM : (majorRaw nI us pqs qsI).maxBound = 0 :=
    rawTerm_foldl_app_maxBound _ _ (rawTerm_foldl_app_maxBound _ _ rfl (fun a ha => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; rfl)) (fun a ha => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha; rfl)
  refine ⟨_, hAD, hAP, ?_, motive_base_typeEq L.hE hn hb hok hctx hmaj u⟩
  exact maxBound_bindRaw false _ _ hmb (maxBound_bindRaw false _ _ (fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq; exact hmbM) rfl)


theorem ofTypes_recast {ζ : Sigs} {ℓ n n' K : Nat} (hn : n = n') (Bs : Fin K → Expr ζ ℓ n) :
    Metalean.Ctx.ofTypes (fun t => exprRecast rfl hn (Bs t)) = teleRecast hn (by omega) (Metalean.Ctx.ofTypes Bs) := by
  subst hn; rfl

theorem ctxRecast_ctxRecast {ζ : Sigs} {ℓ n n' n'' : Nat} (h : n = n') (h' : n' = n'') (Γ : Metalean.Ctx ζ ℓ 0 n) :
    ctxRecast rfl h' (ctxRecast rfl h Γ) = ctxRecast rfl (h.trans h') Γ := by
  subst h h'; rfl

/-- **A stacked group against `Ctx.ofTypes`.** Binders read one by one over a base `Γ1` (convertible to `Pc`),
each convertible there to its public type `Bs t`, read stacked on the base, entrywise convertible to the
telescope of the public types. -/
theorem stackedGroup_canon {L : LogicalWorld} {c1 : List U32} {Γ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c1.length)}
    {np K : Nat} (hn : np = 0 + c1.length) {Pc : Metalean.Ctx L.ζ L.ps.length 0 np}
    (hΓP : CtxEquiv L.E Γ1 (ctxRecast rfl hn Pc)) (hΓ1 : L.E[Γ1] ⊢ ok) (Bs : Fin K → Expr L.ζ L.ps.length np)
    (hcanon : L.E[Pc ++ Metalean.Ctx.ofTypes Bs] ⊢ ok) (Ms : List (U32 × RawTerm)) (hK : Ms.length = K)
    (hread : ∀ t : Fin K, ∃ (ty : U32) (A : Expr L.ζ L.ps.length (0 + c1.length)),
      RawTermDenotes L.nodes ty (Ms[t.val]'(by omega)).2 ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ1)
        (extendFreeStack (k := 0) (fun _ => none) c1) ty A ∧
      ExprProjTeleOK L.E L.B L.nodes ty A ∧ (Ms[t.val]'(by omega)).2.maxBound = 0 ∧
      L.E[Γ1] ⊢ A ≡ exprRecast rfl hn (Bs t) typ)
    (hnd : (Ms.map (·.1)).Nodup) (hdisj : ∀ x ∈ Ms.map (·.1), x ∉ c1) :
    ∃ (c2 : List U32) (Δ : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + c2.length))
      (hm : np + K = 0 + c2.length),
      c2 = (Ms.map (·.1)).reverse ++ c1 ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c1 (varTele Γ1) Ms c2
        Δ (varTele (Γ1 ++ Δ)) ∧
      L.E[Γ1 ++ Δ] ⊢ ok ∧ CtxEquiv L.E (Γ1 ++ Δ) (ctxRecast rfl hm (Pc ++ Metalean.Ctx.ofTypes Bs)) := by
  choose tyf Af hR hD hP hmb hTE using hread
  have hfor : List.Forall₂ (fun q A => ∃ ty, RawTermDenotes L.nodes ty q.2 ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ1)
        (extendFreeStack (k := 0) (fun _ => none) c1) ty A ∧
      ExprProjTeleOK L.E L.B L.nodes ty A ∧ q.2.maxBound = 0 ∧ L.E[Γ1] ⊢ A typ) Ms (List.ofFn Af) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hK], fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hi : i < K := by omega
    exact ⟨tyf ⟨i, hi⟩, hR ⟨i, hi⟩, hD ⟨i, hi⟩, hP ⟨i, hi⟩, hmb ⟨i, hi⟩, (hTE ⟨i, hi⟩).left⟩
  obtain ⟨c2, Δ, hc2, hbind, hemb, hok⟩ := baseBinders_read (Γ1 := Γ1) Ms (List.ofFn Af) hfor List.nil List.nil
    .nil .nil hΓ1 (by simpa using hnd) (by simpa using hdisj)
  rw [Tele.nil_append] at hemb
  have hlenc : c2.length = Ms.length + c1.length := by rw [hc2]; simp
  have hm : np + K = 0 + c2.length := by omega
  have hokC : L.E[ctxRecast rfl hn Pc ++ Metalean.Ctx.ofTypes (fun t => exprRecast rfl hn (Bs t))] ⊢ ok := by
    rw [ofTypes_recast hn, ← ctxRecast_append hn (by omega)]
    exact ctxWF_recast _ hcanon
  have heq := embTele_ctxEquiv hΓP hemb (fun t => exprRecast rfl hn (Bs t)) (by simp) (by omega) hokC
    (fun t => by simpa using hTE t)
  refine ⟨c2, Δ, hm, by simpa using hc2, hbind, hok, ?_⟩
  rw [ofTypes_recast hn, ← ctxRecast_append hn (by omega), ctxRecast_ctxRecast] at heq
  exact heq


/-- Entrywise convertible relative telescopes stay so under a well-typed substitution of their base. -/
theorem ctxEquiv_substN {ζ : Sigs} {E : Env ζ} {ℓ n n' : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {Γ' : Metalean.Ctx ζ ℓ 0 n'} {σ : Subst ζ ℓ n n'} (hσ : E[Γ'] ⊢ σ ⊣ Γ) (hΓ' : E[Γ'] ⊢ ok) :
    ∀ {k : Nat} {Δ₁ Δ₂ : Metalean.Ctx ζ ℓ n (n + k)}, CtxEquiv E (Γ ++ Δ₁) (Γ ++ Δ₂) → E[Γ ++ Δ₁] ⊢ ok →
      CtxEquiv E (Γ' ++ Metalean.Ctx.substN σ k Δ₁) (Γ' ++ Metalean.Ctx.substN σ k Δ₂)
  | 0, _, _, _, _ => ctxEquiv_refl hΓ'
  | k + 1, .snoc D₁ A₁, .snoc D₂ A₂, h, hok => by
    cases h with
    | snoc hpre hA =>
      cases hok with
      | snoc hok0 _ =>
        have ih := ctxEquiv_substN hσ hΓ' hpre hok0
        exact .snoc ih (TypeEq.substitution (SubstWF.liftN (teleWF_of_ok hok0) hσ) hA)


theorem substN_teleRecast {ζ : Sigs} {ℓ np n ce N ni k : Nat} (hn : np = n) (hN : ce = N) (hk : ni = k)
    (hb : np + ni = n + k) (hb' : ce + ni = N + k) (hle : np ≤ ce) (Idx : Metalean.Ctx ζ ℓ np (np + ni)) :
    Metalean.Ctx.substN (fun v : Var n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ N)) k (teleRecast hn hb Idx) =
      teleRecast hN hb' (Metalean.Ctx.substN (fun v : Var np => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ ce)) ni Idx) := by
  subst hn hN hk; rfl

/-- **The recursor's own indices against the public ones.** A family's index readings over the parameters `Γ1`,
entrywise convertible there to its public indices `Idx`, read stacked past the motives and minor premises `X` as a
telescope entrywise convertible to `Idx` weakened past them, over a prefix convertible to the public one `Q`. -/
theorem ownIndices_canon {L : LogicalWorld} {c1 S3 c3 : List U32} (hc3 : c3 = S3 ++ c1)
    {Γ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c1.length)}
    {X : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + c3.length)} (hΓX : L.E[Γ1 ++ X] ⊢ ok)
    {np ni ce : Nat} (hn1 : np = 0 + c1.length) (hce : ce = 0 + c3.length)
    {Q : Metalean.Ctx L.ζ L.ps.length 0 ce} (hΓQ : CtxEquiv L.E (Γ1 ++ X) (ctxRecast rfl hce Q))
    {Idx : Metalean.Ctx L.ζ L.ps.length np (np + ni)} {qsI : List (U32 × RawTerm)} {cI : List U32}
    {ΔI : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + c1.length + cI.length)}
    (hbI : np + ni = 0 + c1.length + cI.length)
    (hI : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
      (extendFreeStack (k := 0) (fun _ => none) c1) List.nil (varTele Γ1) qsI cI ΔI (varTele (Γ1 ++ ΔI)))
    (hokI : L.E[Γ1 ++ ΔI] ⊢ ok) (hmb : ∀ q ∈ qsI, q.2.maxBound = 0)
    (hctxI : CtxEquiv L.E (Γ1 ++ ΔI) (Γ1 ++ teleRecast hn1 hbI Idx))
    (hfr : ∀ q ∈ qsI, q.1 ∉ c3) (hnd : c3.Nodup) :
    ∃ (Δ4 : Metalean.Ctx L.ζ L.ps.length (0 + c3.length) (0 + (cI ++ c3).length))
      (hb4 : ce + ni = 0 + (cI ++ c3).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c3
        (varTele (Γ1 ++ X)) qsI (cI ++ c3) Δ4 (varTele ((Γ1 ++ X) ++ Δ4)) ∧
      L.E[(Γ1 ++ X) ++ Δ4] ⊢ ok ∧
      CtxEquiv L.E ((Γ1 ++ X) ++ Δ4) (ctxRecast rfl hb4 (Q ++ Metalean.Ctx.substN
        (fun v : Var np => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ : Expr L.ζ L.ps.length ce)) ni Idx)) := by
  subst hc3
  obtain ⟨Δ4, hb, heq⟩ := ownIndices_read hΓX hI hokI hmb hfr hnd
  have hl1 : (S3 ++ c1).length = S3.length + c1.length := List.length_append
  have hl2 : (cI ++ (S3 ++ c1)).length = cI.length + (S3.length + c1.length) := by simp
  have hσ := substWF_append_weaken Γ1 X hΓX
  have hsub := ctxEquiv_substN hσ hΓX hctxI hokI
  have hokS : L.E[(Γ1 ++ X) ++ Metalean.Ctx.substN
      (fun v : Var (0 + c1.length) => (Expr.var ⟨v.val, by have := Tele.le X; omega⟩ :
        Expr L.ζ L.ps.length (0 + (S3 ++ c1).length))) cI.length ΔI] ⊢ ok :=
    (TeleWF.substitution hσ (teleWF_of_ok hokI)).appendCtxWF hΓX
  have hlenI : cI.length = ni := by have := Tele.le X; omega
  have hb4 : ce + ni = 0 + (cI ++ (S3 ++ c1)).length := by simp; omega
  rw [substN_teleRecast hn1 hce hlenI.symm hbI (by simp; omega) (by have := Tele.le X; omega)] at hsub
  have hokR := ctxEquiv_wf_left (ctxEquiv_symm hsub) hokS
  have hswap := ctxEquiv_append_right hΓQ (teleWF_of_ok hokR)
  rw [← ctxRecast_append hce (by simp; omega)] at hswap
  refine ⟨Δ4, hb4, hb, ?_, ?_⟩
  · rw [heq]; exact ctxWF_recast _ hokS
  · rw [heq]
    have := ctxEquiv_recast (by simp; omega : 0 + (S3 ++ c1).length + cI.length = 0 + (cI ++ (S3 ++ c1)).length)
      (ctxEquiv_trans hsub hswap)
    rw [ctxRecast_ctxRecast] at this
    exact this


/-- The public major premise type of a recursor whose parameters and indices sit at `0..np` and `ce..ce + ni`. -/
def majC {ζ : Sigs} {ℓ : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ce : Nat) (hle : ι.nparams ≤ ce) : Expr ζ ℓ (ce + ι.nindices s) :=
  .ind η s ls (fun p => .var ⟨p.val, by omega⟩) fun i => .var ⟨ce + i.val, by omega⟩

/-- The public recursor body: the motive of `s` (at `np + s`) applied to the indices and the major premise. -/
def bodyC {ζ : Sigs} {ℓ : Nat} {ι : IndSig} (s : Fin ι.nsorts) (ce : Nat) (hle : ι.nparams + ι.nsorts ≤ ce) :
    Expr ζ ℓ (ce + ι.nindices s + 1) :=
  .app ((Expr.var ⟨ι.nparams + s.val, by omega⟩).apps fun i : Fin (ι.nindices s) => .var ⟨ce + i.val, by omega⟩)
    (.var ⟨ce + ι.nindices s, by omega⟩)

theorem major_tail_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ : Nat} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ} {ce a : Nat}
    (hle : ι.nparams ≤ ce) (hb : ce + ι.nindices s = a) {Γ : Metalean.Ctx ζ ℓ 0 a} (hΓ : E[Γ] ⊢ ok)
    {T : Expr ζ ℓ a} (hC : E[Γ] ⊢ exprRecast rfl hb (majC η s ls ce hle) : T) (vs : List (Var a))
    (hlen : vs.length = ι.nparams + ι.nindices s)
    (hvs : ∀ (i : Nat) (h : i < vs.length), (vs[i]'h).val = if i < ι.nparams then i else ce + (i - ι.nparams)) :
    E[Γ] ⊢ (vs.map Expr.var).foldl .app (indHeadSpec E η s ls).term.wkClosed ≡
      exprRecast rfl hb (majC η s ls ce hle) typ := by
  subst hb
  refine major_typeEq hE hΓ hC _ (by simp [hlen]) (fun i => ?_)
  simp only [List.getElem_map]
  have hv := hvs i.val (by omega)
  by_cases hi : i.val < ι.nparams
  · rw [fin_append_apply_lt _ _ i hi]
    simp only [hi, ↓reduceIte] at hv
    congr 1; exact Fin.ext hv
  · rw [fin_append_apply_ge _ _ i (by omega)]
    simp only [hi, ↓reduceIte] at hv
    congr 1; exact Fin.ext hv


theorem body_tail_eq {ζ : Sigs} {ℓ : Nat} {ι : IndSig} {s : Fin ι.nsorts} {ce a : Nat}
    (hle : ι.nparams + ι.nsorts ≤ ce) (hb : ce + ι.nindices s + 1 = a) (vs : List (Var a)) {vM vMaj : Var a}
    (hlen : vs.length = ι.nindices s) (hvs : ∀ (i : Nat) (h : i < vs.length), (vs[i]'h).val = ce + i)
    (hM : vM.val = ι.nparams + s.val) (hMaj : vMaj.val = ce + ι.nindices s) :
    (.app ((vs.map Expr.var).foldl .app (.var vM)) (.var vMaj) : Expr ζ ℓ a) = exprRecast rfl hb (bodyC s ce hle) := by
  subst hb
  unfold bodyC
  obtain ⟨vM, hvM⟩ := vM
  obtain ⟨vMaj, hvMaj⟩ := vMaj
  simp only at hM hMaj
  subst hM hMaj
  rw [show (vs.map Expr.var).foldl .app (Expr.var ⟨ι.nparams + s.val, _⟩) =
    applyArgs (Expr.var ⟨ι.nparams + s.val, by omega⟩) (vs.map Expr.var) from rfl,
    applyArgs_eq_apps (k := ι.nindices s) _ _ (by simp [hlen])]
  congr 2
  funext i
  simp only [List.getElem_map]
  congr 1
  exact Fin.ext (hvs i.val (by omega))


theorem extendFreeStack_cons_self {k : Nat} (φ : U32 → Option (Var k)) (x : U32) (xs : List U32) :
    extendFreeStack φ (x :: xs) x = some ⟨k + xs.length, by simp⟩ := by
  simp [extendFreeStack, extendFree]

theorem extendFreeStack_cons_ne {k : Nat} (φ : U32 → Option (Var k)) (x : U32) (xs : List U32) {fv : U32}
    (h : fv ≠ x) :
    extendFreeStack φ (x :: xs) fv = (extendFreeStack φ xs fv).map fun v => ⟨v.val, by simp; omega⟩ := by
  simp only [extendFreeStack, extendFree, h, ↓reduceIte, liftFree]
  rfl

/-- In a stack of the locals `all` opened in order, the `j`-th local reads as variable `j`. -/
theorem flat_pos (all : List (U32 × RawTerm)) (hnd : (all.map (·.1)).Nodup) (j : Nat) (hj : j < all.length) :
    extendFreeStack (k := 0) (fun _ => none) (all.map (·.1)).reverse (all[j].1) =
      some ⟨j, by simp; omega⟩ := by
  have h := extendFreeStack_reverse_getElem (k := 0) (fun _ => none) (all.map (·.1)) hnd j (by simp; omega)
  simp only [List.getElem_map] at h
  rw [h]
  congr 1
  apply Fin.ext
  simp

/-- **The major premise binder and the body.** After the parameter, motive, minor premise and index locals (stacked
over `Γ4`, convertible to the public prefix `Q4`), the major premise binder reads as a type convertible to the
public major premise, and the recursor's body as the public body. -/
theorem tail_canon {L : LogicalWorld} {ι : IndSig} {η : Head L.ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level L.ps.length} {ce : Nat} (hle : ι.nparams + ι.nsorts ≤ ce)
    (pqs Mv Miv qsI : List (U32 × RawTerm)) (xMaj : U32) {nI : U32} {us : List U32} {occ : Occurrence}
    {lsL : List (Level L.ps.length)} (hres : L.B.resolve nI = some occ) (hco : L.B.coord occ = some (.ind η s))
    (hus : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us lsL) (hlsF : listToFinFun lsL ι.nlevels = some ls)
    {tyM : U32} (hMR : RawTermDenotes L.nodes tyM (majorRaw nI us pqs qsI))
    (hlenP : pqs.length = ι.nparams) (hlenS : s.val < Mv.length) (hlenM : Mv.length = ι.nsorts)
    (hce : (pqs ++ Mv ++ Miv).length = ce) (hlenI : qsI.length = ι.nindices s)
    {all : List (U32 × RawTerm)} (hall : all = pqs ++ Mv ++ Miv ++ qsI)
    (hnd : ((all ++ [(xMaj, majorRaw nI us pqs qsI)]).map (·.1)).Nodup)
    {c4 : List U32} (hc4 : c4 = (all.map (·.1)).reverse)
    {Γ4 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c4.length)} (hΓ4 : L.E[Γ4] ⊢ ok)
    (hb4 : ce + ι.nindices s = 0 + c4.length) {Q4 : Metalean.Ctx L.ζ L.ps.length 0 (ce + ι.nindices s)}
    (hΓQ : CtxEquiv L.E Γ4 (ctxRecast rfl hb4 Q4))
    (hcanon : L.E[Q4.snoc (majC η s ls ce (by omega))] ⊢ ok) :
    ∃ (Δ5 : Metalean.Ctx L.ζ L.ps.length (0 + c4.length) (0 + (xMaj :: c4).length))
      (hb5 : ce + ι.nindices s + 1 = 0 + (xMaj :: c4).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c4 (varTele Γ4)
        ([(xMaj, majorRaw nI us pqs qsI)]) (xMaj :: c4) Δ5 (varTele (Γ4 ++ Δ5)) ∧
      L.E[Γ4 ++ Δ5] ⊢ ok ∧
      CtxEquiv L.E (Γ4 ++ Δ5) (ctxRecast rfl hb5 (Q4.snoc (majC η s ls ce (by omega)))) ∧
      ∀ {eb : U32}, RawTermDenotes L.nodes eb
          (closeStack (recBodyRaw (qsI, (xMaj, majorRaw nI us pqs qsI), Mv[s.val]'hlenS)) (xMaj :: c4) 0) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ4 ++ Δ5)) (fun _ => none) eb
          (exprRecast rfl hb5 (bodyC (ζ := L.ζ) (ℓ := L.ps.length) s ce hle)) ∧
        ExprProjTeleOK L.E L.B L.nodes eb (exprRecast rfl hb5 (bodyC (ζ := L.ζ) (ℓ := L.ps.length) s ce hle)) := by
  subst hc4
  have hndAll : (all.map (·.1)).Nodup := by
    rw [List.map_append] at hnd; exact hnd.of_append_left
  have hceL : pqs.length + Mv.length + Miv.length = ce := by simp at hce; omega
  have hlenAll : all.length = ce + ι.nindices s := by rw [hall]; simp only [List.length_append]; omega
  have hpos := flat_pos all hndAll
  -- the major premise's type
  have hden : denoteCoord L.E L.B (.ind η s) lsL = some (indHeadSpec L.E η s ls).term := by
    simp [denoteCoord, hlsF]
  have hMraw : majorRaw nI us pqs qsI =
      ((pqs.map (·.1) ++ qsI.map (·.1)).map RawTerm.free).foldl .app (.const nI us) := by
    unfold majorRaw
    rw [List.map_append, List.foldl_append, List.map_map, List.map_map]
    rfl
  let vs : List (Var (0 + (all.map (·.1)).reverse.length)) :=
    (List.finRange ι.nparams).map (fun p => ⟨p.val, by simp; omega⟩) ++
      (List.finRange (ι.nindices s)).map (fun i => ⟨ce + i.val, by simp; omega⟩)
  have hvsLen : vs.length = ι.nparams + ι.nindices s := by simp [vs]
  have hvsVal : ∀ (i : Nat) (h : i < vs.length),
      (vs[i]'h).val = if i < ι.nparams then i else ce + (i - ι.nparams) := by
    intro i h
    by_cases hi : i < ι.nparams
    · simp only [hi, ↓reduceIte]
      simp only [vs, List.getElem_append_left (show i < ((List.finRange ι.nparams).map _).length by simp; omega),
        List.getElem_map, List.getElem_finRange, Fin.val_cast]
    · simp only [hi, ↓reduceIte]
      simp only [vs, List.getElem_append_right (show ((List.finRange ι.nparams).map _).length ≤ i by simp; omega),
        List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange, Fin.val_cast]
  have hxv : List.Forall₂ (fun x v => extendFreeStack (k := 0) (fun _ => none) (all.map (·.1)).reverse x = some v)
      (pqs.map (·.1) ++ qsI.map (·.1)) vs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [vs, hlenP, hlenI], fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    have hv := hvsVal i h2
    by_cases hi : i < ι.nparams
    · rw [List.getElem_append_left (by simp; omega)]
      have hj : (pqs.map (·.1))[i]'(by simp; omega) = (all[i]'(by omega)).1 := by
        simp [hall, List.getElem_append_left, hlenP, hi]
      rw [hj, hpos i (by omega)]
      simp only [hi, ↓reduceIte] at hv
      congr 1; exact Fin.ext hv.symm
    · rw [List.getElem_append_right (by simp; omega)]
      have hj : (qsI.map (·.1))[i - (pqs.map (·.1)).length]'(by simp at h1 ⊢; omega) =
          (all[ce + (i - ι.nparams)]'(by omega)).1 := by
        simp only [List.getElem_map, hall]
        rw [List.getElem_append_right (by simp; omega)]
        congr 2
        simp; omega
      rw [hj, hpos _ (by omega)]
      simp only [hi, ↓reduceIte] at hv
      congr 1; exact Fin.ext hv.symm
  obtain ⟨hMD, hMP⟩ := major_read (Ξ := varTele Γ4) hres hco hus hden hxv (by rw [← hMraw]; exact hMR)
  obtain ⟨uC, hCty⟩ : ∃ uC, L.E[Q4] ⊢ majC η s ls ce (by omega) : .sort uC := by
    cases hcanon with
    | snoc _ h => exact h
  have hmaj := major_tail_typeEq L.hE (by omega) hb4 hΓ4 (ctxEquiv_toLeft hΓQ (typing_recast' hb4 hCty)) vs
    hvsLen hvsVal
  have hndF := hnd
  have hxNot : xMaj ∉ (all.map (·.1)).reverse := by
    rw [List.map_append, List.nodup_append] at hndF
    intro hm
    rw [List.mem_reverse] at hm
    exact hndF.2.2 _ hm _ (by simp) rfl
  have hne : ∀ j (hj : j < all.length), (all[j]'hj).1 ≠ xMaj := fun j hj he =>
    hxNot (by rw [List.mem_reverse, ← he]; exact List.mem_map_of_mem (List.getElem_mem hj))
  have hb5 : ce + ι.nindices s + 1 = 0 + (xMaj :: (all.map (·.1)).reverse).length := by simp; omega
  obtain ⟨uA, huA⟩ := hmaj.left
  refine ⟨Tele.nil.snoc ((vs.map Expr.var).foldl .app (indHeadSpec L.E η s ls).term.wkClosed), hb5,
    .cons rfl hxNot hMR hMD hMP .nil, .snoc hΓ4 ⟨uA, huA⟩, ?_, ?_⟩
  · rw [ctxRecast_snoc rfl hb4 hb5]
    exact .snoc hΓQ hmaj
  · intro eb heb
    let vI : List (Var (0 + (xMaj :: (all.map (·.1)).reverse).length)) :=
      (List.finRange (ι.nindices s)).map (fun i => ⟨ce + i.val, by simp; omega⟩)
    have hvI : List.Forall₂ (fun q v => extendFreeStack (k := 0) (fun _ => none)
        (xMaj :: (all.map (·.1)).reverse) q.1 = some v) qsI vI := by
      rw [List.forall₂_iff_get]
      refine ⟨by simp [vI, hlenI], fun i h1 h2 => ?_⟩
      simp only [List.get_eq_getElem]
      have hq : qsI[i]'h1 = all[ce + i]'(by simp [vI] at h2; omega) := by
        simp only [hall]
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      rw [hq, extendFreeStack_cons_ne _ _ _ (hne _ _), hpos _ (by simp [vI] at h2; omega)]
      simp only [Option.map_some, vI, List.getElem_map, List.getElem_finRange]
      rfl
    have hMv : (Mv[s.val]'hlenS) = all[ι.nparams + s.val]'(by omega) := by
      rw [List.getElem_of_eq hall]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    have hM : extendFreeStack (k := 0) (fun _ => none) (xMaj :: (all.map (·.1)).reverse) (Mv[s.val]'hlenS).1 =
        some ⟨ι.nparams + s.val, by simp; omega⟩ := by
      rw [hMv, extendFreeStack_cons_ne _ _ _ (hne _ _), hpos _ (by omega)]
      rfl
    have hMaj : extendFreeStack (k := 0) (fun _ => none) (xMaj :: (all.map (·.1)).reverse) xMaj =
        some ⟨ce + ι.nindices s, by simp; omega⟩ := by
      rw [extendFreeStack_cons_self]
      exact congrArg some (Fin.ext (by simp only [Nat.zero_add, List.length_reverse, List.length_map]; exact hlenAll))
    have hnd5 : (xMaj :: (all.map (·.1)).reverse).Nodup :=
      List.nodup_cons.mpr ⟨hxNot, List.nodup_reverse.mpr hndAll⟩
    have hb := recBody_read (L := L) (iq := (qsI, (xMaj, majorRaw nI us pqs qsI), Mv[s.val]'hlenS))
      (Ξ5 := varTele (Γ4 ++ Tele.nil.snoc ((vs.map Expr.var).foldl .app (indHeadSpec L.E η s ls).term.wkClosed)))
      hnd5 hM hMaj hvI heb
    rw [body_tail_eq (ζ := L.ζ) (ℓ := L.ps.length) hle hb5 vI (by simp [vI])
      (fun i h => by simp [vI]) rfl rfl] at hb
    exact hb


/-! ### The public recursor telescope in the chain's form -/

theorem substN_var_id {ζ : Sigs} {ℓ n : Nat} :
    ∀ (k : Nat) (Δ : Metalean.Ctx ζ ℓ n (n + k)), Metalean.Ctx.substN (Expr.var) k Δ = Δ
  | 0, Δ => by
    cases Δ with
    | nil => rfl
    | snoc D _ => have := D.le; simp only [Nat.add_eq, Nat.add_zero] at *; omega
  | k + 1, .snoc D A => by
    have ih := substN_var_id k D
    simp only [Metalean.Ctx.substN, ih]
    congr 1
    rw [show (Expr.var : Subst ζ ℓ n n) = Subst.id from rfl, Subst.liftN_id, Expr.subst_id]

/-- The recursor's own index telescope at the cases' end is the family's indices over the parameter variables. -/
theorem allIndexTele_inl_eq {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts) {ce : Nat} (hle : ι.nparams ≤ ce)
    (ps : Fin ι.nparams → Expr ζ ℓ ce) (hps : ∀ p, ps p = .var ⟨p.val, by omega⟩) :
    E.allIndexTele η ls (.inl s) ps = Metalean.Ctx.substN (fun v : Var ι.nparams => (Expr.var ⟨v.val, by omega⟩ :
      Expr ζ ℓ ce)) (ι.nindices s) (((E.get η).block.indices s){ls}) := by
  change ((E.get η).block.indices s){ls}.substN ps (ι.nindices s) = _
  congr 1
  funext p
  exact hps p

theorem indexTele_var_eq {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts) :
    (E.get η).block.indexTele ls s Expr.var = ((E.get η).block.indices s){ls} :=
  substN_var_id _ _

/-- The public recursor body is `bodyC`. -/
theorem recrBody_eq_bodyC {ζ : Sigs} {ℓ : Nat} {ι : IndSig} (s : Fin ι.nsorts) :
    (ι.recrBody (.inl s) : Expr ζ ℓ (ι.recrEnd (.inl s))) = bodyC s ι.casesEnd (by
      simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega) := by
  unfold IndSig.recrBody bodyC Inductive.motiveResult
  simp only [IndSig.RecrBinder.resolve]
  congr 2


theorem fin_sum_eq_zero {n : Nat} (f : Fin n → Nat) (hn : n = 0) : Fin.sum f = 0 := by
  subst hn; rfl

theorem ctxRecast_append_ofTypes_zero {ζ : Sigs} {ℓ a m K : Nat} (hK : K = 0) (A : Metalean.Ctx ζ ℓ 0 a)
    (Bs : Fin K → Expr ζ ℓ a) (h : a = m) (h' : a + K = m) :
    ctxRecast rfl h' (A ++ Metalean.Ctx.ofTypes Bs) = ctxRecast rfl h A := by
  subst hK h; rfl

/-- The public recursor telescope of a primary family: the cases' prefix, the family's indices over the parameter
variables, and the major premise. -/
theorem publicRecrTele_inl_eq {ζ : Sigs} (E : Env ζ) {ℓ : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ) (d : IndBlockDecor E η) :
    publicRecrTele E η (.inl s) ls l d =
      (((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
          publicPrimaryCaseBinders E η ls d ++ publicAuxCaseBinders E η ls d) ++
        Metalean.Ctx.substN (fun v : Var ι.nparams => (Expr.var ⟨v.val, by
          simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩ : Expr ζ ℓ ι.casesEnd)) (ι.nindices s)
          (((E.get η).block.indices s){ls})).snoc
        (majC η s ls ι.casesEnd (by simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega)) := by
  unfold publicRecrTele
  dsimp only
  rw [allIndexTele_inl_eq (E := E) η ls s (by simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega)
    (fun param => Expr.var (Fin.castLE (by simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega) param))
    (fun p => rfl)]
  congr 1
  simp only [Inductive.sortType, majC]
  congr 1
  funext p
  rw [Expr.wkN_eq_rename]
  rfl


theorem exprRecast_sort {ζ : Sigs} {ℓ n n' : Nat} (h : n = n') (u : Level ℓ) :
    exprRecast rfl h (.sort u : Expr ζ ℓ n) = .sort u := by
  subst h; rfl

/-- **A recursor row's type against the public recursor type.** When `recTyRaw`'s five binder lists read as a chain
of telescopes whose concatenation is entrywise convertible to the public recursor telescope, and its body reads as
the public body, the row's type reads as a type convertible to the public recursor head's type. -/
theorem recrType_assemble {L : LogicalWorld} {ι : IndSig} {η : Head L.ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level L.ps.length} {l : Level L.ps.length} {dec : IndBlockDecor L.E η}
    {Pv Mv Miv : List (U32 × RawTerm)} {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)}
    {c1 c2 c3 c4 c5 : List U32}
    {Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + c1.length)}
    {ΔM : Metalean.Ctx L.ζ L.ps.length (0 + c1.length) (0 + c2.length)}
    {ΔMi : Metalean.Ctx L.ζ L.ps.length (0 + c2.length) (0 + c3.length)}
    {Δ4 : Metalean.Ctx L.ζ L.ps.length (0 + c3.length) (0 + c4.length)}
    {Δ5 : Metalean.Ctx L.ζ L.ps.length (0 + c4.length) (0 + c5.length)}
    (h1 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil Pv
      c1 Δ1 (varTele Δ1))
    (h2 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c1
      (varTele Δ1) Mv c2 ΔM (varTele (Δ1 ++ ΔM)))
    (h3 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c2
      (varTele (Δ1 ++ ΔM)) Miv c3 ΔMi (varTele ((Δ1 ++ ΔM) ++ ΔMi)))
    (h4 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c3
      (varTele ((Δ1 ++ ΔM) ++ ΔMi)) iq.1 c4 Δ4 (varTele (((Δ1 ++ ΔM) ++ ΔMi) ++ Δ4)))
    (h5 : BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c4
      (varTele (((Δ1 ++ ΔM) ++ ΔMi) ++ Δ4)) ([iq.2.1]) c5 Δ5
      (varTele ((((Δ1 ++ ΔM) ++ ΔMi) ++ Δ4) ++ Δ5)))
    (hnd : c5.Nodup) (hb5 : ι.recrEnd (.inl s) = 0 + c5.length)
    (hbody : ∀ {eb : U32}, RawTermDenotes L.nodes eb (closeStack (recBodyRaw iq) c5 0) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup
        (varTele ((((Δ1 ++ ΔM) ++ ΔMi) ++ Δ4) ++ Δ5)) (fun _ => none) eb
        (exprRecast rfl hb5 (ι.recrBody (.inl s))) ∧
      ExprProjTeleOK L.E L.B L.nodes eb (exprRecast rfl hb5 (ι.recrBody (ζ₁ := L.ζ) (ℓ := L.ps.length) (.inl s))))
    (hok : L.E[(((Δ1 ++ ΔM) ++ ΔMi) ++ Δ4) ++ Δ5] ⊢ ok)
    (hEquiv : CtxEquiv L.E (((Δ1 ++ ΔM) ++ ΔMi) ++ Δ4 ++ Δ5)
      (ctxRecast rfl hb5 (publicRecrTele L.E η (.inl s) ls l dec)))
    (hret : L.E[publicRecrTele L.E η (.inl s) ls l dec] ⊢ ι.recrBody (.inl s) typ)
    {e : U32} (he : RawTermDenotes L.nodes e (recTyRaw Pv Mv Miv iq)) :
    ∃ ty₀ : Expr L.ζ L.ps.length 0,
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e ty₀ ∧
      ExprProjTeleOK L.E L.B L.nodes e ty₀ ∧
      L.E[.nil] ⊢ (recrHeadSpecWithPerm L.E η (.inl s) ls l dec).type ≡ ty₀ typ := by
  obtain ⟨hD, hP⟩ := recTyRaw_read h1 h2 h3 h4 h5 hnd hbody he
  refine ⟨_, hD, hP, ?_⟩
  have hpi : Δ1.pi (ΔM.pi (ΔMi.pi (Δ4.pi (Δ5.pi (exprRecast rfl hb5 (ι.recrBody (.inl s))))))) =
      (((((Δ1 ++ ΔM) ++ ΔMi) ++ Δ4) ++ Δ5)).pi (exprRecast rfl hb5 (ι.recrBody (.inl s))) := by
    simp only [ctx_pi_append]
  rw [hpi]
  obtain ⟨u, hu⟩ := hret
  have hu' := typing_recast' (e := ι.recrBody (.inl s)) (T := .sort u) hb5 hu
  rw [exprRecast_sort] at hu'
  have h := ctxEquiv_pi_typeEq L.hE hok hEquiv (IsType.typeEq ⟨_, ctxEquiv_toLeft hEquiv hu'⟩)
  rw [pi_ctxRecast] at h
  exact h.symm


end Layered.Check

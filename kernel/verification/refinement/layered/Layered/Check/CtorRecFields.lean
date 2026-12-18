import Layered.Check.CtorTargets

/-!
# Recursive Constructor Fields Read Before Admission

A recursive field's domain `Π tele, I_t params indices` names a former of the block, so the domain itself
does not read in the predecessor world. Its field certificate's inference does: peeling the telescope's
binders strengthens each domain into the world with the block's names masked (`rigidPis_walk`), and the
target spine reads through the former's type (`rigidSpine_read`). Read in the final frame of the opened
constructor walk, whose context is equivalent to `I`'s constructor context, this gives the field's telescope
and indices for the logical inductive the readings correspond to. The telescope's universe bound comes from
the field certificate's sort bound along the inference's `imax` chain.

Coverage. The reading covers recursive fields whose domain is syntactically `Π tele, I_t params indices`,
with `I_t` applied to the block's universe parameters; the kernel admits domains that only expose this form
after head reductions and gadget unannotation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell UnivDenotes)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_refl ctxEquiv_toRight)

namespace Layered.Check

/-- A non-empty telescope splits off its first entry. -/
theorem tele_first {ζ : Sigs} {ℓ b : Nat} :
    ∀ (k : Nat) (Z : Metalean.Ctx ζ ℓ b (b + (k + 1))),
      ∃ (e : Expr ζ ℓ b) (Z' : Metalean.Ctx ζ ℓ (b + 1) (b + (k + 1))), Z = (Tele.nil.snoc e) ++ Z'
  | 0, .snoc Z₀ t => by
    have hZ₀ : Z₀ = Tele.nil := by
      cases Z₀ with
      | nil => rfl
      | snoc Z₁ _ => have := Tele.le Z₁; omega
    subst hZ₀
    exact ⟨t, .nil, rfl⟩
  | k + 1, .snoc Z₀ t => by
    obtain ⟨e, Z₀', h⟩ := tele_first k Z₀
    exact ⟨e, Z₀'.snoc t, by rw [h]; rfl⟩

/-- The entry right after a prefix `Y` of `Y ++ ([e] ++ Z)` is `e`. -/
theorem entry_after_prefix {ζ : Sigs} {ℓ N j m : Nat}
    (Y : Metalean.Ctx ζ ℓ N (N + j)) (e : Expr ζ ℓ (N + j)) (Z : Metalean.Ctx ζ ℓ (N + j + 1) m)
    (h1 : N + j < m) :
    Metalean.Ctx.entry (Y ++ ((Tele.nil.snoc e) ++ Z)) (Nat.le_add_right N j) h1 = e := by
  rw [← Tele.append_assoc]
  rw [Metalean.Ctx.entry_append_left _ _ _ (by omega) h1]
  rw [Metalean.Ctx.entry_append_right _ _ _ (Nat.le_refl _) (by omega)]
  simp

/-- A level moved to another level count and back. -/
theorem levelRecast_symm {ℓ ℓ' : Nat} (hℓ : ℓ = ℓ') (l : Level ℓ') :
    levelRecast hℓ (levelRecast hℓ.symm l) = l := by
  subst hℓ; rfl

/-- A telescope over `b` that does not end at `b` splits off its first entry. -/
theorem tele_first' {ζ : Sigs} {ℓ b : Nat} :
    ∀ {m : Nat} (Z : Metalean.Ctx ζ ℓ b m), b < m →
      ∃ (e : Expr ζ ℓ b) (Z' : Metalean.Ctx ζ ℓ (b + 1) m), Z = (Tele.nil.snoc e) ++ Z'
  | _, .nil, h => absurd h (Nat.lt_irrefl _)
  | _, .snoc (b := m₀) Z₀ t, h => by
    by_cases hb : b = m₀
    · subst hb
      have hZ₀ : Z₀ = Tele.nil := by
        cases Z₀ with
        | nil => rfl
        | snoc Z₁ _ => have := Tele.le Z₁; omega
      subst hZ₀
      exact ⟨t, .nil, rfl⟩
    · obtain ⟨e, Z₀', hZ⟩ := tele_first' Z₀ (by have := Tele.le Z₀; omega)
      exact ⟨e, Z₀'.snoc t, by rw [hZ]; rfl⟩

/-- A telescope from `b` to `b` is empty. -/
theorem tele_self_nil {ζ : Sigs} {ℓ b : Nat} (Z : Metalean.Ctx ζ ℓ b b) : Z = Tele.nil := by
  cases Z with
  | nil => rfl
  | snoc Z₁ _ => have := Tele.le Z₁; omega

theorem levelRecast_eval {ℓ ℓ' : Nat} (hℓ : ℓ = ℓ') (l : Level ℓ) (ν : Param ℓ' → Nat) :
    (levelRecast hℓ l).eval ν = l.eval (fun i => ν (i.cast hℓ)) := by
  subst hℓ; rfl

theorem typing_recast_sort {ζ : Sigs} {E : Env ζ} {ℓ ℓ' n n' : Nat} (hℓ : ℓ = ℓ') (hn : n = n')
    (Γ : Metalean.Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) (lv : Level ℓ')
    (h : E[ctxRecast hℓ hn Γ] ⊢ exprRecast hℓ hn t : .sort lv) :
    E[Γ] ⊢ t : .sort (levelRecast hℓ.symm lv) := by
  subst hℓ hn; exact h

theorem ctxRecast_snoc' {ζ : Sigs} {ℓ ℓ' n n' : Nat} (hℓ : ℓ = ℓ') (hn : n = n') (hn1 : n + 1 = n' + 1)
    (Γ : Metalean.Ctx ζ ℓ 0 n) (A : Expr ζ ℓ n) :
    ctxRecast hℓ hn1 (Γ.snoc A) = (ctxRecast hℓ hn Γ).snoc (exprRecast hℓ hn A) := by
  subst hℓ hn; rfl

/-- The universe-bound predicate a recursive field's telescope keeps along its field certificate's sort `x`:
where the block's level `ul` and `x` are both positive, the entry's level lies below `ul`. -/
def RecLvlBound {ℓ : Nat} (ps : List U32) (hℓ : ℓ = ps.length) (ul x : Lvl) (u : Level ℓ) : Prop :=
  ∀ (ν : Param ps.length → Nat) (φa : Assign), AssignMatches ps φa ν → ul φa ≠ 0 → x φa ≠ 0 →
    (levelRecast hℓ u).eval ν ≤ ul φa

/-- **A recursive field read before admission.** In an opened frame whose context is equivalent to the
logical constructor context `ΓI`, a recursive field's domain node `d`, certified by its field certificate and
reading as the telescope `X` followed by the family `t`'s former applied to the parameters and `idx₀`, gives
the telescope's formation within the inductive's universe and the indices' well-formedness. -/
theorem recField_read {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx} {ul : Lvl}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S) (hkm : GenKnownMatch W g) (huns : Δ.unsafe_ = false)
    (L : LogicalWorld) (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (φ : U32 → Option (Var n))
    (hΓ : L.E[Γ] ⊢ ok) (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    {d : U32} {rd : RawTerm} (hrd : RawTermDenotes L.nodes d rd) (hrdB : rd.maxBound = 0)
    (hfc : FieldCert W T Δ d ul)
    {ι : IndSig} (I : Inductive L.ζ ι) (hnl : ι.nlevels = L.ps.length) {N a : Nat} (hN : N = n)
    (ΓI : Metalean.Ctx L.ζ ι.nlevels 0 N) (hΓI : CtxEquiv L.E Γ (ctxRecast hnl hN ΓI))
    (X : Metalean.Ctx L.ζ ι.nlevels N (N + a)) (t : Fin ι.nsorts) (hpN : ι.nparams ≤ N)
    (idx₀ : Fin (ι.nindices t) → Expr L.ζ ι.nlevels (N + a))
    {rbody : RawTerm} (hpeel : rawPiPeel rd a = some rbody)
    (hTele : ∀ (j : Nat) (hj : j < a) (ra rb : RawTerm), rawPiPeel rd j = some (.pi ra rb) →
      ∀ x, RawTermDenotes L.nodes x ra → ∀ (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length (n + j) (n + j))
        (Γ' : Metalean.Ctx L.ζ L.ps.length 0 (n + j)) (Y : Metalean.Ctx L.ζ ι.nlevels N (N + j))
        (Z : Metalean.Ctx L.ζ ι.nlevels (N + j) (N + a)),
        CtxEquiv L.E Ξ.toCtx Γ' → SubstEquiv L.E Γ' Subst.id Ξ.letSubst → Y ++ Z = X →
        CtxEquiv L.E Γ' (ctxRecast hnl (by omega) (ΓI ++ Y)) →
      ∃ e' : Expr L.ζ L.ps.length (n + j),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (liftFreeN j φ) x e' ∧
        e' = exprRecast hnl (by omega) (Metalean.Ctx.entry X (Nat.le_add_right N j) (by omega)))
    {nI : U32} {usL : List U32} (hhead : (RawTerm.spine rbody).1 = .const nI usL)
    (hArgLen : (RawTerm.spine rbody).2.length = ι.nparams + ι.nindices t)
    (hArgs : ∀ (k : Nat) (hk : k < (RawTerm.spine rbody).2.length) (x : U32),
      RawTermDenotes L.nodes x ((RawTerm.spine rbody).2[k]) →
      ∀ (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length (n + a) (n + a)) (Γ' : Metalean.Ctx L.ζ L.ps.length 0 (n + a))
        (Y : Metalean.Ctx L.ζ ι.nlevels N (N + a)) (Z : Metalean.Ctx L.ζ ι.nlevels (N + a) (N + a)),
        CtxEquiv L.E Ξ.toCtx Γ' → SubstEquiv L.E Γ' Subst.id Ξ.letSubst → Y ++ Z = X →
        CtxEquiv L.E Γ' (ctxRecast hnl (by omega) (ΓI ++ Y)) →
      ∃ e' : Expr L.ζ L.ps.length (n + a),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (liftFreeN a φ) x e' ∧
        (∀ hkn : k < n + a, k < ι.nparams → e' = .var ⟨k, hkn⟩) ∧
        (∀ i : Fin (ι.nindices t), k = ι.nparams + i.val → e' = exprRecast hnl (by omega) (idx₀ i)))
    {dI : DeclInfo} (hdI : W.decl nI = some dI) (hdIp : dI.params = L.ps)
    (hHeadLv : ∀ (us : expr_ast.universe_args.UniverseArgs) (lsC : List Lvl),
      Leap.EndStatement.UniverseArgs.toList us = usL → W.args us = some lsC →
      List.Forall₂ (LvlDenotes L.ps) lsC (List.ofFn (Level.param (ℓ := L.ps.length))))
    (ty' : Expr L.ζ L.ps.length 0)
    (hty'D : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) dI.ty ty')
    (hty'P : ExprProjTeleOK L.E L.B L.nodes dI.ty ty') {lv₀ : Level L.ps.length}
    (hty'Eq : L.E[.nil] ⊢ ty' ≡ Metalean.Ctx.pi (.sort lv₀) (ctxRecast hnl rfl (I.params ++ I.indices t)) typ)
    (hPI : TeleWF L.E (fun _ => True) .nil I.params) (hXI : TeleWF L.E (fun _ => True) I.params (I.indices t))
    (hlv₀ : LvlDenotes L.ps ul lv₀) (hul : LvlDenotes L.ps ul (levelRecast hnl I.level)) :
    TeleWF L.E I.LevelOK ΓI X ∧
      I.IdxWF L.E (ΓI ++ X) t Level.param (fun p => .var ⟨p.val, by omega⟩) idx₀ := by
  let W₀ := maskWorld W S
  let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
  obtain ⟨hTSub, hLocOK⟩ := localsOK_filterMask_of_partialOK hPart hCleanT
  let Δ' : Ctx := { Δ with locals := T Δ.context }
  let Δ₀ : Ctx := { Δ with locals := filterMaskLocalTable W S F T Δ.context }
  have hLocSub : LocalsSubClosed W₀ S F Δ₀ Δ' :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, hTSub.index_closed, hTSub.clean_ty, hTSub.clean_val⟩
  have hCtx : ∀ c, CCtxNames W₀.node Δ₀ c → S c = false := fun c hc => cCtxNames_filterMask_clean hCleanT hc
  have hkm₀ : GenKnownMatch W₀ g := GenKnownMatch.maskWorld S hkm
  have hLocOK₀ : LocalsOK W₀ L Γ ρ Δ₀.locals := LocalsOK.node_congr (W₁ := W) (W₂ := W₀) rfl hLocOK
  have hnd₀ : ∀ u : U32, W₀.node u = L.nodes u.val := fun u => by rw [hSubW.node_eq]; exact hnd u
  obtain ⟨τ, u, hInfR, hWhR, hb⟩ := hfc
  have hInf : Derives W Δ' (.infer .full CEnv.empty d τ) := hInfR.derives_current
  have hWh : Derives W Δ' (.whnf τ (.sort u)) := hWhR.derives_current
  have hheadNotPi : ∀ ra rb, rbody ≠ .pi ra rb := fun ra rb h => by
    rw [h] at hhead; simp [RawTerm.spine] at hhead
  let Q : Nat → U32 → CVal → (n' len' : Nat) → Metalean.Ctx L.ζ L.ps.length 0 n' →
      Leap.EndStatement.LocalContext L.ζ L.ps.length len' n' → (U32 → Option (Var len')) → Subst L.ζ L.ps.length len' n' → Prop :=
    fun j e τ' n' len' Γ' _ φ' sub =>
      ∃ (hl : len' = n + j) (hn' : n' = n + j), j ≤ a ∧ (hl ▸ φ') = liftFreeN j φ ∧
        (∀ v : Var len', sub v = .var ⟨v.val, by omega⟩) ∧
        (∃ r, RawTermDenotes L.nodes e r ∧ rawPiPeel rd j = some r) ∧
        ∃ x : Lvl, Derives W Δ' (.whnf τ' (.sort x)) ∧ (∀ φa, ul φa ≠ 0 → x φa ≤ ul φa) ∧
          ∃ (Y : Metalean.Ctx L.ζ ι.nlevels N (N + j)) (Z : Metalean.Ctx L.ζ ι.nlevels (N + j) (N + a)),
            Y ++ Z = X ∧ CtxEquiv L.E Γ' (ctxRecast hnl (by omega) (ΓI ++ Y)) ∧
            TeleWF L.E (RecLvlBound L.ps hnl ul x) ΓI Y
  have hja : ∀ (j : Nat) (r : RawTerm) (ra rb : RawTerm), j ≤ a → rawPiPeel rd j = some r → r = .pi ra rb → j < a :=
    fun j r ra rb hj hpj hr => by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · exact h
      · exfalso; subst h; rw [hpeel] at hpj; cases hpj; exact hheadNotPi ra rb hr
  have hwalk := rigidPis_walk (Q := Q) hSubW hKn hLocSub hkm₀ huns L hL hLps hLu hCtx hnd
    (hClean := by
      intro j e a' b' τ' n' len' Γ' Ξ φ' sub hc hQ hctx hsubEq
      obtain ⟨hl, hn', hjle, hφ', hsub, ⟨r, hr, hpj⟩, -, -, -, Y, Z, hYZ, hEq, -⟩ := hQ
      subst hl hn'
      change φ' = _ at hφ'
      subst hφ'
      have hsubid : sub = Subst.id := funext fun v => by rw [hsub]; rfl
      subst hsubid
      obtain ⟨ra, rb, rfl, hra, _⟩ := rawTermDenotes_pi_inv hr hc
      obtain ⟨e', he', -⟩ := hTele j (hja j _ ra rb hjle hpj rfl) ra rb hpj a' hra Ξ Γ' Y Z hctx hsubEq hYZ hEq
      refine cleanTerm_of_exprDenotes hnd₀ he' (fun fv v hv => ?_) hRes (fun _ => hStr)
      rw [liftFreeN_apply] at hv
      cases hφv : φ fv with
      | none => rw [hφv] at hv; cases hv
      | some v₀ => simp [F, hFree.1 fv v₀ hφv])
    (hKeep := by
      intro j e a' b' τ' bt u₁ u₂ n' len' Γ' Ξ φ' sub d' D' lv hc hQ hctx hsubEq hτ hWhbt _ hdDen hlv _ hDEq hdAlt
      obtain ⟨hl, hn', hjle, hφ', hsub, ⟨r, hr, hpj⟩, x, hWhx, hBx, Y, Z, hYZ, hEq, hTW⟩ := hQ
      subst hl hn'
      change φ' = _ at hφ'
      subst hφ'
      obtain ⟨ra, rb, rfl, hra, hrb⟩ := rawTermDenotes_pi_inv hr hc
      have hjlt := hja j _ ra rb hjle hpj rfl
      have hsubid : sub = Subst.id := funext fun v => by rw [hsub]; rfl
      subst hsubid
      obtain ⟨e', he', he'eq⟩ := hTele j hjlt ra rb hpj a' hra Ξ Γ' Y Z hctx hsubEq hYZ hEq
      have h1 := hdAlt e' he'
      simp only [Expr.subst_id] at h1 hDEq
      rw [he'eq] at h1
      obtain ⟨eZ, Z', hZ⟩ := tele_first' Z (by omega)
      have hXentry : Metalean.Ctx.entry X (Nat.le_add_right N j) (by omega) = eZ := by
        rw [← hYZ, hZ]; exact entry_after_prefix Y eZ Z' _
      rw [hXentry] at h1
      have hD : L.E[Γ'] ⊢ D' ≡ exprRecast hnl (by omega) eZ : .sort lv := hDEq.symm.trans h1
      rw [hτ] at hWhx
      obtain rfl : x = u₁.imax u₂ := by
        have := derives_whnf_sort hWhx
        cases this; rfl
      have htyr := ctxEquiv_toRight hEq hD.right
      have hTyI := typing_recast_sort hnl (by omega) (ΓI ++ Y) eZ lv htyr
      refine ⟨rfl, rfl, by omega, rfl, fun v => by simp [Subst.lift_id]; rfl, ⟨rb, hrb, rawPiPeel_succ hpj⟩, u₂, hWhbt,
        fun φa hφa => ?_, Y.snoc eZ, Z', ?_, ?_, ?_⟩
      · by_cases h2 : u₂ φa = 0
        · rw [h2]; exact Nat.zero_le _
        · have := hBx φa hφa
          simp only [Lvl.imax, h2, ↓reduceIte] at this
          exact (Nat.le_max_right _ _).trans this
      · rw [← hYZ, hZ, ← Tele.append_assoc]; rfl
      · rw [show ΓI ++ Y.snoc eZ = (ΓI ++ Y).snoc eZ from rfl,
          ctxRecast_snoc' hnl (show N + j = n + j by omega) (show N + j + 1 = n + j + 1 by omega) (ΓI ++ Y) eZ]
        exact .snoc hEq (TypeEq.ofDefEq hD)
      · refine .snoc (hTW.mono fun {u'} hP => ?_) ⟨levelRecast hnl.symm lv, ?_, hTyI⟩
        · intro ν φa hm h1 h2
          have hmx : u₂ φa ≤ Nat.max (u₁ φa) (u₂ φa) := Nat.le_max_right _ _
          exact hP ν φa hm h1 (by simp only [Lvl.imax, h2, ↓reduceIte]; omega)
        · intro ν φa hm h1 h2
          rw [levelRecast_symm, ← hlv ν φa hm]
          have := hBx φa h1
          simp only [Lvl.imax, h2, ↓reduceIte] at this
          exact (Nat.le_max_left _ _).trans this)
    a d rd rbody hrd hpeel 0 CEnv.empty τ Γ ρ (varTele Γ) φ Subst.id
    (by
      refine ⟨rfl, rfl, Nat.zero_le _, rfl, fun v => rfl, ⟨rd, hrd, by cases rd <;> rfl⟩, u, hWh,
        fun φa hφa => ?_, Tele.nil, X, Tele.nil_append X, hΓI, .nil⟩
      rcases hb with hb | hb
      · exact absurd (by rw [hb]; rfl) hφa
      · exact hb φa)
    hInf ⟨0, .mk fun _ h => by simp at h⟩ (cleanEnvFor_empty W₀ S F d) hΓ
    (by rw [varTele_toCtx]; exact ctxEquiv_refl hΓ) (by rw [varTele_letSubst]; exact fun _ => .inl rfl)
    hLocOK₀ rfl hFree
    (cenvRepOn_empty_of_avoids (envTyped_id hΓ)
      fun i _ => avoids_of_maxBound hnd₀ hrd (by rw [hrdB]) (Nat.zero_le i))
  obtain ⟨eF, σF, τF, nF, lenF, ΓF, ρF, ΞF, φF, subF, hrF, hQF, hInfF, ⟨kF, hσFB⟩, hσFC, hΓF, hctxF, hsubEqF,
    hlocF, hσFid, hfmF, hσFRep⟩ := hwalk
  rw [Nat.zero_add] at hQF
  obtain ⟨hl, hn', _, hφF, hsubF, ⟨r', hr', hpeel'⟩, x, hWhF, _, Y, Z, hYZ, hEqF, hTW⟩ := hQF
  subst hl hn'
  change φF = _ at hφF
  subst hφF
  have hsubid : subF = Subst.id := funext fun v => by rw [hsubF]; rfl
  subst hsubid
  rw [hpeel] at hpeel'
  cases hpeel'
  rw [tele_self_nil Z, Tele.append_nil] at hYZ
  subst hYZ
  obtain ⟨h, args, hsp, hhR, hargsR⟩ := nodeSpine_of_raw hrF
  rw [hhead] at hhR
  obtain ⟨us, hhC, hus⟩ : ∃ us, L.nodes h.val = some (.Const nI us) ∧
      Leap.EndStatement.UniverseArgs.toList us = usL := by
    cases hhR with
    | const hc => exact ⟨_, hc, rfl⟩
  have hhW : W.node h = some (.Const nI us) := by rw [hnd]; exact hhC
  have hWn : W.node = fun u : U32 => L.nodes u.val := funext hnd
  have hhL : ∀ d b, W.node h ≠ some (.Lam d b) := by intro d b hl; rw [hhW] at hl; cases hl
  let ρr := ρF.restrictRigid kF
  have hρr : RigidDomBelow ρr.rigid kF := RigidDomBelow.restrict
  have hlocr : LocalsOK W₀ L ΓF ρr Δ₀.locals := hlocF.restrictRigid
  have hσr : CEnvRepOn W₀ L ΓF ρr (maskEnv W₀ S F σF) L.ps L.hnodup (n + a) Level.param Subst.id
      (fun i => ¬ Avoids W₀ eF i) :=
    cEnvRepOn_frame (ρ₁ := ρF) (ρ₂ := ρr) ((mask_below).2.2 hσFB) rfl (restrictRigid_agree ρF.rigid kF) hσFRep
  have hφa : ∀ fv v, liftFreeN a φ fv = some v → F fv.val := fun fv v hv => by
    rw [liftFreeN_apply] at hv
    cases hφv : φ fv with
    | none => rw [hφv] at hv; cases hv
    | some v₀ => simp [F, hFree.1 fv v₀ hφv]
  have hargsC : ∀ a ∈ args, CleanTerm W₀ S F a := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < (RawTerm.spine rbody).2.length := by rw [← hargsR.length_eq]; exact hk
    obtain ⟨e₂, he₂, _⟩ := hArgs k hk' _ (hargsR.get hk hk') ΞF ΓF Y .nil hctxF hsubEqF (by rw [Tele.append_nil]) hEqF
    exact cleanTerm_of_exprDenotes hnd₀ he₂ hφa hRes (fun _ => hStr)
  have hdIC : CleanTerm W₀ S F dI.ty := cleanTerm_of_exprDenotes hnd₀ hty'D (fun _ _ h => by simp at h) hRes (fun _ => hStr)
  let Xs := ctxRecast hnl rfl (I.params ++ I.indices t)
  let Ph : Expr L.ζ L.ps.length (n + a) → Prop := fun H =>
    L.E[ΓF] ⊢ H ≡ (Metalean.Ctx.pi (.sort lv₀) Xs).subst Fin.elim0 typ
  obtain ⟨u₀, hu₀⟩ := hty'Eq.left
  have hty'Γ : L.E[ΓF] ⊢ ty'.subst Fin.elim0 : .sort u₀ := by
    simpa using hu₀.substitution (SubstEq.nil (Γ := ΓF) (σ₁ := Fin.elim0) (σ₂ := Fin.elim0))
  have hHead : ∀ (σ' : CEnv) (τ₀ : CVal), Derives W Δ' (.infer .full σ' h τ₀) → σ'.Below kF → σ'.noSubst = true →
      CleanVal W₀ S F τ₀ ∧ (maskVal W₀ S F τ₀).Below kF ∧ ∃ H, RepC W₀ L ΓF ρr (maskVal W₀ S F τ₀) H ∧
        (∃ u, L.E[ΓF] ⊢ H : .sort u) ∧ Ph H := by
    intro σ' τ₀ hI _ hσ'id
    obtain ⟨σ'', lsC, d, _, hres'', hargs', hd, _, _, _, _, hCT⟩ := derives_inferFull_const_inv hI hhW
    obtain ⟨d', σ₀, hd', _, hRoot, hEv⟩ := derives_constType_inv hCT
    rw [hdI] at hd hd'
    cases hd
    cases hd'
    have hσ''id : σ''.noSubst = true := by rw [hres''.noSubst_eq]; exact hσ'id
    have hsubId := CEnv.subst_of_noSubst hσ''id
    have hunder : lsC.map (·.under σ'') = lsC := by
      have hid : (fun u : Lvl => u.under σ'') = id := funext fun u => funext fun φ => by
        simp [Lvl.under, hsubId]
      rw [hid, List.map_id]
    rw [hunder, hdIp] at hRoot
    obtain ⟨cτ₀, hEv₀⟩ := derives_strengthen_stage1 hSubW hKn hEv hLocSub ⟨cleanEnvFor_of_isRoot hRoot, hdIC⟩
    have ihE : MotiveEval W₀ g Δ₀ (maskEnv W₀ S F σ₀) dI.ty (maskVal W₀ S F τ₀) := derives_sound hkm₀ hEv₀
    have hLE : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.eval (maskEnv W₀ S F σ₀) dI.ty (maskVal W₀ S F τ₀))) L :=
      hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => h.elim cEnvNames_maskEnv_clean (hdIC.1 c))
    have hσ₀Rep := CEnvRepOn.of_isRoot (W := W₀) (Γ := ΓF) (ρ := ρr) L.hnodup
      (maskEnv_isRoot (W₀ := W₀) (S_new := S) (F_ok := F) hRoot)
      (by simp) (hHeadLv us lsC hus hargs') (fun i => ¬ Avoids W₀ dI.ty i)
    have hlsEq : (fun i : Param L.ps.length => (List.ofFn (Level.param (ℓ := L.ps.length)))[i.val]'(by simp)) =
        Level.param := funext fun i => by simp
    have hinst : ty'{fun i : Param L.ps.length => (List.ofFn (Level.param (ℓ := L.ps.length)))[i.val]'(by simp)} =
        ty' := by rw [hlsEq, Expr.instL_param]
    have htyped : L.E[ΓF] ⊢ (ty'{fun i : Param L.ps.length =>
        (List.ofFn (Level.param (ℓ := L.ps.length)))[i.val]'(by simp)}).subst Fin.elim0 : .sort u₀ := by
      rw [hinst]; exact hty'Γ
    obtain ⟨hτB, r, hRep, hEq⟩ := ihE.2 L hLE kF ΓF ρr L.ps L.hnodup 0 .nil (fun _ => none) _ Fin.elim0 ty' hΓF hρr
      hlocr.2 ((mask_below).2.2 (CEnv.Below.of_isRoot hRoot)) (fun _ _ h => by simp at h) hσ₀Rep hty'D hty'P
      ⟨_, htyped⟩
    have hEq' := hEq _ htyped
    rw [hinst] at hEq'
    refine ⟨cτ₀, hτB, r, hRep, ⟨u₀, hEq'.right⟩, ?_⟩
    exact (TypeEq.ofDefEq hEq').symm.trans
      (TypeEq.substitution (SubstEq.nil (Γ := ΓF) (σ₁ := Fin.elim0) (σ₂ := Fin.elim0)) hty'Eq)
  obtain ⟨H, xs', R, hPh, hden, hPA, cτF, hτFB, hτFRep, uR, hRsort⟩ :=
    rigidSpine_read hSubW hKn hLocSub hkm₀ huns L hL hLps hLu hCtx ΓF ρr ΞF
      (liftFreeN a φ) Subst.id hΓF hctxF hsubEqF hρr hlocr hfmF hhL Ph hHead (by rw [hWn]; exact hsp) hInfF hσFB hσFid
      hσFC hargsC hσr
  have hxsLen : xs'.length = ι.nparams + ι.nindices t := by
    rw [← hden.length_eq, hargsR.length_eq, hArgLen]
  let ys := xs'.map (·.subst Subst.id)
  have hpa : PiApps L.E ΓF H (ys.take ι.nparams ++ ys.drop ι.nparams) R := by
    rw [List.take_append_drop]; exact hPA
  have hysLen : ys.length = ι.nparams + ι.nindices t := by simp [ys, hxsLen]
  have hArg : ∀ (k : Nat) (hk : k < xs'.length), ∃ e₂ : Expr L.ζ L.ps.length (n + a),
      (∃ T, L.E[ΓF] ⊢ (xs'[k]).subst Subst.id ≡ e₂.subst Subst.id : T) ∧
      (∀ hkn : k < n + a, k < ι.nparams → e₂ = .var ⟨k, hkn⟩) ∧
      (∀ i : Fin (ι.nindices t), k = ι.nparams + i.val → e₂ = exprRecast hnl (by omega) (idx₀ i)) := by
    intro k hk
    have hka : k < args.length := by rw [hden.length_eq]; exact hk
    have hkr : k < (RawTerm.spine rbody).2.length := by rw [← hargsR.length_eq]; exact hka
    obtain ⟨_, halt⟩ := hden.get hka hk
    obtain ⟨e₂, he₂, hv, hi⟩ := hArgs k hkr _ (hargsR.get hka hkr) ΞF ΓF Y .nil hctxF hsubEqF (by rw [Tele.append_nil]) hEqF
    exact ⟨e₂, halt e₂ he₂, hv, hi⟩
  -- the field's sort along the telescope is the block's universe
  have hRsort0 : L.E[ΓF] ⊢ R ≡ .sort lv₀ typ := by
    obtain ⟨σR, -, hRσ⟩ := PiApps.tele L.hE hΓF Fin.elim0 Xs (.sort lv₀) hPA (by simp [hxsLen]) hPh
    simpa only [Expr.subst_sort] using hRσ
  obtain ⟨_, hWhF₀⟩ := derives_strengthen_stage1 hSubW hKn hWhF hLocSub cτF
  have ihW : MotiveWhnf W₀ g Δ₀ (maskVal W₀ S F τF) (maskVal W₀ S F (.sort x)) := derives_sound hkm₀ hWhF₀
  have hLW : WorldAgreesC W₀ g (Form.inputNames W₀ Δ₀ (.whnf (maskVal W₀ S F τF) (maskVal W₀ S F (.sort x)))) L :=
    hL.of_sub fun c hc => hc.elim (hCtx c) (fun h => cValNames_maskVal_clean cτF h)
  obtain ⟨_, R', hR'Rep, hRR'⟩ := ihW.2 L hLW kF ΓF ρr R hΓF hρr hlocr.2 hτFB hτFRep ⟨_, hRsort⟩
  have hxF : ∀ (ν : Param L.ps.length → Nat) (φa : Assign), AssignMatches L.ps φa ν → x φa = ul φa := by
    cases hR'Rep with
    | @sort _ lvx hlvx =>
      have hsx : L.E[ΓF] ⊢ .sort lv₀ ≡ .sort lvx typ := hRsort0.symm.trans (TypeEq.ofDefEq (hRR' _ hRsort))
      have hlveq := TypeEq.sort_inj L.hE hΓF hsx
      intro ν φa hm
      rw [hlvx ν φa hm, ← hlveq, ← hlv₀ ν φa hm]
  refine ⟨hTW.mono fun {u'} hP => ?_, ?_⟩
  · intro ν'
    let ν : Param L.ps.length → Nat := fun i => ν' (i.cast hnl.symm)
    obtain ⟨φa, hφa⟩ := exists_u32_valuation L.hnodup ν
    have hm : AssignMatches L.ps φa ν := fun i => hφa i
    have hulν : ul φa = I.level.eval ν' := by
      rw [hul ν φa hm, levelRecast_eval]
      congr 1
    simp only [Level.eval_imax]
    by_cases hz : I.level.eval ν' = 0
    · simp [hz, Nat.imax]
    · have h1 : ul φa ≠ 0 := by rw [hulν]; exact hz
      have h2 : x φa ≠ 0 := by rw [hxF ν φa hm]; exact h1
      have h3 := hP ν φa hm h1 h2
      rw [levelRecast_eval, hulν] at h3
      have h4 : u'.eval ν' ≤ I.level.eval ν' := by
        have : (fun i => ν (i.cast hnl)) = ν' := funext fun i => by simp [ν]
        rw [this] at h3; exact h3
      simp [Nat.imax, hz]
      omega
  · refine idxWF_of_piApps L.hE I t (by omega) (ΓI ++ Y) idx₀ hPI hXI hnl (by omega) ΓF hΓF
      hEqF hPh hpa (by simp [hysLen]) (by simp [hysLen]) ?_ ?_
    · intro k hk hkn
      have hk' : k < xs'.length := by simp [ys] at hk; omega
      obtain ⟨e₂, ⟨T, hT⟩, hv, _⟩ := hArg k hk'
      refine ⟨T, ?_⟩
      simp only [ys, List.getElem_take, List.getElem_map]
      rw [Expr.subst_id] at hT ⊢
      rw [← hv hkn (by simp [ys] at hk; omega)]
      simpa [Expr.subst_id] using hT
    · intro i hi
      have hk' : ι.nparams + i.val < xs'.length := by omega
      obtain ⟨e₂, ⟨T, hT⟩, _, hti⟩ := hArg (ι.nparams + i.val) hk'
      refine ⟨T, ?_⟩
      simp only [ys, List.getElem_drop, List.getElem_map]
      rw [← hti i (by omega)]
      simpa [Expr.subst_id] using hT

theorem rawPiPeel_maxBound : ∀ (k : Nat) (r r' : RawTerm), rawPiPeel r k = some r' → r'.maxBound ≤ r.maxBound + k
  | 0, r, r', h => by simp only [rawPiPeel, Option.some.injEq] at h; subst h; simp
  | k + 1, r, r', h => by
    cases r with
    | pi a b =>
      simp only [rawPiPeel] at h
      have := rawPiPeel_maxBound k b r' h
      simp only [RawTerm.maxBound]
      omega
    | _ => simp [rawPiPeel] at h

/-- The opened domain of a constructor binder of a closed type has no loose bound variables. -/
theorem opened_domain_maxBound {rc ra rb : RawTerm} {p : Nat} {qs : List (U32 × RawTerm)} (hrc : rc.maxBound = 0)
    (hpeel : rawPiPeel rc p = some (.pi ra rb)) (hqs : qs.length = p) :
    (ra.substBlock (qs.map fun q => RawTerm.free q.1) 0).maxBound = 0 := by
  have h := rawPiPeel_maxBound p rc _ hpeel
  simp only [RawTerm.maxBound, hrc] at h
  have hra : ra.maxBound ≤ (qs.map (·.1)).length := by simp [hqs]; omega
  have := rawTerm_substBlock_free_maxBound hra
  simpa [List.map_map, Function.comp_def] using this

/-- The recursive fields of a logical constructor `(s, c)` of `I` correspond to the physical constructor `ct`
with field shapes `sh`: `sh` has one recursive entry per recursive field, and at the binder `p` holding the
`f`-th recursive field, the domain opened at any locals `qs` under any free map `φ` sending the parameter and
ordinary-field locals to their frame variables is the telescope `Π tele` of the field followed by the target
family's former (named `names[t]`, applied to the block's universe levels `lvls`) at the parameter variables
and indices `idx₀`; in frames equivalent to the logical context so far, the telescope's domains read as the
field's telescope entries and the indices read as `idx₀`, which the field's indices are the image of. This also restricts the covered constructors to recursive
fields whose domain has this syntactic form. -/
def CtorRecMatch {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ) (ps : List U32)
    (hnd : ps.Nodup) {ι : IndSig} (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0) (hnl : ι.nlevels = ps.length)
    (np : Nat) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ct : inductive.Ctor)
    (sh : List (Option (U32 × Usize))) (names lvls : List U32) : Prop :=
  sh.countP (·.isSome) = (ι.ctors s c).nrecFields ∧
  ∀ (rc : RawTerm), RawTermDenotes nodes ct.d.ty rc →
  ∀ (p : Nat) (ra rb : RawTerm) (y : U32 × Usize) (f : Fin (ι.ctors s c).nrecFields),
    rawPiPeel rc p = some (.pi ra rb) → np ≤ p → sh[p - np]? = some (some y) →
    (sh.take (p - np)).countP (·.isSome) = f.val →
    ∀ (qs : List (U32 × RawTerm)), qs.length = p →
    ∀ {n : Nat} (hn : ι.nparams + (ι.ctors s c).nfields = n) (φ : U32 → Option (Var n)),
      CtorFreeSpec np sh qs φ →
    ∃ (rbody : RawTerm) (nI : U32)
      (idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
        Expr ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
      rawPiPeel (ra.substBlock (qs.map fun q => RawTerm.free q.1) 0) ((ι.ctors s c).recursiveArity f) = some rbody ∧
      names[(ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)).val]? = some nI ∧
      (RawTerm.spine rbody).1 = .const nI lvls ∧
      (RawTerm.spine rbody).2.length =
        ι.nparams + ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) ∧
      (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
        ((I.ctors s c).recursive f).indices i = (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
      (∀ (j : Nat) (hj : j < (ι.ctors s c).recursiveArity f) (ra' rb' : RawTerm),
        rawPiPeel (ra.substBlock (qs.map fun q => RawTerm.free q.1) 0) j = some (.pi ra' rb') →
        ∀ x, RawTermDenotes nodes x ra' → ∀ (Ξ : Leap.EndStatement.LocalContext ζ₀ ps.length (n + j) (n + j))
          (Γ : Metalean.Ctx ζ₀ ps.length 0 (n + j))
          (Y : Metalean.Ctx ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields) (ι.nparams + (ι.ctors s c).nfields + j))
          (Z : Metalean.Ctx ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + j)
            (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
          CtxEquiv E₀ Ξ.toCtx Γ → SubstEquiv E₀ Γ Subst.id Ξ.letSubst → Y ++ Z = ((I.ctors s c).recursive f).tele →
          CtxEquiv E₀ Γ (ctxRecast hnl (by omega) ((I.params ++ (I.ctors s c).ordinaryTele) ++ Y)) →
        ∃ e' : Expr ζ₀ ps.length (n + j), ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (liftFreeN j φ) x e' ∧
          e' = exprRecast hnl (by omega)
            (Metalean.Ctx.entry ((I.ctors s c).recursive f).tele (Nat.le_add_right _ j) (by omega))) ∧
      (∀ (k : Nat) (hk : k < (RawTerm.spine rbody).2.length) (x : U32),
        RawTermDenotes nodes x ((RawTerm.spine rbody).2[k]) →
        ∀ (Ξ : Leap.EndStatement.LocalContext ζ₀ ps.length (n + (ι.ctors s c).recursiveArity f) (n + (ι.ctors s c).recursiveArity f))
          (Γ : Metalean.Ctx ζ₀ ps.length 0 (n + (ι.ctors s c).recursiveArity f))
          (Y : Metalean.Ctx ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields)
            (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f))
          (Z : Metalean.Ctx ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)
            (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)),
          CtxEquiv E₀ Ξ.toCtx Γ → SubstEquiv E₀ Γ Subst.id Ξ.letSubst → Y ++ Z = ((I.ctors s c).recursive f).tele →
          CtxEquiv E₀ Γ (ctxRecast hnl (by omega) ((I.params ++ (I.ctors s c).ordinaryTele) ++ Y)) →
        ∃ e' : Expr ζ₀ ps.length (n + (ι.ctors s c).recursiveArity f),
          ExprDenotes E₀ .all B₀ nodes levels ps hnd Ξ (liftFreeN ((ι.ctors s c).recursiveArity f) φ) x e' ∧
          (∀ hkn : k < n + (ι.ctors s c).recursiveArity f, k < ι.nparams → e' = .var ⟨k, hkn⟩) ∧
          (∀ i : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))), k = ι.nparams + i.val →
            e' = exprRecast hnl (by omega) (idx₀ i)))

theorem ctorFreeSpec_take {n np : Nat} {sh : List (Option (U32 × Usize))} {qs : List (U32 × RawTerm)}
    {φ : U32 → Option (Var n)} (h : CtorFreeSpec np sh qs φ) (p : Nat) : CtorFreeSpec np sh (qs.take p) φ := by
  intro j hj hcond
  have hj' : j < qs.length := by simp at hj; omega
  simpa [List.getElem_take] using h j hj' hcond


end Layered.Check

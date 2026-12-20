import Layered.Nbe.Sound.ConvAndCongRules

/-!
# Soundness Preservation Proofs: Strings, Numerals, Native Arithmetic & Simple Steps (12 rules)

Proves `SoundnessMotive` preservation for 12 `Derives` rules:
1. `sound_stepSucc` (`Derives.stepSucc`)
2. `sound_strProj` (`Derives.strProj`)
3. `sound_strNil` (`Derives.strNil`)
4. `sound_strCons` (`Derives.strCons`)
5. `sound_strCtor` (`Derives.strCtor`)
7. `sound_asNatLit` (`Derives.asNatLit`)
8. `sound_asNatZero` (`Derives.asNatZero`)
9. `sound_asNatSucc` (`Derives.asNatSucc`)
10. `sound_stepLocal` (`Derives.stepLocal`)
11. `sound_stepProj` (`Derives.stepProj`)
12. `sound_stepNative` (`Derives.stepNative`)
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)
open Leap.SessionTheory (canonicalProjTerm_typing_inv)

namespace Layered.Nbe.Sound

/-! ### Small Helpers -/

private theorem listToFinFun_len {α : Type} {xs : List α} {k : Nat} {f : Fin k → α}
    (h : Leap.EndStatement.listToFinFun xs k = some f) : xs.length = k := by
  unfold Leap.EndStatement.listToFinFun at h
  split at h
  · assumption
  · cases h

private theorem listToFinFun_nil_some {α : Type} {k : Nat} (hk : k = 0) :
    ∃ f : Fin k → α, Leap.EndStatement.listToFinFun List.nil k = some f := by
  subst hk
  exact ⟨fun i => i.elim0, by
    simp only [Leap.EndStatement.listToFinFun, List.length_nil, ↓reduceDIte, Option.some.injEq]
    funext i; exact i.elim0⟩

/-- If `denoteCoord E B rc ls = some t` and `denoteCoord E B rc List.nil = some t₀`, then
`ls = List.nil` (because `denoteCoord` checks exact universe-level arity). -/
theorem denoteCoord_eq_nil_of_nil {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ₁ ℓ₂ : Nat}
    {rc : RoleCoord (ζ := ζ)} {ls : List (Level ℓ₁)} {t : Expr ζ ℓ₁ 0} {t₀ : Expr ζ ℓ₂ 0}
    (h1 : denoteCoord E B rc ls = some t)
    (h0 : denoteCoord E B rc List.nil = some t₀) :
    ls = List.nil := by
  cases rc with
  | const kind nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h1 h0
    obtain ⟨_, h1', _⟩ := h1; obtain ⟨_, h0', _⟩ := h0
    have hl1 := listToFinFun_len h1'; have hl0 := listToFinFun_len h0'
    simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h1 h0
    obtain ⟨_, h1', _⟩ := h1; obtain ⟨_, h0', _⟩ := h0
    have hl1 := listToFinFun_len h1'; have hl0 := listToFinFun_len h0'
    simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | ctor η s c =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h1 h0
    obtain ⟨dec1, _, _, hf1', _⟩ := h1
    obtain ⟨dec0, _, _, hf0', _⟩ := h0
    have hl1 := listToFinFun_len hf1'; have hl0 := listToFinFun_len hf0'
    simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | recr η s =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h1 h0
    obtain ⟨dec1, hdec1, hf1⟩ := h1
    obtain ⟨dec0, hdec0, hf0⟩ := h0
    rw [hdec1] at hdec0; cases hdec0
    cases hop : dec1.onlyProp with
    | false => simp [hop] at hf0
    | true =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff] at hf1 hf0
      obtain ⟨_, hf1', _⟩ := hf1; obtain ⟨_, hf0', _⟩ := hf0
      have hl1 := listToFinFun_len hf1'; have hl0 := listToFinFun_len hf0'
      simp at hl0; exact List.eq_nil_of_length_eq_zero (by omega)
  | quotTy η | quotMk η | quotLift η | quotInd η =>
    simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h0

/-- If `denoteCoord E B rc List.nil = some t` at level `ℓ`, then `denoteCoord E B rc List.nil`
also succeeds at level `0` with some `t₀` such that `t = t₀{fun i => i.elim0}`. -/
theorem denoteCoord_nil_at_zero {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ : Nat}
    {rc : RoleCoord (ζ := ζ)} {t : Expr ζ ℓ 0}
    (h : denoteCoord E B rc List.nil = some t) :
    ∃ t₀ : Expr ζ 0 0,
      denoteCoord E B rc List.nil = some t₀ ∧
      t = t₀{(fun i : Param 0 => i.elim0 : Param 0 → Level ℓ)} := by
  let ls0 : Param 0 → Level ℓ := fun i => i.elim0
  suffices hex : ∃ t₀ : Expr ζ 0 0, denoteCoord E B rc List.nil = some t₀ by
    obtain ⟨t₀, ht₀⟩ := hex
    have hinst := denoteCoord_instL ls0 ht₀
    simp only [List.map_nil] at hinst
    rw [h] at hinst
    exact ⟨t₀, ht₀, Option.some.inj hinst⟩
  cases rc with
  | const kind nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h ⊢
    obtain ⟨_, h', _⟩ := h
    have hl := listToFinFun_len h'; simp at hl
    obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
    exact ⟨.const η f0, f0, hf0, rfl⟩
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h ⊢
    obtain ⟨_, h', _⟩ := h
    have hl := listToFinFun_len h'; simp at hl
    obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
    exact ⟨(Metalean.Checker.Value.indHeadSpec E η s f0).term, f0, hf0, rfl⟩
  | ctor η s c =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨dec, hdec, _, hf', _⟩ := h
    have hl := listToFinFun_len hf'; simp at hl
    obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
    exact ⟨_, dec, hdec, f0, hf0, rfl⟩
  | recr η s =>
    simp only [denoteCoord, Bind.bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨dec, hdec, hf⟩ := h
    cases hop : dec.onlyProp with
    | false => simp [hop] at hf
    | true =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff] at hf
      obtain ⟨_, hf', _⟩ := hf
      have hl := listToFinFun_len hf'; simp at hl
      obtain ⟨f0, hf0⟩ := listToFinFun_nil_some (α := Level 0) hl
      exact ⟨_, dec, hdec, by simp [hop, Option.bind_eq_some_iff]; exact ⟨f0, hf0, rfl⟩⟩
  | quotTy η | quotMk η | quotLift η | quotInd η =>
    simp [denoteCoord, Metalean.Checker.Value.quotHeadSpec] at h

/-- Lift `litC E B sp List.nil = some t` down to universe depth `0`. -/
theorem litC_nil_at_zero {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ℓ : Nat} {sp : Lean.Name} {t : Expr ζ ℓ 0}
    (h : litC E B sp List.nil = some t) :
    ∃ t₀ : Expr ζ 0 0,
      litC E B sp List.nil = some t₀ ∧
      t = t₀{(fun i : Param 0 => i.elim0 : Param 0 → Level ℓ)} := by
  unfold litC at h ⊢
  cases hsup : B.support sp with
  | none => simp [hsup] at h
  | some occ =>
    simp only [hsup, Bind.bind, Option.bind] at h ⊢
    cases hco : B.coord occ with
    | none => simp [hco] at h
    | some rc =>
      simp only [hco] at h ⊢
      exact denoteCoord_nil_at_zero h

private theorem fixed_mem_char : `Char ∈ fixedSpellings := by decide
private theorem fixed_mem_list_nil : `List.nil ∈ fixedSpellings := by decide
private theorem fixed_mem_list_cons : `List.cons ∈ fixedSpellings := by decide
private theorem fixed_mem_char_of_nat : `Char.ofNat ∈ fixedSpellings := by decide
private theorem fixed_mem_string_of_list : `String.ofList ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_zero : `Nat.zero ∈ fixedSpellings := by decide
private theorem fixed_mem_nat_succ : `Nat.succ ∈ fixedSpellings := by decide

/-- From `W.Known slot n`, `slot = g.resolve sp`, and `L.B.support sp = some occ`, deduce
`L.B.resolve n = some occ`. -/
private theorem resolve_of_support {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K L) {sp : Lean.Name} (hsp : sp ∈ fixedSpellings)
    {slot : Option Std.U32} {n : Std.U32} {occ : Occurrence}
    (hkm : slot = g.resolve sp) (hslot : slot = some n) (hsup : L.B.support sp = some occ) :
    L.B.resolve n = some occ := by
  have hg : g.resolve sp = some n := hkm.symm.trans hslot
  have hagree := hL.spellingsAgree sp hsp
  rw [hg] at hagree
  dsimp only at hagree
  cases hd : W.decl n with
  | none => rw [hd] at hagree; rw [hsup] at hagree; cases hagree
  | some d =>
    rw [hd] at hagree
    by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
    · simp only [hs, and_self, ↓reduceIte] at hagree
      obtain ⟨occ', hres', hsup'⟩ := hagree
      rw [hsup] at hsup'; cases hsup'; exact hres'
    · simp only [hs, ↓reduceIte] at hagree; rw [hsup] at hagree; cases hagree

theorem applyArgs_head_typed {ζ : Sigs} {E : Env ζ}
    {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {h : Expr ζ ℓ n} {args : List (Expr ζ ℓ n)} {T : Expr ζ ℓ n}
    (ht : E[Γ] ⊢ applyArgs h args : T) :
    ∃ Th, E[Γ] ⊢ h : Th := by
  induction args generalizing h T with
  | nil => exact ⟨T, ht⟩
  | cons a rest ih =>
    obtain ⟨T1, h1⟩ := ih ht
    obtain ⟨D, B, hf, _, _⟩ := Defeq.app_inv h1
    exact ⟨.forallE D B, hf⟩

theorem repC_below_zero_any_rigid {W : World} {L : LogicalWorld}
    {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {ρ₁ ρ₂ : VarMap L.ζ L.ps.length m} (hloc : ρ₁.loc = ρ₂.loc)
    {v : CVal} {e : Expr L.ζ L.ps.length m}
    (hb : v.Below 0) (hr : RepC W L Γ ρ₁ v e) :
    RepC W L Γ ρ₂ v e :=
  repC_frame L 0 Γ ρ₁ ρ₂ v e hb hloc (fun _ h => by omega) hr

private theorem repC_neutral_nil {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {h : CHead} {h' : Expr L.ζ L.ps.length m}
    (hh : CHeadRep W L Γ ρ h h') :
    RepC W L Γ ρ (.neutral h List.nil) h' := by
  simpa [applyArgs] using
    RepC.neutral (args := List.nil) (args' := List.nil) hh rfl (fun _ hi => by cases hi)

private theorem repC_neutral_one {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {h : CHead} {a : CVal} {h' a' : Expr L.ζ L.ps.length m}
    (hh : CHeadRep W L Γ ρ h h') (ha : RepC W L Γ ρ a a') :
    RepC W L Γ ρ (.neutral h (a :: List.nil)) (.app h' a') := by
  simpa [applyArgs] using
    RepC.neutral (args := a :: List.nil) (args' := a' :: List.nil) hh rfl (fun j hj => by
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; exact ha)

private theorem repC_neutral_three {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {h : CHead} {a b c : CVal} {h' a' b' c' : Expr L.ζ L.ps.length m}
    (hh : CHeadRep W L Γ ρ h h')
    (ha : RepC W L Γ ρ a a') (hb : RepC W L Γ ρ b b') (hc : RepC W L Γ ρ c c') :
    RepC W L Γ ρ (.neutral h (a :: b :: c :: List.nil)) (.app (.app (.app h' a') b') c') := by
  simpa [applyArgs] using
    RepC.neutral (args := a :: b :: c :: List.nil) (args' := a' :: b' :: c' :: List.nil) hh rfl
      (fun j hj => by
        match j with
        | 0 => exact ha
        | 1 => exact hb
        | 2 => exact hc)

/-! ### 1. `stepSucc` -/

theorem sound_stepSucc {W : World} {g : GenContextC} {Δ : Ctx}
    {s : Std.U32} {us : List Lvl} {c : nbe.Class} {a : CVal} {k : Nat}
    (hsucc : W.known.nat_succ = some s)
    (ihA : SoundnessMotive W g Δ (.asNat a k)) :
    SoundnessMotive W g Δ
      (.step (.neutral (.const s us c) (a :: List.nil)) (.nat (k + 1))) := by
  refine ⟨(fun _ hc => by cases hc), ?_⟩
  intro L hL dep m Γ ρ e' hΓ hρ hloc heB heRep hty
  cases heB with
  | neutral _ haB =>
    have haB0 : a.Below dep := haB a List.mem_cons_self
    cases heRep with
    | @neutral _ _ h' args' hhRep hlen hargsRep =>
      cases args' with
      | nil => simp at hlen
      | cons a' rest' =>
        cases rest' with
        | cons _ _ => simp at hlen
        | nil =>
          cases hhRep with
          | @const _ _ _ occ rc _ t_s hres hco _ hden =>
            have haRep : RepC W L Γ ρ a a' := hargsRep 0 (by simp)
            obtain ⟨T₀, hT₀⟩ := hty
            simp only [applyArgs] at hT₀
            obtain ⟨D, B, hfTy, haTy, _⟩ := Defeq.app_inv hT₀
            have hLA : WorldAgreesC W g (Form.inputNames W Δ (.asNat a k)) L :=
              hL.of_sub (fun x hx => by
                rcases hx with hx | hx
                · exact .inl hx
                · exact .inr (.neuSpine List.mem_cons_self hx))
            obtain ⟨na', haLit, haEq⟩ := ihA L hLA dep Γ ρ a' hΓ hρ hloc haB0 haRep ⟨D, haTy⟩
            obtain ⟨d', hd', hdsafe⟩ := hL.resolveSafe s occ hres
            obtain ⟨occ', hres', hsup⟩ :=
              resolve_known_safe hL fixed_mem_nat_succ hL.knownMatch.nat_succ hsucc hd' hdsafe
            rw [hres] at hres'; cases hres'
            have hg : g.resolve `Nat.succ = some s := hL.knownMatch.nat_succ.symm.trans hsucc
            obtain ⟨s₀, hs₀⟩ := hL.reservedBuiltins.2.2.1 s d' hg hd' hdsafe
            let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
            have hsL : litC L.E L.B (ℓ := L.ps.length) `Nat.succ List.nil = some (s₀{ls0}) := by
              simpa using litC_instL ls0 hs₀
            have hden0 : denoteCoord L.E L.B rc List.nil = some (s₀{ls0}) := by
              simpa [litC, hsup, hco] using hsL
            have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hden hden0
            subst hlsNil
            rw [hden] at hden0
            have htEq : t_s = s₀{ls0} := Option.some.inj hden0
            have hlitSucc : litN L.E L.B (k + 1) = some (.app t_s na') := by
              unfold litN
              simp only [hsL, ← htEq, haLit, Bind.bind, Option.bind, Pure.pure]
            have hAppEq := Defeq.app_typed_congr hfTy (haEq D haTy)
            refine ⟨.nat, .app t_s.wkClosed na'.wkClosed, ?_, fun T hT => ?_⟩
            · simpa [Expr.wkClosed] using
                (RepC.nat (W := W) (L := L) (Γ := Γ) (ρ := ρ) hlitSucc)
            · exact Defeq.retype L.hE hΓ hAppEq hT

/-! ### 2. `strProj` -/

theorem sound_strProj {W : World} {g : GenContextC} {Δ : Ctx}
    {e n : Std.U32} {c c' r : CVal} {i : Nat}
    (ihStrCtor : SoundnessMotive W g Δ (.strCtor (.str e) c))
    (ihWhnf : SoundnessMotive W g Δ (.whnf c c'))
    (ihProj : SoundnessMotive W g Δ (.project c' n i r)) :
    SoundnessMotive W g Δ (.project (.str e) n i r) := by
  have hfoot_sc : ∀ x, CValNames W.node c x →
      CFootprint W g (Form.inputNames W Δ (.project (.str e) n i r)) x := fun x hx =>
    (ihStrCtor.1 x hx).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hfoot_wh : ∀ x, CValNames W.node c' x →
      CFootprint W g (Form.inputNames W Δ (.project (.str e) n i r)) x := fun x hx =>
    (ihWhnf.1 x hx).mono (fun z hz => by
      rcases hz with hz | hz; exact .ofKey (.inl hz); exact hfoot_sc z hz)
  have hfoot_pr : ∀ x, Form.inputNames W Δ (.project c' n i r) x →
      CFootprint W g (Form.inputNames W Δ (.project (.str e) n i r)) x := fun x hx => by
    rcases hx with hx | hx | rfl
    · exact .ofKey (.inl hx)
    · exact hfoot_wh x hx
    · exact .ofKey (.inr (.inr rfl))
  refine ⟨fun x hx => (ihProj.1 x hx).mono hfoot_pr, ?_⟩
  intro L hL dep m Γ ρ hΓ hρ hloc _
  have hLsc : WorldAgreesC W g (Form.inputNames W Δ (.strCtor (.str e) c)) L :=
    hL.of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; exact .inr (.inl hz))
  have hLwh : WorldAgreesC W g (Form.inputNames W Δ (.whnf c c')) L :=
    hL.mono (fun z hz => by rcases hz with hz | hz; exact .ofKey (.inl hz); exact hfoot_sc z hz)
  have hLpr : WorldAgreesC W g (Form.inputNames W Δ (.project c' n i r)) L := hL.mono hfoot_pr
  constructor
  · intro s' hsRep ⟨T, hT⟩
    obtain ⟨hcB0, c₁, hc₁Rep, hsc₁⟩ := ihStrCtor.2 L hLsc dep Γ ρ s' hΓ hρ hloc hsRep ⟨T, hT⟩
    obtain ⟨hc'B, c₂, hc₂Rep, hc₁₂⟩ :=
      ihWhnf.2 L hLwh dep Γ ρ c₁ hΓ hρ hloc (hcB0.mono (Nat.zero_le _)) hc₁Rep ⟨T, (hsc₁ T hT).right⟩
    exact (ihProj.2 L hLpr dep Γ ρ hΓ hρ hloc hc'B).1 c₂ hc₂Rep ⟨T, (hc₁₂ T (hsc₁ T hT).right).right⟩
  · intro p' hpRep ⟨U, hU⟩
    cases hpRep with
    | @proj ι η _ _ _ s' occ sSort cIdx hi ls₀ v₀ ps_raw fieldIdx dec
        hres hco hdec hc hlt hfi hsRep hsIndTy hSO hgp hpt =>
      obtain ⟨hpsTy, _⟩ := canonicalProjTerm_typing_inv L.hE hU
      obtain ⟨hcB0, c₁, hc₁Rep, hsc₁⟩ :=
        ihStrCtor.2 L hLsc dep Γ ρ s' hΓ hρ hloc hsRep ⟨_, hsIndTy⟩
      have hsc₁Ind := hsc₁ _ hsIndTy
      obtain ⟨hc'B, c₂, hc₂Rep, hc₁₂⟩ :=
        ihWhnf.2 L hLwh dep Γ ρ c₁ hΓ hρ hloc (hcB0.mono (Nat.zero_le _)) hc₁Rep ⟨_, hsc₁Ind.right⟩
      have hs_c₂ := hsc₁Ind.trans (hc₁₂ _ hsc₁Ind.right)
      let p₂ := Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
        sSort cIdx hi ls₀ v₀ ps_raw fieldIdx c₂
      have hp₂Rep : CHeadRep W L Γ ρ (.proj n i c') p₂ :=
        .proj hres hco hdec hc hlt hfi hc₂Rep hs_c₂.right hSO hgp hpt
      have hcongr := hgp.congr L.hE hpsTy hs_c₂
      obtain ⟨hrB, r', hrRep, hp₂r⟩ :=
        (ihProj.2 L hLpr dep Γ ρ hΓ hρ hloc hc'B).2 p₂ hp₂Rep ⟨_, hcongr.right⟩
      refine ⟨hrB, r', hrRep, fun U' hU' => ?_⟩
      have hcongr' := Defeq.retype L.hE hΓ hcongr hU'
      exact hcongr'.trans (hp₂r U' hcongr'.right)

/-! ### 3. `strNil` and `strCons` -/

private theorem derives_apply_const_nonnat {W : World} {Δ : Ctx}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {args : List CVal} {a r : CVal}
    (_ha : ∀ k, a ≠ .nat k)
    (hd : Derives W Δ (.apply (.neutral (.const cn us cls) args) a r)) :
    r = .neutral (.const cn us cls) (args ++ (a :: List.nil)) := by
  generalize hf : Form.apply (.neutral (.const cn us cls) args) a r = f at hd
  cases hd with
  | neutralApp _ => cases hf; rfl
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

private theorem derives_apply_const_nat {W : World} {Δ : Ctx}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {k : Nat} {r : CVal}
    (hd : Derives W Δ (.apply (.neutral (.const cn us cls) List.nil) (.nat k) r)) :
    r = .neutral (.const cn us cls) (.nat k :: List.nil) ∨
      (W.known.nat_succ = some cn ∧ r = .nat (k + 1)) := by
  generalize hf : Form.apply (.neutral (.const cn us cls) List.nil) (.nat k) r = f at hd
  cases hd with
  | neutralApp _ => cases hf; exact .inl rfl
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

private theorem derives_apply_const_cons {W : World} {Δ : Ctx}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {x : CVal} {xs : List CVal} {a r : CVal}
    (hd : Derives W Δ (.apply (.neutral (.const cn us cls) (x :: xs)) a r)) :
    r = .neutral (.const cn us cls) ((x :: xs) ++ (a :: List.nil)) := by
  generalize hf : Form.apply (.neutral (.const cn us cls) (x :: xs)) a r = f at hd
  cases hd with
  | neutralApp _ => cases hf; rfl
  | stuckApp hs => cases hf; cases hs
  | _ => cases hf

private theorem valScoped_const_closed {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {args : List CVal}
    (hus : ∀ u ∈ us, ∃ lv : Level L.ps.length, LvlDenotes L.ps u lv)
    (hargs : ∀ a ∈ args, ValScoped W L Γ ρ a) :
    ValScoped W L Γ ρ (.neutral (.const cn us cls) args) :=
  .neutral (.const hus) (fun _ hi => hargs _ (List.getElem_mem hi))

private theorem cHeadRep_const_unique {W : World} {L : LogicalWorld} {m : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {cn : Std.U32} {us : List Lvl} {cls : nbe.Class} {e₁ e₂ : Expr L.ζ L.ps.length m}
    (h1 : CHeadRep W L Γ ρ (.const cn us cls) e₁)
    (h2 : CHeadRep W L Γ ρ (.const cn us cls) e₂) :
    e₁ = e₂ := by
  cases h1 with | const hr1 hc1 hl1 hd1 =>
    cases h2 with | const hr2 hc2 hl2 hd2 =>
      rw [hr1] at hr2; cases hr2
      rw [hc1] at hc2; cases hc2
      have hlsEq : ∀ {us : List Lvl} {ls₁ ls₂ : List (Level L.ps.length)},
          List.Forall₂ (LvlDenotes L.ps) us ls₁ →
          List.Forall₂ (LvlDenotes L.ps) us ls₂ → ls₁ = ls₂ := by
        intro us' ls₁ ls₂ ha hb
        induction ha generalizing ls₂ with
        | nil => cases hb; rfl
        | cons h1' _ ih =>
          cases hb with | cons h2' hb' =>
            rw [LvlDenotes.unique L.hnodup h1' h2', ih hb']
      rw [hlsEq hl1 hl2] at hd1
      rw [hd1] at hd2; cases hd2; rfl

private theorem strList_repC_unique {W : World} {L : LogicalWorld} {Δ : Ctx}
    {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m} {ρ : VarMap L.ζ L.ps.length m}
    {check : Bool} {cs : List Char} {r : CVal} {e₁ e₂ : Expr L.ζ L.ps.length m}
    (hd : Derives W Δ (.strList check cs r))
    (h1 : RepC W L Γ ρ r e₁) (h2 : RepC W L Γ ρ r e₂) :
    e₁ = e₂ := by
  induction cs generalizing r e₁ e₂ with
  | nil =>
    generalize hf : Form.strList check List.nil r = f at hd
    cases hd with
    | strNil _ _ _ _ _ hch hni hdApp _ =>
      cases hf
      obtain ⟨clsCh, _, rfl⟩ := hch
      obtain ⟨clsNi, _, rfl⟩ := hni
      have hr := derives_apply_const_nonnat (fun _ h => by cases h) hdApp
      subst hr
      cases h1 with | @neutral _ _ _ a1' hh1 hlen1 ha1 =>
        cases h2 with | @neutral _ _ _ a2' hh2 hlen2 ha2 =>
          cases a1' with
          | nil => simp at hlen1
          | cons x1 r1 =>
            cases r1 with
            | cons _ _ => simp at hlen1
            | nil =>
              cases a2' with
              | nil => simp at hlen2
              | cons x2 r2 =>
                cases r2 with
                | cons _ _ => simp at hlen2
                | nil =>
                  have hhEq := cHeadRep_const_unique hh1 hh2
                  have hx1 := ha1 0 (by simp)
                  have hx2 := ha2 0 (by simp)
                  cases hx1 with | @neutral _ _ _ ca1 hch1 hlch1 _ =>
                    cases hx2 with | @neutral _ _ _ ca2 hch2 hlch2 _ =>
                      cases ca1 with | cons _ _ => simp at hlch1 | nil =>
                      cases ca2 with | cons _ _ => simp at hlch2 | nil =>
                      have hchEq := cHeadRep_const_unique hch1 hch2
                      simp only [applyArgs, hhEq, hchEq]
    | _ => cases hf
  | cons c cs ih =>
    generalize hf : Form.strList check (c :: cs) r = f at hd
    cases hd with
    | strCons hdTail _ _ _ hch hco hcn hd1 hd2 hd3 hd4 _ =>
      cases hf
      obtain ⟨clsCh, _, rfl⟩ := hch
      obtain ⟨clsCo, _, rfl⟩ := hco
      obtain ⟨clsCn, _, rfl⟩ := hcn
      have hC1 := derives_apply_const_nonnat (fun _ h => by cases h) hd1
      subst hC1
      have hCh := derives_apply_const_nat hd2
      have hP := derives_apply_const_cons hd3
      subst hP
      have hreq := derives_apply_const_cons hd4
      subst hreq
      cases h1 with | @neutral _ _ _ a1' hh1 hlen1 ha1 =>
        cases h2 with | @neutral _ _ _ a2' hh2 hlen2 ha2 =>
          cases a1' with | nil => simp at hlen1 | cons x1 t1 =>
          cases t1 with | nil => simp at hlen1 | cons y1 t1' =>
          cases t1' with | nil => simp at hlen1 | cons z1 t1'' =>
          cases t1'' with | cons _ _ => simp at hlen1 | nil =>
          cases a2' with | nil => simp at hlen2 | cons x2 t2 =>
          cases t2 with | nil => simp at hlen2 | cons y2 t2' =>
          cases t2' with | nil => simp at hlen2 | cons z2 t2'' =>
          cases t2'' with | cons _ _ => simp at hlen2 | nil =>
          have hhEq := cHeadRep_const_unique hh1 hh2
          have hxEq : x1 = x2 := by
            have hx1 := ha1 0 (by simp); have hx2 := ha2 0 (by simp)
            cases hx1 with | @neutral _ _ _ ca1 hch1 hl1 _ =>
              cases hx2 with | @neutral _ _ _ ca2 hch2 hl2 _ =>
                cases ca1 with | cons _ _ => simp at hl1 | nil =>
                cases ca2 with | cons _ _ => simp at hl2 | nil =>
                have hchEq := cHeadRep_const_unique hch1 hch2
                simpa [applyArgs] using hchEq
          have hyEq : y1 = y2 := by
            have hy1 := ha1 1 (by simp); have hy2 := ha2 1 (by simp)
            rcases hCh with hChEq | ⟨_, hChEq⟩
            · rw [hChEq] at hy1 hy2
              cases hy1 with | @neutral _ _ _ na1 hcn1 hl1 han1 =>
                cases hy2 with | @neutral _ _ _ na2 hcn2 hl2 han2 =>
                  cases na1 with | nil => simp at hl1 | cons n1 nr1 =>
                  cases nr1 with | cons _ _ => simp at hl1 | nil =>
                  cases na2 with | nil => simp at hl2 | cons n2 nr2 =>
                  cases nr2 with | cons _ _ => simp at hl2 | nil =>
                  have hcnEq := cHeadRep_const_unique hcn1 hcn2
                  have hn1 := han1 0 (by simp); have hn2 := han2 0 (by simp)
                  cases hn1 with | nat hlit1 =>
                    cases hn2 with | nat hlit2 =>
                      rw [hlit1] at hlit2; cases hlit2
                      simp [hcnEq]
            · rw [hChEq] at hy1 hy2
              cases hy1 with | nat hlit1 =>
                cases hy2 with | nat hlit2 =>
                  rw [hlit1] at hlit2; cases hlit2; rfl
          have hzEq : z1 = z2 := ih hdTail (ha1 2 (by simp)) (ha2 2 (by simp))
          simp [hhEq, hxEq, hyEq, hzEq]
    | _ => cases hf

theorem sound_strNil {W : World} {g : GenContextC} {Δ : Ctx}
    {check : Bool} {ch ni : Std.U32} {chC niC r T : CVal}
    (hkm : GenKnownMatch W g)
    (hchK : W.Known W.known.char_ ch)
    (hniK : W.Known W.known.list_nil ni)
    (hchN : W.Named ch List.nil chC)
    (hniN : W.Named ni (Lvl.zero :: List.nil) niC)
    (hdApp : Derives W Δ (.apply niC chC r))
    (ihVT : check = true → SoundnessMotive W g Δ (.vtype .full r T)) :
    SoundnessMotive W g Δ (.strList check List.nil r) := by
  obtain ⟨clsCh, _, rfl⟩ := hchN
  obtain ⟨clsNi, _, rfl⟩ := hniN
  have hr : r = .neutral (.const ni (Lvl.zero :: List.nil) clsNi)
      (.neutral (.const ch List.nil clsCh) List.nil :: List.nil) :=
    derives_apply_const_nonnat (fun _ h => by cases h) hdApp
  subst hr
  set rVal : CVal := .neutral (.const ni (Lvl.zero :: List.nil) clsNi)
      (.neutral (.const ch List.nil clsCh) List.nil :: List.nil)
  have hfoot : ∀ x, CValNames W.node rVal x →
      CFootprint W g (Form.inputNames W Δ (.strList check List.nil rVal)) x := by
    intro x hx
    dsimp only [rVal] at hx
    cases hx with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`List.nil, fixed_mem_list_nil, hkm.list_nil.symm.trans hniK.1⟩
    | neuSpine hm ha =>
      simp only [List.mem_singleton] at hm
      subst hm
      cases ha with
      | neuHead hh =>
        cases hh
        exact .ofSpelling ⟨`Char, fixed_mem_char, hkm.char_.symm.trans hchK.1⟩
      | neuSpine hm' _ => cases hm'
  refine ⟨hfoot, ?_⟩
  intro L hL m Γ ρ hΓ hloc
  have hrB : rVal.Below 0 :=
    .neutral .const (fun a ha => by
      simp at ha; subst ha; exact .neutral .const (fun _ h => by cases h))
  refine ⟨hrB, ?_, ?_⟩
  · intro hck hsafe hps hLu hlocFull
    have hLvt : WorldAgreesC W g (Form.inputNames W Δ (.vtype .full rVal T)) L :=
      hL.mono (fun x hx => by
        rcases hx with hx | hx
        · exact .ofKey (.inl hx)
        · exact hfoot x hx)
    let ρ0 := ρ.restrictRigid 0
    have hsc0 : ValScoped W L Γ ρ0 rVal :=
      valScoped_const_closed
        (fun u hu => by simp at hu; subst hu; exact ⟨.zero, LvlDenotes.zero⟩)
        (fun a ha => by
          simp at ha; subst ha
          exact valScoped_const_closed (fun _ h => by cases h) (fun _ h => by cases h))
    obtain ⟨_, r', T', hr'Rep, _, hr'Ty⟩ :=
      (ihVT hck).2 hsafe L hLvt hps hLu 0 Γ ρ0 hΓ (RigidDomBelow.restrict (β := ρ.rigid) (k := 0)) (hlocFull.restrictRigid (k := 0)) hrB hsc0
    dsimp only [rVal] at hr'Rep
    cases hr'Rep with
    | @neutral _ _ _ a' hhRep hlen haRep =>
      cases a' with | nil => simp at hlen | cons ch' ar =>
      cases ar with | cons _ _ => simp at hlen | nil =>
      have hchRep := haRep 0 (by simp)
      cases hhRep with | @const _ _ _ _ _ _ ni_t hresNi hcoNi hlsNi hdenNi =>
        cases hlsNi with | cons hlv0 hlsNil =>
          cases hlsNil
          have hlv0Eq : _ = Level.zero := LvlDenotes.unique L.hnodup hlv0 LvlDenotes.zero
          subst hlv0Eq
          cases hchRep with | @neutral _ _ _ ca' hchH hlenCh _ =>
            cases ca' with | cons _ _ => simp at hlenCh | nil =>
            cases hchH with | @const _ _ _ _ _ _ ch_t hresCh hcoCh hlsCh hdenCh =>
              cases hlsCh
              obtain ⟨dNi, hdNi, hdsNi⟩ := hL.resolveSafe ni _ hresNi
              obtain ⟨occNi', hresNi', hsupNi⟩ :=
                resolve_known_safe hL fixed_mem_list_nil hL.knownMatch.list_nil hniK.1 hdNi hdsNi
              rw [hresNi] at hresNi'; cases hresNi'
              obtain ⟨dCh, hdCh, hdsCh⟩ := hL.resolveSafe ch _ hresCh
              obtain ⟨occCh', hresCh', hsupCh⟩ :=
                resolve_known_safe hL fixed_mem_char hL.knownMatch.char_ hchK.1 hdCh hdsCh
              rw [hresCh] at hresCh'; cases hresCh'
              have hlitNil : litC L.E L.B (ℓ := L.ps.length) `List.nil (Level.zero :: List.nil) = some ni_t := by
                simp [litC, hsupNi, hcoNi, hdenNi]
              have hlitCh : litC L.E L.B (ℓ := L.ps.length) `Char List.nil = some ch_t := by
                simp [litC, hsupCh, hcoCh, hdenCh]
              have hlitL : litL L.E L.B (ℓ := L.ps.length) List.nil = some (.app ni_t ch_t) := by
                simp [litL, hlitNil, hlitCh]
              refine ⟨.app ni_t ch_t, T', hlitL, ?_, ?_⟩
              · simpa [Expr.wkClosed] using
                  repC_neutral_one (CHeadRep.const hresNi hcoNi (List.Forall₂.cons LvlDenotes.zero .nil) hdenNi)
                    (repC_neutral_nil (CHeadRep.const hresCh hcoCh .nil hdenCh))
              · simpa [applyArgs, Expr.wkClosed] using hr'Ty
  · intro t ht
    unfold litL at ht
    cases hniL : litC L.E L.B (ℓ := L.ps.length) `List.nil (Level.zero :: List.nil) with
    | none => simp [hniL] at ht
    | some nil_ =>
      simp only [hniL, Bind.bind, Option.bind] at ht
      cases hchL : litC L.E L.B (ℓ := L.ps.length) `Char List.nil with
      | none => simp [hchL] at ht
      | some ch_ =>
        simp only [hchL, Pure.pure, Option.some.injEq] at ht
        subst ht
        unfold litC at hniL hchL
        cases hsupNi : L.B.support `List.nil with
        | none => simp [hsupNi] at hniL
        | some occNi =>
          simp only [hsupNi, Bind.bind, Option.bind] at hniL
          cases hcoNi : L.B.coord occNi with
          | none => simp [hcoNi] at hniL
          | some rcNi =>
            simp only [hcoNi] at hniL
            cases hsupCh : L.B.support `Char with
            | none => simp [hsupCh] at hchL
            | some occCh =>
              simp only [hsupCh, Bind.bind, Option.bind] at hchL
              cases hcoCh : L.B.coord occCh with
              | none => simp [hcoCh] at hchL
              | some rcCh =>
                simp only [hcoCh] at hchL
                have hresNi := resolve_of_support hL fixed_mem_list_nil hL.knownMatch.list_nil hniK.1 hsupNi
                have hresCh := resolve_of_support hL fixed_mem_char hL.knownMatch.char_ hchK.1 hsupCh
                simpa [Expr.wkClosed] using
                  repC_neutral_one (CHeadRep.const hresNi hcoNi (List.Forall₂.cons LvlDenotes.zero .nil) hniL)
                    (repC_neutral_nil (CHeadRep.const hresCh hcoCh .nil hchL))

private theorem strCons_lit {W : World} {g : GenContextC} {K : Std.U32 → Prop}
    {L : LogicalWorld} {m : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 m}
    {ρ : VarMap L.ζ L.ps.length m} {c : Char} {cs : List Char} {ch co cn : Std.U32}
    {clsCo clsCh clsCn : nbe.Class} {Ch Lval : CVal} (hL : WorldAgreesC W g K L)
    (hchK : W.Known W.known.char_ ch)
    (hcoK : W.Known W.known.list_cons co)
    (hcnK : W.Known W.known.char_of_nat cn)
    (hChOr : Ch = .neutral (.const cn List.nil clsCn) (.nat c.toNat :: List.nil) ∨
      (W.known.nat_succ = some cn ∧ Ch = .nat (c.toNat + 1)))
    (hTailLit : ∀ t : Expr L.ζ L.ps.length 0, litL L.E L.B cs = some t → RepC W L Γ ρ Lval t.wkClosed)
    (t : Expr L.ζ L.ps.length 0) (ht : litL L.E L.B (c :: cs) = some t) :
    RepC W L Γ ρ (.neutral (.const co (Lvl.zero :: List.nil) clsCo)
      (.neutral (.const ch List.nil clsCh) List.nil :: Ch :: Lval :: List.nil)) t.wkClosed := by
  unfold litL at ht
  cases hcoL : litC L.E L.B (ℓ := L.ps.length) `List.cons (Level.zero :: List.nil) with
  | none => simp [hcoL] at ht
  | some cons_ =>
    simp only [hcoL, Bind.bind, Option.bind] at ht
    cases hchL : litC L.E L.B (ℓ := L.ps.length) `Char List.nil with
    | none => simp [hchL] at ht
    | some ch_ =>
      simp only [hchL] at ht
      cases hcnL : litC L.E L.B (ℓ := L.ps.length) `Char.ofNat List.nil with
      | none => simp [hcnL] at ht
      | some ofNat_ =>
        simp only [hcnL] at ht
        cases hnL : litN L.E L.B (ℓ := L.ps.length) c.toNat with
        | none => simp [hnL] at ht
        | some n_ =>
          simp only [hnL] at ht
          cases htlL : litL L.E L.B (ℓ := L.ps.length) cs with
          | none => simp [htlL] at ht
          | some tl_ =>
            simp only [htlL, Pure.pure, Option.some.injEq] at ht
            subst ht
            have htlRep := hTailLit tl_ htlL
            unfold litC at hcoL hchL hcnL
            cases hsupCo : L.B.support `List.cons with
            | none => simp [hsupCo] at hcoL
            | some occCo =>
              simp only [hsupCo, Bind.bind, Option.bind] at hcoL
              cases hcoCo : L.B.coord occCo with
              | none => simp [hcoCo] at hcoL
              | some rcCo =>
                simp only [hcoCo] at hcoL
                cases hsupCh : L.B.support `Char with
                | none => simp [hsupCh] at hchL
                | some occCh =>
                  simp only [hsupCh, Bind.bind, Option.bind] at hchL
                  cases hcoCh : L.B.coord occCh with
                  | none => simp [hcoCh] at hchL
                  | some rcCh =>
                    simp only [hcoCh] at hchL
                    cases hsupCn : L.B.support `Char.ofNat with
                    | none => simp [hsupCn] at hcnL
                    | some occCn =>
                      simp only [hsupCn, Bind.bind, Option.bind] at hcnL
                      cases hcoCn : L.B.coord occCn with
                      | none => simp [hcoCn] at hcnL
                      | some rcCn =>
                        simp only [hcoCn] at hcnL
                        have hresCo := resolve_of_support hL fixed_mem_list_cons hL.knownMatch.list_cons hcoK.1 hsupCo
                        have hresCh := resolve_of_support hL fixed_mem_char hL.knownMatch.char_ hchK.1 hsupCh
                        have hresCn := resolve_of_support hL fixed_mem_char_of_nat hL.knownMatch.char_of_nat hcnK.1 hsupCn
                        have hChRep : RepC W L Γ ρ Ch (Expr.app ofNat_ n_).wkClosed := by
                          rcases hChOr with rfl | ⟨hsuccEq, rfl⟩
                          · simpa [Expr.wkClosed] using
                              repC_neutral_one (CHeadRep.const hresCn hcoCn .nil hcnL) (RepC.nat hnL)
                          · have hsupSucc : L.B.support `Nat.succ = some occCn := by
                              obtain ⟨dCn, hdCn, hdsCn⟩ := hL.resolveSafe cn occCn hresCn
                              obtain ⟨occ', hres', hsup'⟩ :=
                                resolve_known_safe hL fixed_mem_nat_succ hL.knownMatch.nat_succ hsuccEq hdCn hdsCn
                              rw [hresCn] at hres'; cases hres'; exact hsup'
                            have hlitSucc : litN L.E L.B (ℓ := L.ps.length) (c.toNat + 1) = some (.app ofNat_ n_) := by
                              simp [litN, litC, hsupSucc, hcoCn, hcnL, hnL]
                            exact RepC.nat hlitSucc
                        simpa [Expr.wkClosed] using
                          repC_neutral_three
                            (CHeadRep.const hresCo hcoCo (List.Forall₂.cons LvlDenotes.zero .nil) hcoL)
                            (repC_neutral_nil (CHeadRep.const hresCh hcoCh .nil hchL))
                            hChRep htlRep

theorem sound_strCons {W : World} {g : GenContextC} {Δ : Ctx}
    {check : Bool} {c : Char} {cs : List Char} {ch co cn : Std.U32}
    {chC coC cnC Lval C1 Ch P r T : CVal}
    (hkm : GenKnownMatch W g)
    (hdTail : Derives W Δ (.strList check cs Lval))
    (ihTail : SoundnessMotive W g Δ (.strList check cs Lval))
    (hchK : W.Known W.known.char_ ch)
    (hcoK : W.Known W.known.list_cons co)
    (hcnK : W.Known W.known.char_of_nat cn)
    (hchN : W.Named ch List.nil chC)
    (hcoN : W.Named co (Lvl.zero :: List.nil) coC)
    (hcnN : W.Named cn List.nil cnC)
    (hd1 : Derives W Δ (.apply coC chC C1))
    (hd2 : Derives W Δ (.apply cnC (.nat c.toNat) Ch))
    (hd3 : Derives W Δ (.apply C1 Ch P))
    (hd4 : Derives W Δ (.apply P Lval r))
    (ihVT : check = true → SoundnessMotive W g Δ (.vtype .full r T)) :
    SoundnessMotive W g Δ (.strList check (c :: cs) r) := by
  obtain ⟨clsCh, _, rfl⟩ := hchN
  obtain ⟨clsCo, _, rfl⟩ := hcoN
  obtain ⟨clsCn, _, rfl⟩ := hcnN
  have hC1 := derives_apply_const_nonnat (fun _ h => by cases h) hd1
  subst hC1
  have hChOr := derives_apply_const_nat hd2
  have hP := derives_apply_const_cons hd3
  subst hP
  have hr := derives_apply_const_cons hd4
  subst hr
  set rVal : CVal := .neutral (.const co (Lvl.zero :: List.nil) clsCo)
      (.neutral (.const ch List.nil clsCh) List.nil :: Ch :: Lval :: List.nil)
  have hfoot : ∀ x, CValNames W.node rVal x →
      CFootprint W g (Form.inputNames W Δ (.strList check (c :: cs) rVal)) x := by
    intro x hx
    dsimp only [rVal] at hx
    cases hx with
    | neuHead hh =>
      cases hh
      exact .ofSpelling ⟨`List.cons, fixed_mem_list_cons, hkm.list_cons.symm.trans hcoK.1⟩
    | neuSpine hm ha =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · cases ha with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Char, fixed_mem_char, hkm.char_.symm.trans hchK.1⟩
        | neuSpine hm' _ => cases hm'
      · rcases hChOr with rfl | ⟨_, rfl⟩
        · cases ha with
          | neuHead hh => cases hh; exact .ofSpelling ⟨`Char.ofNat, fixed_mem_char_of_nat, hkm.char_of_nat.symm.trans hcnK.1⟩
          | neuSpine hm' hnat =>
            simp only [List.mem_singleton] at hm'; subst hm'; cases hnat
        · cases ha
      · exact (ihTail.1 x ha).of_sub (fun z hz => by
          rcases hz with hz | hz; exact .inl hz; cases hz)
  refine ⟨hfoot, ?_⟩
  intro L hL m Γ ρ hΓ hloc
  have hLtail : WorldAgreesC W g (Form.inputNames W Δ (.strList check cs Lval)) L :=
    hL.of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; cases hz)
  obtain ⟨hLvalB, hTailCheck, hTailLit⟩ := ihTail.2 L hLtail Γ ρ hΓ hloc
  have hChB : Ch.Below 0 := by
    rcases hChOr with rfl | ⟨_, rfl⟩
    · exact .neutral .const (fun a ha => by simp at ha; subst ha; exact .nat)
    · exact .nat
  have hrB : rVal.Below 0 :=
    .neutral .const (fun a ha => by
      simp at ha
      rcases ha with rfl | rfl | rfl
      · exact .neutral .const (fun _ h => by cases h)
      · exact hChB
      · exact hLvalB)
  refine ⟨hrB, ?_, ?_⟩
  · intro hck hsafe hps hLu hlocFull
    obtain ⟨tl, _, htlLit, htlRep, _⟩ := hTailCheck hck hsafe hps hLu hlocFull
    have hLvt : WorldAgreesC W g (Form.inputNames W Δ (.vtype .full rVal T)) L :=
      hL.mono (fun x hx => by
        rcases hx with hx | hx
        · exact .ofKey (.inl hx)
        · exact hfoot x hx)
    let ρ0 := ρ.restrictRigid 0
    have hLvalScoped0 : ∀ (cs' : List Char) (v' : CVal),
        Derives W Δ (.strList check cs' v') → ValScoped W L Γ ρ0 v' := by
      intro cs'
      induction cs' with
      | nil =>
        intro v' hdv
        generalize hf : Form.strList check List.nil v' = f at hdv
        cases hdv with
        | strNil _ _ _ _ _ hch' hni' hdApp' _ =>
          cases hf
          obtain ⟨_, _, rfl⟩ := hch'; obtain ⟨_, _, rfl⟩ := hni'
          rw [derives_apply_const_nonnat (fun _ h => by cases h) hdApp']
          exact valScoped_const_closed
            (fun u hu => by simp at hu; subst hu; exact ⟨.zero, LvlDenotes.zero⟩)
            (fun a ha => by
              simp at ha; subst ha
              exact valScoped_const_closed (fun _ h => by cases h) (fun _ h => by cases h))
        | _ => cases hf
      | cons c' cs' ihs =>
        intro v' hdv
        generalize hf : Form.strList check (c' :: cs') v' = f at hdv
        cases hdv with
        | strCons hdT' _ _ _ hch' hco' hcn' hd1' hd2' hd3' hd4' _ =>
          cases hf
          obtain ⟨_, _, rfl⟩ := hch'; obtain ⟨_, _, rfl⟩ := hco'; obtain ⟨_, _, rfl⟩ := hcn'
          rw [derives_apply_const_nonnat (fun _ h => by cases h) hd1'] at hd3'
          have hCh' := derives_apply_const_nat hd2'
          rw [derives_apply_const_cons hd3'] at hd4'
          rw [derives_apply_const_cons hd4']
          refine valScoped_const_closed
            (fun u hu => by simp at hu; subst hu; exact ⟨.zero, LvlDenotes.zero⟩) (fun a ha => ?_)
          simp at ha
          rcases ha with rfl | rfl | rfl
          · exact valScoped_const_closed (fun _ h => by cases h) (fun _ h => by cases h)
          · rcases hCh' with rfl | ⟨_, rfl⟩
            · exact valScoped_const_closed (fun _ h => by cases h)
                (fun b hb => by simp at hb; subst hb; exact .nat)
            · exact .nat
          · exact ihs _ hdT'
        | _ => cases hf
    have hChSc0 : ValScoped W L Γ ρ0 Ch := by
      rcases hChOr with rfl | ⟨_, rfl⟩
      · exact valScoped_const_closed (fun _ h => by cases h)
          (fun b hb => by simp at hb; subst hb; exact .nat)
      · exact .nat
    have hsc0 : ValScoped W L Γ ρ0 rVal :=
      valScoped_const_closed
        (fun u hu => by simp at hu; subst hu; exact ⟨.zero, LvlDenotes.zero⟩)
        (fun a ha => by
          simp at ha
          rcases ha with rfl | rfl | rfl
          · exact valScoped_const_closed (fun _ h => by cases h) (fun _ h => by cases h)
          · exact hChSc0
          · exact hLvalScoped0 cs a hdTail)
    obtain ⟨_, r', T', hr'Rep0, _, hr'Ty⟩ :=
      (ihVT hck).2 hsafe L hLvt hps hLu 0 Γ ρ0 hΓ (RigidDomBelow.restrict (β := ρ.rigid) (k := 0)) (hlocFull.restrictRigid (k := 0)) hrB hsc0
    have hr'Rep : RepC W L Γ ρ rVal r' := repC_below_zero_any_rigid (ρ₁ := ρ0) (ρ₂ := ρ) rfl hrB hr'Rep0
    dsimp only [rVal] at hr'Rep
    cases hr'Rep with
    | @neutral _ _ _ a' hhRep hlen haRep =>
      cases a' with | nil => simp at hlen | cons ch' ar1 =>
      cases ar1 with | nil => simp at hlen | cons chArg' ar2 =>
      cases ar2 with | nil => simp at hlen | cons l' ar3 =>
      cases ar3 with | cons _ _ => simp at hlen | nil =>
      have hchRep := haRep 0 (by simp)
      have hChRep := haRep 1 (by simp)
      have hLRep := haRep 2 (by simp)
      cases hhRep with | @const _ _ _ _ _ _ co_t hresCo hcoCo hlsCo hdenCo =>
        cases hlsCo with | cons hlv0 hlsNil =>
          cases hlsNil
          have hlv0Eq : _ = Level.zero := LvlDenotes.unique L.hnodup hlv0 LvlDenotes.zero
          subst hlv0Eq
          cases hchRep with | @neutral _ _ _ ca' hchH hlenCh _ =>
            cases ca' with | cons _ _ => simp at hlenCh | nil =>
            cases hchH with | @const _ _ _ _ _ _ ch_t hresCh hcoCh hlsCh hdenCh =>
              cases hlsCh
              obtain ⟨dCo, hdCo, hdsCo⟩ := hL.resolveSafe co _ hresCo
              obtain ⟨occCo', hresCo', hsupCo⟩ :=
                resolve_known_safe hL fixed_mem_list_cons hL.knownMatch.list_cons hcoK.1 hdCo hdsCo
              rw [hresCo] at hresCo'; cases hresCo'
              obtain ⟨dCh, hdCh, hdsCh⟩ := hL.resolveSafe ch _ hresCh
              obtain ⟨occCh', hresCh', hsupCh⟩ :=
                resolve_known_safe hL fixed_mem_char hL.knownMatch.char_ hchK.1 hdCh hdsCh
              rw [hresCh] at hresCh'; cases hresCh'
              have hLvalEq := strList_repC_unique hdTail hLRep htlRep
              subst hLvalEq
              have hlitCo : litC L.E L.B (ℓ := L.ps.length) `List.cons (Level.zero :: List.nil) = some co_t := by
                simp [litC, hsupCo, hcoCo, hdenCo]
              have hlitCh : litC L.E L.B (ℓ := L.ps.length) `Char List.nil = some ch_t := by
                simp [litC, hsupCh, hcoCh, hdenCh]
              rcases hChOr with rfl | ⟨hsuccEq, rfl⟩
              · cases hChRep with | @neutral _ _ _ na' hcnH hlenCn hcnA =>
                  cases na' with | nil => simp at hlenCn | cons nat' nar =>
                  cases nar with | cons _ _ => simp at hlenCn | nil =>
                  have hnatRep := hcnA 0 (by simp)
                  cases hnatRep with | @nat _ nat_t hnatLit =>
                    cases hcnH with | @const _ _ _ _ _ _ cn_t hresCn hcoCn hlsCn hdenCn =>
                      cases hlsCn
                      obtain ⟨dCn, hdCn, hdsCn⟩ := hL.resolveSafe cn _ hresCn
                      obtain ⟨occCn', hresCn', hsupCn⟩ :=
                        resolve_known_safe hL fixed_mem_char_of_nat hL.knownMatch.char_of_nat hcnK.1 hdCn hdsCn
                      rw [hresCn] at hresCn'; cases hresCn'
                      have hlitCn : litC L.E L.B (ℓ := L.ps.length) `Char.ofNat List.nil = some cn_t := by
                        simp [litC, hsupCn, hcoCn, hdenCn]
                      have hlitAll : litL L.E L.B (ℓ := L.ps.length) (c :: cs) =
                          some (.app (.app (.app co_t ch_t) (.app cn_t nat_t)) tl) := by
                        simp [litL, hlitCo, hlitCh, hlitCn, hnatLit, htlLit]
                      refine ⟨_, T', hlitAll, ?_, ?_⟩
                      · simpa [Expr.wkClosed] using
                          repC_neutral_three
                            (CHeadRep.const hresCo hcoCo (List.Forall₂.cons LvlDenotes.zero .nil) hdenCo)
                            (repC_neutral_nil (CHeadRep.const hresCh hcoCh .nil hdenCh))
                            (repC_neutral_one (CHeadRep.const hresCn hcoCn .nil hdenCn) (RepC.nat hnatLit))
                            htlRep
                      · simpa [applyArgs, Expr.wkClosed] using hr'Ty
              · cases hChRep with | nat hsuccLit =>
                  unfold litN at hsuccLit
                  cases hsL : litC L.E L.B (ℓ := L.ps.length) `Nat.succ List.nil with
                  | none => simp [hsL] at hsuccLit
                  | some s_ =>
                    simp only [hsL, Bind.bind, Option.bind] at hsuccLit
                    cases hnL : litN L.E L.B (ℓ := L.ps.length) c.toNat with
                    | none => simp [hnL] at hsuccLit
                    | some n_ =>
                      simp only [hnL, Pure.pure, Option.some.injEq] at hsuccLit
                      subst hsuccLit
                      have hsupCnEq : L.B.support `Char.ofNat = L.B.support `Nat.succ := by
                        have h1 := hL.spellingsAgree `Nat.succ fixed_mem_nat_succ
                        have h2 := hL.spellingsAgree `Char.ofNat fixed_mem_char_of_nat
                        rw [← hL.knownMatch.nat_succ, hsuccEq] at h1
                        rw [← hL.knownMatch.char_of_nat, hcnK.1] at h2
                        dsimp only at h1 h2
                        cases hd : W.decl cn with
                        | none => rw [hd] at h1 h2; rw [h1, h2]
                        | some d =>
                          rw [hd] at h1 h2
                          by_cases hs : d.unsafe_ = false ∧ d.partial_ = false
                          · simp only [hs, and_self, ↓reduceIte] at h1 h2
                            obtain ⟨o1, hr1, hs1⟩ := h1
                            obtain ⟨o2, hr2, hs2⟩ := h2
                            rw [hr1] at hr2; cases hr2; rw [hs1, hs2]
                          · simp only [hs, ↓reduceIte] at h1 h2; rw [h1, h2]
                      have hlitCn : litC L.E L.B (ℓ := L.ps.length) `Char.ofNat List.nil = some s_ := by
                        unfold litC at hsL ⊢; rwa [hsupCnEq]
                      have hlitAll : litL L.E L.B (ℓ := L.ps.length) (c :: cs) =
                          some (.app (.app (.app co_t ch_t) (.app s_ n_)) tl) := by
                        simp [litL, hlitCo, hlitCh, hlitCn, hnL, htlLit]
                      refine ⟨_, T', hlitAll, ?_, ?_⟩
                      · simpa [Expr.wkClosed] using
                          repC_neutral_three
                            (CHeadRep.const hresCo hcoCo (List.Forall₂.cons LvlDenotes.zero .nil) hdenCo)
                            (repC_neutral_nil (CHeadRep.const hresCh hcoCh .nil hdenCh))
                            (RepC.nat (k := c.toNat + 1) (t := .app s_ n_) (by simp [litN, hsL, hnL]))
                            htlRep
                      · simpa [applyArgs, Expr.wkClosed] using hr'Ty
  · exact strCons_lit hL hchK hcoK hcnK hChOr hTailLit

/-! ### 4. `strCtor` -/

theorem sound_strCtor {W : World} {g : GenContextC} {Δ : Ctx}
    {e ol : Std.U32} {s : String} {Lval olC r : CVal}
    (hkm : GenKnownMatch W g)
    (hnd : W.node e = some (.Str s))
    (ihList : SoundnessMotive W g Δ (.strList false s.toList Lval))
    (hwrap : W.StringWrapper ol)
    (holN : W.Named ol List.nil olC)
    (ihApp : SoundnessMotive W g Δ (.apply olC Lval r)) :
    SoundnessMotive W g Δ (.strCtor (.str e) r) := by
  obtain ⟨clsOl, _, rfl⟩ := holN
  have hfoot_app : ∀ x, Form.inputNames W Δ (.apply (.neutral (.const ol List.nil clsOl) List.nil) Lval r) x →
      CFootprint W g (Form.inputNames W Δ (.strCtor (.str e) r)) x := fun x hx => by
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · cases hx with
      | neuHead hh => cases hh; exact .ofSpelling ⟨`String.ofList, fixed_mem_string_of_list, hkm.string_of_list.symm.trans hwrap.1⟩
      | neuSpine hm _ => cases hm
    · exact (ihList.1 x hx).of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; cases hz)
  refine ⟨fun x hx => (ihApp.1 x hx).mono hfoot_app, ?_⟩
  intro L hL dep m Γ ρ s' hΓ _ hloc hsRep hTy
  cases hsRep with
  | str hndL hlitS =>
    rw [hnd] at hndL; cases hndL
    unfold litS at hlitS
    cases hofL : litC L.E L.B (ℓ := L.ps.length) `String.ofList List.nil with
    | none => simp [hofL] at hlitS
    | some ofL_ =>
      simp only [hofL, Bind.bind, Option.bind] at hlitS
      cases hlL : litL L.E L.B (ℓ := L.ps.length) s.toList with
      | none => simp [hlL] at hlitS
      | some l_ =>
        simp only [hlL, Pure.pure, Option.some.injEq] at hlitS
        subst hlitS
        unfold litC at hofL
        cases hsupOl : L.B.support `String.ofList with
        | none => simp [hsupOl] at hofL
        | some occOl =>
          simp only [hsupOl, Bind.bind, Option.bind] at hofL
          cases hcoOl : L.B.coord occOl with
          | none => simp [hcoOl] at hofL
          | some rcOl =>
            simp only [hcoOl] at hofL
            have hresOl := resolve_of_support hL fixed_mem_string_of_list hL.knownMatch.string_of_list hwrap.1 hsupOl
            have hLlist : WorldAgreesC W g (Form.inputNames W Δ (.strList false s.toList Lval)) L :=
              hL.of_sub (fun z hz => by rcases hz with hz | hz; exact .inl hz; cases hz)
            have hLapp : WorldAgreesC W g
                (Form.inputNames W Δ (.apply (.neutral (.const ol List.nil clsOl) List.nil) Lval r)) L :=
              hL.mono hfoot_app
            have holB0 : (CVal.neutral (.const ol List.nil clsOl) List.nil).Below 0 :=
              .neutral .const (fun _ h => by cases h)
            let ρ0 := ρ.restrictRigid 0
            have hloc0 : LocalsPartialOK W L Γ ρ0 Δ.locals := hloc.restrictRigid (k := 0)
            have holRep0 : RepC W L Γ ρ0 (.neutral (.const ol List.nil clsOl) List.nil) ofL_.wkClosed :=
              repC_neutral_nil (.const hresOl hcoOl .nil hofL)
            obtain ⟨hLvalB, _, hLlit0⟩ := ihList.2 L hLlist Γ ρ0 hΓ hloc0
            have hLRep0 : RepC W L Γ ρ0 Lval l_.wkClosed := hLlit0 l_ hlL
            have hTy' : ∃ T, L.E[Γ] ⊢ .app ofL_.wkClosed l_.wkClosed : T := by
              simpa [Expr.wkClosed] using hTy
            obtain ⟨hrB0, r', hr'Rep0, hr'Eq⟩ :=
              ihApp.2 L hLapp 0 Γ ρ0 ofL_.wkClosed l_.wkClosed
                hΓ (RigidDomBelow.restrict (β := ρ.rigid) (k := 0)) hloc0 holB0 hLvalB holRep0 hLRep0 hTy'
            have hr'Rep : RepC W L Γ ρ r r' := repC_below_zero_any_rigid (ρ₁ := ρ0) (ρ₂ := ρ) rfl hrB0 hr'Rep0
            refine ⟨hrB0, r', hr'Rep, fun T hT => ?_⟩
            simpa [Expr.wkClosed] using hr'Eq T (by simpa [Expr.wkClosed] using hT)

/-! ### 5. `asNatLit`, `asNatZero`, `asNatSucc` -/

theorem sound_asNatLit {W : World} {g : GenContextC} {Δ : Ctx} {v : CVal} {k : Nat}
    (ihWhnf : SoundnessMotive W g Δ (.whnf v (.nat k))) :
    SoundnessMotive W g Δ (.asNat v k) := by
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep hTy
  obtain ⟨_, r', hr'Rep, hr'Eq⟩ := ihWhnf.2 L hL dep Γ ρ e hΓ hρ hloc hvB heRep hTy
  cases hr'Rep with
  | nat hlit =>
    exact ⟨_, hlit, hr'Eq⟩

theorem sound_asNatZero {W : World} {g : GenContextC} {Δ : Ctx}
    {v : CVal} {z : Std.U32} {us : List Lvl} {c : nbe.Class}
    (ihWhnf : SoundnessMotive W g Δ (.whnf v (.neutral (.const z us c) List.nil)))
    (hz : W.ReservedSafe W.known.nat_zero z) :
    SoundnessMotive W g Δ (.asNat v 0) := by
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep hTy
  obtain ⟨_, r', hr'Rep, hr'Eq⟩ := ihWhnf.2 L hL dep Γ ρ e hΓ hρ hloc hvB heRep hTy
  cases hr'Rep with
  | @neutral _ _ _ a' hhRep hlen _ =>
    cases a' with | cons _ _ => simp at hlen | nil =>
    cases hhRep with | @const _ _ _ _ rc _ z_t hres hco _ hden =>
      obtain ⟨d, hd, hdsafe⟩ := hz.2
      obtain ⟨occ', hres', hsup⟩ :=
        resolve_known_safe hL fixed_mem_nat_zero hL.knownMatch.nat_zero hz.1 hd hdsafe
      rw [hres] at hres'; cases hres'
      have hg : g.resolve `Nat.zero = some z := hL.knownMatch.nat_zero.symm.trans hz.1
      obtain ⟨z₀, hz₀⟩ := hL.reservedBuiltins.2.1 z d hg hd hdsafe
      let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
      have hzL : litC L.E L.B (ℓ := L.ps.length) `Nat.zero List.nil = some (z₀{ls0}) := by
        simpa using litC_instL ls0 hz₀
      have hden0 : denoteCoord L.E L.B rc List.nil = some (z₀{ls0}) := by
        simpa [litC, hsup, hco] using hzL
      have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hden hden0
      subst hlsNil
      rw [hden] at hden0
      have htEq : z_t = z₀{ls0} := Option.some.inj hden0
      have hlit0 : litN L.E L.B (ℓ := L.ps.length) 0 = some z_t := by
        simpa [litN, htEq] using hzL
      exact ⟨z_t, hlit0, by simpa [applyArgs] using hr'Eq⟩

theorem sound_asNatSucc {W : World} {g : GenContextC} {Δ : Ctx}
    {v a : CVal} {s : Std.U32} {us : List Lvl} {c : nbe.Class} {k : Nat}
    (ihWhnf : SoundnessMotive W g Δ (.whnf v (.neutral (.const s us c) (a :: List.nil))))
    (hs : W.ReservedSafe W.known.nat_succ s)
    (ihAsNat : SoundnessMotive W g Δ (.asNat a k)) :
    SoundnessMotive W g Δ (.asNat v (k + 1)) := by
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  obtain ⟨hneuB, r', hr'Rep, hr'Eq⟩ := ihWhnf.2 L hL dep Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  have hneuTy := (hr'Eq T₀ hT₀).right
  have haB : a.Below dep := by
    cases hneuB with | neutral _ h => exact h a (by simp)
  have hfoot_a : ∀ x, Form.inputNames W Δ (.asNat a k) x →
      CFootprint W g (Form.inputNames W Δ (.asNat v (k + 1))) x := fun x hx => by
    rcases hx with hx | hx
    · exact .ofKey (.inl hx)
    · exact ihWhnf.1 x (.neuSpine (by simp) hx)
  have hLa : WorldAgreesC W g (Form.inputNames W Δ (.asNat a k)) L := hL.mono hfoot_a
  cases hr'Rep with
  | @neutral _ _ _ a' hhRep hlen hargsRep =>
    cases a' with | nil => simp at hlen | cons arg' ar =>
    cases ar with | cons _ _ => simp at hlen | nil =>
    have haRep := hargsRep 0 (by simp)
    cases hhRep with | @const _ _ _ _ rc _ s_t hres hco _ hden =>
      obtain ⟨d, hd, hdsafe⟩ := hs.2
      obtain ⟨occ', hres', hsup⟩ :=
        resolve_known_safe hL fixed_mem_nat_succ hL.knownMatch.nat_succ hs.1 hd hdsafe
      rw [hres] at hres'; cases hres'
      have hg : g.resolve `Nat.succ = some s := hL.knownMatch.nat_succ.symm.trans hs.1
      obtain ⟨s₀, hs₀⟩ := hL.reservedBuiltins.2.2.1 s d hg hd hdsafe
      let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
      have hsL : litC L.E L.B (ℓ := L.ps.length) `Nat.succ List.nil = some (s₀{ls0}) := by
        simpa using litC_instL ls0 hs₀
      have hden0 : denoteCoord L.E L.B rc List.nil = some (s₀{ls0}) := by
        simpa [litC, hsup, hco] using hsL
      have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hden hden0
      subst hlsNil
      rw [hden] at hden0
      have htEq : s_t = s₀{ls0} := Option.some.inj hden0
      have hAppTy : L.E[Γ] ⊢ .app s_t.wkClosed arg' : T₀ := by simpa [applyArgs] using hneuTy
      obtain ⟨D, B, hfunTy, haTy, _⟩ := Defeq.app_inv hAppTy
      obtain ⟨ak, hlitK, haEq⟩ := ihAsNat L hLa dep Γ ρ arg' hΓ hρ hloc haB haRep ⟨D, haTy⟩
      have haEqD := haEq D haTy
      have hlitSucc : litN L.E L.B (ℓ := L.ps.length) (k + 1) = some (.app s_t ak) := by
        unfold litN
        simp only [hsL, ← htEq, hlitK, Bind.bind, Option.bind, Pure.pure]
      refine ⟨.app s_t ak, hlitSucc, fun T hT => ?_⟩
      have hstep1 := hr'Eq T hT
      have hAppT : L.E[Γ] ⊢ .app s_t.wkClosed arg' : T := by simpa [applyArgs] using hstep1.right
      have hAppCongr := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hfunTy.left haEqD) hAppT
      simpa [Expr.wkClosed] using hstep1.trans hAppCongr

/-! ### 6. `stepLocal`, `stepProj`, `stepNative` -/

theorem sound_stepLocal {W : World} {g : GenContextC} {Δ : Ctx}
    {lid i : Nat} {ty : CVal} {value : Std.U32} {args : List CVal} {h r : CVal}
    (ihEval : SoundnessMotive W g Δ (.eval CEnv.empty value h))
    (ihSpine : SoundnessMotive W g Δ (.applySpine h args r))
    (hΔloc : Δ.locals lid = some ⟨i, ty, some value⟩) :
    SoundnessMotive W g Δ (.step (.neutral (.loc lid i ty (some value)) args) r) := by
  have hfoot_ev : ∀ x, CValNames W.node h x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.loc lid i ty (some value)) args) r)) x := by
    intro x hx
    refine (ihEval.1 x hx).of_sub (fun z hz => ?_)
    rcases hz with hz | hz | hz
    · exact .inl hz
    · cases hz with | cell hget _ => simp at hget
    · exact .inl ⟨lid, ⟨i, ty, some value⟩, hΔloc, .inr ⟨value, rfl, hz⟩⟩
  have hfoot_sp : ∀ x, Form.inputNames W Δ (.applySpine h args r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.loc lid i ty (some value)) args) r)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact hfoot_ev x hx
    · obtain ⟨a, haM, haN⟩ := hx
      exact .ofKey (.inr (.neuSpine haM haN))
  refine ⟨fun x hx => (ihSpine.1 x hx).mono hfoot_sp, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral _ hargsB =>
    cases heRep with
    | @neutral _ _ h' args' hhRep hlen hargsRep =>
      cases hhRep with
      | loc hγ _ _ =>
        obtain ⟨_, _, hvalInfo⟩ := hloc lid ⟨i, ty, some value⟩ h' hΔloc hγ
        obtain ⟨hAvoids, k, mv, Ξ, φ, sub, v', Tv, hET, hfm, hden, hpt, hxeq⟩ := hvalInfo value rfl
        have hLeval : WorldAgreesC W g (Form.inputNames W Δ (.eval CEnv.empty value h)) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz | hz
            · exact .inl hz
            · cases hz with | cell hget _ => simp at hget
            · exact .inl ⟨lid, ⟨i, ty, some value⟩, hΔloc, .inr ⟨value, rfl, hz⟩⟩)
        have hLsp : WorldAgreesC W g (Form.inputNames W Δ (.applySpine h args r)) L :=
          hL.mono hfoot_sp
        have hσEmpty : CEnvRepOn W L Γ ρ CEnv.empty L.ps L.hnodup k Level.param sub
            (fun j => ¬ Avoids W value j) :=
          ⟨SubstDenotesC.id, hET,
            fun _ _ hj => by simp [CEnv.empty, CEnv.cell, CEnv.cells] at hj,
            fun j _ hnav => absurd (hAvoids j) hnav⟩
        have hσB : CEnv.empty.Below dep :=
          .mk (fun _ hm => by cases hm)
        have hv'Ty : L.E[Γ] ⊢ (v'{Level.param (ℓ := L.ps.length)}).subst sub : Tv := by
          simpa [Expr.instL_param] using hxeq.right
        obtain ⟨hhB, h₁', hh₁Rep, hv_h₁⟩ :=
          ihEval.2 L hLeval dep Γ ρ L.ps L.hnodup k Ξ φ Level.param sub v'
            hΓ hρ hloc hσB hfm hσEmpty hden hpt ⟨Tv, hv'Ty⟩
        have hx_h₁ : L.E[Γ] ⊢ h' ≡ h₁' : Tv :=
          hxeq.trans (by simpa [Expr.instL_param] using hv_h₁ Tv hv'Ty)
        have hAppHeadEq := Defeq.applyArgs_head_congr L.hE hΓ hx_h₁ hT₀
        have hfa : List.Forall₂ (RepC W L Γ ρ) args args' := by
          rw [List.forall₂_iff_get]
          exact ⟨hlen, fun q hq1 _ => hargsRep q hq1⟩
        obtain ⟨hrB, r', hr'Rep, hr'Eq⟩ :=
          ihSpine.2 L hLsp dep Γ ρ h₁' args' hΓ hρ hloc hhB hargsB hh₁Rep hfa ⟨T₀, hAppHeadEq.right⟩
        refine ⟨hrB, r', hr'Rep, fun T hT => ?_⟩
        have hHeadT := Defeq.applyArgs_head_congr L.hE hΓ hx_h₁ hT
        exact hHeadT.trans (hr'Eq T hHeadT.right)

theorem sound_stepLet {W : World} {g : GenContextC} {Δ : Ctx}
    {v tv : CVal} {args : List CVal} {r : CVal}
    (ihSpine : SoundnessMotive W g Δ (.applySpine v args r)) :
    SoundnessMotive W g Δ (.step (.neutral (.letVal v tv) args) r) := by
  have hfoot_sp : ∀ x, Form.inputNames W Δ (.applySpine v args r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.letVal v tv) args) r)) x := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact .ofKey (.inl hx)
    · exact .ofKey (.inr (.neuHead (.letVal hx)))
    · obtain ⟨a, haM, haN⟩ := hx
      exact .ofKey (.inr (.neuSpine haM haN))
  refine ⟨fun x hx => (ihSpine.1 x hx).mono hfoot_sp, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep hty
  cases hvB with
  | neutral hhB hargsB =>
    cases hhB with
    | letVal hvB' _ =>
      cases heRep with
      | @neutral _ _ h' args' hhRep hlen hargsRep =>
        cases hhRep with
        | letVal hvRep _ _ =>
          have hLsp : WorldAgreesC W g (Form.inputNames W Δ (.applySpine v args r)) L :=
            hL.mono hfoot_sp
          have hfa : List.Forall₂ (RepC W L Γ ρ) args args' := by
            rw [List.forall₂_iff_get]
            exact ⟨hlen, fun q hq1 _ => hargsRep q hq1⟩
          exact ihSpine.2 L hLsp dep Γ ρ h' args' hΓ hρ hloc hvB' hargsB hvRep hfa hty

theorem sound_stepProj {W : World} {g : GenContextC} {Δ : Ctx}
    {owner : Std.U32} {field : Nat} {recv recv' gval r : CVal} {args : List CVal}
    (ihWhnf : SoundnessMotive W g Δ (.whnf recv recv'))
    (ihProj : SoundnessMotive W g Δ (.project recv' owner field gval))
    (ihSpine : SoundnessMotive W g Δ (.applySpine gval args r)) :
    SoundnessMotive W g Δ (.step (.neutral (.proj owner field recv) args) r) := by
  have hfoot_wh : ∀ x, CValNames W.node recv' x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.proj owner field recv) args) r)) x :=
    fun x hx => (ihWhnf.1 x hx).of_sub (fun z hz => by
      rcases hz with hz | hz; exact .inl hz; exact .inr (.neuHead (.projRecv hz)))
  have hfoot_pr : ∀ x, Form.inputNames W Δ (.project recv' owner field gval) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.proj owner field recv) args) r)) x :=
    fun x hx => by
      rcases hx with hx | hx | rfl
      · exact .ofKey (.inl hx)
      · exact hfoot_wh x hx
      · exact .ofKey (.inr (.neuHead .projOwner))
  have hfoot_sp : ∀ x, Form.inputNames W Δ (.applySpine gval args r) x →
      CFootprint W g (Form.inputNames W Δ (.step (.neutral (.proj owner field recv) args) r)) x :=
    fun x hx => by
      rcases hx with hx | hx | hx
      · exact .ofKey (.inl hx)
      · exact (ihProj.1 x hx).mono hfoot_pr
      · obtain ⟨a, haM, haN⟩ := hx
        exact .ofKey (.inr (.neuSpine haM haN))
  refine ⟨fun x hx => (ihSpine.1 x hx).mono hfoot_sp, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral hhB hargsB =>
    cases hhB with | proj hrecvB =>
      cases heRep with
      | @neutral _ _ _ args' hhRep hlen hargsRep =>
        cases hhRep with
        | @proj ι η _ _ _ s' occ sSort cIdx hi ls₀ v₀ ps_raw fieldIdx dec
            hres hco hdec hc hlt hfi hsRep hsIndTy hSO hgp hpt =>
          have hLwh : WorldAgreesC W g (Form.inputNames W Δ (.whnf recv recv')) L :=
            hL.of_sub (fun z hz => by
              rcases hz with hz | hz; exact .inl hz; exact .inr (.neuHead (.projRecv hz)))
          have hLpr : WorldAgreesC W g (Form.inputNames W Δ (.project recv' owner field gval)) L :=
            hL.mono hfoot_pr
          have hLsp : WorldAgreesC W g (Form.inputNames W Δ (.applySpine gval args r)) L :=
            hL.mono hfoot_sp
          obtain ⟨Tp0, hTp0⟩ := applyArgs_head_typed hT₀
          obtain ⟨hpsTy, _⟩ := canonicalProjTerm_typing_inv L.hE hTp0
          obtain ⟨hrecv'B, s₂, hs₂Rep, hs_s₂⟩ :=
            ihWhnf.2 L hLwh dep Γ ρ s' hΓ hρ hloc hrecvB hsRep ⟨_, hsIndTy⟩
          have hs_s₂Ind := hs_s₂ _ hsIndTy
          let p₂ := Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort cIdx hi ls₀ v₀ ps_raw fieldIdx s₂
          have hp₂Rep : CHeadRep W L Γ ρ (.proj owner field recv') p₂ :=
            .proj hres hco hdec hc hlt hfi hs₂Rep hs_s₂Ind.right hSO hgp hpt
          have hcongr := hgp.congr L.hE hpsTy hs_s₂Ind
          obtain ⟨hgB, g', hg'Rep, hp₂g⟩ :=
            (ihProj.2 L hLpr dep Γ ρ hΓ hρ hloc hrecv'B).2 p₂ hp₂Rep ⟨_, hcongr.right⟩
          have hp_g := hcongr.trans (hp₂g _ hcongr.right)
          have hAppHeadEq := Defeq.applyArgs_head_congr L.hE hΓ hp_g hT₀
          have hfa : List.Forall₂ (RepC W L Γ ρ) args args' := by
            rw [List.forall₂_iff_get]
            exact ⟨hlen, fun q hq1 _ => hargsRep q hq1⟩
          obtain ⟨hrB, r', hr'Rep, hr'Eq⟩ :=
            ihSpine.2 L hLsp dep Γ ρ g' args' hΓ hρ hloc hgB hargsB hg'Rep hfa ⟨T₀, hAppHeadEq.right⟩
          refine ⟨hrB, r', hr'Rep, fun T hT => ?_⟩
          have hHeadT := Defeq.applyArgs_head_congr L.hE hΓ hp_g hT
          exact hHeadT.trans (hr'Eq T hHeadT.right)

theorem sound_stepNative {W : World} {g : GenContextC} {Δ : Ctx}
    {n : Std.U32} {us : List Lvl} {a b r : CVal} {op : native.Op} {x y : Nat}
    (hkm : GenKnownMatch W g)
    (hcls : W.ClassIs n .Definition)
    (hop : W.natOp n = some op)
    (hauth : W.authorized n)
    (ihA : SoundnessMotive W g Δ (.asNat a x))
    (ihB : SoundnessMotive W g Δ (.asNat b y))
    (hres : NativeResult W op x y r) :
    SoundnessMotive W g Δ (.step (.neutral (.const n us .Definition) (a :: b :: List.nil)) r) := by
  have hfoot : ∀ c, CValNames W.node r c →
      CFootprint W g (Form.inputNames W Δ
        (.step (.neutral (.const n us .Definition) (a :: b :: List.nil)) r)) c := by
    intro c hc
    cases op <;> simp only [NativeResult] at hres
    all_goals try (subst hres; cases hc)
    · split at hres
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.true, by decide, hkm.bool_true.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.false, by decide, hkm.bool_false.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
    · split at hres
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.true, by decide, hkm.bool_true.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
      · obtain ⟨bn, hbn, cls', _, rfl⟩ := hres
        cases hc with
        | neuHead hh => cases hh; exact .ofSpelling ⟨`Bool.false, by decide, hkm.bool_false.symm.trans hbn.1⟩
        | neuSpine hm _ => cases hm
  refine ⟨hfoot, ?_⟩
  intro L hL dep m Γ ρ e hΓ hρ hloc hvB heRep ⟨T₀, hT₀⟩
  cases hvB with
  | neutral _ hargsB =>
    have haB : a.Below dep := hargsB a (by simp)
    have hbB : b.Below dep := hargsB b (by simp)
    cases heRep with
    | @neutral _ _ _ args' hhRep hlen hargsRep =>
      cases args' with | nil => simp at hlen | cons a' ar1 =>
      cases ar1 with | nil => simp at hlen | cons b' ar2 =>
      cases ar2 with | cons _ _ => simp at hlen | nil =>
      have haRep := hargsRep 0 (by simp)
      have hbRep := hargsRep 1 (by simp)
      cases hhRep with | @const _ _ _ _ rc _ h_t hresN hcoN _ hdenN =>
        obtain ⟨h0, a0, b0, Tnat0, r0, hh0, ha0, hb0, hrNat, hrBool, hEq0⟩ :=
          hL.nativeSound n op x y r _ rc hcls hop hauth hres hresN hcoN
        let ls0 : Param 0 → Level L.ps.length := fun i => i.elim0
        have hhL : denoteCoord L.E L.B rc List.nil = some (h0{ls0}) := by
          simpa using denoteCoord_instL ls0 hh0
        have hlsNil : _ = List.nil := denoteCoord_eq_nil_of_nil hdenN hhL
        subst hlsNil
        rw [hdenN] at hhL
        have htEq : h_t = h0{ls0} := Option.some.inj hhL
        have haL : litN L.E L.B (ℓ := L.ps.length) x = some (a0{ls0}) := litN_instL ls0 ha0
        have hbL : litN L.E L.B (ℓ := L.ps.length) y = some (b0{ls0}) := litN_instL ls0 hb0
        have hApp2Ty : L.E[Γ] ⊢ .app (.app h_t.wkClosed a') b' : T₀ := by simpa [applyArgs] using hT₀
        obtain ⟨Db, Bb, hApp1Ty, hbTy, _⟩ := Defeq.app_inv hApp2Ty
        obtain ⟨Da, Ba, hhTy, haTy, _⟩ := Defeq.app_inv hApp1Ty
        have hLa : WorldAgreesC W g (Form.inputNames W Δ (.asNat a x)) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz; exact .inl hz; exact .inr (.neuSpine (by simp) hz))
        have hLb : WorldAgreesC W g (Form.inputNames W Δ (.asNat b y)) L :=
          hL.of_sub (fun z hz => by
            rcases hz with hz | hz; exact .inl hz; exact .inr (.neuSpine (by simp) hz))
        obtain ⟨ax, haxLit, haEq⟩ := ihA L hLa dep Γ ρ a' hΓ hρ hloc haB haRep ⟨Da, haTy⟩
        obtain ⟨by_, hbyLit, hbEq⟩ := ihB L hLb dep Γ ρ b' hΓ hρ hloc hbB hbRep ⟨Db, hbTy⟩
        rw [haL] at haxLit; have haxEq : a0{ls0} = ax := Option.some.inj haxLit; subst haxEq
        rw [hbL] at hbyLit; have hbyEq : b0{ls0} = by_ := Option.some.inj hbyLit; subst hbyEq
        have haEqDa := haEq Da haTy
        have hbEqDb := hbEq Db hbTy
        have hStep1 := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hhTy.left haEqDa) hApp1Ty
        have hEqΓ : L.E[Γ] ⊢ .app (.app (h0{ls0}).wkClosed (a0{ls0}).wkClosed) (b0{ls0}).wkClosed ≡
            (r0{ls0}).wkClosed : (Tnat0{ls0}).wkClosed := by
          have h1 := Defeq.wkClosed_defeq (Γ := Γ) hΓ (hEq0.instLevel ls0)
          simpa [Expr.instL_app, Expr.wkClosed] using h1
        have hrB : r.Below dep := by
          cases op <;> simp only [NativeResult] at hres
          all_goals try (subst hres; exact .nat)
          · split at hres
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
          · split at hres
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
            · obtain ⟨_, _, _, _, rfl⟩ := hres; exact .neutral .const (fun _ h => by cases h)
        have hrRep : RepC W L Γ ρ r (r0{ls0}).wkClosed := by
          cases op <;> simp only [NativeResult] at hres
          all_goals try (subst hres; exact RepC.nat (litN_instL ls0 (hrNat _ rfl)))
          · split at hres
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
          · split at hres
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
            · obtain ⟨bn, _, cls', _, rfl⟩ := hres
              obtain ⟨bocc, brc, hbRes, hbCo, hbDen⟩ := hrBool bn cls' rfl
              have hbDenL : denoteCoord L.E L.B brc List.nil = some (r0{ls0}) := by
                simpa using denoteCoord_instL ls0 hbDen
              exact repC_neutral_nil (.const hbRes hbCo .nil hbDenL)
        refine ⟨hrB, (r0{ls0}).wkClosed, hrRep, fun T hT => ?_⟩
        have hApp2T : L.E[Γ] ⊢ .app (.app h_t.wkClosed a') b' : T := by simpa [applyArgs] using hT
        have hAppCongr := Defeq.retype L.hE hΓ (Defeq.app_typed_congr hStep1 hbEqDb) hApp2T
        rw [htEq] at hAppCongr
        have hEqT := Defeq.retype L.hE hΓ hEqΓ hAppCongr.right
        simpa [applyArgs, htEq] using hAppCongr.trans hEqT

end Layered.Nbe.Sound

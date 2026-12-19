import Layered.Check.RecursorRow
import Layered.Check.RecursorMinor
import Model.ProofParts

/-!
# Recursor Rows Read From the Recursor Declarations

A generated recursor row's type follows from the recursor declarations' certificates: it reads over the recursor's universe parameters as a type convertible to the public recursor head at the generic
levels (`recrRow_build`), and every level instance follows by instantiating the levels.

Every family former's type is read as a literal Π chain over the parameters and indices (`hLit`, the premise
`FormersLiteral` of the typed admission). The minor premise group enters as `MinorsOblig`, which holds without
constructors (`minors_nil`); for blocks with constructors it is an open premise of the admission (`RecrCtorOblig`),
together with the computation rules. The minor premise readings of `RecursorMinor`, which are to discharge it, cover
recursive fields with an empty argument telescope only.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord arenaCell UnivDenotes listToFinFun publicRecrTele publicPrimaryCaseBinders publicAuxCaseBinders
    recrHeadSpecWithPerm termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv)

namespace Layered.Check

/-- The recursor's levels at its own universe parameters: the elimination level first unless the block eliminates
only into `Prop`. -/
def recLsGen {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (dec : IndBlockDecor E η) {n : Nat}
    (hpsLen : n = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)) : Fin ι.nlevels → Level n := fun j =>
  if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
  else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩

/-- The recursor's elimination level at its own universe parameters. -/
def recLGen {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (dec : IndBlockDecor E η) {n : Nat}
    (hpsLen : n = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)) : Level n :=
  if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩

/-- **Every level instance of a recursor head.** A recursor head well formed at the recursor's own levels, whose type
is convertible to `ty₀`, is well formed at every level list and its type convertible to `ty₀` there. -/
theorem recr_allLevels {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)} (s : ι.SortIdx)
    (dec : IndBlockDecor E η) {n : Nat} (hpsLen : n = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    {ty₀ : Expr ζ n 0}
    (hwf : E[(recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).tele] ⊢ ok ∧
      E[(recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).tele] ⊢
        (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).body :
        (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).ret)
    (hTE : E[.nil] ⊢ (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).type ≡ ty₀ typ) :
    ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = n),
      let lsFun : Param n → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      let lsI : Fin ι.nlevels → Level ℓ := fun j =>
        if hop : dec.onlyProp then ls[j.val]'(by have := j.isLt; simp [hop] at hpsLen; omega)
        else ls[j.val + 1]'(by have := j.isLt; simp [hop] at hpsLen; omega)
      let l : Level ℓ :=
        if hop : dec.onlyProp then .zero else ls[0]'(by simp [hop] at hpsLen; omega)
      let H := recrHeadSpecWithPerm E η s lsI l dec
      (E[H.tele] ⊢ ok) ∧ (E[H.tele] ⊢ H.body : H.ret) ∧ (E[.nil] ⊢ H.type ≡ ty₀{lsFun} typ) := by
  intro ℓ ls hlen lsFun lsI l H
  have key : H = (recrHeadSpecWithPerm E η s (recLsGen dec hpsLen) (recLGen dec hpsLen) dec).instL lsFun := by
    rw [recrHeadSpecWithPerm_instL]
    change recrHeadSpecWithPerm E η s lsI l dec = _
    congr 1
    · funext j
      by_cases hop : dec.onlyProp <;> simp [lsI, recLsGen, hop, lsFun]
    · by_cases hop : dec.onlyProp <;> simp [l, recLGen, hop, lsFun]
  rw [key]
  refine ⟨CtxWF.instLevel lsFun hwf.1, Defeq.instLevel lsFun hwf.2, ?_⟩
  rw [HeadSpec.type_instL]
  exact TypeEqR.instLevel lsFun hTE


/-- A recursor row type's facts: the row type reads as a closed type, and at every level instance the public recursor
head is well formed with its type convertible to the instantiated reading. -/
def RecrTypeFacts (L : LogicalWorld) {ι : IndSig} (η : Head L.ζ (.inductive ι)) (s : Fin ι.nsorts)
    (dec : IndBlockDecor L.E η) (hpsLen : L.ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (e : U32) : Prop :=
  ∃ (ty₀ : Expr L.ζ L.ps.length 0) (u : Level L.ps.length),
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e ty₀ ∧
    ExprProjTeleOK L.E L.B L.nodes e ty₀ ∧ (L.E[.nil] ⊢ ty₀ : .sort u) ∧
    ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = L.ps.length),
      let lsFun : Param L.ps.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      let lsI : Fin ι.nlevels → Level ℓ := fun j =>
        if hop : dec.onlyProp then ls[j.val]'(by have := j.isLt; simp [hop] at hpsLen; omega)
        else ls[j.val + 1]'(by have := j.isLt; simp [hop] at hpsLen; omega)
      let l : Level ℓ :=
        if hop : dec.onlyProp then .zero else ls[0]'(by simp [hop] at hpsLen; omega)
      let H := recrHeadSpecWithPerm L.E η (.inl s) lsI l dec
      (L.E[H.tele] ⊢ ok) ∧ (L.E[H.tele] ⊢ H.body : H.ret) ∧ (L.E[.nil] ⊢ H.type ≡ ty₀{lsFun} typ)

/-- **A recursor row's type, at every level instance.** From the recursor declarations' certificates, the families'
facts at the recursor's own levels, and the minor premise group, the row of family `s` reads as a closed type, convertible
at every level instance to the public recursor head's type, whose telescope is well formed and body well typed. -/
theorem recrRowType_core {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} (h0 : ι.nnested = 0) (s : Fin ι.nsorts)
    (dec : IndBlockDecor L.E η) (hpsLen : L.ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hAllow : (L.E.get η).block.RecAllowed (recLsGen dec hpsLen) (recLGen dec hpsLen))
    (hsrc : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)),
      L.E[(L.E.get η).block.params{recLsGen dec hpsLen} ++ (dec.srcFields (.inl s₀) c){recLsGen dec hpsLen}] ⊢ ok)
    (hmatch : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)), (dec.ctorPerm (.inl s₀) c).TeleMatch
      ((((L.E.get η).block.ctors s₀ c).fieldTele (L.E.get η).block η (recLsGen dec hpsLen) .var).castEnd
        (Nat.add_assoc ..))
      ((dec.srcFields (.inl s₀) c){recLsGen dec hpsLen}))
    (pqs : List (U32 × RawTerm)) (hlenP : pqs.length = ι.nparams)
    (hlocP : ∀ q ∈ pqs, ∃ a, RawTermDenotes L.nodes a q.2)
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (hIs : Is.length = ι.nsorts)
    (tys : Fin ι.nsorts → U32) {us : List U32} {elim : U32}
    (hfam : ∀ t : Fin ι.nsorts,
      FamilyRowFacts L gs η (recLsGen dec hpsLen) pqs us elim t (tys t) (Is[t.val]'(by omega)))
    {W0 : World} {T0 : LocalTable} {Δ0 : Ctx} {e0 : U32} (h0s : 0 < ι.nsorts)
    (hpeel0 : PiPeel W0 T0 Δ0 L.nodes gs (tys ⟨0, h0s⟩) pqs e0)
    {lsL : List (Level L.ps.length)} (hus : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us lsL)
    (hlsF : listToFinFun lsL ι.nlevels = some (recLsGen dec hpsLen))
    (hu : UnivDenotes L.srcLevels L.ps L.hnodup elim (recLGen dec hpsLen))
    (Miv : List (U32 × RawTerm))
    (hndAll : ((pqs ++ Is.map (·.2.2) ++ Miv ++ (Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)).1 ++
      [(Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)).2.1]).map (·.1)).Nodup)
    (hMinors : ∀ (c2 : List U32) (_ : c2 = ((Is.map (·.2.2)).map (·.1)).reverse ++ (pqs.map (·.1)).reverse)
      (Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length))
      (ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length) (0 + c2.length))
      (hn : ι.nparams = 0 + ((pqs.map (·.1)).reverse).length) (hm2 : ι.motivesEnd = 0 + c2.length),
      CtxEquiv L.E Δ1 (ctxRecast rfl hn ((L.E.get η).block.params{recLsGen dec hpsLen})) →
      L.E[Δ1 ++ ΔM] ⊢ ok →
      CtxEquiv L.E (Δ1 ++ ΔM) (ctxRecast rfl hm2 ((L.E.get η).block.params{recLsGen dec hpsLen} ++
        L.E.primaryMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
        L.E.auxMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen))) →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil pqs
        ((pqs.map (·.1)).reverse) Δ1 (varTele Δ1) →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((pqs.map (·.1)).reverse) (varTele Δ1) (Is.map (·.2.2)) c2 ΔM (varTele (Δ1 ++ ΔM)) →
      ∃ (c3 : List U32) (ΔMi : Metalean.Ctx L.ζ L.ps.length (0 + c2.length) (0 + c3.length))
        (hm3 : ι.motivesEnd + Fin.sum ι.nctors = 0 + c3.length),
        c3 = (Miv.map (·.1)).reverse ++ c2 ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c2
          (varTele (Δ1 ++ ΔM)) Miv c3 ΔMi (varTele ((Δ1 ++ ΔM) ++ ΔMi)) ∧
        L.E[(Δ1 ++ ΔM) ++ ΔMi] ⊢ ok ∧
        CtxEquiv L.E ((Δ1 ++ ΔM) ++ ΔMi) (ctxRecast rfl hm3 ((L.E.get η).block.params{recLsGen dec hpsLen} ++
          L.E.primaryMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
          L.E.auxMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
          publicPrimaryCaseBinders L.E η (recLsGen dec hpsLen) dec)))
    {e : U32} (he : RawTermDenotes L.nodes e (recTyRaw pqs (Is.map (·.2.2)) Miv (Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)))) :
    RecrTypeFacts L η s dec hpsLen e := by
  have hwf := recrHeadSpecWithPerm_wf (.inl s) (recLsGen dec hpsLen) (recLGen dec hpsLen) dec L.hE hAllow h0 hsrc
    hmatch
  have hB := L.hE.inductiveWF η
  have hpsTele : TeleWF L.E (fun _ => True) .nil (L.E.get η).block.params{recLsGen dec hpsLen} := by
    simpa using hB.params.instLevel (Q := fun _ => True) (recLsGen dec hpsLen) fun _ => trivial
  have hΓparams : L.E[(L.E.get η).block.params{recLsGen dec hpsLen}] ⊢ ok := by
    simpa using hpsTele.appendCtxWF .nil
  have hparamVars (p : Fin ι.nparams) :
      L.E[(L.E.get η).block.params{recLsGen dec hpsLen}] ⊢ Expr.var p :
        (L.E.get η).block.paramType (recLsGen dec hpsLen) Expr.var p := by
    simpa using hΓparams.var p
  have hcanonT : ∀ t : Fin ι.nsorts, L.E[(L.E.get η).block.params{recLsGen dec hpsLen} ++
      (((L.E.get η).block.indices t){recLsGen dec hpsLen}).snoc
        (.ind η t (recLsGen dec hpsLen) (fun i => (Expr.var i).wkN (ι.nindices t))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩)] ⊢ ok := by
    intro t
    have h := (hB.allMotiveTele (.inl t) hΓparams hparamVars).appendCtxWF hΓparams
    rw [Env.allMotiveTele_inl] at h
    unfold Inductive.motiveTele at h
    rw [indexTele_var_eq] at h
    exact h
  have hTele : L.E[publicRecrTele L.E η (.inl s) (recLsGen dec hpsLen) (recLGen dec hpsLen) dec] ⊢ ok := hwf.1
  have hcanonM : L.E[(L.E.get η).block.params{recLsGen dec hpsLen} ++
      L.E.primaryMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen)] ⊢ ok := by
    have h := hTele
    rw [publicRecrTele_inl_eq] at h
    cases h with
    | snoc h' _ => exact ctxWF_append_left (ctxWF_append_left (ctxWF_append_left (ctxWF_append_left h')))
  have hret : L.E[publicRecrTele L.E η (.inl s) (recLsGen dec hpsLen) (recLGen dec hpsLen) dec] ⊢
      ι.recrBody (.inl s) typ := hwf.2.regular
  obtain ⟨ty₀, hD, hP, hTE⟩ := recrRow_build hG h0 s hcanonM hcanonT hTele hret pqs hlenP hlocP Is hIs tys hfam h0s
    hpeel0 hus hlsF hu Miv hndAll hMinors he
  obtain ⟨u, hu₀⟩ := hTE.right
  exact ⟨ty₀, u, hD, hP, hu₀, recr_allLevels (.inl s) dec hpsLen hwf hTE⟩


/-- **No minor premises.** A block without constructors has an empty minor premise group: its stack and telescope
are unchanged and the public case binders are empty. -/
theorem minors_nil {L : LogicalWorld} {ι : IndSig} {η : Head L.ζ (.inductive ι)} (dec : IndBlockDecor L.E η)
    (hpsLen : L.ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hnc : Fin.sum ι.nctors = 0) (pqs : List (U32 × RawTerm))
    (Mv : List (U32 × RawTerm)) :
    ∀ (c2 : List U32) (_ : c2 = (Mv.map (·.1)).reverse ++ (pqs.map (·.1)).reverse)
      (Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length))
      (ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length) (0 + c2.length))
      (hn : ι.nparams = 0 + ((pqs.map (·.1)).reverse).length) (hm2 : ι.motivesEnd = 0 + c2.length),
      CtxEquiv L.E Δ1 (ctxRecast rfl hn ((L.E.get η).block.params{recLsGen dec hpsLen})) →
      L.E[Δ1 ++ ΔM] ⊢ ok →
      CtxEquiv L.E (Δ1 ++ ΔM) (ctxRecast rfl hm2 ((L.E.get η).block.params{recLsGen dec hpsLen} ++
        L.E.primaryMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
        L.E.auxMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen))) →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil pqs
        ((pqs.map (·.1)).reverse) Δ1 (varTele Δ1) →
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((pqs.map (·.1)).reverse) (varTele Δ1) Mv c2 ΔM (varTele (Δ1 ++ ΔM)) →
      ∃ (c3 : List U32) (ΔMi : Metalean.Ctx L.ζ L.ps.length (0 + c2.length) (0 + c3.length))
        (hm3 : ι.motivesEnd + Fin.sum ι.nctors = 0 + c3.length),
        c3 = ((List.nil : List (U32 × RawTerm)).map (·.1)).reverse ++ c2 ∧
        BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c2
          (varTele (Δ1 ++ ΔM)) List.nil c3 ΔMi (varTele ((Δ1 ++ ΔM) ++ ΔMi)) ∧
        L.E[(Δ1 ++ ΔM) ++ ΔMi] ⊢ ok ∧
        CtxEquiv L.E ((Δ1 ++ ΔM) ++ ΔMi) (ctxRecast rfl hm3 ((L.E.get η).block.params{recLsGen dec hpsLen} ++
          L.E.primaryMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
          L.E.auxMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
          publicPrimaryCaseBinders L.E η (recLsGen dec hpsLen) dec)) := by
  intro c2 _ Δ1 ΔM hn hm2 _ hok hctx _ _
  have hm3 : ι.motivesEnd + Fin.sum ι.nctors = 0 + c2.length := by rw [hnc]; exact hm2
  refine ⟨c2, .nil, hm3, by simp, .nil, hok, ?_⟩
  unfold publicPrimaryCaseBinders
  rw [ctxRecast_append_ofTypes_zero hnc _ _ hm2]
  exact hctx


/-- **A family's row facts from its motive certificate.** The `MotiveCert` walk of a family, its `InfoIn` locals
`iq`, and the family former's facts in `L` (whose nodes extend the certificate's arena) give `FamilyRowFacts`. -/
theorem familyRowFacts_of_cert {L : LogicalWorld} {gs : Option inductive.Gadgets} {ι : IndSig}
    {η : Head L.ζ (.inductive ι)} {ls : Fin ι.nlevels → Level L.ps.length} {t : Fin ι.nsorts}
    {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine} {n0 : Nat} {pqs : List (U32 × RawTerm)}
    {levels : Slice U32} {elim : U32} {ind : inductive.Ind} {info : inductive.Info}
    {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)} {N : scope_backend.Storage}
    (hN : L.nodes = termCell N) (hxN : TermArenasExtend en.t.scope N)
    (hMC : MotiveCert W T Δ en gs n0 pqs levels elim ind info)
    (hIn : InfoIn en.t.scope en.locals info iq)
    {R : RawTerm} {ty' : Expr L.ζ L.ps.length 0} (hR : RawTermDenotes L.nodes ind.d.ty R) (hmb : R.maxBound = 0)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ind.d.ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ind.d.ty ty')
    (hlit : ∀ j < pqs.length + ind.indices.val, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hEq : L.E[.nil] ⊢ ty' ≡ ((L.E.get η).block.params{ls} ++ ((L.E.get η).block.indices t){ls}).pi
      (.sort ((L.E.get η).block.level{ls})) typ)
    (hpw : (pqs ++ iq.1 ++ [iq.2.1]).Pairwise (fun a b => a.1.val < b.1.val))
    (hni : ind.indices.val = ι.nindices t) {occ : Occurrence} (hres : L.B.resolve ind.d.name = some occ)
    (hco : L.B.coord occ = some (.ind η t)) :
    FamilyRowFacts L gs η ls pqs levels.val elim t ind.d.ty iq := by
  obtain ⟨tyI, eI, qsI, xM, xMo, hlen, hinst, hpeel, -, ⟨hrun, -⟩, -, -⟩ := hMC
  obtain ⟨hIdx, -, hMaj, hMot⟩ := hIn
  obtain ⟨q1, q2, hq, hrunI, hrun2⟩ := forall₂_append_left_inv hrun
  have hq1 : q1 = iq.1 := forall₂_varOK_functional hrunI hIdx
  have hq2 : q2 = [iq.2.1, iq.2.2] := forall₂_varOK_functional hrun2 (.cons hMaj (.cons hMot .nil))
  rw [hq1, hq2] at hq
  obtain ⟨hqs, hrest⟩ := List.append_inj' hq rfl
  simp only [List.cons.injEq, and_true] at hrest
  obtain ⟨hmajq, hmotq⟩ := hrest
  subst hqs
  have hvar : ∀ {v : U32} {q : U32 × RawTerm}, VarOK en.t.scope en.locals v q →
      ∃ a, RawTermDenotes L.nodes a q.2 := fun {v q} hv => by
    obtain ⟨ty, _, _, _, hr⟩ := hv
    exact ⟨ty, by rw [hN]; exact hr.mono hxN.cells⟩
  obtain ⟨tyM, htyM⟩ := hvar hMaj
  obtain ⟨aM, haM⟩ := hvar hMot
  have hlenI : iq.1.length = ι.nindices t := by rw [← hni, ← hlen]; exact hIdx.length_eq.symm
  refine ⟨W, T, Δ, tyI, eI, ind.d.name, R, ty', occ, tyM, aM, ?_, ?_, hR, hmb, hd, hpt,
    fun j hj => hlit j (by omega), hEq, hpw, fun q hq => ?_, hlenI, hres, hco, ?_, ?_, htyM, haM⟩
  · rw [hN]; exact hinst.mono (WorldExtends.refl _) (fun _ _ _ h => h) hxN
  · rw [hN]; exact hpeel.mono (WorldExtends.refl _) (fun _ _ _ h => h) hxN (fun _ h => h)
  · obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hIdx _ hq
    exact hvar hv
  · rw [← hmajq]
  · rw [← hmotq, ← hmajq]


/-- `ExprProjTeleOK` survives instantiating the levels of the reading. -/
theorem exprProjTeleOK_instL {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} :
    ∀ {ℓ n : Nat} {h : U32} {e : Expr ζ ℓ n}, ExprProjTeleOK E B nodes h e →
      ∀ {ℓ' : Nat} (σ : Param ℓ → Level ℓ'), ExprProjTeleOK E B nodes h (e{σ}) := by
  intro ℓ n h e hp
  induction hp with
  | bound hc => intro _ σ; exact .bound hc
  | free hc => intro _ σ; exact .free hc
  | sort hc => intro _ σ; exact .sort hc
  | const hc => intro _ σ; exact .const hc
  | natLit hc => intro _ σ; exact .natLit hc
  | strLit hc => intro _ σ; exact .strLit hc
  | app hc _ _ ih1 ih2 => intro _ σ; exact .app hc (ih1 σ) (ih2 σ)
  | lam hc _ _ ih1 ih2 => intro _ σ; exact .lam hc (ih1 σ) (ih2 σ)
  | pi hc _ _ ih1 ih2 => intro _ σ; exact .pi hc (ih1 σ) (ih2 σ)
  | letE hc _ _ _ ih1 ih2 ih3 => intro _ σ; exact .letE hc (ih1 σ) (ih2 σ) (ih3 σ)
  | proj hc hres hco hdec hall hlt hfi _ hpp ih =>
    intro _ σ
    rw [Metalean.Checker.Value.canonicalProjTerm_instL]
    exact .proj hc hres hco hdec hall hlt hfi (ih σ) (fun j hjf hjt hused => by
      obtain ⟨vj, hg⟩ := hpp j hjf hjt hused
      exact ⟨vj{σ}, hg.instL σ⟩)


/-- Every level a read raw term mentions denotes a universe. -/
theorem levelsOK_of_exprDenotes {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)} {h : U32}
      {e : Expr ζ ps.length n}, ExprDenotes E K B nodes levels ps hnd Ξ φ h e →
      ∀ {raw : RawTerm}, RawTermDenotes nodes h raw → raw.LevelsOK (fun l => ∃ u, UnivDenotes levels ps hnd l u) := by
  intro n m Ξ φ h e hd
  induction hd with
  | bound _ hc => intro raw hr; cases hr <;> simp_all [RawTerm.LevelsOK]
  | free hc _ => intro raw hr; cases hr <;> simp_all [RawTerm.LevelsOK]
  | sort hc hu =>
    intro raw hr
    cases hr <;> simp_all [RawTerm.LevelsOK]
    rename_i l' hc'
    exact ⟨_, hu⟩
  | const hc _ _ hus _ =>
    intro raw hr
    cases hr with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      intro l hl
      have key : ∀ {xs : List U32} {ys : List (Level ps.length)},
          List.Forall₂ (UnivDenotes levels ps hnd) xs ys → ∀ x ∈ xs, ∃ u, UnivDenotes levels ps hnd x u := by
        intro xs ys hf
        induction hf with
        | nil => intro x hx; cases hx
        | cons hxy _ ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨_, hxy⟩
          · exact ih x hx
      exact key hus l hl
    | _ => simp_all
  | app hc _ _ ih1 ih2 =>
    intro raw hr
    cases hr with
    | app hc' hf ha => rw [hc] at hc'; cases hc'; exact ⟨ih1 hf, ih2 ha⟩
    | _ => simp_all
  | lam hc _ _ ih1 ih2 =>
    intro raw hr
    cases hr with
    | lam hc' hf ha => rw [hc] at hc'; cases hc'; exact ⟨ih1 hf, ih2 ha⟩
    | _ => simp_all
  | pi hc _ _ ih1 ih2 =>
    intro raw hr
    cases hr with
    | pi hc' hf ha => rw [hc] at hc'; cases hc'; exact ⟨ih1 hf, ih2 ha⟩
    | _ => simp_all
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro raw hr
    cases hr with
    | letE hc' h1 h2 h3 => rw [hc] at hc'; cases hc'; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
    | _ => simp_all
  | natLit hc _ => intro raw hr; cases hr <;> simp_all [RawTerm.LevelsOK]
  | strLit hc _ => intro raw hr; cases hr <;> simp_all [RawTerm.LevelsOK]
  | proj hc _ _ _ _ _ _ _ _ _ _ ih =>
    intro raw hr
    cases hr with
    | @proj _ _ _ _ rs hc' hs =>
      rw [hc] at hc'; cases hc'
      have := ih (raw := rs) hs
      exact this
    | _ => simp_all


theorem cast_map_instL {ζ₀ ζ₁ : Sigs} {ℓa ℓb ℓ : Nat} (h : ℓa = ℓb) (X : Expr ζ₀ ℓa 0) (pre : ζ₀ ⟶ ζ₁)
    (σ : Param ℓb → Level ℓ) :
    ((h ▸ X : Expr ζ₀ ℓb 0).map pre){σ} = (X.map pre){fun j => σ (Fin.cast h j)} := by
  subst h; rfl

/-- The block's former type `Π params, Π indices, Sort level`, in the extended environment at levels `τ`. -/
theorem former_type_map_instL {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} (I : Inductive ζ₀ ι) (s : Fin ι.nsorts)
    {ℓ : Nat} (τ : Fin ι.nlevels → Level ℓ) :
    (((I.params ++ I.indices s).pi (.sort I.level)).map (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))){τ} =
      (((E₀.snoc (.inductive I)).get .here).block.params{τ} ++
        (((E₀.snoc (.inductive I)).get .here).block.indices s){τ}).pi
        (.sort (((E₀.snoc (.inductive I)).get .here).block.level{τ})) := by
  simp only [Env.get, Entry.map, Inductive.map, Entry.block]
  rw [Metalean.Ctx.map_pi, Metalean.Ctx.pi_instL, Metalean.Ctx.map_append, Metalean.Ctx.instL_append]
  rfl

/-- **A family former in the extended world at the recursor's levels.** A former's reading at the block's levels in
the world before admission reads, in the extended world over the output arenas and the recursor's universe
parameters, as a type convertible to `Π params, Π indices, Sort level` at the recursor's levels. -/
theorem formerFacts_L1 {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {pre₀ : punitEnv.as ⟶ E₀.as} {B₀ : BindingTable E₀ pre₀}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step} (hext : BindingTableExtends B₀ B₁ (.step .refl))
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    {N1 NOut : Nat → Option expr_ast.Node} {Lv1 LvOut : Nat → Option level_ast.Univ}
    (hndm : ∀ e nd, N1 e = some nd → NOut e = some nd) (hlvm : ∀ l u, Lv1 l = some u → LvOut l = some u)
    {ps0 ps1 : List U32} (hnd0 : ps0.Nodup) (hnd1 : ps1.Nodup) (hnl : ι.nlevels = ps0.length)
    (hcase : (dec.onlyProp = true ∧ ps1 = ps0) ∨ (dec.onlyProp = false ∧ ∃ n0, ps1 = n0 :: ps0))
    (hpsLen : ps1.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (s : Fin ι.nsorts) {ty : U32} {raw : RawTerm} (hraw : RawTermDenotes NOut ty raw)
    {ty' : Expr ζ₀ ps0.length 0}
    (hd0 : ExprDenotes E₀ .all B₀ N1 Lv1 ps0 hnd0 .nil (fun _ => none) ty ty')
    (hpt0 : ExprProjTeleOK E₀ B₀ N1 ty ty')
    (hFull0 : E₀[.nil] ⊢ (hnl ▸ ((I.params ++ I.indices s).pi (.sort I.level)) : Expr ζ₀ ps0.length 0) ≡ ty' typ) :
    ∃ T : Expr (ζ₀.snoc (.inductive ι)) ps1.length 0,
      ExprDenotes (E₀.snoc (.inductive I)) .all B₁ NOut LvOut ps1 hnd1 .nil (fun _ => none) ty T ∧
      ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ NOut ty T ∧
      (E₀.snoc (.inductive I))[.nil] ⊢ T ≡
        ((((E₀.snoc (.inductive I)).get .here).block.params{recLsGen dec hpsLen} ++
          (((E₀.snoc (.inductive I)).get .here).block.indices s){recLsGen dec hpsLen}).pi
          (.sort (((E₀.snoc (.inductive I)).get .here).block.level{recLsGen dec hpsLen}))) typ := by
  have hd1 := exprDenotes_map_env hext hndm hlvm hd0
  have hpt1 := exprProjTeleOK_map_env hext hndm hpt0
  have hF1 : (E₀.snoc (.inductive I))[.nil] ⊢
      (hnl ▸ ((I.params ++ I.indices s).pi (.sort I.level)) : Expr ζ₀ ps0.length 0).map (.step .refl) ≡
        ty'.map (.step .refl) typ :=
    TypeEqR.map (.step .refl) (fun _ _ h => h) hFull0
  rcases hcase with ⟨hop, hps⟩ | ⟨hop, n0, hps⟩
  all_goals subst ps1
  · refine ⟨ty'.map (.step .refl), hd1, hpt1, ?_⟩
    have hc := cast_map_instL hnl ((I.params ++ I.indices s).pi (.sort I.level)) (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))
      (Level.param : Param ps0.length → Level ps0.length)
    rw [Expr.instL_param] at hc
    have hτ : (fun j : Fin ι.nlevels => (Level.param (Fin.cast hnl j) : Level ps0.length)) = recLsGen dec hpsLen := by
      funext j; simp [recLsGen, hop]; rfl
    rw [hτ, former_type_map_instL] at hc
    rw [← hc]
    exact hF1.symm
  · have hlok := levelsOK_of_exprDenotes hd1 hraw
    have hd2 := exprDenotes_levelShift hnd0 hnd1 hd1 hraw hlok
    refine ⟨_, hd2, exprProjTeleOK_instL hpt1 _, ?_⟩
    have hinst := TypeEqR.instLevel (fun j : Param ps0.length => (Level.param j.succ : Level (n0 :: ps0).length)) hF1
    have hc := cast_map_instL hnl ((I.params ++ I.indices s).pi (.sort I.level)) (.step .refl : ζ₀ ⟶ ζ₀.snoc (.inductive ι))
      (fun j : Param ps0.length => (Level.param j.succ : Level (n0 :: ps0).length))
    have hτ : (fun j : Fin ι.nlevels => (Level.param (Fin.cast hnl j).succ : Level (n0 :: ps0).length)) =
        recLsGen dec hpsLen := by
      funext j; simp [recLsGen, hop]; rfl
    rw [hτ, former_type_map_instL] at hc
    rw [hc] at hinst
    exact hinst.symm


/-- The block's level parameters read, over the recursor's universe parameters, as the recursor's own levels. -/
theorem levels_univDenotes {ι : IndSig} {LvOut : Nat → Option level_ast.Univ} {ps0 ps1 : List U32}
    (hnd1 : ps1.Nodup) (hnl : ι.nlevels = ps0.length) {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η)
    (hcase : (dec.onlyProp = true ∧ ps1 = ps0) ∨ (dec.onlyProp = false ∧ ∃ n0, ps1 = n0 :: ps0))
    (hpsLen : ps1.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    {levs : List U32} (hlv : List.Forall₂ (fun l p => LvOut l.val = some (.Param p)) levs ps0) :
    List.Forall₂ (UnivDenotes LvOut ps1 hnd1) levs (List.ofFn (recLsGen dec hpsLen)) ∧
      listToFinFun (List.ofFn (recLsGen dec hpsLen)) ι.nlevels = some (recLsGen dec hpsLen) := by
  have hlenL : levs.length = ι.nlevels := by rw [hlv.length_eq, hnl]
  refine ⟨?_, by simp [listToFinFun]⟩
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlenL], fun j h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  have hc := (List.forall₂_iff_get.mp hlv).2 j h1 (by omega)
  simp only [List.get_eq_getElem] at hc
  rcases hcase with ⟨hop, rfl⟩ | ⟨hop, n0, rfl⟩
  · refine ⟨_, .param (i := ⟨j, by omega⟩) hc rfl, ?_⟩
    simp [recLsGen, hop]; rfl
  · refine ⟨_, .param (i := ⟨j + 1, by simp; omega⟩) hc (by simp), ?_⟩
    simp [recLsGen, hop]; rfl


/-- The elimination level reads as the recursor's own elimination level. -/
theorem elim_univDenotes {LvOut : Nat → Option level_ast.Univ} {ps0 ps1 : List U32} (hnd1 : ps1.Nodup)
    {ι : IndSig} {ζ : Sigs} {E : Env ζ} {η : Head ζ (.inductive ι)} (dec : IndBlockDecor E η)
    (hpsLen : ps1.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)) {elim : U32}
    (helim : (dec.onlyProp = true ∧ LvOut elim.val = some .Zero) ∨
      (dec.onlyProp = false ∧ ∃ n0, LvOut elim.val = some (.Param n0) ∧ ps1 = n0 :: ps0)) :
    UnivDenotes LvOut ps1 hnd1 elim (recLGen dec hpsLen) := by
  rcases helim with ⟨hop, hz⟩ | ⟨hop, n0, hp, rfl⟩
  · refine ⟨_, .zero hz, ?_⟩
    simp [recLGen, hop]; rfl
  · refine ⟨_, .param (i := ⟨0, by simp⟩) hp rfl, ?_⟩
    simp [recLGen, hop]; rfl


/-- The minor premise group obligation: the minor premise locals read stacked on the parameters and motives as a
telescope entrywise convertible to the public case binders. -/
def MinorsOblig (L : LogicalWorld) {ι : IndSig} (η : Head L.ζ (.inductive ι)) (dec : IndBlockDecor L.E η)
    (hpsLen : L.ps.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (pqs : List (U32 × RawTerm)) (Mv Miv : List (U32 × RawTerm)) : Prop :=
  ∀ (c2 : List U32) (_ : c2 = (Mv.map (·.1)).reverse ++ (pqs.map (·.1)).reverse)
    (Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length))
    (ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length) (0 + c2.length))
    (hn : ι.nparams = 0 + ((pqs.map (·.1)).reverse).length) (hm2 : ι.motivesEnd = 0 + c2.length),
    CtxEquiv L.E Δ1 (ctxRecast rfl hn ((L.E.get η).block.params{recLsGen dec hpsLen})) →
    L.E[Δ1 ++ ΔM] ⊢ ok →
    CtxEquiv L.E (Δ1 ++ ΔM) (ctxRecast rfl hm2 ((L.E.get η).block.params{recLsGen dec hpsLen} ++
      L.E.primaryMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
      L.E.auxMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen))) →
    BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil pqs
      ((pqs.map (·.1)).reverse) Δ1 (varTele Δ1) →
    BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
      ((pqs.map (·.1)).reverse) (varTele Δ1) Mv c2 ΔM (varTele (Δ1 ++ ΔM)) →
    ∃ (c3 : List U32) (ΔMi : Metalean.Ctx L.ζ L.ps.length (0 + c2.length) (0 + c3.length))
      (hm3 : ι.motivesEnd + Fin.sum ι.nctors = 0 + c3.length),
      c3 = (Miv.map (·.1)).reverse ++ c2 ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) c2
        (varTele (Δ1 ++ ΔM)) Miv c3 ΔMi (varTele ((Δ1 ++ ΔM) ++ ΔMi)) ∧
      L.E[(Δ1 ++ ΔM) ++ ΔMi] ⊢ ok ∧
      CtxEquiv L.E ((Δ1 ++ ΔM) ++ ΔMi) (ctxRecast rfl hm3 ((L.E.get η).block.params{recLsGen dec hpsLen} ++
        L.E.primaryMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
        L.E.auxMotiveBinders η (recLsGen dec hpsLen) (recLGen dec hpsLen) ++
        publicPrimaryCaseBinders L.E η (recLsGen dec hpsLen) dec))

/-- The world a block's recursor rows are read in: the environment extended by the block, the output arenas, and
the recursor's universe parameters. -/
def recWorld {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι} (hE₁ : EnvWF (E₀.snoc (.inductive I)))
    {pre₀ : punitEnv.as ⟶ E₀.as} (B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step)
    (NOut : Nat → Option expr_ast.Node) (LvOut : Nat → Option level_ast.Univ) (ps1 : List U32) (hnd1 : ps1.Nodup) :
    LogicalWorld :=
  LogicalWorld.mk (ζ₀.snoc (.inductive ι)) (E₀.snoc (.inductive I)) hE₁ pre₀.step B₁ NOut LvOut ps1 hnd1 false false

open scoped Model.ProofParts

start_proof recrRowBind_certificate {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (hE₁ : EnvWF (E₀.snoc (.inductive I))) {pre₀ : punitEnv.as ⟶ E₀.as} {B₀ : BindingTable E₀ pre₀}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step} (hext : BindingTableExtends B₀ B₁ (.step .refl))
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here) (h0 : ι.nnested = 0) (s : Fin ι.nsorts)
    {N1 : Nat → Option expr_ast.Node} {Lv1 LvOut : Nat → Option level_ast.Univ}
    {NA : scope_backend.Storage}
    (hndm : ∀ e nd, N1 e = some nd → termCell NA e = some nd) (hlvm : ∀ l u, Lv1 l = some u → LvOut l = some u)
    {ps0 ps1 : List U32} (hnd0 : ps0.Nodup) (hnd1 : ps1.Nodup) (hnl : ι.nlevels = ps0.length)
    (hcase : (dec.onlyProp = true ∧ ps1 = ps0) ∨ (dec.onlyProp = false ∧ ∃ n0, ps1 = n0 :: ps0))
    (hpsLen : ps1.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g →
      GadgetsSound (recWorld hE₁ B₁ (termCell NA) LvOut ps1 hnd1) g.unary.val g.binary.val)
    (hAllow : ((E₀.snoc (.inductive I)).get .here).block.RecAllowed (recLsGen dec hpsLen) (recLGen dec hpsLen))
    (hsrc : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)),
      Metalean.CtxWF (E₀.snoc (.inductive I)) (((E₀.snoc (.inductive I)).get .here).block.params{recLsGen dec hpsLen} ++
        (dec.srcFields (.inl s₀) c){recLsGen dec hpsLen}))
    (hmatch : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)), (dec.ctorPerm (.inl s₀) c).TeleMatch
      (((((E₀.snoc (.inductive I)).get .here).block.ctors s₀ c).fieldTele ((E₀.snoc (.inductive I)).get .here).block
        .here (recLsGen dec hpsLen) .var).castEnd (Nat.add_assoc ..))
      ((dec.srcFields (.inl s₀) c){recLsGen dec hpsLen}))
    (inds : List inductive.Ind) (hnsorts : inds.length = ι.nsorts)
    (hni : ∀ t : Fin ι.nsorts, (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).indices.val = ι.nindices t)
    (hFam0 : ∀ t : Fin ι.nsorts, ∃ ty' : Expr ζ₀ ps0.length 0,
      ExprDenotes E₀ .all B₀ N1 Lv1 ps0 hnd0 .nil (fun _ => none) (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty ty' ∧
      ExprProjTeleOK E₀ B₀ N1 (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty ty' ∧
      E₀[.nil] ⊢ (hnl ▸ ((I.params ++ I.indices t).pi (.sort I.level)) : Expr ζ₀ ps0.length 0) ≡ ty' typ)
    (pqs : List (U32 × RawTerm)) (hlenP : pqs.length = ι.nparams)
    (hLit : ∀ t : Fin ι.nsorts, ∃ R, RawTermDenotes (termCell NA) (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty R ∧
      R.maxBound = 0 ∧ ∀ j < pqs.length + (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).indices.val, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hres : ∀ t : Fin ι.nsorts, ∃ occ, B₁.resolve (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.name = some occ ∧
      B₁.coord occ = some (.ind .here t))
    {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine} (hxN : TermArenasExtend en.t.scope NA)
    {levels : Slice U32} {elim : U32} (infos : List inductive.Info) (hinfos : infos.length = ι.nsorts)
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (hIs : Is.length = ι.nsorts)
    (hMC : ∀ t : Fin ι.nsorts, ∃ n, MotiveCert W T Δ en gs n pqs levels elim (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm))
      (infos[t.val]'(Nat.lt_of_lt_of_eq t.isLt hinfos.symm)))
    (hII : ∀ t : Fin ι.nsorts, InfoIn en.t.scope en.locals (infos[t.val]'(Nat.lt_of_lt_of_eq t.isLt hinfos.symm)) (Is[t.val]'(Nat.lt_of_lt_of_eq t.isLt hIs.symm)))
    (hpw : ∀ t : Fin ι.nsorts, (pqs ++ (Is[t.val]'(Nat.lt_of_lt_of_eq t.isLt hIs.symm)).1 ++ [(Is[t.val]'(Nat.lt_of_lt_of_eq t.isLt hIs.symm)).2.1]).Pairwise
      (fun a b => a.1.val < b.1.val))
    (h0s : 0 < ι.nsorts) {e0 : U32}
    (hpeel0 : PiPeel W T Δ (termCell en.t.scope) gs (inds[0]'(Nat.lt_of_lt_of_eq h0s hnsorts.symm)).d.ty pqs e0)
    {params : List U32} (hVarP : List.Forall₂ (VarOK en.t.scope en.locals) params pqs)
    (hlv : List.Forall₂ (fun l p => LvOut l.val = some (.Param p)) levels.val ps0)
    (helim : (dec.onlyProp = true ∧ LvOut elim.val = some .Zero) ∨
      (dec.onlyProp = false ∧ ∃ n0, LvOut elim.val = some (.Param n0) ∧ ps1 = n0 :: ps0))
    (Miv : List (U32 × RawTerm))
    (hndAll : ((pqs ++ Is.map (·.2.2) ++ Miv ++ (Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)).1 ++
      [(Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)).2.1]).map (·.1)).Nodup)
    (hMinors : (Fin.sum ι.nctors = 0 ∧ Miv = []) ∨
      MinorsOblig (recWorld hE₁ B₁ (termCell NA) LvOut ps1 hnd1) .here dec hpsLen pqs (Is.map (·.2.2)) Miv)
    {e : U32} (he : RawTermDenotes (termCell NA) e (recTyRaw pqs (Is.map (·.2.2)) Miv (Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)))) :
    RecrTypeFacts (recWorld hE₁ B₁ (termCell NA) LvOut ps1 hnd1) .here s dec hpsLen e := by
  obtain ⟨hus, hlsF⟩ := levels_univDenotes hnd1 hnl dec hcase hpsLen hlv
  have hu := elim_univDenotes (ps0 := ps0) hnd1 dec hpsLen helim
  clear * - ι hE₁ pre₀ B₀ B₁ hext dec h0 s N1 Lv1 LvOut NA hndm hlvm ps0 ps1 hnd0 hnd1 hnl hcase hpsLen gs hG hAllow hsrc hmatch inds hnsorts hni hFam0 pqs hlenP hLit hres W T Δ en hxN levels elim infos hinfos Is hIs hMC hII hpw h0s e0 hpeel0 params hVarP Miv hndAll hMinors e he hus hlsF hu

resume_proof recrRowBind_certificate := by
  let L₁ := recWorld hE₁ B₁ (termCell NA) LvOut ps1 hnd1
  have hfam : ∀ t : Fin ι.nsorts, FamilyRowFacts L₁ gs .here (recLsGen dec hpsLen) pqs levels.val elim t
      (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty (Is[t.val]'(Nat.lt_of_lt_of_eq t.isLt hIs.symm)) := by
    intro t
    obtain ⟨ty', hd0, hpt0, hF0⟩ := hFam0 t
    obtain ⟨R, hR, hmbR, hlit⟩ := hLit t
    obtain ⟨T1, hd1, hpt1, hT1⟩ := formerFacts_L1 hext dec hndm hlvm hnd0 hnd1 hnl hcase hpsLen t hR hd0 hpt0 hF0
    obtain ⟨n, hmc⟩ := hMC t
    obtain ⟨occ, hres1, hco1⟩ := hres t
    exact familyRowFacts_of_cert (L := L₁) rfl hxN hmc (hII t) hR hmbR hd1 hpt1 hlit hT1 (hpw t) (hni t) hres1 hco1
  clear * - ι dec h0 s hpsLen gs hG hAllow hsrc hmatch inds hnsorts pqs hlenP W T Δ en hxN Is hIs h0s e0 hpeel0 params hVarP Miv hndAll hMinors e he L₁ hus hlsF hu hfam

finish_proof recrRowBind_certificate := by
  have hlocP : ∀ q ∈ pqs, ∃ a, RawTermDenotes L₁.nodes a q.2 := by
    intro q hq
    obtain ⟨v, _, hv⟩ := List.Forall₂.mem_right hVarP _ hq
    obtain ⟨ty, _, _, _, hr⟩ := hv
    exact ⟨ty, hr.mono hxN.cells⟩
  have hpeelO : PiPeel W T Δ L₁.nodes gs (inds[0]'(Nat.lt_of_lt_of_eq h0s hnsorts.symm)).d.ty pqs e0 :=
    hpeel0.mono (WorldExtends.refl _) (fun _ _ _ h => h) hxN (fun _ h => h)
  have hMin : MinorsOblig L₁ .here dec hpsLen pqs (Is.map (·.2.2)) Miv := by
    rcases hMinors with ⟨hnc, rfl⟩ | hM
    · exact minors_nil (L := L₁) dec hpsLen hnc pqs (Is.map (·.2.2))
    · exact hM
  exact recrRowType_core (L := L₁) hG h0 s dec hpsLen hAllow hsrc hmatch pqs hlenP hlocP Is hIs
    (fun t => (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty) hfam h0s hpeelO hus hlsF hu Miv hndAll hMin he

/-- **A recursor row from the run's certificates.** The families' former readings before admission, the recursor
declarations' certificates, the levels, and the minor premise group give family `s`'s row type at every level instance
of the public recursor head. -/
theorem recrRowBind_parts {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (hE₁ : EnvWF (E₀.snoc (.inductive I))) {pre₀ : punitEnv.as ⟶ E₀.as} {B₀ : BindingTable E₀ pre₀}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₀.step} (hext : BindingTableExtends B₀ B₁ (.step .refl))
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here) (h0 : ι.nnested = 0) (s : Fin ι.nsorts)
    {N1 : Nat → Option expr_ast.Node} {Lv1 LvOut : Nat → Option level_ast.Univ}
    {NA : scope_backend.Storage}
    (hndm : ∀ e nd, N1 e = some nd → termCell NA e = some nd) (hlvm : ∀ l u, Lv1 l = some u → LvOut l = some u)
    {ps0 ps1 : List U32} (hnd0 : ps0.Nodup) (hnd1 : ps1.Nodup) (hnl : ι.nlevels = ps0.length)
    (hcase : (dec.onlyProp = true ∧ ps1 = ps0) ∨ (dec.onlyProp = false ∧ ∃ n0, ps1 = n0 :: ps0))
    (hpsLen : ps1.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g →
      GadgetsSound (recWorld hE₁ B₁ (termCell NA) LvOut ps1 hnd1) g.unary.val g.binary.val)
    (hAllow : ((E₀.snoc (.inductive I)).get .here).block.RecAllowed (recLsGen dec hpsLen) (recLGen dec hpsLen))
    (hsrc : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)),
      Metalean.CtxWF (E₀.snoc (.inductive I)) (((E₀.snoc (.inductive I)).get .here).block.params{recLsGen dec hpsLen} ++
        (dec.srcFields (.inl s₀) c){recLsGen dec hpsLen}))
    (hmatch : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)), (dec.ctorPerm (.inl s₀) c).TeleMatch
      (((((E₀.snoc (.inductive I)).get .here).block.ctors s₀ c).fieldTele ((E₀.snoc (.inductive I)).get .here).block
        .here (recLsGen dec hpsLen) .var).castEnd (Nat.add_assoc ..))
      ((dec.srcFields (.inl s₀) c){recLsGen dec hpsLen}))
    (inds : List inductive.Ind) (hnsorts : inds.length = ι.nsorts)
    (hni : ∀ t : Fin ι.nsorts, (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).indices.val = ι.nindices t)
    (hFam0 : ∀ t : Fin ι.nsorts, ∃ ty' : Expr ζ₀ ps0.length 0,
      ExprDenotes E₀ .all B₀ N1 Lv1 ps0 hnd0 .nil (fun _ => none) (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty ty' ∧
      ExprProjTeleOK E₀ B₀ N1 (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty ty' ∧
      E₀[.nil] ⊢ (hnl ▸ ((I.params ++ I.indices t).pi (.sort I.level)) : Expr ζ₀ ps0.length 0) ≡ ty' typ)
    (pqs : List (U32 × RawTerm)) (hlenP : pqs.length = ι.nparams)
    (hLit : ∀ t : Fin ι.nsorts, ∃ R, RawTermDenotes (termCell NA) (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.ty R ∧
      R.maxBound = 0 ∧ ∀ j < pqs.length + (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).indices.val, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hres : ∀ t : Fin ι.nsorts, ∃ occ, B₁.resolve (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm)).d.name = some occ ∧
      B₁.coord occ = some (.ind .here t))
    {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine} (hxN : TermArenasExtend en.t.scope NA)
    {levels : Slice U32} {elim : U32} (infos : List inductive.Info) (hinfos : infos.length = ι.nsorts)
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (hIs : Is.length = ι.nsorts)
    (hMC : ∀ t : Fin ι.nsorts, ∃ n, MotiveCert W T Δ en gs n pqs levels elim (inds[t.val]'(Nat.lt_of_lt_of_eq t.isLt hnsorts.symm))
      (infos[t.val]'(Nat.lt_of_lt_of_eq t.isLt hinfos.symm)))
    (hII : ∀ t : Fin ι.nsorts, InfoIn en.t.scope en.locals (infos[t.val]'(Nat.lt_of_lt_of_eq t.isLt hinfos.symm)) (Is[t.val]'(Nat.lt_of_lt_of_eq t.isLt hIs.symm)))
    (hpw : ∀ t : Fin ι.nsorts, (pqs ++ (Is[t.val]'(Nat.lt_of_lt_of_eq t.isLt hIs.symm)).1 ++ [(Is[t.val]'(Nat.lt_of_lt_of_eq t.isLt hIs.symm)).2.1]).Pairwise
      (fun a b => a.1.val < b.1.val))
    (h0s : 0 < ι.nsorts) {e0 : U32}
    (hpeel0 : PiPeel W T Δ (termCell en.t.scope) gs (inds[0]'(Nat.lt_of_lt_of_eq h0s hnsorts.symm)).d.ty pqs e0)
    {params : List U32} (hVarP : List.Forall₂ (VarOK en.t.scope en.locals) params pqs)
    (hlv : List.Forall₂ (fun l p => LvOut l.val = some (.Param p)) levels.val ps0)
    (helim : (dec.onlyProp = true ∧ LvOut elim.val = some .Zero) ∨
      (dec.onlyProp = false ∧ ∃ n0, LvOut elim.val = some (.Param n0) ∧ ps1 = n0 :: ps0))
    (Miv : List (U32 × RawTerm))
    (hndAll : ((pqs ++ Is.map (·.2.2) ++ Miv ++ (Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)).1 ++
      [(Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)).2.1]).map (·.1)).Nodup)
    (hMinors : (Fin.sum ι.nctors = 0 ∧ Miv = []) ∨
      MinorsOblig (recWorld hE₁ B₁ (termCell NA) LvOut ps1 hnd1) .here dec hpsLen pqs (Is.map (·.2.2)) Miv)
    {e : U32} (he : RawTermDenotes (termCell NA) e (recTyRaw pqs (Is.map (·.2.2)) Miv (Is[s.val]'(Nat.lt_of_lt_of_eq s.isLt hIs.symm)))) :
    RecrTypeFacts (recWorld hE₁ B₁ (termCell NA) LvOut ps1 hnd1) .here s dec hpsLen e :=
  @recrRowBind_certificate ζ₀ E₀ ι I hE₁ pre₀ B₀ B₁ hext dec h0 s N1 Lv1 LvOut NA hndm hlvm
    ps0 ps1 hnd0 hnd1 hnl hcase hpsLen gs hG hAllow hsrc hmatch inds hnsorts hni hFam0 pqs hlenP hLit hres
    W T Δ en hxN levels elim infos hinfos Is hIs hMC hII hpw h0s e0 hpeel0 params hVarP hlv helim Miv hndAll hMinors e he


theorem subperm_nodup {α : Type} {l₁ l₂ : List α} (h : l₁.Subperm l₂) (h₂ : l₂.Nodup) : l₁.Nodup := by
  obtain ⟨l, hp, hsl⟩ := h
  exact hp.nodup_iff.mp (h₂.sublist hsl)

theorem map_motive_sublist_flatMap :
    ∀ (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))),
      (Is.map (·.2.2)).Sublist (Is.flatMap fun iq => iq.1 ++ [iq.2.1, iq.2.2])
  | [] => List.Sublist.slnil
  | iq :: rest => by
    simp only [List.map_cons, List.flatMap_cons]
    exact List.Sublist.append (l₁ := [iq.2.2]) (List.singleton_sublist.mpr (by simp))
      (map_motive_sublist_flatMap rest)

/-- The recursor row's locals are distinct: they are opened in increasing order. -/
theorem hndAll_of_pairwise (Pv Miv : List (U32 × RawTerm))
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (opens : List (List (U32 × RawTerm)))
    (hpw : (Pv ++ Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ++ opens.flatten).Pairwise
      (fun a b => a.1.val < b.1.val))
    (hsub : Miv.Sublist opens.flatten) (s : Nat) (hs : s < Is.length) :
    ((Pv ++ Is.map (·.2.2) ++ Miv ++ (Is[s]'hs).1 ++ [(Is[s]'hs).2.1]).map (·.1)).Nodup := by
  have hB : ((Pv ++ Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ++ opens.flatten).map (·.1)).Nodup :=
    List.pairwise_map.mpr (hpw.imp fun {a b} h e => by rw [e] at h; exact Nat.lt_irrefl _ h)
  obtain ⟨A, C, hIs, hA⟩ : ∃ A C, Is = A ++ (Is[s]'hs) :: C ∧ A.length = s :=
    ⟨Is.take s, Is.drop (s + 1), by simp, by simp; omega⟩
  set iq := Is[s]'hs
  have hperm : List.Perm (Pv ++ Is.map (·.2.2) ++ Miv ++ iq.1 ++ [iq.2.1])
      (Pv ++ (A.map (·.2.2) ++ ((iq.1 ++ [iq.2.1, iq.2.2]) ++ C.map (·.2.2))) ++ Miv) := by
    rw [hIs]
    rw [List.perm_iff_count]
    intro a
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, List.count_nil]
    omega
  have hsl : (Pv ++ (A.map (·.2.2) ++ ((iq.1 ++ [iq.2.1, iq.2.2]) ++ C.map (·.2.2))) ++ Miv).Sublist
      (Pv ++ Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ++ opens.flatten) := by
    rw [hIs]
    simp only [List.flatMap_append, List.flatMap_cons]
    refine List.Sublist.append (List.Sublist.append (List.Sublist.refl Pv) ?_) hsub
    exact List.Sublist.append (map_motive_sublist_flatMap A)
      (List.Sublist.append (List.Sublist.refl _) (map_motive_sublist_flatMap C))
  exact (hperm.map _).nodup_iff.mpr (hB.sublist (hsl.map _))


/-- The minor premise locals are the last locals each minor premise opens. -/
theorem miv_sublist_opens {N : scope_backend.Storage} {locals : alloc.vec.Vec (U32 × Option U32)}
    {gs : Option inductive.Gadgets} {n0 np : Nat} {inds : List inductive.Ind} {levels : List U32}
    {pqs mqs : List (U32 × RawTerm)} :
    ∀ {ms : List U32} {Miv : List (U32 × RawTerm)} {cas : List CtorArgsT}
      {opens : List (List (U32 × RawTerm))} {crs : List (inductive.Ctor × RawTerm × List (Option (RawTerm × Nat)))},
      List.Forall₂ (VarOK N locals) ms Miv →
      List.Forall₂ (fun cr x => MinorCert N locals gs n0 np inds levels pqs mqs cr x.1 x.2.1 x.2.2) crs
        (ms.zip (cas.zip opens)) →
      (ms.zip (cas.zip opens)).length = ms.length →
      Miv.Sublist opens.flatten
  | [], [], _, _, _, .nil, _, _ => List.nil_sublist _
  | m :: ms, z :: Miv, cas, opens, crs, .cons hz hrest, hmc, hlen => by
    cases cas with
    | nil => simp at hlen
    | cons c cas =>
      cases opens with
      | nil => simp at hlen
      | cons o opens =>
        simp only [List.zip_cons_cons] at hmc
        cases hmc with
        | cons hcr hmc' =>
          obtain ⟨_, fqs, _, w, zq, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, hvar, -, -, -, -, -, -, hop⟩ := hcr
          have hzq : z = zq := VarOK.functional hz (by simpa using hvar)
          simp only [List.flatten_cons]
          refine List.Sublist.append (l₁ := [z]) ?_ (miv_sublist_opens hrest hmc' (by simpa using hlen))
          have hop' : o = minorOpened fqs w zq := hop
          rw [hop', hzq]
          simp [minorOpened]


/-- A family's own locals come after the parameters, among the locals the recursor declarations open in order. -/
theorem family_sublist_flatMap (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) :
    ∀ (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))), iq ∈ Is →
      (iq.1 ++ [iq.2.1]).Sublist (Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]))
  | [], h => absurd h List.not_mem_nil
  | x :: xs, h => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact (List.Sublist.append (List.Sublist.refl _) (by simp)).trans (List.sublist_append_left _ _)
    · exact (family_sublist_flatMap iq xs h).trans (List.sublist_append_right _ _)

theorem pairwise_family (Pv : List (U32 × RawTerm))
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {opens : List (List (U32 × RawTerm))}
    (hpw : (Pv ++ Is.flatMap (fun iq => iq.1 ++ [iq.2.1, iq.2.2]) ++ opens.flatten).Pairwise
      (fun a b => a.1.val < b.1.val))
    {iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)} (hiq : iq ∈ Is) :
    (Pv ++ iq.1 ++ [iq.2.1]).Pairwise (fun a b => a.1.val < b.1.val) := by
  refine hpw.sublist ?_
  rw [List.append_assoc Pv]
  exact (List.Sublist.append (List.Sublist.refl Pv) (family_sublist_flatMap iq Is hiq)).trans
    (List.sublist_append_left _ _)

theorem forall₂_at {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ (k : Nat) (h1 : k < l1.length) (h2 : k < l2.length), R (l1[k]'h1) (l2[k]'h2)
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons hr _, 0, _, _ => hr
  | _, _, .cons _ hrest, k + 1, h1, h2 =>
    forall₂_at hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem fin_sum_zero_apply : ∀ {n : Nat} (f : Fin n → Nat), Fin.sum f = 0 → ∀ i, f i = 0
  | 0, _, _, i => i.elim0
  | n + 1, f, h, i => by
    unfold Fin.sum at h
    rw [Fin.foldr_succ] at h
    have h0 : f 0 = 0 := by omega
    have hr : Fin.sum (fun j : Fin n => f j.succ) = 0 := by unfold Fin.sum; beta_reduce; omega
    exact Fin.cases (motive := fun i => f i = 0) h0 (fun j => fin_sum_zero_apply _ hr j) i

end Layered.Check

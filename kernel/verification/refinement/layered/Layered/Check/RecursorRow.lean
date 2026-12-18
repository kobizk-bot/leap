import Layered.Check.RecursorCanon

/-!
# A Recursor Row From the Recursor Declarations' Certificates

The checker's recursor declarations open the block's parameters (`PiPeel` of the first former's type), each
family's index locals, major premise and motive (`MotiveCert`), and the minor premises. Read in the world extended
by the admitted block, these binder lists form the chain `recrType_assemble` consumes.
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
open Leap.SessionTheory (CtxEquiv)

namespace Layered.Check

/-- **The parameter binders.** The parameter locals a `PiPeel` of the first former's type opens read, over the empty
context, as a telescope convertible to the public parameters. -/
theorem params_build {L : LogicalWorld} {W : World} {T : LocalTable} {Δ₀ : Ctx}
    {gs : Option inductive.Gadgets} (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {np : Nat} {Pc : Metalean.Ctx L.ζ L.ps.length 0 np} {B : Expr L.ζ L.ps.length np}
    {ty e' : U32} {pqs : List (U32 × RawTerm)} {R : RawTerm} {ty' : Expr L.ζ L.ps.length 0}
    (hpeel : PiPeel W T Δ₀ L.nodes gs ty pqs e')
    (hpw : pqs.Pairwise (fun a b => a.1.val < b.1.val)) (hloc : ∀ q ∈ pqs, ∃ a, RawTermDenotes L.nodes a q.2)
    (hR : RawTermDenotes L.nodes ty R) (hmb : R.maxBound = 0)
    (hd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty')
    (hpt : ExprProjTeleOK L.E L.B L.nodes ty ty')
    (hlit : ∀ j < pqs.length, ∃ a b, rawPiPeel R j = some (.pi a b))
    (hEq : L.E[.nil] ⊢ ty' ≡ Pc.pi B typ) (hlen : pqs.length = np) :
    ∃ (Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length))
      (hn : np = 0 + ((pqs.map (·.1)).reverse).length),
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none) List.nil .nil pqs
        ((pqs.map (·.1)).reverse) Δ1 (varTele Δ1) ∧
      L.E[Δ1] ⊢ ok ∧ CtxEquiv L.E Δ1 (ctxRecast rfl hn Pc) ∧ ∀ q ∈ pqs, q.2.maxBound = 0 := by
  obtain ⟨u, hu⟩ := hEq.left
  obtain ⟨clos', Δ, t', hclos', hbind, hok, hpi, hmbq⟩ :=
    piPeel_read (k := 0) (φ₀ := fun _ => none) hG hpeel List.nil List.nil .nil ty R ty' rfl
      (by simpa using hpw) (fun _ _ => rfl) hloc .nil ⟨u, hu⟩ hR (by simp [hmb])
      (by rw [List.map_nil, RawTerm.substBlock_nil]; exact hR) hd hpt hlit
  simp only [List.nil_append] at hclos'
  subst hclos'
  rw [Tele.nil_append] at hbind hok hpi
  have hn : np = 0 + ((pqs.map (·.1)).reverse).length := by simp [hlen]
  obtain ⟨hctx, -⟩ := ctx_pi_inj_cast L.hE hn.symm hok (hpi.trans hEq)
  exact ⟨Δ, hn, hbind, hok, hctx, hmbq⟩


/-- **The motive binders.** The motive locals of the families, each read over the parameters by `familyMotive_read`,
read stacked on the parameters as a telescope entrywise convertible to the public motive binders. -/
theorem motives_build {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} {ls : Fin ι.nlevels → Level L.ps.length} {l : Level L.ps.length}
    {pqs : List (U32 × RawTerm)} (hn : ι.nparams = 0 + ((pqs.map (·.1)).reverse).length)
    {Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length)} (hok1 : L.E[Δ1] ⊢ ok)
    (hΓP : CtxEquiv L.E Δ1 (ctxRecast rfl hn ((L.E.get η).block.params{ls})))
    (hcanonM : L.E[(L.E.get η).block.params{ls} ++ L.E.primaryMotiveBinders η ls l] ⊢ ok)
    (hcanonT : ∀ t : Fin ι.nsorts, L.E[(L.E.get η).block.params{ls} ++
      (((L.E.get η).block.indices t){ls}).snoc (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩)] ⊢ ok)
    (Mv : List (U32 × RawTerm)) (hMlen : Mv.length = ι.nsorts) {us : List U32} {lsL : List (Level L.ps.length)}
    (hus : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us lsL) (hlsF : listToFinFun lsL ι.nlevels = some ls)
    {elim : U32} (hu : UnivDenotes L.srcLevels L.ps L.hnodup elim l)
    (hfam : ∀ t : Fin ι.nsorts, ∃ (W : World) (T : LocalTable) (Δ₀ : Ctx) (ty tyI eI : U32)
      (qsI : List (U32 × RawTerm)) (xM nI : U32) (R : RawTerm) (ty' : Expr L.ζ L.ps.length 0) (occ : Occurrence)
      (tyM aM : U32),
      InstPis W T Δ₀ L.nodes ty pqs tyI ∧ PiPeel W T Δ₀ L.nodes gs tyI qsI eI ∧ RawTermDenotes L.nodes ty R ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
      (∀ j < pqs.length + qsI.length, ∃ a b, rawPiPeel R j = some (.pi a b)) ∧
      L.E[.nil] ⊢ ty' ≡ ((L.E.get η).block.params{ls} ++ ((L.E.get η).block.indices t){ls}).pi
        (.sort ((L.E.get η).block.level{ls})) typ ∧
      (pqs ++ qsI ++ [(xM, majorRaw nI us pqs qsI)]).Pairwise (fun a b => a.1.val < b.1.val) ∧
      (∀ q ∈ qsI, ∃ a, RawTermDenotes L.nodes a q.2) ∧ qsI.length = ι.nindices t ∧
      L.B.resolve nI = some occ ∧ L.B.coord occ = some (.ind η t) ∧
      RawTermDenotes L.nodes tyM (majorRaw nI us pqs qsI) ∧
      (Mv[t.val]'(by omega)).2 = motiveRaw qsI xM (majorRaw nI us pqs qsI) elim ∧
      RawTermDenotes L.nodes aM (Mv[t.val]'(by omega)).2)
    (hnd : (Mv.map (·.1)).Nodup) (hdisj : ∀ x ∈ Mv.map (·.1), x ∉ (pqs.map (·.1)).reverse) :
    ∃ (c2 : List U32) (ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length) (0 + c2.length))
      (hm : ι.nparams + ι.nsorts = 0 + c2.length),
      c2 = (Mv.map (·.1)).reverse ++ (pqs.map (·.1)).reverse ∧
      BindRawDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (k := 0) (fun _ => none)
        ((pqs.map (·.1)).reverse) (varTele Δ1) Mv c2 ΔM (varTele (Δ1 ++ ΔM)) ∧
      L.E[Δ1 ++ ΔM] ⊢ ok ∧
      CtxEquiv L.E (Δ1 ++ ΔM) (ctxRecast rfl hm ((L.E.get η).block.params{ls} ++ L.E.primaryMotiveBinders η ls l)) := by
  have hBs : ∀ t : Fin ι.nsorts, L.E.allMotiveType η ls Expr.var l (.inl t) =
      ((((L.E.get η).block.indices t){ls}).snoc (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩)).pi (.sort l) := by
    intro t
    rw [Env.allMotiveType_inl]
    unfold Inductive.motiveType Inductive.motiveTele
    rw [indexTele_var_eq]
  refine stackedGroup_canon hn hΓP hok1 (fun t => L.E.allMotiveType η ls Expr.var l (.inl t)) hcanonM Mv hMlen
    (fun t => ?_) hnd hdisj
  obtain ⟨W, T, Δ₀, ty, tyI, eI, qsI, xM, nI, R, ty', occ, tyM, aM, hinst, hpeel, hR, hd, hpt, hlit, hEq, hpw,
    hloc, hlen, hres, hco, hMR, hMv, haM⟩ := hfam t
  rw [hMv] at haM
  obtain ⟨A, hAD, hAP, hmb, hAE⟩ := familyMotive_read hG (hcanonT t) hn hinst hpeel hR hd hpt hlit hEq hok1 hΓP hpw
    hloc hlen hres hco hus hlsF hMR hu haM
  refine ⟨aM, A, by rw [hMv]; exact haM, hAD, hAP, by rw [hMv]; exact hmb, ?_⟩
  rw [hBs t]
  exact hAE


/-- The facts a family contributes to the recursor rows: its former's type reads as a type convertible to the public
`Π params, Π indices, Sort`, a literal Π chain, and the `MotiveCert` walk opens its indices, major premise and motive
`iq` with the major premise at the family's name applied to the parameters and indices. -/
def FamilyRowFacts (L : LogicalWorld) (gs : Option inductive.Gadgets) {ι : IndSig} (η : Head L.ζ (.inductive ι))
    (ls : Fin ι.nlevels → Level L.ps.length) (pqs : List (U32 × RawTerm)) (us : List U32) (elim : U32)
    (t : Fin ι.nsorts) (ty : U32) (iq : List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm)) : Prop :=
  ∃ (W : World) (T : LocalTable) (Δ₀ : Ctx) (tyI eI nI : U32) (R : RawTerm) (ty' : Expr L.ζ L.ps.length 0)
    (occ : Occurrence) (tyM aM : U32),
    InstPis W T Δ₀ L.nodes ty pqs tyI ∧ PiPeel W T Δ₀ L.nodes gs tyI iq.1 eI ∧ RawTermDenotes L.nodes ty R ∧
    R.maxBound = 0 ∧
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
    ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
    (∀ j < pqs.length + iq.1.length, ∃ a b, rawPiPeel R j = some (.pi a b)) ∧
    L.E[.nil] ⊢ ty' ≡ ((L.E.get η).block.params{ls} ++ ((L.E.get η).block.indices t){ls}).pi
      (.sort ((L.E.get η).block.level{ls})) typ ∧
    (pqs ++ iq.1 ++ [iq.2.1]).Pairwise (fun a b => a.1.val < b.1.val) ∧
    (∀ q ∈ iq.1, ∃ a, RawTermDenotes L.nodes a q.2) ∧ iq.1.length = ι.nindices t ∧
    L.B.resolve nI = some occ ∧ L.B.coord occ = some (.ind η t) ∧
    iq.2.1.2 = majorRaw nI us pqs iq.1 ∧ iq.2.2.2 = motiveRaw iq.1 iq.2.1.1 iq.2.1.2 elim ∧
    RawTermDenotes L.nodes tyM iq.2.1.2 ∧ RawTermDenotes L.nodes aM iq.2.2.2

/-- **A recursor row from the certificates.** Given the families' facts, the parameter walk of the first family,
and the minor premise group, the row `recTyRaw` of family `s` reads as a type convertible to the public recursor
head's type. -/
theorem recrRow_build {L : LogicalWorld} {gs : Option inductive.Gadgets}
    (hG : ∀ g, gs = some g → GadgetsSound L g.unary.val g.binary.val)
    {ι : IndSig} {η : Head L.ζ (.inductive ι)} (h0 : ι.nnested = 0) (s : Fin ι.nsorts)
    {ls : Fin ι.nlevels → Level L.ps.length} {l : Level L.ps.length} {dec : IndBlockDecor L.E η}
    (hcanonM : L.E[(L.E.get η).block.params{ls} ++ L.E.primaryMotiveBinders η ls l] ⊢ ok)
    (hcanonT : ∀ t : Fin ι.nsorts, L.E[(L.E.get η).block.params{ls} ++
      (((L.E.get η).block.indices t){ls}).snoc (.ind η t ls (fun i => (Expr.var i).wkN (ι.nindices t))
        fun index => .var ⟨ι.nparams + index.val, by omega⟩)] ⊢ ok)
    (hTele : L.E[publicRecrTele L.E η (.inl s) ls l dec] ⊢ ok)
    (hret : L.E[publicRecrTele L.E η (.inl s) ls l dec] ⊢ ι.recrBody (.inl s) typ)
    (pqs : List (U32 × RawTerm)) (hlenP : pqs.length = ι.nparams)
    (hlocP : ∀ q ∈ pqs, ∃ a, RawTermDenotes L.nodes a q.2)
    (Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))) (hIs : Is.length = ι.nsorts)
    (tys : Fin ι.nsorts → U32) {us : List U32} {elim : U32}
    (hfam : ∀ t : Fin ι.nsorts, FamilyRowFacts L gs η ls pqs us elim t (tys t) (Is[t.val]'(by omega)))
    {W0 : World} {T0 : LocalTable} {Δ0 : Ctx} {e0 : U32} (h0s : 0 < ι.nsorts)
    (hpeel0 : PiPeel W0 T0 Δ0 L.nodes gs (tys ⟨0, h0s⟩) pqs e0)
    {lsL : List (Level L.ps.length)} (hus : List.Forall₂ (UnivDenotes L.srcLevels L.ps L.hnodup) us lsL)
    (hlsF : listToFinFun lsL ι.nlevels = some ls) (hu : UnivDenotes L.srcLevels L.ps L.hnodup elim l)
    (Miv : List (U32 × RawTerm))
    (hndAll : ((pqs ++ Is.map (·.2.2) ++ Miv ++ (Is[s.val]'(by omega)).1 ++
      [(Is[s.val]'(by omega)).2.1]).map (·.1)).Nodup)
    (hMinors : ∀ (c2 : List U32) (_ : c2 = ((Is.map (·.2.2)).map (·.1)).reverse ++ (pqs.map (·.1)).reverse)
      (Δ1 : Metalean.Ctx L.ζ L.ps.length 0 (0 + ((pqs.map (·.1)).reverse).length))
      (ΔM : Metalean.Ctx L.ζ L.ps.length (0 + ((pqs.map (·.1)).reverse).length) (0 + c2.length))
      (hn : ι.nparams = 0 + ((pqs.map (·.1)).reverse).length) (hm2 : ι.motivesEnd = 0 + c2.length),
      CtxEquiv L.E Δ1 (ctxRecast rfl hn ((L.E.get η).block.params{ls})) →
      L.E[Δ1 ++ ΔM] ⊢ ok →
      CtxEquiv L.E (Δ1 ++ ΔM) (ctxRecast rfl hm2 ((L.E.get η).block.params{ls} ++
        L.E.primaryMotiveBinders η ls l ++ L.E.auxMotiveBinders η ls l)) →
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
        CtxEquiv L.E ((Δ1 ++ ΔM) ++ ΔMi) (ctxRecast rfl hm3 ((L.E.get η).block.params{ls} ++
          L.E.primaryMotiveBinders η ls l ++ L.E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders L.E η ls dec)))
    {e : U32} (he : RawTermDenotes L.nodes e (recTyRaw pqs (Is.map (·.2.2)) Miv (Is[s.val]'(by omega)))) :
    ∃ ty₀ : Expr L.ζ L.ps.length 0,
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) e ty₀ ∧
      ExprProjTeleOK L.E L.B L.nodes e ty₀ ∧
      L.E[.nil] ⊢ (recrHeadSpecWithPerm L.E η (.inl s) ls l dec).type ≡ ty₀ typ := by
  -- the parameters, from the first family's former
  obtain ⟨W, T, Δ₀, tyI, eI, nI, R0, ty'0, occ, tyM, aM, -, -, hR0, hmb0, hd0, hpt0, hlit0, hEq0, hpw0, -, -, -, -,
    -, -, -, -⟩ := hfam ⟨0, h0s⟩
  obtain ⟨Δ1, hn, h1, hok1, hΓP, -⟩ := params_build (B := (((L.E.get η).block.indices ⟨0, h0s⟩){ls}).pi
      (.sort ((L.E.get η).block.level{ls}))) hG hpeel0
    (List.Pairwise.sublist (List.sublist_append_left _ _) (List.Pairwise.sublist (List.sublist_append_left _ _) hpw0))
    hlocP hR0 hmb0 hd0 hpt0 (fun j hj => hlit0 j (by omega)) (by rw [← ctx_pi_append]; exact hEq0) hlenP
  -- the motives
  have hMlen : (Is.map (·.2.2)).length = ι.nsorts := by simp [hIs]
  have hndA := hndAll
  rw [List.map_append, List.map_append, List.map_append, List.map_append] at hndA
  have hndPM : ((pqs.map (·.1)) ++ ((Is.map (·.2.2)).map (·.1))).Nodup :=
    hndA.of_append_left.of_append_left.of_append_left
  obtain ⟨c2, ΔM, hm, hc2, h2, hok2, hctx2⟩ := motives_build hG hn hok1 hΓP hcanonM hcanonT (Is.map (·.2.2)) hMlen
    hus hlsF hu (fun t => by
      obtain ⟨W, T, Δ₀, tyI, eI, nI, R, ty', occ, tyM, aM, hinst, hpeel, hR, -, hd, hpt, hlit, hEq, hpw, hloc, hlen,
        hres, hco, hmaj, hmot, hMR, haM⟩ := hfam t
      refine ⟨W, T, Δ₀, tys t, tyI, eI, (Is[t.val]'(by omega)).1, (Is[t.val]'(by omega)).2.1.1, nI, R, ty', occ, tyM,
        aM, hinst, hpeel, hR, hd, hpt, hlit, hEq, ?_, hloc, hlen, hres, hco, by rw [← hmaj]; exact hMR, ?_, ?_⟩
      · rw [← hmaj]; exact hpw
      · simp only [List.getElem_map]; rw [hmot, hmaj]
      · simp only [List.getElem_map]; exact haM)
    (List.nodup_append.mp hndPM).2.1
    (fun x hx hxP => (List.nodup_append.mp hndPM).2.2 _ (List.mem_reverse.mp hxP) _ hx rfl)
  -- the auxiliary motives are empty
  have hm2 : ι.motivesEnd = 0 + c2.length := by simp only [IndSig.motivesEnd, h0]; omega
  have hctx2' : CtxEquiv L.E (Δ1 ++ ΔM) (ctxRecast rfl hm2 ((L.E.get η).block.params{ls} ++
      L.E.primaryMotiveBinders η ls l ++ L.E.auxMotiveBinders η ls l)) := by
    unfold Env.auxMotiveBinders
    rw [ctxRecast_append_ofTypes_zero h0 _ _ hm]
    exact hctx2
  -- the minor premises
  obtain ⟨c3, ΔMi, hm3, hc3, h3, hok3, hctx3⟩ := hMinors c2 hc2 Δ1 ΔM hn hm2 hΓP hok2 hctx2' h1 h2
  have hsumA : Fin.sum ι.auxNctors = 0 := fin_sum_eq_zero _ h0
  have hce : ι.casesEnd = 0 + c3.length := by simp only [IndSig.casesEnd, hsumA]; omega
  have hctx3' : CtxEquiv L.E ((Δ1 ++ ΔM) ++ ΔMi) (ctxRecast rfl hce ((L.E.get η).block.params{ls} ++
      L.E.primaryMotiveBinders η ls l ++ L.E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders L.E η ls dec ++
      publicAuxCaseBinders L.E η ls dec)) := by
    unfold publicAuxCaseBinders
    rw [ctxRecast_append_ofTypes_zero hsumA _ _ hm3]
    exact hctx3
  -- the family's own indices
  obtain ⟨W, T, Δ₀, tyI, eI, nI, R, ty', occ, tyM, aM, hinst, hpeel, hR, -, hd, hpt, hlit, hEq, hpw, hloc, hlen,
    hres, hco, hmaj, hmot, hMR, haM⟩ := hfam s
  obtain ⟨cI, ΔI, hbI, hcI, hI, hokI, hmbI, hctxI⟩ := family_indices_canon (Idx := ((L.E.get η).block.indices s){ls})
    hG hn hinst hpeel hR hd hpt hlit hEq hok1 hΓP
    (List.Pairwise.sublist (List.sublist_append_left _ _) hpw) hloc hlen
  have hc3' : c3 = ((Miv.map (·.1)).reverse ++ ((Is.map (·.2.2)).map (·.1)).reverse) ++ (pqs.map (·.1)).reverse := by
    rw [hc3, hc2, List.append_assoc]
  have hlen3 : c3.length = Miv.length + ι.nsorts + ι.nparams := by rw [hc3, hc2]; simp [hIs, hlenP]; omega
  have hc3r : c3 = ((pqs ++ Is.map (·.2.2) ++ Miv).map (·.1)).reverse := by
    rw [hc3, hc2]; simp [List.reverse_append, List.map_append]
  have hndPre : ((pqs ++ Is.map (·.2.2) ++ Miv ++ (Is[s.val]'(by omega)).1).map (·.1)).Nodup := by
    have := hndAll; rw [List.map_append] at this; exact this.of_append_left
  have hndC3 : c3.Nodup := by
    rw [hc3r]; rw [List.map_append] at hndPre; exact List.nodup_reverse.mpr hndPre.of_append_left
  have hfr : ∀ q ∈ (Is[s.val]'(by omega)).1, q.1 ∉ c3 := by
    intro q hq hm
    rw [hc3r, List.mem_reverse] at hm
    rw [List.map_append] at hndPre
    exact (List.nodup_append.mp hndPre).2.2 _ hm _ (List.mem_map_of_mem hq) rfl
  have hΓX : L.E[Δ1 ++ (ΔM ++ ΔMi)] ⊢ ok := by rw [← Tele.append_assoc]; exact hok3
  have hΓQ : CtxEquiv L.E (Δ1 ++ (ΔM ++ ΔMi)) (ctxRecast rfl hce ((L.E.get η).block.params{ls} ++
      L.E.primaryMotiveBinders η ls l ++ L.E.auxMotiveBinders η ls l ++ publicPrimaryCaseBinders L.E η ls dec ++
      publicAuxCaseBinders L.E η ls dec)) := by rw [← Tele.append_assoc]; exact hctx3'
  obtain ⟨Δ4, hb4, h4, hok4, hctx4⟩ := ownIndices_canon hc3' hΓX hn hce hΓQ hbI hI hokI hmbI hctxI hfr hndC3
  rw [← Tele.append_assoc] at h4 hok4 hctx4
  -- the major premise and the body
  have hle : ι.nparams + ι.nsorts ≤ ι.casesEnd := by simp only [IndSig.casesEnd, IndSig.motivesEnd]; omega
  have hiq : (Is[s.val]'(by omega)).2.1 = ((Is[s.val]'(by omega)).2.1.1, majorRaw nI us pqs (Is[s.val]'(by omega)).1) := by
    rw [← hmaj]
  have hceL : (pqs ++ Is.map (·.2.2) ++ Miv).length = ι.casesEnd := by
    have := hm3; simp only [IndSig.motivesEnd, h0] at this
    simp only [List.length_append, List.length_map, hIs, hlenP, IndSig.casesEnd, IndSig.motivesEnd, hsumA, h0]
    omega
  have hcanon := hTele
  rw [publicRecrTele_inl_eq] at hcanon
  obtain ⟨Δ5, hb5, h5, hok5, hctx5, hbody⟩ := tail_canon (ls := ls) hle pqs (Is.map (·.2.2)) Miv
    (Is[s.val]'(by omega)).1 (Is[s.val]'(by omega)).2.1.1 hres hco hus hlsF (by rw [← hmaj]; exact hMR) hlenP
    (by simp [hIs]) hMlen hceL hlen rfl (by rw [← hiq]; exact hndAll)
    (by rw [hcI, hc3r]; simp [List.map_append, List.reverse_append]) hok4 hb4 hctx4 hcanon
  have hnd5 : ((Is[s.val]'(by omega)).2.1.1 :: (cI ++ c3)).Nodup := by
    have hc5 : (Is[s.val]'(by omega)).2.1.1 :: (cI ++ c3) = ((pqs ++ Is.map (·.2.2) ++ Miv ++
        (Is[s.val]'(by omega)).1 ++ [(Is[s.val]'(by omega)).2.1]).map (·.1)).reverse := by
      rw [hcI, hc3r]; simp [List.map_append, List.reverse_append]
    rw [hc5]
    exact List.nodup_reverse.mpr hndAll
  have heqB : recBodyRaw ((Is[s.val]'(by omega)).1, ((Is[s.val]'(by omega)).2.1.1, majorRaw nI us pqs
      (Is[s.val]'(by omega)).1), (Is.map (·.2.2))[s.val]'(by simp [hIs])) = recBodyRaw (Is[s.val]'(by omega)) := by
    simp [recBodyRaw]
  refine recrType_assemble (s := s) (dec := dec) (l := l) h1 h2 h3 h4 (by rw [hiq]; exact h5) hnd5 hb5
    (fun {eb} heb => by
      have := hbody (by rw [heqB]; exact heb)
      rw [← recrBody_eq_bodyC] at this
      exact this) hok5 (by rw [publicRecrTele_inl_eq]; exact hctx5) hret he


end Layered.Check

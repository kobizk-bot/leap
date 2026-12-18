module

public import Model.Inductive.BlockPred
public import Model.Inductive.ZeroIh
public import Model.Inductive.ZeroIhChild
public import Model.Inductive.ZeroBacked
public import Model.Inductive.ZeroRank
public import Model.Inductive.FlatSupport

/-!
# Block model-support assembly (`Model.Inductive.BlockSupport`)

Assembles `block_supported : BlockSupportedFn` from:
- `flat_setSupported` (`Model.Inductive.FlatSupport`) for flat blocks (`syn.registry = []`);
- `block_nestedSupported₀_of` (`Model.Inductive.ZeroRank`), `zero_ihChild`
  (`Model.Inductive.ZeroIhChild`), `recBacked_of_matched` (`Model.Inductive.ZeroIh`), and
  `backed_of_matched` for nested blocks (`syn.registry ≠ []`).
-/

@[expose] public section

namespace Model

open Metalean CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead DExpr)

/-- Ordinary-child edge backing under a matched head on a nested container's auxiliary member. -/
theorem backed_of_matched
    (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (k₀ : Fin syn.registry.length)
    (i : InstalledBlock P (bev.entry k₀).η)
    (F : FamilyMap P b syn bev gp pos k₀ i)
    (famIdx : (nestedStates P b syn bev k₀).sig.SortIdx → Fin syn.registry.length)
    (hfam : ∀ s' : Fin (nestedStates P b syn bev k₀).sig.nsorts,
      famIdx (.inl s') = sibEntry P b syn bev hprov gp k₀ s')
    (hfam' : ∀ a₂ : Fin (nestedStates P b syn bev k₀).sig.nnested,
      famIdx (.inr a₂) = F.famAux (a₂.cast (installed_dims i).2))
    (a₁ : Fin (nestedStates P b syn bev k₀).sig.nnested)
    (c₁ : Fin ((nestedStates P b syn bev k₀).sig.auxNctors a₁))
    (hSk : StateEqNoRec P.E (blockOf P b syn bev)
      (nestedStates P b syn bev (famIdx (.inr a₁)))
      ((nestedStates P b syn bev k₀).fam (.inr a₁)))
    (fd : Fin ((nestedStates P b syn bev (famIdx (.inr a₁))).sig.ctors
      (nestedStates P b syn bev (famIdx (.inr a₁))).sort
      ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        hSk.nctors_eq.symm)).nfields)
    (his : (nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
      ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        hSk.nctors_eq.symm)).isChild fd = true)
    (a' : Fin syn.registry.length)
    (htgt : ((nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
      ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        hSk.nctors_eq.symm)).ordChild fd his).target = .inr a')
    {tCt tDom bDom : DExpr SessionHead}
    (htC : (i.syn.outss[i.b.types.length + a₁.val]?.bind (·[c₁.val]?)) = some tCt)
    (htD : DExpr.piDomainAt tCt
      (wr bev (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm) fd).val = some tDom)
    (hm : matchedHead P b syn gp (gp.groupOf k₀) F.famAux tDom bDom = some (.priv a'.val)) :
    NestedOrdEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) famIdx a₁ c₁
      hSk
      ((nestedCtorValid hlay bev hprov (famIdx (.inr a₁))
        ((c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
          hSk.nctors_eq.symm)).ordChild fd his)
      a' htgt := by
  let S := nestedStates P b syn bev
  let st₀ := S k₀
  let c_k := (c₁.cast ((P.E.get st₀.head).block.auxSorts a₁).nctors_eq.symm).cast hSk.nctors_eq.symm
  -- The `(M8)` IH slot `f` at the child's position, read off the installing step:
  have hslot : ∃ f : Fin (st₀.sig.auxCtors a₁ c₁).nIhs,
      ((st₀.sig.auxCtors a₁ c₁).ihFieldPos f).val = fd.val ∧
      a' = famIdx ((st₀.sig.auxCtors a₁ c₁).ihTarget f) := by
    let a₁' : Fin i.syn.registry.length := a₁.cast (installed_dims i).2
    have hka : famIdx (.inr a₁) = F.famAux a₁' := hfam' a₁
    have hocc : (syn.registry[famIdx (.inr a₁)]).key.containerOcc = (i.syn.registry[a₁']).key.containerOcc :=
      (congrArg (fun x : Fin syn.registry.length => (syn.registry[x]).key.containerOcc) hka).trans (F.key a₁').1
    obtain ⟨hJ_a, hs_a⟩ := entry_installed_sig P b syn bev i a₁' _ hocc
    have hη_a : HEq (bev.entry (famIdx (.inr a₁))).η (((i.bev.entry a₁').η.map (.step .refl)).map i.ext.sigs) := by
      have hc1 := ((blockRoles_extends i.P₀ i.b i.syn i.bev).trans i.roles).coord_mono _ _
        (i.bev.reads.2.2.2.2.2.1 a₁').1
      have hck := (bev.reads.2.2.2.2.2.1 (famIdx (.inr a₁))).1
      rw [hocc] at hck
      obtain ⟨_, hη, _⟩ := RoleCoord.ind.inj (Option.some.inj (hck.symm.trans hc1))
      rw [head_map_comp_zi]
      exact (heq_head_map_prefix _ _ _ _ hη).symm
    have hcong : ∀ {J₁ J₂ : IndSig} (hJ : J₁ = J₂) {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts}
        (hs : HEq s₁ s₂), J₁.nctors s₁ = J₂.nctors s₂ ∧ ∀ (cA : Fin (J₁.nctors s₁)) (cB : Fin (J₂.nctors s₂)),
          cA.val = cB.val → (J₁.ctors s₁ cA).nfields = (J₂.ctors s₂ cB).nfields := by
      intro _ _ hJ; subst hJ; intro _ _ hs; cases hs
      exact ⟨rfl, fun cA cB hc => by rw [Fin.ext hc]⟩
    obtain ⟨hnc, hnf⟩ := hcong hJ_a hs_a
    let c₁' : Fin ((i.bev.entry a₁').J.nctors (i.bev.entry a₁').sort) := ⟨c_k.val, hnc ▸ c_k.isLt⟩
    have hfamC : ∀ s' : Fin i.b.types.length,
        famIdx (sortIdxCast i.sig_eq (Sum.inl s')) =
          sibEntry P b syn bev hprov gp k₀ (s'.cast (congrArg IndSig.nsorts i.sig_eq)) := by
      intro s'
      exact (congrArg famIdx (sortIdx_inl_cast_zi i.sig_eq s')).trans (hfam _)
    have hfamC' : ∀ a₂ : Fin i.syn.registry.length,
        famIdx (sortIdxCast i.sig_eq (Sum.inr a₂)) = F.famAux a₂ := by
      intro a₂
      exact (congrArg famIdx (sortIdx_inr_cast_zi i.sig_eq a₂)).trans
        ((hfam' _).trans (congrArg F.famAux (Fin.ext rfl)))
    have hfdK : fd.val < ((bev.entry (famIdx (.inr a₁))).J.ctors (bev.entry (famIdx (.inr a₁))).sort c_k).nfields :=
      fd.isLt
    have hpK : fd.val <
        (bev.entry (famIdx (.inr a₁))).J.allCtorArity (.inl (bev.entry (famIdx (.inr a₁))).sort) c_k := by
      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]
      omega
    have hpI : fd.val < (i.bev.entry a₁').J.allCtorArity (.inl (i.bev.entry a₁').sort) c₁' := by
      have := hnf c_k c₁' rfl
      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at this ⊢
      omega
    have core := matchedHead_gives_ihSlot_core P b syn bev hprov hlay gp pos k₀ i F
      (fun t => famIdx (sortIdxCast i.sig_eq t)) hfamC hfamC' a₁' c₁' (famIdx (.inr a₁)) hJ_a hη_a hs_a c_k rfl
      ⟨_, hpK⟩ ⟨_, hpI⟩ rfl htC htD a' hm
    have htr : ∀ {J₁ J₂ : IndSig} (h : J₁ = J₂) {X : Type} (fam : J₂.SortIdx → X)
        {b₁ : Fin J₁.nnested} {b₂ : Fin J₂.nnested} (hb : b₁.val = b₂.val)
        {d₁ : Fin (J₁.auxNctors b₁)} {d₂ : Fin (J₂.auxNctors b₂)} (hd : d₁.val = d₂.val) (m : Nat) (k : X)
        (H : ∃ g : Fin (J₁.auxCtors b₁ d₁).nIhs,
          ((J₁.auxCtors b₁ d₁).ihFieldPos g).val = m ∧ k = fam (sortIdxCast h ((J₁.auxCtors b₁ d₁).ihTarget g))),
        ∃ g : Fin (J₂.auxCtors b₂ d₂).nIhs,
          ((J₂.auxCtors b₂ d₂).ihFieldPos g).val = m ∧ k = fam ((J₂.auxCtors b₂ d₂).ihTarget g) := by
      intro _ _ h; subst h
      intro _ _ _ _ hb _ _ hd _ _ H
      obtain rfl := Fin.ext hb
      obtain rfl := Fin.ext hd
      exact H
    exact htr i.sig_eq famIdx rfl rfl fd.val a' core
  obtain ⟨f, hf_pos, hk'⟩ := hslot
  have hSk' : StateEqNoRec P.E (blockOf P b syn bev) (S a') (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)) := by
    rw [hk']
    cases ht : (st₀.sig.auxCtors a₁ c₁).ihTarget f with
    | inl s' =>
      rw [hfam s']
      exact sibEntry_state P b syn bev hprov gp k₀ s'
    | inr a₂ =>
      rw [hfam' a₂]
      exact famAux_state P b syn bev gp pos k₀ i F a₂
  exact ordBacked_of_ihSlot P.wf (blockOf_wf P b syn bev hlay) S st₀ (nestedStates_paramsTyping P b syn bev k₀)
    famIdx a₁ c₁ hSk _ a' htgt f hf_pos hk' hSk' (by
      have h1 := (TeleWFR.map (K₂ := .noRec) (Env.Prefix.step (E₁ := P.E)
        (entry := .inductive (blockOf P b syn bev)) .refl) (fun _ _ _ => trivial)
        (blockOf_wf P b syn bev hlay).params).appendCtxWF .nil
      have h2 : (P.E.snoc (.inductive (blockOf P b syn bev)))[Ctx.nil ++
          (blockOf P b syn bev).params.map (Sigs.Prefix.step .refl)] ⊢[.noRec] ok := h1
      rwa [Tele.nil_append] at h2)

private theorem entry_installed_nonempty (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (hprov : P.Provenance) (gp : GroupPartition P.rows syn.registry)
    (k₀ : Fin syn.registry.length) : Nonempty (InstalledBlock P (bev.entry k₀).η) := by
  obtain ⟨row, hrow, hnm, _, _, np, ni, cs, rec, refl, res, idx, hk, _, _⟩ := gp.entriesOK k₀
  have hcoord : P.ρ.coord row.name = some (.ind (bev.entry k₀).η (bev.entry k₀).sort) := by
    rw [hnm]; exact (bev.reads.2.2.2.2.2.1 k₀).1
  obtain ⟨rc, _, _, _, hrc, _, _, _, _, _, hform, _, _, _⟩ := P.denotes.reads row hrow
  obtain ⟨ι', η', s', dec, hrcEq, hdec, _⟩ := hform _ _ _ _ _ _ _ _ _ hk
  rw [hcoord, hrcEq] at hrc
  cases hrc
  exact Pred.installed_of_indDecor hprov hdec

/-- Nested rank for a zero-capable block containing at least one nested container. -/
theorem zero_rank_nested (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hzero : ∃ φ, syn.resultLevel.eval φ = 0)
    (hnest : ∃ a : Fin syn.registry.length, 0 < (bev.entry a).J.nnested) :
    ∃ (famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
        Fin syn.registry.length) (rank : Fin syn.registry.length → Nat)
      (hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
        ((nestedStates P b syn bev k₀).fam t)),
      (∀ k₀, famIdx k₀ (.inl (nestedStates P b syn bev k₀).sort) = k₀) ∧
      ∀ k₀, NestedRankAt (nestedStates P b syn bev) (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
        famIdx rank hstate k₀ := by
  obtain ⟨gp, pos, hFam⟩ := familyMap_of_layout P b syn bev hprov hlay hzero hnest
  let inst : ∀ k₀ : Fin syn.registry.length, InstalledBlock P (bev.entry k₀).η :=
    fun k₀ => Classical.choice (entry_installed_nonempty P b syn bev hprov gp k₀)
  let Fam : ∀ k₀, FamilyMap P b syn bev gp pos k₀ (inst k₀) :=
    fun k₀ => Classical.choice (hFam k₀ (inst k₀))
  let famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
      Fin syn.registry.length := fun k₀ t =>
    match t with
    | .inl s => sibEntry P b syn bev hprov gp k₀ s
    | .inr a₂ => (Fam k₀).famAux (a₂.cast (installed_dims (inst k₀)).2)
  let hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
      ((nestedStates P b syn bev k₀).fam t) := fun k₀ t => by
    cases t with
    | inl s => exact sibEntry_state P b syn bev hprov gp k₀ s
    | inr a₂ => exact famAux_state P b syn bev gp pos k₀ (inst k₀) (Fam k₀) a₂
  refine ⟨famIdx, fun k => pos (gp.groupOf k), hstate,
    fun k₀ => sibEntry_self P b syn bev hprov hlay gp k₀, ?_⟩
  exact zero_rank_nested_of P b syn bev hprov hlay gp pos inst Fam famIdx
    (fun _ _ => rfl) (fun _ _ => rfl) hstate
    (fun k₀ a₁ c₁ fd his a' htgt _ _ _ _ htC _ htD _ hm =>
      backed_of_matched P b syn bev hprov hlay gp pos k₀ (inst k₀) (Fam k₀) (famIdx k₀)
        (fun _ => rfl) (fun _ => rfl) a₁ c₁ (hstate k₀ (.inr a₁)) fd his a' htgt htC htD hm)
    (fun k₀ a₁ c₁ r_k _ _ _ _ htC hbC htD hbD hm =>
      recBacked_of_matched P b syn bev hprov hlay gp pos k₀ (inst k₀) (Fam k₀) (famIdx k₀)
        (fun _ => rfl) (fun _ => rfl) a₁ c₁ (hstate k₀ (.inr a₁)) r_k htC hbC htD hbD hm)

/-- Model support for every accepted safe inductive block. -/
theorem block_supported : BlockSupportedFn := by
  intro P b syn rs hpos bev hprov
  by_cases hreg : syn.registry = []
  · exact flat_setSupported P b syn bev hreg
  · refine Or.inr ⟨(List.length_pos_of_ne_nil hreg).ne', ?_⟩
    exact block_nestedSupported₀_of P b syn bev hprov hpos
      (zero_ihChild P b syn bev hpos hprov)
      (zero_rank_nested P b syn bev hprov hpos)

end Model

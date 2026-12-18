module

public import Model.Inductive.Corresp
public import Model.Inductive.RecRules

/-!
# Inductive block predecessor extension (`Model.Inductive.BlockPred`)

Defines `BlockCheckEv`, `blockPred` (parameterized by `Entry.SetSupported`), and proves
`blockPred_rows`, `blockPred_provenance`, `blockPred_safe_shape`, plus the parameterized façade
operations `extendBlock_of_supported`, `extendBlock_rows_of_supported`,
`provenance_block_of_supported`, `extendBlock_unsafe_of_supported`, and
`extendBlock_safe_shape_of_supported`. Consistently uses `bev' := canonBlockEv P b syn hpos hres bev`
across `blockOf`, `blockRoles`, `block_wf`, `blockOf_rowsDenote`, `InstalledBlock`, and `SetSupported`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

/-- Typed check evidence for an inductive block over predecessor `P`. -/
def BlockCheckEv (P : Pred) (b : BlockDecl) (rs : List Row) : Type :=
  b.isUnsafe = false → (∀ r ∈ rs, r.name ∉ P.rows.map (·.name)) →
    Σ syn : BlockSyn b, PLift (BlockLayoutPos P.rows b syn rs) × BlockEv P b syn

/-- Extended predecessor for a safe inductive block, parameterized by its model-support witness
at `bev' := canonBlockEv P b syn hpos hres bev`. -/
noncomputable def blockPred (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hres : ∀ r ∈ rs, ReservedOK P.rows r)
    (syn : BlockSyn b) (hpos : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hsupp : Entry.SetSupported P.E (.inductive (blockOf P b syn (canonBlockEv P b syn hpos hres bev)))) :
    Pred :=
  let bev' := canonBlockEv P b syn hpos hres bev
  { ζ         := P.ζ.snoc (.inductive (blockSig P b syn bev'))
    E         := P.E.snoc (.inductive (blockOf P b syn bev'))
    pre       := P.pre.step
    wf        := block_wf P b syn bev' hpos
    rows      := P.rows ++ rs
    ρ         := blockRoles P b syn bev'
    denotes   := blockOf_rowsDenote P b syn hfresh hpos hres bev
    supported := P.supported.step hsupp }

theorem blockPred_rows (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hres : ∀ r ∈ rs, ReservedOK P.rows r)
    (syn : BlockSyn b) (hpos : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hsupp : Entry.SetSupported P.E (.inductive (blockOf P b syn (canonBlockEv P b syn hpos hres bev)))) :
    (blockPred P hfresh hres syn hpos bev hsupp).rows = P.rows ++ rs :=
  rfl

private theorem ctx_map_refl_bp {ζ : Sigs} {ℓ m : Nat} :
    ∀ {n : Nat} (Γ : Ctx ζ ℓ m n), Γ.map Sigs.Prefix.refl = Γ
  | _, .nil => rfl
  | _, .snoc Γ t => by
    change Ctx.snoc (Γ.map Sigs.Prefix.refl) (t.map Sigs.Prefix.refl) = Ctx.snoc Γ t
    rw [ctx_map_refl_bp Γ]
    exact congrArg (Ctx.snoc Γ) ((Expr.functor ℓ _).map_id_apply _ t)

private theorem roles_extends_refl {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Roles E pre) : Roles.Extends ρ ρ Env.Prefix.refl where
  pre_sigs := rfl
  coord_mono n rc h := by
    have hmap : rc.map (Env.Prefix.refl (E := E)).sigs = rc := by
      cases rc <;> rfl
    rwa [hmap]
  indDecor_mono η d h := by
    have hmap : d.map (Env.Prefix.refl (E := E)) = d := by
      cases d
      simp only [IndBlockDecor.map]
      congr 1
      funext s c
      exact ctx_map_refl_bp _
    rwa [hmap]

theorem blockPred_provenance (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hres : ∀ r ∈ rs, ReservedOK P.rows r)
    (syn : BlockSyn b) (hpos : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hsupp : Entry.SetSupported P.E (.inductive (blockOf P b syn (canonBlockEv P b syn hpos hres bev))))
    (hprov : P.Provenance) :
    (blockPred P hfresh hres syn hpos bev hsupp).Provenance := by
  let bev' := canonBlockEv P b syn hpos hres bev
  intro ι₀ η₀ hpos₀
  exact provenance_ext (P := P) (P' := blockPred P hfresh hres syn hpos bev hsupp)
    (Env.Prefix.step .refl)
    (blockRoles_extends P b syn bev')
    (fun r hr => List.mem_append_left rs hr)
    (fun {ι} η' hnot _ => by
      cases η' with
      | here =>
        exact ⟨{
          P₀ := P
          b := b
          syn := syn
          rs := rs
          bev := bev'
          ext := Env.Prefix.refl
          sig_eq := rfl
          layout := hpos
          rows_sub := fun _ hr => hr
          head_eq := rfl
          roles := roles_extends_refl (blockRoles P b syn bev')
        }⟩
      | there η₀ => exact absurd rfl (hnot η₀))
    hprov η₀ hpos₀

theorem blockPred_safe_shape (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hfresh : BlockFresh P.rows flagged rs) (hres : ∀ r ∈ rs, ReservedOK P.rows r)
    (syn : BlockSyn b) (hpos : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hsupp : Entry.SetSupported P.E (.inductive (blockOf P b syn (canonBlockEv P b syn hpos hres bev)))) :
    let P' := blockPred P hfresh hres syn hpos bev hsupp
    ∃ (ι : IndSig) (I : Metalean.Inductive P.ζ ι)
      (ρ' : Roles (P.E.snoc (.inductive I)) P.pre.step),
      (⟨P'.ζ, P'.E, P'.pre, P'.ρ⟩ :
        Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Roles E pre) =
      ⟨P.ζ.snoc (.inductive ι), P.E.snoc (.inductive I), P.pre.step, ρ'⟩ ∧
      Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) ∧
      ι.nparams = b.params ∧
      (∃ d, ρ'.indDecor Head.here = some d) ∧
      (∃ hs : b.types.length = ι.nsorts,
        ∀ i : Fin b.types.length,
          let t := b.types[i]
          let s : Fin ι.nsorts := i.cast hs
          ρ'.coord t.sig.name = some (.ind Head.here s) ∧
          ι.nindices s = t.indices ∧
          ρ'.coord (.str t.sig.name "rec") = some (.recr Head.here (.inl s)) ∧
          (∃ r ∈ rs, r.name = t.sig.name ∧ r.params = t.sig.params ∧ r.type = t.sig.type ∧
            r.unsafeFlag = false ∧ r.partialFlag = false) ∧
          ∃ hc : t.ctors.length = ι.nctors s,
            ∀ j : Fin t.ctors.length,
              let c := t.ctors[j]
              ρ'.coord c.sig.name = some (.ctor Head.here s (j.cast hc)) ∧
              ι.allCtorArity (.inl s) (j.cast hc) = c.fields ∧
              ∃ r ∈ rs, r.name = c.sig.name ∧ r.params = c.sig.params ∧ r.type = c.sig.type ∧
                r.unsafeFlag = false ∧ r.partialFlag = false) ∧
      (∀ t₀, b.types.head? = some t₀ → ∀ a : Fin ι.nnested,
        ρ'.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr Head.here (.inr a))) ∧
      (∀ n rc, ρ'.coord n = some rc →
        (∃ rc₀, P.ρ.coord n = some rc₀ ∧ rc = rc₀.map (Sigs.Prefix.step .refl)) ∨
        (n ∈ rs.map (·.name) ∧
          ((∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
           ∃ s : ι.SortIdx, rc = .recr Head.here s))) := by
  let bev' := canonBlockEv P b syn hpos hres bev
  exact ⟨blockSig P b syn bev', blockOf P b syn bev', blockRoles P b syn bev', rfl,
    blockRoles_safe_shape (P := P) (b := b) (syn := syn) (bev := bev') hpos⟩

/-! ### Equivalence between `b.isUnsafe` and the all-safe predicate under `BlockRows` -/

private theorem isUnsafe_eq_true_of_all_safe_false {rows₀ : List Row} {flagged : List Name}
    {b : BlockDecl} {rs : List Row} (hrows : BlockRows rows₀ flagged b rs)
    (hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    b.isUnsafe = true := by
  cases hu : b.isUnsafe with
  | true => rfl
  | false =>
    exfalso
    have hpos_ex : ∃ syn : BlockSyn b, BlockLayoutPos rows₀ b syn rs := by
      have h := hrows.2.2; simp only [hu, Bool.false_eq_true, ↓reduceIte] at h; exact h
    obtain ⟨syn, hpos⟩ := hpos_ex
    have hall : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true := by
      rw [List.all_eq_true]
      intro t ht
      have ⟨htu, _, hct⟩ := hpos.2.1 t ht
      simp only [htu, Bool.not_false, Bool.true_and, List.all_eq_true]
      intro c hc
      simp [(hct c hc).1]
    rw [hall] at hflag; cases hflag

private theorem isUnsafe_eq_false_of_all_safe_true {rows₀ : List Row} {flagged : List Name}
    {b : BlockDecl} {rs : List Row} (hrows : BlockRows rows₀ flagged b rs)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true) :
    b.isUnsafe = false := by
  cases hu : b.isUnsafe with
  | false => rfl
  | true =>
    exfalso
    have huns : BlockUnsafeLayout b rs := by
      have h := hrows.2.2; simp only [hu, ↓reduceIte] at h; exact h
    obtain ⟨_, _, _, _, _, _, hne, _, _, hallU, _⟩ := huns
    cases hts : b.types with
    | nil => exact hne hts
    | cons t rest =>
      have htMem : t ∈ b.types := by rw [hts]; exact List.mem_cons_self ..
      have htTrue := (hallU t htMem).1
      have htFalse := (List.all_eq_true.mp hsafe) t htMem
      simp [htTrue] at htFalse

/-! ### Parameterized façade operations (instantiated in `Model/Inductive.lean` with `block_supported`) -/

abbrev BlockSupportedFn : Prop :=
  ∀ (P : Pred) {b : BlockDecl} {syn : BlockSyn b} {rs : List Row},
    BlockLayoutPos P.rows b syn rs → (bev : BlockEv P b syn) → P.Provenance →
    Entry.SetSupported P.E (.inductive (blockOf P b syn bev))

noncomputable def extendBlock_of_supported (hsuppFn : BlockSupportedFn)
    (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) : Pred :=
  if hs : b.isUnsafe = false then
    let ⟨syn, ⟨hpos⟩, bev⟩ := ev hs (fun r hr => (hrows.1.2 r hr).2.1)
    blockPred P hrows.1 hrows.2.1 syn hpos bev
      (hsuppFn P hpos (canonBlockEv P b syn hpos hrows.2.1 bev) hprov)
  else
    P

theorem extendBlock_rows_of_supported (hsuppFn : BlockSupportedFn)
    (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) :
    (extendBlock_of_supported hsuppFn P hrows ev hprov).rows =
      P.rows ++ rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) := by
  unfold extendBlock_of_supported
  split
  · next hs =>
    have hpos_ex : ∃ syn : BlockSyn b, BlockLayoutPos P.rows b syn rs := by
      have h := hrows.2.2; simp only [hs, Bool.false_eq_true, ↓reduceIte] at h; exact h
    obtain ⟨syn₀, hpos₀⟩ := hpos_ex
    have hfilt : rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) = rs := by
      rw [List.filter_eq_self]
      intro r hr
      have ⟨hu, hp⟩ := hpos₀.2.2.2.2.2.2.2.2.1 r hr
      simp [hu, hp]
    rw [hfilt]
    rfl
  · next hns =>
    have hu : b.isUnsafe = true := by cases hb : b.isUnsafe <;> simp_all
    have huns : BlockUnsafeLayout b rs := by
      have h := hrows.2.2; simp only [hu, ↓reduceIte] at h; exact h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hallF, _⟩ := huns
    have hfilt : rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      have ⟨hu', _⟩ := hallF r hr
      simp [hu']
    rw [hfilt, List.append_nil]

theorem provenance_block_of_supported (hsuppFn : BlockSupportedFn)
    (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance) :
    (extendBlock_of_supported hsuppFn P hrows ev hprov).Provenance := by
  unfold extendBlock_of_supported
  split
  · next hs =>
    exact blockPred_provenance P hrows.1 hrows.2.1 _ _ _ _ hprov
  · exact hprov

theorem extendBlock_unsafe_of_supported (hsuppFn : BlockSupportedFn)
    (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    extendBlock_of_supported hsuppFn P hrows ev hprov = P := by
  have hu := isUnsafe_eq_true_of_all_safe_false hrows hflag
  unfold extendBlock_of_supported
  simp [hu]

theorem extendBlock_safe_shape_of_supported (hsuppFn : BlockSupportedFn)
    (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true) :
    let P' := extendBlock_of_supported hsuppFn P hrows ev hprov
    ∃ (ι : IndSig) (I : Metalean.Inductive P.ζ ι)
      (ρ' : Roles (P.E.snoc (.inductive I)) P.pre.step),
      (⟨P'.ζ, P'.E, P'.pre, P'.ρ⟩ :
        Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Roles E pre) =
      ⟨P.ζ.snoc (.inductive ι), P.E.snoc (.inductive I), P.pre.step, ρ'⟩ ∧
      Roles.Extends P.ρ ρ' (Env.Prefix.step .refl) ∧
      ι.nparams = b.params ∧
      (∃ d, ρ'.indDecor Head.here = some d) ∧
      (∃ hs : b.types.length = ι.nsorts,
        ∀ i : Fin b.types.length,
          let t := b.types[i]
          let s : Fin ι.nsorts := i.cast hs
          ρ'.coord t.sig.name = some (.ind Head.here s) ∧
          ι.nindices s = t.indices ∧
          ρ'.coord (.str t.sig.name "rec") = some (.recr Head.here (.inl s)) ∧
          (∃ r ∈ rs, r.name = t.sig.name ∧ r.params = t.sig.params ∧ r.type = t.sig.type ∧
            r.unsafeFlag = false ∧ r.partialFlag = false) ∧
          ∃ hc : t.ctors.length = ι.nctors s,
            ∀ j : Fin t.ctors.length,
              let c := t.ctors[j]
              ρ'.coord c.sig.name = some (.ctor Head.here s (j.cast hc)) ∧
              ι.allCtorArity (.inl s) (j.cast hc) = c.fields ∧
              ∃ r ∈ rs, r.name = c.sig.name ∧ r.params = c.sig.params ∧ r.type = c.sig.type ∧
                r.unsafeFlag = false ∧ r.partialFlag = false) ∧
      (∀ t₀, b.types.head? = some t₀ → ∀ a : Fin ι.nnested,
        ρ'.coord (.str t₀.sig.name s!"rec_{a.val + 1}") = some (.recr Head.here (.inr a))) ∧
      (∀ n rc, ρ'.coord n = some rc →
        (∃ rc₀, P.ρ.coord n = some rc₀ ∧ rc = rc₀.map (Sigs.Prefix.step .refl)) ∨
        (n ∈ rs.map (·.name) ∧
          ((∃ t ∈ b.types, n = t.sig.name ∨ ∃ c ∈ t.ctors, n = c.sig.name) ∨
           ∃ s : ι.SortIdx, rc = .recr Head.here s))) := by
  have hs := isUnsafe_eq_false_of_all_safe_true hrows hsafe
  dsimp only [extendBlock_of_supported]
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  exact blockPred_safe_shape P hrows.1 hrows.2.1 _ _ _ _

end Model

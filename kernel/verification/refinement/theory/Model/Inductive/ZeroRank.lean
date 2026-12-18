module

public import Model.Inductive.ZeroGraph
public import Model.Inductive.CtorValidProof
public import SessionTheory.ListLemmas

/-!
# The rank of the zero graph

Recursive targets of the certificate (`recTarget_sib`, `recTarget_aux`), the rank of an
all-ordinary or nested registry, the IH slots of the block (`zero_ihChild`), and the assembly of
nested support (`block_supported`).
-/

@[expose] public section

namespace Model

open Metalean CategoryTheory Leap.EndStatement
open Leap.SessionTheory (SessionHead DExpr univCopy)

/-! ### 1. Generic transport along equal signatures -/

theorem roleCoord_ind_congr {ζ : Sigs} {J₁ J₂ : IndSig} (hJ : J₁ = J₂)
    {η₁ : Head ζ (.inductive J₁)} {η₂ : Head ζ (.inductive J₂)} (hη : HEq η₁ η₂)
    {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts} (hs : HEq s₁ s₂) :
    (RoleCoord.ind η₁ s₁ : RoleCoord (ζ := ζ)) = .ind η₂ s₂ := by
  subst hJ; cases hη; cases hs; rfl

theorem sortIdx_inl_of_heq {J₁ J₂ : IndSig} (hJ : J₁ = J₂) {x : J₁.SortIdx} {t : Fin J₂.nsorts}
    (h : HEq x (Sum.inl t : J₂.SortIdx)) : ∃ t' : Fin J₁.nsorts, x = .inl t' ∧ HEq t' t := by
  subst hJ; cases h; exact ⟨t, rfl, HEq.rfl⟩

theorem sortIdx_inr_of_heq {J₁ J₂ : IndSig} (hJ : J₁ = J₂) {x : J₁.SortIdx} {t : Fin J₂.nnested}
    (h : HEq x (Sum.inr t : J₂.SortIdx)) : ∃ t' : Fin J₁.nnested, x = .inr t' ∧ HEq t' t := by
  subst hJ; cases h; exact ⟨t, rfl, HEq.rfl⟩

theorem fin_val_of_heq {n m : Nat} (h : n = m) {x : Fin n} {y : Fin m} (hxy : HEq x y) :
    x.val = y.val := by
  subst h; cases hxy; rfl

section StateTransport

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

/-- The recursive target of a constructor field, read across a `StateEqNoRec`. -/
theorem StateEqNoRec.recursiveTarget_heq {st₁ st₂ : NestedState E₀ I}
    (h : StateEqNoRec E₀ I st₁ st₂) (c : Fin (st₁.sig.nctors st₁.sort))
    (r : Fin (st₁.sig.ctors st₁.sort c).nrecFields) :
    HEq ((st₁.sig.ctors st₁.sort c).recursiveTarget r)
      ((st₂.sig.ctors st₂.sort (c.cast h.nctors_eq)).recursiveTarget (r.cast (h.nrecFields_eq c))) := by
  obtain ⟨_, rfl, _⟩ := h; rfl

end StateTransport

/-- An installation of a head, read at a head equal to it up to its signature. -/
def InstalledBlock.transport {P : Pred} {J₁ J₂ : IndSig} {η₁ : Head P.ζ (.inductive J₁)}
    {η₂ : Head P.ζ (.inductive J₂)} (hJ : J₁ = J₂) (hη : HEq η₁ η₂) (i : InstalledBlock P η₁) :
    InstalledBlock P η₂ where
  P₀ := i.P₀
  b := i.b
  syn := i.syn
  rs := i.rs
  bev := i.bev
  ext := i.ext
  sig_eq := i.sig_eq.trans hJ
  layout := i.layout
  rows_sub := i.rows_sub
  head_eq := by subst hJ; cases hη; exact i.head_eq
  roles := i.roles

/-! ### 2. Entries are determined by their keys -/

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

theorem entry_eq_of_key {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {e₁ e₂ : Fin syn.registry.length}
    (hocc : (syn.registry[e₁]).key.containerOcc = (syn.registry[e₂]).key.containerOcc)
    (hsort : (syn.registry[e₁]).key.containerSort = (syn.registry[e₂]).key.containerSort)
    (hlev : (syn.registry[e₁]).key.rawLevels = (syn.registry[e₂]).key.rawLevels)
    (hpar : (syn.registry[e₁]).key.abstractedParams = (syn.registry[e₂]).key.abstractedParams) :
    e₁ = e₂ := by
  have hk : (syn.registry[e₁]).key = (syn.registry[e₂]).key := by
    revert hocc hsort hlev hpar
    rcases (syn.registry[e₁]).key with ⟨o₁, s₁, l₁, p₁⟩
    rcases (syn.registry[e₂]).key with ⟨o₂, s₂, l₂, p₂⟩
    intro h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl
  exact key_index_unique (registry_keys_nodup hlay) hk rfl

/-- Two entries with one container head and sort and one key level and parameter list are equal. -/
theorem entry_eq_of_state (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) {e₁ e₂ : Fin syn.registry.length}
    (hJ : (bev.entry e₁).J = (bev.entry e₂).J) (hη : HEq (bev.entry e₁).η (bev.entry e₂).η)
    (hs : HEq (bev.entry e₁).sort (bev.entry e₂).sort)
    (hlev : (syn.registry[e₁]).key.rawLevels = (syn.registry[e₂]).key.rawLevels)
    (hpar : (syn.registry[e₁]).key.abstractedParams = (syn.registry[e₂]).key.abstractedParams) :
    e₁ = e₂ := by
  have hc₁ := (bev.reads.2.2.2.2.2.1 e₁).1
  have hc₂ := (bev.reads.2.2.2.2.2.1 e₂).1
  rw [roleCoord_ind_congr hJ hη hs] at hc₁
  have hocc := P.ρ.coordInj _ _ _ hc₁ hc₂
  have hsort : (syn.registry[e₁]).key.containerSort = (syn.registry[e₂]).key.containerSort := by
    rw [← (group_of_entry P b syn bev hprov gp e₁).2.2, ← (group_of_entry P b syn bev hprov gp e₂).2.2]
    exact fin_val_of_heq (congrArg IndSig.nsorts hJ) hs
  exact entry_eq_of_key P b syn hlay hocc hsort hlev hpar

/-! ### 3. Recursive targets of primary family members -/

theorem group_levels_eq (gp : GroupPartition P.rows syn.registry) {e₁ e₂ : Fin syn.registry.length}
    (hg : gp.groupOf e₁ = gp.groupOf e₂) :
    (syn.registry[e₁]).key.rawLevels = (syn.registry[e₂]).key.rawLevels ∧
    (syn.registry[e₁]).key.abstractedParams = (syn.registry[e₂]).key.abstractedParams := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₁, hp₁⟩ := gp.entriesOK e₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hl₂, hp₂⟩ := gp.entriesOK e₂
  exact ⟨by rw [hl₁, hl₂, hg], by rw [hp₁, hp₂, hg]⟩

private theorem recTarget_aux_key_eq {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {e₁ e₂ : Fin syn.registry.length}
    {usI : List Name}
    {occ₁ occ₂ : Name} {sort₁ sort₂ : Nat}
    {keyRaw₁ keyRaw₂ rawL₁ rawL₂ : List RawUniv}
    {keyAbs₁ keyAbs₂ absP₁ absP₂ : List (DExpr SessionHead)}
    (hoccK : occ₁ = occ₂) (hsortK : sort₁ = sort₂)
    (hkeyRaw : keyRaw₁ = keyRaw₂) (hkeyAbs : keyAbs₁ = keyAbs₂)
    (hl : rawL₁ = rawL₂) (hp : absP₁ = absP₂)
    (hka : (syn.registry[e₁]).key.containerOcc = occ₁ ∧
      (syn.registry[e₁]).key.containerSort = sort₁ ∧
      (∃ ls₁, keyRaw₁.mapM (fun u => (univCopy usI rawL₁ u).map (·.1)) = some ls₁ ∧
        (syn.registry[e₁]).key.rawLevels = ls₁) ∧
      (∃ ps₁, keyAbs₁.mapM
        (fun q => (DExpr.copyLevels usI rawL₁ q).map (DExpr.instTerms absP₁ 0)) = some ps₁ ∧
        (syn.registry[e₁]).key.abstractedParams = ps₁))
    (hF : (syn.registry[e₂]).key.containerOcc = occ₂ ∧
      (syn.registry[e₂]).key.containerSort = sort₂ ∧
      (∃ ls₂, keyRaw₂.mapM (fun u => (univCopy usI rawL₂ u).map (·.1)) = some ls₂ ∧
        (syn.registry[e₂]).key.rawLevels = ls₂) ∧
      (∃ ps₂, keyAbs₂.mapM
        (fun q => (DExpr.copyLevels usI rawL₂ q).map (DExpr.instTerms absP₂ 0)) = some ps₂ ∧
        (syn.registry[e₂]).key.abstractedParams = ps₂)) :
    e₁ = e₂ := by
  subst hoccK; subst hsortK; subst hkeyRaw; subst hkeyAbs; subst hl; subst hp
  obtain ⟨hocc₁, hsort₁, ⟨ls₁, hm₁, hl₁⟩, ⟨ps₁, hp₁, hpp₁⟩⟩ := hka
  obtain ⟨hocc₂, hsort₂, ⟨ls₂, hm₂, hl₂⟩, ⟨ps₂, hp₂, hpp₂⟩⟩ := hF
  have hls := mapM_det hm₁ hm₂
  have hps := mapM_det hp₁ hp₂
  exact entry_eq_of_key P b syn hlay (hocc₁.trans hocc₂.symm)
    (hsort₁.trans hsort₂.symm) (hl₁.trans (hls.trans hl₂.symm)) (hpp₁.trans (hps.trans hpp₂.symm))

/-- A native recursive field of a member of `k₀`'s family that targets a sibling sort `t` targets
the entry of `k₀`'s group at `t`. -/
theorem recTarget_sib (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) {k₀ k : Fin syn.registry.length}
    (s₁ : Fin (bev.entry k₀).J.nsorts)
    (hSk : StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev k)
      ((nestedStates P b syn bev k₀).fam (.inl s₁)))
    (hgk : gp.groupOf k = gp.groupOf k₀)
    (c : Fin ((nestedStates P b syn bev k).sig.nctors (nestedStates P b syn bev k).sort))
    (r_k : Fin (((nestedStates P b syn bev k).sig.ctors (nestedStates P b syn bev k).sort c).nrecFields))
    (t : Fin (bev.entry k₀).J.nsorts)
    (ht : ((((nestedStates P b syn bev k₀).fam (.inl s₁)).sig.ctors
        ((nestedStates P b syn bev k₀).fam (.inl s₁)).sort (c.cast hSk.nctors_eq)).recursiveTarget
          (r_k.cast (hSk.nrecFields_eq c))) = .inl t) :
    (nestedCtorValid hlay bev hprov k c).recTargetIdx r_k = sibEntry P b syn bev hprov gp k₀ t := by
  have hrt := StateEqNoRec.recursiveTarget_heq hSk c r_k
  rw [ht] at hrt
  obtain ⟨t', ht', htt⟩ := sortIdx_inl_of_heq hSk.sig_eq hrt
  have hm := (nestedCtorValid hlay bev hprov k c).recTargetMatch r_k
  unfold NestedRecTargetMatches at hm
  rw [ht'] at hm
  have hsib := sibEntry_state P b syn bev hprov gp k₀ t
  obtain ⟨_, hlev, hpar⟩ := cert_rec_key_sibling hlay bev hprov k c r_k t' ht'
  obtain ⟨hsg, _⟩ := sibEntry_spec P b syn bev hprov gp k₀ t
  obtain ⟨hl, hp⟩ := group_levels_eq P b syn gp (hgk.trans hsg.symm)
  exact entry_eq_of_state P b syn bev hprov hlay gp
    (hm.sig_eq.trans (hSk.sig_eq.trans hsib.sig_eq.symm))
    (hm.head_heq.trans (hSk.head_heq.trans hsib.head_heq.symm))
    (hm.sort_heq.trans (htt.trans hsib.sort_heq.symm))
    (hlev.trans hl) (hpar.trans hp)

/-- A native recursive field of a member of `k₀`'s family that targets an auxiliary sort `a₁` of
the container targets the family image of `a₁`. -/
theorem recTarget_aux (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    {k₀ k : Fin syn.registry.length} (i : InstalledBlock P (bev.entry k₀).η)
    (F : FamilyMap P b syn bev gp pos k₀ i)
    (s₁ : Fin (bev.entry k₀).J.nsorts)
    (hSk : StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev k)
      ((nestedStates P b syn bev k₀).fam (.inl s₁)))
    (hgk : gp.groupOf k = gp.groupOf k₀)
    (c : Fin ((nestedStates P b syn bev k).sig.nctors (nestedStates P b syn bev k).sort))
    (r_k : Fin (((nestedStates P b syn bev k).sig.ctors (nestedStates P b syn bev k).sort c).nrecFields))
    (a₁ : Fin (bev.entry k₀).J.nnested)
    (ht : ((((nestedStates P b syn bev k₀).fam (.inl s₁)).sig.ctors
        ((nestedStates P b syn bev k₀).fam (.inl s₁)).sort (c.cast hSk.nctors_eq)).recursiveTarget
          (r_k.cast (hSk.nrecFields_eq c))) = .inr a₁) :
    (nestedCtorValid hlay bev hprov k c).recTargetIdx r_k = F.famAux (a₁.cast (installed_dims i).2) := by
  have hrt := StateEqNoRec.recursiveTarget_heq hSk c r_k
  rw [ht] at hrt
  obtain ⟨a₁', ht', haa⟩ := sortIdx_inr_of_heq hSk.sig_eq hrt
  have hka := cert_rec_key_aux_spec hlay bev hprov k c r_k a₁' ht'
    (i.transport hSk.sig_eq.symm hSk.head_heq.symm)
  dsimp only [InstalledBlock.transport] at hka
  have hval : a₁'.val = a₁.val := fin_val_of_heq (congrArg IndSig.nnested hSk.sig_eq) haa
  have h₁ : a₁'.val < i.syn.registry.length := by rw [hval, ← (installed_dims i).2]; exact a₁.isLt
  have h₂ : a₁.val < i.syn.registry.length := by rw [← (installed_dims i).2]; exact a₁.isLt
  have hkey : (i.syn.registry[a₁'.val]'h₁).key = (i.syn.registry[a₁.val]'h₂).key := by
    simp only [hval]
  obtain ⟨hl, hp⟩ := group_levels_eq P b syn gp hgk
  exact recTarget_aux_key_eq P b syn hlay (congrArg (·.containerOcc) hkey) (congrArg (·.containerSort) hkey) (congrArg (·.rawLevels) hkey) (congrArg (·.abstractedParams) hkey) hl hp hka (F.key (a₁.cast (installed_dims i).2))

/-! ### 4. A child edge of an ordinary group leaves the group -/

section NoChild

theorem sizeOf_le_apps_zr (f : OpenTerm) : ∀ (xs : List OpenTerm), sizeOf f ≤ sizeOf (f.apps xs)
  | [] => Nat.le_refl _
  | x :: xs => by
    have h1 := sizeOf_le_apps_zr (.app f x) xs
    have h2 : sizeOf f < sizeOf (OpenTermH.app f x) := by simp only [OpenTermH.app.sizeOf_spec]; omega
    change sizeOf f ≤ sizeOf ((OpenTermH.app f x).apps xs)
    omega

theorem sizeOf_lt_apps_zr (f : OpenTerm) {xs : List OpenTerm}
    {x : OpenTerm} (hx : x ∈ xs) : sizeOf x < sizeOf (f.apps xs) := by
  induction xs generalizing f with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · have h1 := sizeOf_le_apps_zr (.app f x) ys
      have h2 : sizeOf x < sizeOf (OpenTermH.app f x) := by simp only [OpenTermH.app.sizeOf_spec]; omega
      change sizeOf x < sizeOf ((OpenTermH.app f x).apps ys)
      omega
    · exact ih (.app f y) hy

theorem OpenTermH.spine_apps_gen {Hd : Type} :
    ∀ (xs : List (OpenTermH Hd)) (f : OpenTermH Hd), (f.apps xs).spine = (f.spine.1, f.spine.2 ++ xs)
  | [], f => by simp [OpenTermH.apps]
  | x :: xs, f => by
    change ((OpenTermH.app f x).apps xs).spine = _
    rw [OpenTermH.spine_apps_gen xs]
    simp [OpenTermH.spine]

/-- A spine argument is smaller than its term. -/
theorem sizeOf_lt_of_mem_spine (e : OpenTerm) {x : OpenTerm} (hx : x ∈ e.spine.2) :
    sizeOf x < sizeOf e := by
  have h := sizeOf_lt_apps_zr e.spine.1 hx
  rwa [← OpenTermH.apps_spine e] at h

/-- `t` occurs in `e` as a subterm satisfying `Q`. -/
inductive HasSub (Q : OpenTerm → Prop) : OpenTerm → Prop
  | here {e} : Q e → HasSub Q e
  | appL {f a} : HasSub Q f → HasSub Q (.app f a)
  | appR {f a} : HasSub Q a → HasSub Q (.app f a)
  | lamL {t b} : HasSub Q t → HasSub Q (.lam t b)
  | lamR {t b} : HasSub Q b → HasSub Q (.lam t b)
  | piL {t b} : HasSub Q t → HasSub Q (.pi t b)
  | piR {t b} : HasSub Q b → HasSub Q (.pi t b)
  | letT {t v b} : HasSub Q t → HasSub Q (.letE t v b)
  | letV {t v b} : HasSub Q v → HasSub Q (.letE t v b)
  | letB {t v b} : HasSub Q b → HasSub Q (.letE t v b)
  | proj {o i s} : HasSub Q s → HasSub Q (.proj o i s)

theorem HasSub.apps_fn {Q : OpenTerm → Prop} :
    ∀ (xs : List OpenTerm) {f : OpenTerm}, HasSub Q f → HasSub Q (f.apps xs)
  | [], _, h => h
  | _ :: xs, _, h => HasSub.apps_fn xs (.appL h)

theorem HasSub.apps_arg {Q : OpenTerm → Prop} :
    ∀ (xs : List OpenTerm) (f : OpenTerm) {x : OpenTerm}, x ∈ xs → HasSub Q x → HasSub Q (f.apps xs)
  | [], _, _, hx, _ => by cases hx
  | y :: ys, f, x, hx, h => by
    rcases List.mem_cons.mp hx with rfl | hy
    · exact HasSub.apps_fn ys (.appR h)
    · exact HasSub.apps_arg ys (.app f y) hy h

/-- A `Q`-subterm whose arguments all are larger than `q` is larger than `q`. -/
theorem HasSub.size_lt {Q : OpenTerm → Prop} {q : OpenTerm}
    (hQ : ∀ t, Q t → sizeOf q < sizeOf t) : ∀ {e : OpenTerm}, HasSub Q e → sizeOf q < sizeOf e := by
  intro e h
  induction h with
  | here h => exact hQ _ h
  | appL _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.app.sizeOf_spec]; omega)
  | appR _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.app.sizeOf_spec]; omega)
  | lamL _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.lam.sizeOf_spec]; omega)
  | lamR _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.lam.sizeOf_spec]; omega)
  | piL _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.pi.sizeOf_spec]; omega)
  | piR _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.pi.sizeOf_spec]; omega)
  | letT _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.letE.sizeOf_spec]; omega)
  | letV _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.letE.sizeOf_spec]; omega)
  | letB _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.letE.sizeOf_spec]; omega)
  | proj _ ih => exact Nat.lt_trans ih (by simp only [OpenTermH.proj.sizeOf_spec]; omega)

/-- A private head at the end of a canonical walk was already in the walked term. -/
theorem canonWalk_mentionsHd_back {rows₀ : List Row} {unary binary : List Name} {x z : OpenTerm}
    {bs : List OpenBinderT} (k : Nat) (hw : CanonWalk rows₀ unary binary x bs z)
    (hz : z.MentionsHd (.priv k)) : x.MentionsHd (.priv k) := by
  induction hw with
  | done => exact hz
  | expose hexp _ ih =>
    rename_i x y _ _
    have hy := ih hz
    rcases hexp with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
        ⟨n, us, rest, r, v, hdef, hsp, _, _, _, _, _, _, rfl⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · rcases OpenTermH.mentionsHd_substOne h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨v, by simp, h2⟩
      · exact Or.inr ⟨y, by simp [hy], h1⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · rcases OpenTermH.mentionsHd_substOne h1 with h2 | h2
        · exact Or.inl (Or.inr (Or.inr h2))
        · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inr ⟨y, hy, h1⟩
    · apply OpenTermH.mentionsHd_of_spine
      rw [hsp]
      rcases OpenTermH.mentionsHd_apps _ _ hy with h1 | ⟨y, hy, h1⟩
      · exact absurd (OpenTermH.mentionsHd_substLevels h1) (Term.toOpen_not_mentions_priv k v)
      · exact Or.inr ⟨y, hy, h1⟩
  | peel _ _ ih =>
    rcases OpenTermH.mentionsHd_substOne (ih hz) with h1 | h1
    · exact Or.inr h1
    · exact h1.elim

/-- The replacement of entry `k` at the root of a term. -/
def IsHitAt (ps : List OpenTerm) (occ : Name) (t : OpenTerm) : Prop :=
  ∃ ls rest, t.spine = (.const (.name occ) ls, ps ++ rest)

/-- A private head in a partially replaced term comes from a replaced occurrence or was there. -/
theorem partialRepl_priv_source {Pb : List OpenBinderT} {lsB : List ULevel} {reg : Registry}
    (k : Fin reg.length) {s b : OpenTerm} (h : PartialRepl Pb lsB reg s b)
    (hm : b.MentionsHd (.priv k.val)) :
    s.MentionsHd (.priv k.val) ∨
      HasSub (IsHitAt (reg[k].key.abstractedParams.map (dexprOpenAt Pb)) reg[k].key.containerOcc) s := by
  match h with
  | @PartialRepl.hit _ _ _ a rest_s rest_b hrest =>
    let sTerm := (OpenTermH.const (.name reg[a].key.containerOcc) (reg[a].key.rawLevels.map ULevel.ofRaw)).apps
      (reg[a].key.abstractedParams.map (dexprOpenAt Pb) ++ rest_s)
    have hgo : ∀ {rs rb : List OpenTerm}, List.Forall₂ (PartialRepl Pb lsB reg) rs rb →
        (∀ x ∈ rs, x ∈ rest_s) →
        (∀ x ∈ rs, sizeOf x < sizeOf sTerm) →
        ∀ y ∈ rb, y.MentionsHd (.priv k.val) →
          ∃ x ∈ rest_s, x.MentionsHd (.priv k.val) ∨
            HasSub (IsHitAt (reg[k].key.abstractedParams.map (dexprOpenAt Pb)) reg[k].key.containerOcc) x := by
      intro rs rb hfa
      induction hfa with
      | nil => intro _ _ y hy; cases hy
      | @cons x y xs ys hr _ ih =>
        intro hsub hsz y' hy' hm'
        rcases List.mem_cons.mp hy' with rfl | hy''
        · have hlt := hsz x (List.mem_cons_self ..)
          exact ⟨x, hsub x (List.mem_cons_self ..), partialRepl_priv_source k hr hm'⟩
        · exact ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
            (fun z hz => hsz z (List.mem_cons_of_mem _ hz)) y' hy'' hm'
    rcases OpenTermH.mentionsHd_apps _ _ hm with h1 | ⟨y, hy, h1⟩
    · have hak : a = k := Fin.ext (by simpa [OpenTermH.MentionsHd] using h1)
      subst hak
      refine Or.inr (.here ⟨reg[a].key.rawLevels.map ULevel.ofRaw, rest_s, ?_⟩)
      rw [OpenTermH.spine_apps_gen]
      simp [OpenTermH.spine]
    · rcases List.mem_append.mp hy with hv | hr
      · exfalso
        simp only [OpenTermH.vars, List.mem_map] at hv
        obtain ⟨_, _, rfl⟩ := hv
        exact h1
      · obtain ⟨x, hx, hx'⟩ := hgo hrest (fun x hx => hx)
          (fun x hx => sizeOf_lt_apps_zr _ (List.mem_append_right _ hx)) y hr h1
        rcases hx' with hx' | hx'
        · exact Or.inl (OpenTermH.mentionsHd_apps_of _ _ (Or.inr ⟨x, List.mem_append_right _ hx, hx'⟩))
        · exact Or.inr (HasSub.apps_arg _ _ (List.mem_append_right _ hx) hx')
  | .bound | .free | .sort | .const | .natLit | .strLit => exact Or.inl hm
  | .app hf ha =>
    rcases hm with hm | hm
    · rcases partialRepl_priv_source k hf hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.appL h)
    · rcases partialRepl_priv_source k ha hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.appR h)
  | .lam ht hb =>
    rcases hm with hm | hm
    · rcases partialRepl_priv_source k ht hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.lamL h)
    · rcases partialRepl_priv_source k hb hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.lamR h)
  | .pi ht hb =>
    rcases hm with hm | hm
    · rcases partialRepl_priv_source k ht hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.piL h)
    · rcases partialRepl_priv_source k hb hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.piR h)
  | .letE ht hv hb =>
    rcases hm with hm | hm | hm
    · rcases partialRepl_priv_source k ht hm with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.letT h)
    · rcases partialRepl_priv_source k hv hm with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr (.letV h)
    · rcases partialRepl_priv_source k hb hm with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (.letB h)
  | .proj hs =>
    rcases hm with hm | hm
    · exact Or.inl (Or.inl hm)
    · rcases partialRepl_priv_source k hs hm with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (.proj h)
termination_by sizeOf s

end NoChild

/-! ### 5. The specialized term of a clean container exit -/

section SpecClean

theorem OpenTermH.spine_app' {Hd : Type} (f a : OpenTermH Hd) :
    (OpenTermH.app f a).spine = (f.spine.1, f.spine.2 ++ [a]) := by
  simp only [OpenTermH.spine]

theorem not_mentionsHd_of_mentions_false {active : List SessionHead} {h : SessionHead} (hh : h ∈ active) :
    ∀ (x : OpenTerm), OpenTerm.mentions active x = false → ¬ x.MentionsHd h
  | .const hd _, hm, hj => by
    have hc : active.contains hd = true := List.contains_iff_mem.mpr (hj ▸ hh)
    simp only [OpenTerm.mentions] at hm
    rw [hc] at hm; cases hm
  | .app f a, hm, hj | .lam f a, hm, hj | .pi f a, hm, hj => by
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    rcases hj with hj | hj
    · exact not_mentionsHd_of_mentions_false hh f hm.1 hj
    · exact not_mentionsHd_of_mentions_false hh a hm.2 hj
  | .letE t v b, hm, hj => by
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    rcases hj with hj | hj | hj
    · exact not_mentionsHd_of_mentions_false hh t hm.1.1 hj
    · exact not_mentionsHd_of_mentions_false hh v hm.1.2 hj
    · exact not_mentionsHd_of_mentions_false hh b hm.2 hj
  | .proj o _ s, hm, hj => by
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    rcases hj with hj | hj
    · have hc : active.contains o = true := List.contains_iff_mem.mpr (hj ▸ hh)
      rw [hc] at hm; cases hm.1
    · exact not_mentionsHd_of_mentions_false hh s hm.2 hj
  | .bound _, _, hj | .free _, _, hj | .sort _, _, hj | .natLit _, _, hj | .strLit _, _, hj => hj.elim

theorem noPriv_of_privBelow {n : Nat} {active : List SessionHead}
    (hact : ∀ a, a < n → SessionHead.priv a ∈ active) :
    ∀ (x : OpenTerm), PrivBelow n x → OpenTerm.mentions active x = false → ∀ j, ¬ x.MentionsHd (.priv j)
  | .const (.priv a) _, hp, hm, j, hj => by
    have hj' : a = j := by injection hj
    subst hj'
    exact not_mentionsHd_of_mentions_false (hact a hp) (.const (.priv a) _) hm rfl
  | .const (.name _) _, _, _, _, hj => by cases hj
  | .app f a, hp, hm, j, hj | .lam f a, hp, hm, j, hj | .pi f a, hp, hm, j, hj => by
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    rcases hj with hj | hj
    · exact noPriv_of_privBelow hact f hp.1 hm.1 j hj
    · exact noPriv_of_privBelow hact a hp.2 hm.2 j hj
  | .letE t v b, hp, hm, j, hj => by
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    rcases hj with hj | hj | hj
    · exact noPriv_of_privBelow hact t hp.1 hm.1.1 j hj
    · exact noPriv_of_privBelow hact v hp.2.1 hm.1.2 j hj
    · exact noPriv_of_privBelow hact b hp.2.2 hm.2 j hj
  | .proj (.priv _) _ _, hp, _, _, _ => hp.elim
  | .proj (.name _) _ s, hp, hm, j, hj => by
    simp only [OpenTerm.mentions, Bool.or_eq_false_iff] at hm
    rcases hj with hj | hj
    · cases hj
    · exact noPriv_of_privBelow hact s hp hm.2 j hj
  | .bound _, _, _, _, hj | .free _, _, _, _, hj | .sort _, _, _, _, hj
  | .natLit _, _, _, _, hj | .strLit _, _, _, _, hj => hj.elim

variable {N kLevels : List Name} {us : List ULevel} {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
  {P_K : List Nat} {ps : List OpenTerm} {nK : Nat}
  {hitHead : Fin nK → Name} {hitLs : Fin nK → List ULevel} {hitPs : Fin nK → List OpenTerm}

/-- A clean container term specializes to a term with no private head when the parameters have none. -/
theorem specOrigin_no_priv
    (hps : ∀ p ∈ ps, ∀ j, ¬ p.MentionsHd (SessionHead.priv j)) (hθ : ∀ x p, θ x = some p → p ∈ ps) :
    ∀ {x s : OpenTerm}, SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x s →
      (∀ j, ¬ x.MentionsHd (SessionHead.priv j)) → ∀ j, ¬ s.MentionsHd (SessionHead.priv j) := by
  intro x s h hx j hs
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ n rest rest' hn hrest =>
    rcases OpenTermH.mentionsHd_apps _ _ hs with h1 | ⟨y, hy, h1⟩
    · cases h1
    · rcases List.mem_append.mp hy with hp | hr
      · exact hps y hp j h1
      · obtain ⟨x', hx', hrel⟩ := List.Forall₂.mem_right hrest _ hr
        have hlt : sizeOf y < sizeOf ((OpenTermH.const (SessionHead.name n) us).apps (ps ++ rest')) :=
          sizeOf_lt_apps_zr _ (List.mem_append_right _ hr)
        exact specOrigin_no_priv hps hθ hrel
          (fun j' hj' => hx j' (OpenTermH.mentionsHd_apps_of _ _ (Or.inr ⟨x', List.mem_append_right _ hx', hj'⟩)))
          j h1
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ a₁ lsK rest rest' hrest =>
    exact hx a₁.val (OpenTermH.mentionsHd_apps_of _ _ (Or.inl rfl))
  | .param hθx => exact hps _ (hθ _ _ hθx) j hs
  | .free _ | .bound | .sort _ | .natLit | .strLit => exact hs
  | .const _ hP _ => exact hP j hs
  | .app hf ha =>
    rcases hs with hs | hs
    · exact specOrigin_no_priv hps hθ hf (fun j' hj' => hx j' (Or.inl hj')) j hs
    · exact specOrigin_no_priv hps hθ ha (fun j' hj' => hx j' (Or.inr hj')) j hs
  | .lam ht hb =>
    rcases hs with hs | hs
    · exact specOrigin_no_priv hps hθ ht (fun j' hj' => hx j' (Or.inl hj')) j hs
    · exact specOrigin_no_priv hps hθ hb (fun j' hj' => hx j' (Or.inr hj')) j hs
  | .pi ht hb =>
    rcases hs with hs | hs
    · exact specOrigin_no_priv hps hθ ht (fun j' hj' => hx j' (Or.inl hj')) j hs
    · exact specOrigin_no_priv hps hθ hb (fun j' hj' => hx j' (Or.inr hj')) j hs
  | .letE ht hv hb =>
    rcases hs with hs | hs | hs
    · exact specOrigin_no_priv hps hθ ht (fun j' hj' => hx j' (Or.inl hj')) j hs
    · exact specOrigin_no_priv hps hθ hv (fun j' hj' => hx j' (Or.inr (Or.inl hj'))) j hs
    · exact specOrigin_no_priv hps hθ hb (fun j' hj' => hx j' (Or.inr (Or.inr hj'))) j hs
  | .proj hs0 =>
    rcases hs with hs | hs
    · exact hx j (Or.inl hs)
    · exact specOrigin_no_priv hps hθ hs0 (fun j' hj' => hx j' (Or.inr hj')) j hs
termination_by _ s => sizeOf s

/-- A term clean of the container's names and private heads. -/
def SpecClean (N : List Name) (x : OpenTerm) : Prop :=
  (∀ n ∈ N, ¬ x.MentionsHd (SessionHead.name n)) ∧ ∀ j, ¬ x.MentionsHd (SessionHead.priv j)

/-- A sibling-headed spine of the specialized term of a clean term starts inside a parameter. -/
theorem specOrigin_spine_name (hθ : ∀ x p, θ x = some p → p ∈ ps) :
    ∀ {x s : OpenTerm}, SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x s → SpecClean N x →
      ∀ {occ : Name} {ls : List ULevel} {args : List OpenTerm},
        s.spine = (.const (.name occ) ls, args) → occ ∈ N →
        ∃ p ∈ ps, ∃ xs, p.spine.1 = .const (.name occ) ls ∧ args = p.spine.2 ++ xs := by
  intro x s h hx occ ls args hsp hocc
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ n rest rest' hn hrest =>
    exact (hx.1 n hn (OpenTermH.mentionsHd_apps_of _ _ (Or.inl rfl))).elim
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ a₁ lsK rest rest' hrest =>
    exact (hx.2 a₁.val (OpenTermH.mentionsHd_apps_of _ _ (Or.inl rfl))).elim
  | .param hθx => exact ⟨_, hθ _ _ hθx, [], congrArg Prod.fst hsp, by rw [hsp]; simp⟩
  | .free _ | .bound | .sort _ | .natLit | .strLit => simp [OpenTermH.spine] at hsp
  | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ => simp [OpenTermH.spine] at hsp
  | .const hN _ _ =>
    simp only [OpenTermH.spine, Prod.mk.injEq] at hsp
    obtain ⟨hhd, _⟩ := hsp
    injection hhd with hhd
    exact absurd hhd (hN occ hocc)
  | @SpecOrigin.app _ _ _ _ _ _ _ _ _ _ _ f f' a a' hf ha =>
    rw [OpenTermH.spine_app'] at hsp
    simp only [Prod.mk.injEq] at hsp
    obtain ⟨hhd, hargs⟩ := hsp
    have hsp' : f'.spine = (.const (.name occ) ls, f'.spine.2) := Prod.ext hhd rfl
    obtain ⟨p, hp, xs, hph, hxs⟩ := specOrigin_spine_name hθ hf
      ⟨fun n hn hm => hx.1 n hn (Or.inl hm), fun j hm => hx.2 j (Or.inl hm)⟩ hsp' hocc
    refine ⟨p, hp, xs ++ [a'], hph, ?_⟩
    rw [← hargs, hxs, List.append_assoc]

theorem specOrigin_no_hit_root (hθ : ∀ x p, θ x = some p → p ∈ ps)
    (hown : ∀ p ∈ ps, ∀ n ∈ N, ∀ ls pfx, p.spine = (.const (.name n) ls, pfx) →
      pfx.length < ps.length → pfx ≠ ps.take pfx.length)
    {occ : Name} (hocc : occ ∈ N) {x s : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x s) (hx : SpecClean N x) :
    ¬ IsHitAt ps occ s := by
  intro ⟨ls, rest, hsp⟩
  obtain ⟨p, hp, xs, hph, hargs⟩ := specOrigin_spine_name hθ h hx hsp hocc
  by_cases hle : ps.length ≤ p.spine.2.length
  · have htake : ps = p.spine.2.take ps.length := by
      have h1 := congrArg (List.take ps.length) hargs
      rw [List.take_append_of_le_length (le_refl _), List.take_length,
        List.take_append_of_le_length hle] at h1
      exact h1
    have hmem : p ∈ p.spine.2 := List.mem_of_mem_take (htake ▸ hp)
    exact absurd (sizeOf_lt_of_mem_spine p hmem) (Nat.lt_irrefl _)
  · have hlt : p.spine.2.length < ps.length := Nat.lt_of_not_le hle
    have htake : p.spine.2 = ps.take p.spine.2.length := by
      have h1 := congrArg (List.take p.spine.2.length) hargs
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_append_of_le_length (le_refl _),
        List.take_length] at h1
      exact h1.symm
    exact hown p hp occ hocc ls p.spine.2 (Prod.ext hph rfl) hlt htake

/-- The specialized term of a clean term holds no replaceable sibling occurrence at the
parameters `ps`: such an occurrence would contain a parameter it came from, or be an own prefix. -/
theorem specOrigin_no_hit (hθ : ∀ x p, θ x = some p → p ∈ ps)
    (hown : ∀ p ∈ ps, ∀ n ∈ N, ∀ ls pfx, p.spine = (.const (.name n) ls, pfx) →
      pfx.length < ps.length → pfx ≠ ps.take pfx.length)
    {occ : Name} (hocc : occ ∈ N) :
    ∀ {x s : OpenTerm}, SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x s → SpecClean N x →
      ¬ HasSub (IsHitAt ps occ) s := by
  intro x s h hx hsub
  have hr := specOrigin_no_hit_root hθ hown hocc h hx
  match h with
  | @SpecOrigin.occ _ _ _ _ _ _ _ _ _ _ _ n rest rest' hn hrest =>
    exact hx.1 n hn (OpenTermH.mentionsHd_apps_of _ _ (Or.inl rfl))
  | @SpecOrigin.priv _ _ _ _ _ _ _ _ _ _ _ a₁ lsK rest rest' hrest =>
    exact hx.2 a₁.val (OpenTermH.mentionsHd_apps_of _ _ (Or.inl rfl))
  | .param hθx =>
    have hp := hθ _ _ hθx
    have hsz := HasSub.size_lt (q := _) (fun t ⟨_, _, hsp⟩ =>
      sizeOf_lt_of_mem_spine t (by rw [hsp]; exact List.mem_append_left _ hp)) hsub
    exact Nat.lt_irrefl _ hsz
  | .free _ =>
    cases hsub with | here h' => exact hr h'
  | .bound => cases hsub with | here h' => exact hr h'
  | .sort hl => cases hsub with | here h' => exact hr h'
  | .natLit => cases hsub with | here h' => exact hr h'
  | .strLit => cases hsub with | here h' => exact hr h'
  | .const hN hP hls => cases hsub with | here h' => exact hr h'
  | .app hf ha =>
    cases hsub with
    | here h' => exact hr h'
    | appL h' =>
      exact specOrigin_no_hit hθ hown hocc hf
        ⟨fun n hn hm => hx.1 n hn (Or.inl hm), fun j hm => hx.2 j (Or.inl hm)⟩ h'
    | appR h' =>
      exact specOrigin_no_hit hθ hown hocc ha
        ⟨fun n hn hm => hx.1 n hn (Or.inr hm), fun j hm => hx.2 j (Or.inr hm)⟩ h'
  | .lam ht hb =>
    cases hsub with
    | here h' => exact hr h'
    | lamL h' =>
      exact specOrigin_no_hit hθ hown hocc ht
        ⟨fun n hn hm => hx.1 n hn (Or.inl hm), fun j hm => hx.2 j (Or.inl hm)⟩ h'
    | lamR h' =>
      exact specOrigin_no_hit hθ hown hocc hb
        ⟨fun n hn hm => hx.1 n hn (Or.inr hm), fun j hm => hx.2 j (Or.inr hm)⟩ h'
  | .pi ht hb =>
    cases hsub with
    | here h' => exact hr h'
    | piL h' =>
      exact specOrigin_no_hit hθ hown hocc ht
        ⟨fun n hn hm => hx.1 n hn (Or.inl hm), fun j hm => hx.2 j (Or.inl hm)⟩ h'
    | piR h' =>
      exact specOrigin_no_hit hθ hown hocc hb
        ⟨fun n hn hm => hx.1 n hn (Or.inr hm), fun j hm => hx.2 j (Or.inr hm)⟩ h'
  | .letE ht hv hb =>
    cases hsub with
    | here h' => exact hr h'
    | letT h' =>
      exact specOrigin_no_hit hθ hown hocc ht
        ⟨fun n hn hm => hx.1 n hn (Or.inl hm), fun j hm => hx.2 j (Or.inl hm)⟩ h'
    | letV h' =>
      exact specOrigin_no_hit hθ hown hocc hv
        ⟨fun n hn hm => hx.1 n hn (Or.inr (Or.inl hm)), fun j hm => hx.2 j (Or.inr (Or.inl hm))⟩ h'
    | letB h' =>
      exact specOrigin_no_hit hθ hown hocc hb
        ⟨fun n hn hm => hx.1 n hn (Or.inr (Or.inr hm)), fun j hm => hx.2 j (Or.inr (Or.inr hm))⟩ h'
  | .proj hs0 =>
    cases hsub with
    | here h' => exact hr h'
    | proj h' =>
      exact specOrigin_no_hit hθ hown hocc hs0
        ⟨fun n hn hm => hx.1 n hn (Or.inr hm), fun j hm => hx.2 j (Or.inr hm)⟩ h'
termination_by _ s => sizeOf s

end SpecClean

/-! ### 6. Opened key parameters -/

section OpenedParams

theorem DExpr.mentions_mono {T₁ T₂ : SessionHead → Prop} (hT : ∀ hd, T₁ hd → T₂ hd) :
    ∀ (d : DExpr SessionHead), d.Mentions T₁ (fun _ _ => False) → d.Mentions T₂ (fun _ _ => False)
  | .const _ _, h => hT _ h
  | .app f a, h | .lam f a, h | .pi f a, h => h.elim (fun h => Or.inl (DExpr.mentions_mono hT f h))
      (fun h => Or.inr (DExpr.mentions_mono hT a h))
  | .letE t v b, h => h.elim (fun h => Or.inl (DExpr.mentions_mono hT t h))
      (fun h => h.elim (fun h => Or.inr (Or.inl (DExpr.mentions_mono hT v h)))
        (fun h => Or.inr (Or.inr (DExpr.mentions_mono hT b h))))
  | .proj _ _ s, h => h.elim (fun h => Or.inl (hT _ h)) (fun h => Or.inr (DExpr.mentions_mono hT s h))
  | .natLit _, ⟨_, h, _⟩ | .strLit _, ⟨_, h, _⟩ => h.elim
  | .bound _, h | .sort _, h => h.elim

theorem dexprToOpen_mentionsHd {h : SessionHead} :
    ∀ (d : DExpr SessionHead), (dexprToOpen d).MentionsHd h → d.Mentions (fun hd => hd = h) (fun _ _ => False)
  | .const _ _, hm => hm
  | .app f a, hm | .lam f a, hm | .pi f a, hm => hm.elim (fun hm => Or.inl (dexprToOpen_mentionsHd f hm))
      (fun hm => Or.inr (dexprToOpen_mentionsHd a hm))
  | .letE t v b, hm => hm.elim (fun hm => Or.inl (dexprToOpen_mentionsHd t hm))
      (fun hm => hm.elim (fun hm => Or.inr (Or.inl (dexprToOpen_mentionsHd v hm)))
        (fun hm => Or.inr (Or.inr (dexprToOpen_mentionsHd b hm))))
  | .proj _ _ s, hm => hm.elim Or.inl (fun hm => Or.inr (dexprToOpen_mentionsHd s hm))
  | .natLit _, hm | .strLit _, hm | .bound _, hm | .sort _, hm => hm.elim

theorem openAtDepth_mentionsHd {h : SessionHead} {cb : Nat} {xs : List Nat} {d : DExpr SessionHead}
    (hm : (openAtDepth cb xs (dexprToOpen d)).MentionsHd h) :
    d.Mentions (fun hd => hd = h) (fun _ _ => False) := by
  unfold openAtDepth at hm
  rcases OpenTermH.mentionsHd_mapVars _ 0 hm with h1 | ⟨d', i, h1⟩ | ⟨_, _, h1⟩
  · exact dexprToOpen_mentionsHd d h1
  · split at h1 <;> exact h1.elim
  · exact h1.elim

theorem openAtDepth_app (cb : Nat) (xs : List Nat) (f a : DExpr SessionHead) :
    openAtDepth cb xs (dexprToOpen (.app f a)) =
      .app (openAtDepth cb xs (dexprToOpen f)) (openAtDepth cb xs (dexprToOpen a)) := rfl

/-- A constant-headed spine of an opened tree is the opening of the tree's spine. -/
theorem openAtDepth_spine_const {xs : List Nat} :
    ∀ (d : DExpr SessionHead) {n : Name} {ls : List ULevel} {pfx : List OpenTerm},
      (openAtDepth 0 xs (dexprToOpen d)).spine = (.const (.name n) ls, pfx) →
      ∃ us, d.spine.1 = .const (.name n) us ∧ pfx = d.spine.2.map (fun x => openAtDepth 0 xs (dexprToOpen x))
  | .app f a, n, ls, pfx, h => by
    rw [openAtDepth_app, OpenTermH.spine_app'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hhd, hargs⟩ := h
    obtain ⟨us, hus, hpf⟩ := openAtDepth_spine_const f (Prod.ext hhd rfl)
    refine ⟨us, by simpa [DExpr.spine] using hus, ?_⟩
    subst hargs
    have hsp : (DExpr.app f a).spine.2 = f.spine.2 ++ [a] := by simp [DExpr.spine]
    rw [hsp, List.map_append, ← hpf]
    rfl
  | .const hd us, n, ls, pfx, h => by
    change (OpenTermH.const hd (us.map ULevel.ofRaw)).spine = _ at h
    simp only [OpenTermH.spine, Prod.mk.injEq] at h
    obtain ⟨hhd, hpf⟩ := h
    injection hhd with hhd
    subst hhd
    exact ⟨us, rfl, by simp [DExpr.spine, ← hpf]⟩
  | .bound i, n, ls, pfx, h => by
    simp only [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars] at h
    split at h <;> simp [OpenTermH.spine] at h
  | .sort _, _, _, _, h | .lam _ _, _, _, _, h | .pi _ _, _, _, _, h | .letE _ _ _, _, _, _, h
  | .proj _ _ _, _, _, _, h | .natLit _, _, _, _, h | .strLit _, _, _, _, h => by
    simp [openAtDepth, dexprToOpen, OpenTerm.ofDExpr, OpenTermH.mapVars, OpenTermH.spine] at h

theorem closedAt_spine_args {k : Nat} :
    ∀ (d : DExpr SessionHead), (dexprToOpen d).ClosedAt k → ∀ x ∈ d.spine.2, (dexprToOpen x).ClosedAt k
  | .app f a, h, x, hx => by
    simp only [DExpr.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact closedAt_spine_args f h.1 x hx
    · exact h.2
  | .const _ _, _, _, hx | .bound _, _, _, hx | .sort _, _, _, hx | .lam _ _, _, _, hx
  | .pi _ _, _, _, hx | .letE _ _ _, _, _, hx | .proj _ _ _, _, _, hx | .natLit _, _, _, hx
  | .strLit _, _, _, hx => by simp [DExpr.spine] at hx

theorem map_dexprOpenAt_inj {Pb : List OpenBinderT} (hnd : (Pb.map Prod.fst).Nodup) :
    ∀ {l₁ l₂ : List (DExpr SessionHead)}, (∀ x ∈ l₁, (dexprToOpen x).ClosedAt Pb.length) →
      (∀ x ∈ l₂, (dexprToOpen x).ClosedAt Pb.length) →
      l₁.map (dexprOpenAt Pb) = l₂.map (dexprOpenAt Pb) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | x :: xs, y :: ys, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [dexprOpenAt_inj hnd (h₁ x (List.mem_cons_self ..)) (h₂ y (List.mem_cons_self ..)) h.1,
      map_dexprOpenAt_inj hnd (fun z hz => h₁ z (List.mem_cons_of_mem _ hz))
        (fun z hz => h₂ z (List.mem_cons_of_mem _ hz)) h.2]

end OpenedParams

/-! ### 7. `no_child_in_group` -/

theorem no_child_in_group (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry)
    (hown : ∀ g : Fin gp.ngroups, gp.groupNested g = 0 → ∀ param ∈ gp.groupParams g,
      match param.spine with
      | (.const (.name sib) _, pfx) => sib ∈ gp.groupSibs g → pfx.length < (gp.groupParams g).length →
          pfx ≠ (gp.groupParams g).take pfx.length
      | _ => True)
    (a : Fin syn.registry.length) (hord : (bev.entry a).J.nnested = 0)
    (c : Fin ((nestedStates P b syn bev a).sig.nctors (nestedStates P b syn bev a).sort))
    (fd : Fin ((nestedStates P b syn bev a).sig.ctors (nestedStates P b syn bev a).sort c).nfields)
    (his : (nestedCtorValid hlay bev hprov a c).isChild fd = true) (a' : Fin syn.registry.length)
    (htgt : ((nestedCtorValid hlay bev hprov a c).ordChild fd his).target = .inr a') :
    gp.groupOf a' ≠ gp.groupOf a := by
  intro hg
  obtain ⟨idx, hex⟩ := cert_child_exit hlay bev hprov a c fd his a' htgt
  obtain ⟨i⟩ := hprov (bev.entry a).η (auxEntry_not_seed P b syn bev a)
  obtain ⟨kLevels, us, θ, fl, P_K, hitHead, hitLs, hitPs, z_K, z_s, b_m, z_b, bs, ws, hθ, hspec,
    hmentK, hprivK, hpr, hcw, hzb⟩ := aux_ordField_spec_walk hlay bev a c fd a' idx hex i
  let N := i.b.types.map (·.sig.name)
  let ps := (syn.registry[a]).key.abstractedParams.map (dexprOpenAt syn.P)
  -- the sibling list of `a`'s group is the container's
  obtain ⟨hslen, hsco⟩ := group_sib_coords P b syn bev hprov gp a
  have hsibs : gp.groupSibs (gp.groupOf a) = N := installed_sibs i hslen hsco
  -- the container's exit is clean
  have hclean : SpecClean N z_K := by
    refine ⟨fun n hn => not_mentionsHd_of_mentions_false ?_ z_K hmentK, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
      exact List.mem_append_left _ (List.mem_map_of_mem ht)
    · exact noPriv_of_privBelow (fun a₁ ha₁ =>
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨a₁, ha₁⟩, rfl⟩)) z_K hprivK hmentK
  -- the key parameters
  have hpsNoPriv : ∀ p ∈ ps, ∀ j, ¬ p.MentionsHd (SessionHead.priv j) := by
    intro p hp j hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    exact entry_absParams_noPriv hlay a d hd
      (DExpr.mentions_mono (fun hd h => ⟨j, h⟩) d (openAtDepth_mentionsHd hm))
  have hgN : gp.groupNested (gp.groupOf a) = 0 := by
    rw [(group_of_entry P b syn bev hprov gp a).2.1, hord]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpA⟩ := gp.entriesOK a
  have hndP : (syn.P.map Prod.fst).Nodup := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hown' : ∀ p ∈ ps, ∀ n ∈ N, ∀ ls pfx, p.spine = (.const (.name n) ls, pfx) →
      pfx.length < ps.length → pfx ≠ ps.take pfx.length := by
    intro p hp n hn ls pfx hsp hlt heq
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    obtain ⟨us', hhd, hpfx⟩ := openAtDepth_spine_const d hsp
    have hd' : d ∈ gp.groupParams (gp.groupOf a) := by rw [← hpA]; exact hd
    have hown_d := hown (gp.groupOf a) hgN d hd'
    have hdsp : d.spine = (.const (.name n) us', d.spine.2) := Prod.ext hhd rfl
    rw [hdsp] at hown_d
    have hlen : ps.length = (gp.groupParams (gp.groupOf a)).length := by
      simp only [ps, List.length_map, hpA]
    have hpfxLen : pfx.length = d.spine.2.length := by rw [hpfx, List.length_map]
    apply hown_d (by rw [hsibs]; exact hn) (by omega)
    have hcl := entry_absParams_closed hlay bev a
    apply map_dexprOpenAt_inj hndP (fun x hx => closedAt_spine_args d (hcl d hd) x hx)
      (fun x hx => by
        rw [← hpA] at hx
        exact hcl x (List.mem_of_mem_take hx))
    rw [← hpA, List.map_take, ← hpfxLen]
    exact hpfx.symm.trans heq
  -- the private head of the walk's exit
  have hmb : z_b.MentionsHd (SessionHead.priv a'.val) :=
    OpenTermH.mentionsHd_of_spine (Or.inl (by rw [hzb]; rfl))
  have hmm := canonWalk_mentionsHd_back a'.val hcw hmb
  rcases partialRepl_priv_source a' hpr hmm with hzs | hhit
  · exact specOrigin_no_priv hpsNoPriv hθ hspec hclean.2 a'.val hzs
  · obtain ⟨_, hp⟩ := group_levels_eq P b syn gp hg
    rw [hp] at hhit
    have hocc : (syn.registry[a']).key.containerOcc ∈ N := by
      have h1 := gp.occ a'
      rw [hg, hsibs] at h1
      exact List.mem_of_getElem? h1
    exact specOrigin_no_hit hθ hown' hocc hspec hclean hhit

/-! ### 8. The rank of an all-ordinary registry -/

theorem DExpr.mentions_of_piDomainAt {T : SessionHead → Prop} {L : Bool → SessionHead → Prop} :
    ∀ (k : Nat) {ct dom : DExpr SessionHead}, DExpr.piDomainAt ct k = some dom →
      dom.Mentions T L → ct.Mentions T L
  | 0, .pi d _, dom, h, hm => by
    simp only [DExpr.piDomainAt, Option.some.injEq] at h; subst h; exact Or.inl hm
  | k + 1, .pi _ b, dom, h, hm => Or.inr (DExpr.mentions_of_piDomainAt k h hm)
  | 0, .bound _, _, h, _ | 0, .sort _, _, h, _ | 0, .const _ _, _, h, _ | 0, .app _ _, _, h, _
  | 0, .lam _ _, _, h, _ | 0, .letE _ _ _, _, h, _ | 0, .proj _ _ _, _, h, _ | 0, .natLit _, _, h, _
  | 0, .strLit _, _, h, _ => by simp [DExpr.piDomainAt] at h
  | _ + 1, .bound _, _, h, _ | _ + 1, .sort _, _, h, _ | _ + 1, .const _ _, _, h, _
  | _ + 1, .app _ _, _, h, _ | _ + 1, .lam _ _, _, h, _ | _ + 1, .letE _ _ _, _, h, _
  | _ + 1, .proj _ _ _, _, h, _ | _ + 1, .natLit _, _, h, _ | _ + 1, .strLit _, _, h, _ => by
    simp [DExpr.piDomainAt] at h

/-- A child edge of entry `k` to `k'` is a private mention of `k'` in `k`'s expanded constructors. -/
theorem child_mentionsPriv (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (k : Fin syn.registry.length)
    (c : Fin ((nestedStates P b syn bev k).sig.nctors (nestedStates P b syn bev k).sort))
    (fd : Fin ((nestedStates P b syn bev k).sig.ctors (nestedStates P b syn bev k).sort c).nfields)
    (his : (nestedCtorValid hlay bev hprov k c).isChild fd = true) (k' : Fin syn.registry.length)
    (htgt : ((nestedCtorValid hlay bev hprov k c).ordChild fd his).target = .inr k') :
    MentionsPriv syn.outss b.types.length k.val k'.val := by
  obtain ⟨idx, hex⟩ := cert_child_exit hlay bev hprov k c fd his k' htgt
  obtain ⟨ct, dom, hct, hdom, hm⟩ := exit_mentions_priv hlay hex
  refine ⟨ct, ?_, DExpr.mentions_of_piDomainAt _ hdom hm⟩
  cases hcts : syn.outss[b.types.length + k.val]? with
  | none => rw [hcts] at hct; cases hct
  | some cts =>
    rw [hcts] at hct
    simp only [Option.bind_some] at hct
    simp only [Option.getD_some]
    exact List.mem_of_getElem? hct

theorem zero_rank_ordinary (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hord : ∀ a : Fin syn.registry.length, (bev.entry a).J.nnested = 0) :
    ∃ (famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
        Fin syn.registry.length) (rank : Fin syn.registry.length → Nat)
      (hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
        ((nestedStates P b syn bev k₀).fam t)),
      (∀ k₀, famIdx k₀ (.inl (nestedStates P b syn bev k₀).sort) = k₀) ∧
      ∀ k₀, NestedRankAt (nestedStates P b syn bev) (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
        famIdx rank hstate k₀ := by
  obtain ⟨gp, pos, hown, hlt⟩ :=
    (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 : GroupOrderOK P.rows b syn)
  let famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
      Fin syn.registry.length := fun k₀ t =>
    match t with
    | .inl s => sibEntry P b syn bev hprov gp k₀ s
    | .inr a₁ => Fin.elim0 (a₁.cast (hord k₀))
  have hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
      ((nestedStates P b syn bev k₀).fam t) := by
    intro k₀ t
    cases t with
    | inl s => exact sibEntry_state P b syn bev hprov gp k₀ s
    | inr a₁ => exact Fin.elim0 (a₁.cast (hord k₀))
  refine ⟨famIdx, fun k => pos (gp.groupOf k), hstate,
    fun k₀ => sibEntry_self P b syn bev hprov hlay gp k₀, fun k₀ => ⟨?_, ?_⟩⟩
  · intro s₁ c k hSk c_k hc
    have hgk : gp.groupOf k = gp.groupOf k₀ := (sibEntry_spec P b syn bev hprov gp k₀ s₁).1
    refine ⟨fun r_k => ?_, fun fd his k' htgt => ?_⟩
    · dsimp only [famIdx]
      split
      · rename_i t heq
        exact recTarget_sib P b syn bev hprov hlay gp s₁ hSk hgk c_k r_k t heq
      · rename_i a₁ _
        exact Fin.elim0 (a₁.cast (hord k₀))
    · have hne := no_child_in_group P b syn bev hprov hlay gp hown k (hord k) c_k fd his k' htgt
      have hment := child_mentionsPriv P b syn bev hprov hlay k c_k fd his k' htgt
      have hgN : ∀ e, gp.groupNested (gp.groupOf e) = 0 := fun e => by
        rw [(group_of_entry P b syn bev hprov gp e).2.1, hord e]
      have h := hlt k k' (hgN k) (hgN k') (fun h => hne h.symm) hment
      change pos (gp.groupOf k') < pos (gp.groupOf k₀)
      rw [← hgk]; exact h
  · intro a₁
    exact Fin.elim0 (a₁.cast (hord k₀))

/-! ### 9. Peeled heads of fields -/

section PeeledHead

variable {Hd : Type}

/-- The constant at the head of a spine. -/
def OpenTermH.spineHead (e : OpenTermH Hd) : Option Hd :=
  match e.spine.1 with
  | .const hd _ => some hd
  | _ => none

/-- The constant at the head of the body under the leading `Π`s. -/
def OpenTermH.peeledHead : OpenTermH Hd → Option Hd
  | .pi _ b => OpenTermH.peeledHead b
  | e => e.spineHead

def OpenTermH.IsVar (t : OpenTermH Hd) : Prop := (∃ j, t = .bound j) ∨ (∃ x, t = .free x)

theorem OpenTermH.spineHead_app (f a : OpenTermH Hd) : (OpenTermH.app f a).spineHead = f.spineHead := by
  simp only [OpenTermH.spineHead, OpenTermH.spine_app']

theorem OpenTermH.spineHead_var {t : OpenTermH Hd} (h : t.IsVar) : t.spineHead = none := by
  rcases h with ⟨j, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem OpenTermH.peeledHead_var {t : OpenTermH Hd} (h : t.IsVar) : t.peeledHead = none := by
  rcases h with ⟨j, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem OpenTermH.spineHead_mapVars {onB onF : Nat → Nat → OpenTermH Hd}
    (hB : ∀ d i, (onB d i).IsVar) (hF : ∀ d x, (onF d x).IsVar) :
    ∀ (e : OpenTermH Hd) (d : Nat), (e.mapVars onB onF d).spineHead = e.spineHead
  | .app f a, d => by
    change (OpenTermH.app (f.mapVars onB onF d) (a.mapVars onB onF d)).spineHead = _
    rw [OpenTermH.spineHead_app, OpenTermH.spineHead_app, OpenTermH.spineHead_mapVars hB hF f d]
  | .bound i, d => by change (onB d i).spineHead = _; rw [OpenTermH.spineHead_var (hB d i)]; rfl
  | .free x, d => by change (onF d x).spineHead = _; rw [OpenTermH.spineHead_var (hF d x)]; rfl
  | .sort _, _ | .const _ _, _ | .lam _ _, _ | .pi _ _, _ | .letE _ _ _, _ | .proj _ _ _, _
  | .natLit _, _ | .strLit _, _ => rfl

theorem OpenTermH.peeledHead_mapVars {onB onF : Nat → Nat → OpenTermH Hd}
    (hB : ∀ d i, (onB d i).IsVar) (hF : ∀ d x, (onF d x).IsVar) :
    ∀ (e : OpenTermH Hd) (d : Nat), (e.mapVars onB onF d).peeledHead = e.peeledHead
  | .pi A B, d => OpenTermH.peeledHead_mapVars hB hF B (d + 1)
  | .bound i, d => by change (onB d i).peeledHead = _; rw [OpenTermH.peeledHead_var (hB d i)]; rfl
  | .free x, d => by change (onF d x).peeledHead = _; rw [OpenTermH.peeledHead_var (hF d x)]; rfl
  | .app f a, d => OpenTermH.spineHead_mapVars hB hF (.app f a) d
  | .sort _, _ | .const _ _, _ | .lam _ _, _ | .letE _ _ _, _ | .proj _ _ _, _
  | .natLit _, _ | .strLit _, _ => rfl

theorem OpenTermH.peeledHead_substOne_free (B : OpenTermH Hd) (i d : Nat) :
    (B.substOne (.free i) d).peeledHead = B.peeledHead := by
  unfold OpenTermH.substOne
  apply OpenTermH.peeledHead_mapVars
  · intro d' j
    split
    · exact Or.inl ⟨_, rfl⟩
    · split
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
  · intro _ x; exact Or.inr ⟨x, rfl⟩

theorem OpenTermH.peeledHead_abstractAt (x d : Nat) (e : OpenTermH Hd) :
    (e.abstractAt x d).peeledHead = e.peeledHead := by
  unfold OpenTermH.abstractAt
  apply OpenTermH.peeledHead_mapVars
  · intro _ i; exact Or.inl ⟨i, rfl⟩
  · intro d' j
    split
    · exact Or.inl ⟨d', rfl⟩
    · exact Or.inr ⟨j, rfl⟩

theorem OpenTermH.piDomAt_bindRaw_peeledHead :
    ∀ (bs : List (OpenBinderH Hd)) (body : OpenTermH Hd) (k : Nat) (hk : k < bs.length),
      ∃ D, (OpenTermH.bindRaw false bs body).piDomAt k = some D ∧ D.peeledHead = (bs[k]'hk).2.peeledHead
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | (x, A) :: bs, body, 0, _ => ⟨A, rfl, rfl⟩
  | (x, A) :: bs, body, k + 1, hk => by
    obtain ⟨D, hD, hDh⟩ := OpenTermH.piDomAt_bindRaw_peeledHead bs body k (by simpa using hk)
    refine ⟨D.abstractAt x (0 + k), ?_, by rw [OpenTermH.peeledHead_abstractAt, hDh]; rfl⟩
    change ((OpenTermH.bindRaw false bs body).abstractAt x 0).piDomAt k = _
    rw [OpenTermH.piDomAt_abstractAt, hD]
    rfl

end PeeledHead

def DExpr.spineHead (e : DExpr SessionHead) : Option SessionHead :=
  match e.spine.1 with
  | .const hd _ => some hd
  | _ => none

theorem DExpr.peeledHead_eq : ∀ (e : DExpr SessionHead),
    DExpr.peeledHead e = match e with | .pi _ b => DExpr.peeledHead b | e => DExpr.spineHead e
  | .pi _ _ => rfl
  | .bound _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .strLit _ => rfl

theorem toClosedDExpr_spineHead :
    ∀ {e : OpenTerm} {r : DExpr SessionHead}, OpenTerm.toClosedDExpr e = some r →
      DExpr.spineHead r = e.spineHead
  | .app f a, r, he => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨rf, hf, ra, _, rfl⟩ := he
    rw [OpenTermH.spineHead_app, ← toClosedDExpr_spineHead hf]
    simp [DExpr.spineHead, DExpr.spine]
  | .const _ _, r, he => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at he; subst he; rfl
  | .free _, r, he => by simp [OpenTerm.toClosedDExpr] at he
  | .bound _, r, he | .sort _, r, he | .natLit _, r, he | .strLit _, r, he => by
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at he; subst he; rfl
  | .lam _ _, r, he | .pi _ _, r, he => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, _, _, rfl⟩ := he; rfl
  | .letE _ _ _, r, he => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, _, _, _, _, rfl⟩ := he; rfl
  | .proj _ _ _, r, he => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, rfl⟩ := he; rfl

theorem toClosedDExpr_peeledHead :
    ∀ {e : OpenTerm} {r : DExpr SessionHead}, OpenTerm.toClosedDExpr e = some r →
      DExpr.peeledHead r = e.peeledHead
  | .pi t b, r, he => by
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, rb, hb, rfl⟩ := he
    have h := toClosedDExpr_peeledHead hb
    exact h
  | .app f a, r, he => by
    have h := toClosedDExpr_spineHead he
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, _, _, rfl⟩ := he
    rw [DExpr.peeledHead_eq]; exact h
  | .lam _ _, r, he => by
    have h := toClosedDExpr_spineHead he
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, _, _, rfl⟩ := he
    exact h
  | .letE _ _ _, r, he => by
    have h := toClosedDExpr_spineHead he
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, _, _, _, _, rfl⟩ := he
    exact h
  | .proj _ _ _, r, he => by
    have h := toClosedDExpr_spineHead he
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, _, rfl⟩ := he
    exact h
  | .const _ _, r, he | .bound _, r, he | .sort _, r, he | .natLit _, r, he | .strLit _, r, he => by
    have h := toClosedDExpr_spineHead he
    simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at he
    subst he; exact h
  | .free _, r, he => by simp [OpenTerm.toClosedDExpr] at he

/-- A field walk keeps a peeled head that no definition unfolds. -/
theorem fieldWalk_peeledHead {rows₀ : List Row} {Avoid Indep : OpenTerm → Prop} {u bn : List Name}
    {x z : OpenTerm} {bs : List OpenBinderT} (hw : FieldWalkT rows₀ Avoid Indep u bn x bs z)
    {hd : SessionHead} (hdef : ∀ n, hd = .name n → ∀ r ∈ rows₀, r.name = n → ∀ v h, r.kind ≠ .definition v h)
    (hx : x.peeledHead = some hd) : z.peeledHead = some hd := by
  induction hw with
  | done => exact hx
  | @expose x y _ _ hstep _ ih =>
    exfalso
    have hsh : x.spineHead = some hd := by
      cases x with
      | pi A B =>
        rcases hstep with ⟨_, _, _, _, hsp, _⟩ | ⟨_, _, _, _, hsp, _⟩ | ⟨_, _, _, _, _, _, _, hsp, _⟩ <;>
          simp [OpenTermH.spine] at hsp
      | _ => exact hx
    unfold OpenTermH.spineHead at hsh
    rcases hstep with ⟨_, _, _, _, hsp, _⟩ | ⟨_, _, _, _, hsp, _⟩ |
        ⟨n, _, _, r, v, h, _, hsp, hr, hnm, hk, _⟩
    · rw [hsp] at hsh; cases hsh
    · rw [hsp] at hsh; cases hsh
    · rw [hsp] at hsh
      simp only [Option.some.injEq] at hsh
      exact hdef n hsh.symm r hr hnm v h hk
  | peel _ _ _ _ ih =>
    exact ih (by rw [OpenTermH.peeledHead_substOne_free]; exact hx)

theorem OpenTermH.mentionsHd_of_peeledHead {Hd : Type} {hd : Hd} :
    ∀ {e : OpenTermH Hd}, e.peeledHead = some hd → e.MentionsHd hd
  | .pi _ b, h => Or.inr (OpenTermH.mentionsHd_of_peeledHead (e := b) h)
  | .app f a, h => by
    apply OpenTermH.mentionsHd_of_spine
    left
    change (OpenTermH.app f a).spineHead = some hd at h
    unfold OpenTermH.spineHead at h
    split at h
    · rename_i hd' ls hsp
      simp only [Option.some.injEq] at h
      rw [hsp, h]; rfl
    · cases h
  | .const _ _, h => by simp only [OpenTermH.peeledHead, OpenTermH.spineHead, OpenTermH.spine,
      Option.some.injEq] at h; exact h
  | .bound _, h | .free _, h | .sort _, h | .lam _ _, h | .letE _ _ _, h | .proj _ _ _, h
  | .natLit _, h | .strLit _, h => by cases h

/-! ### 10. The matched head at a field -/

section MatchedHeadSec

theorem peeledHead_of_spine_const {e : OpenTerm} {hd : SessionHead} {ls : List ULevel}
    (h : e.spine.1 = .const hd ls) : e.peeledHead = some hd := by
  cases e with
  | app f a => change (OpenTermH.app f a).spineHead = _; unfold OpenTermH.spineHead; rw [h]
  | const c ls' => change (OpenTermH.const c ls').spineHead = _; unfold OpenTermH.spineHead; rw [h]
  | _ => simp [OpenTermH.spine] at h

/-- The constructor body of a member in `outss` is the peeled expanded root, in both layout cases. -/
theorem outss_ctor_spec {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (j : Fin (memberCountT b syn.registry))
    (c : Fin (ctorsOfT syn.outss j.val)) :
    ∃ r body, OpenTerm.toClosedDExpr (syn.expandedRoot j c) = some r ∧
      DExpr.peelPis b.params r = some body ∧ (syn.outss[j.val]?).bind (·[c.val]?) = some body := by
  have hspec := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  by_cases hne : syn.registry = []
  · have h1 := hspec.1 hne
    have hrq := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hout : syn.outss = syn.seeds := replaceQueueAt_noalloc hrq rfl hne
    have hseedsF := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨cd, hcd, hroot⟩ := Option.map_eq_some_iff.mp h1
    obtain ⟨t, ht, hct⟩ := Option.bind_eq_some_iff.mp hcd
    obtain ⟨hjt, rfl⟩ := List.getElem?_eq_some_iff.mp ht
    obtain ⟨hct', rfl⟩ := List.getElem?_eq_some_iff.mp hct
    have hjs : j.val < syn.seeds.length := by rw [← hseedsF.length_eq]; exact hjt
    have hF := List.Forall₂.getElem hseedsF j.val hjt hjs
    have hcs : c.val < (syn.seeds[j.val]'hjs).length := by rw [← hF.length_eq]; exact hct'
    have hseed := List.Forall₂.getElem hF c.val hct' hcs
    obtain ⟨r, hr, hpeel⟩ := Option.bind_eq_some_iff.mp hseed
    refine ⟨r, _, by rw [← hroot]; exact hr, hpeel, ?_⟩
    have h2 : (syn.outss[j.val]?).bind (·[c.val]?) = (syn.seeds[j.val]?).bind (·[c.val]?) :=
      congrArg (fun L : List (List (DExpr SessionHead)) => (L[j.val]?).bind (·[c.val]?)) hout
    rw [h2, List.getElem?_eq_getElem hjs]
    simp only [Option.bind_some, List.getElem?_eq_getElem hcs]
  · exact hspec.2 hne

/-- The `g`-th field domain of a member's constructor body in `outss` has the peeled head of the
opened field. -/
theorem outss_dom_peeledHead {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos rows₀ b syn rs) (j : Fin (memberCountT b syn.registry))
    (c : Fin (ctorsOfT syn.outss j.val)) (g : Fin (syn.fields j c).length) :
    ∃ body dom, (syn.outss[j.val]?).bind (·[c.val]?) = some body ∧
      DExpr.piDomainAt body g.val = some dom ∧ DExpr.peeledHead dom = ((syn.fields j c)[g]).2.peeledHead := by
  obtain ⟨r, body, hr, hpeel, hbody⟩ := outss_ctor_spec hlay j c
  obtain ⟨hpm, hroot, _, _, _, _, _, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  have hPlen : (syn.ctorParams j c).length = b.params := by
    have := congrArg List.length hpm
    simp only [List.length_map] at this
    rw [this]; exact hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbs : (syn.ctorParams j c ++ syn.fields j c)[b.params + g.val]'(by
      simp only [List.length_append, hPlen]; exact Nat.add_lt_add_left g.isLt _) = (syn.fields j c)[g] := by
    rw [List.getElem_append_right (by omega)]
    simp [hPlen]
  obtain ⟨D, hD, hDh⟩ := OpenTermH.piDomAt_bindRaw_peeledHead (syn.ctorParams j c ++ syn.fields j c)
    (syn.ret j c) (b.params + g.val) (by simp only [List.length_append, hPlen]; exact Nat.add_lt_add_left g.isLt _)
  rw [OpenTermH.bindRaw_append, ← hroot] at hD
  obtain ⟨D', hD', hDD'⟩ := toClosedDExpr_piDomAt _ hr hD
  rw [DExpr.piDomainAt_peelPis _ _ hpeel] at hD'
  refine ⟨body, D', hbody, hD', ?_⟩
  rw [toClosedDExpr_peeledHead hDD', hDh, hbs]

/-- At a recursive exit to entry `t`, the matched head is `none` or `.priv t`. -/
theorem matchedHead_of_recExit {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {e : Fin syn.registry.length}
    {c : Fin (ctorsOfT syn.outss (Fin.natAdd b.types.length e : Fin (memberCountT b syn.registry)).val)}
    {g : Fin (syn.fields (Fin.natAdd b.types.length e) c).length}
    {t : Fin syn.registry.length} {idx : List OpenTerm}
    (hex : syn.exits (Fin.natAdd b.types.length e) c g = .recursive (.inr t) idx)
    (gp : GroupPartition P.rows syn.registry) (grp : Fin gp.ngroups) {n : Nat}
    (famAux : Fin n → Fin syn.registry.length) (tDom : DExpr SessionHead) {bCt bDom : DExpr SessionHead}
    (hbC : (syn.outss[b.types.length + e.val]?.bind (·[c.val]?)) = some bCt)
    (hbD : DExpr.piDomainAt bCt g.val = some bDom) :
    matchedHead P b syn gp grp famAux tDom bDom = none ∨
      matchedHead P b syn gp grp famAux tDom bDom = some (.priv t.val) := by
  obtain ⟨body, dom, hbody, hdom, hpeel⟩ := outss_dom_peeledHead hlay (Fin.natAdd b.types.length e) c g
  have hbb : body = bCt := Option.some.inj (hbody.symm.trans hbC)
  subst hbb
  have hdd : dom = bDom := Option.some.inj (hdom.symm.trans hbD)
  subst hdd
  obtain ⟨hfw, hexit, _, _⟩ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Fin.natAdd b.types.length e) c g
  rw [hex] at hexit
  obtain ⟨hd, hmem, hsp, _, _⟩ := hexit
  have hhd : hd = .priv t.val := by
    have hnlt : ¬ b.types.length + t.val < b.types.length := by omega
    simp only [memberHeadT, hnlt, ↓reduceDIte, Nat.add_sub_cancel_left, t.isLt, ↓reduceIte,
      Option.some.injEq] at hmem
    exact hmem.symm
  have htail : (syn.tails (Fin.natAdd b.types.length e) c g).peeledHead = some (.priv t.val) :=
    peeledHead_of_spine_const (by rw [hsp, hhd])
  have key : ∀ x, DExpr.peeledHead dom = some (.priv x) → x = t.val := by
    intro x hx
    rw [hpeel] at hx
    have h1 := fieldWalk_peeledHead hfw (fun _ h => by cases h) hx
    rw [htail] at h1
    injection h1 with h1
    injection h1 with h1
    exact h1.symm
  unfold matchedHead
  split
  · rename_i a'' _ hb
    rw [key a'' hb]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rename_i a'' _ hb
    rw [key a'' hb]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

end MatchedHeadSec

/-! ### 11. The installing step's constructor at a field -/

section TemplateSec

/-- At an ordinary field of a member of `k₀`'s group, the installing step's constructor has a
domain at the same position, and the matched head is `none`. -/
theorem primary_template (hprov : P.Provenance)
    (gp : GroupPartition P.rows syn.registry) {k₀ e : Fin syn.registry.length}
    (i : InstalledBlock P (bev.entry k₀).η) (s₁ : Fin (bev.entry k₀).J.nsorts)
    (hSk : StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev e)
      ((nestedStates P b syn bev k₀).fam (.inl s₁)))
    (c : Fin ((bev.entry e).J.nctors (bev.entry e).sort))
    (fd : Fin ((bev.entry e).J.ctors (bev.entry e).sort c).nfields) :
    ∃ tCt tDom, (i.syn.outss[(syn.registry[e]).key.containerSort]?.bind (·[c.val]?)) = some tCt ∧
      DExpr.piDomainAt tCt (wr bev e c fd).val = some tDom ∧
      ∀ (famAux : Fin i.syn.registry.length → Fin syn.registry.length) (bDom : DExpr SessionHead),
        matchedHead P b syn gp (gp.groupOf k₀) famAux tDom bDom = none := by
  let i' : InstalledBlock P (bev.entry e).η := i.transport hSk.sig_eq.symm hSk.head_heq.symm
  obtain ⟨hgK, hexK⟩ := installed_wr_exit_ord bev e c fd i'
  let s_K : Fin i'.b.types.length := (bev.entry e).sort.cast (congrArg IndSig.nsorts i'.sig_eq.symm)
  let c_K : Fin (i'.b.types[s_K]).ctors.length := c.cast (installed_nctors_eq i' (bev.entry e).sort)
  let c_K_out : Fin (ctorsOfT i'.syn.outss s_K.val) := c_K.cast (i'.bev.dims_prim_ctors s_K)
  obtain ⟨body, dom, hbody, hdom, hpeel⟩ := outss_dom_peeledHead i'.layout
    (Fin.castAdd i'.syn.registry.length s_K) c_K_out ⟨(wr bev e c fd).val, hgK⟩
  obtain ⟨hfw, hexit, _, _⟩ := i'.layout.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Fin.castAdd i'.syn.registry.length s_K) c_K_out ⟨(wr bev e c fd).val, hgK⟩
  rw [hexK] at hexit
  have hsv : (syn.registry[e]).key.containerSort = s_K.val :=
    ((group_of_entry P b syn bev hprov gp e).2.2).symm
  refine ⟨body, dom, by rw [hsv]; exact hbody, hdom, fun famAux bDom => ?_⟩
  have hbad : ∀ hd, DExpr.peeledHead dom = some hd →
      hd ∈ (i'.b.types.map fun t => SessionHead.name t.sig.name) ++
        List.ofFn (fun a : Fin i'.syn.registry.length => SessionHead.priv a.val) →
      (∀ n, hd = .name n → n ∈ i'.b.types.map (·.sig.name)) → False := by
    intro hd hdh hmem hname
    rw [hpeel] at hdh
    have hdef : ∀ n, hd = .name n → ∀ r ∈ i'.P₀.rows, r.name = n → ∀ v h, r.kind ≠ .definition v h := by
      intro n hn r hr hrn _ _ _
      obtain ⟨k, hk, hkn⟩ := List.mem_iff_getElem.mp (hname n hn)
      simp only [List.getElem_map] at hkn
      have hk' : k < i'.b.types.length := by simpa using hk
      exact i'.bev.names_fresh _ (primNamesFn_mem_blockRowNames i'.b i'.syn ⟨k, hk'⟩)
        (List.mem_map.mpr ⟨r, hr, hrn.trans hkn.symm⟩)
    have hz := fieldWalk_peeledHead hfw hdef hdh
    exact not_mentionsHd_of_mentions_false hmem _ hexit.1 (OpenTermH.mentionsHd_of_peeledHead hz)
  obtain ⟨hslen, hsco⟩ := group_sib_coords P b syn bev hprov gp k₀
  have hsibs : gp.groupSibs (gp.groupOf k₀) = i.b.types.map (·.sig.name) := installed_sibs i hslen hsco
  unfold matchedHead
  split
  · rename_i sib a'' ht _
    rw [ite_eq_right_iff]
    rintro ⟨ha', _, hsib⟩
    exfalso
    have hmemS : sib ∈ i'.b.types.map (·.sig.name) := by
      have := List.mem_of_getElem? hsib
      rwa [hsibs] at this
    refine hbad (.name sib) ht ?_ (fun n hn => by injection hn with hn; subst hn; exact hmemS)
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hmemS
    exact List.mem_append_left _ (List.mem_map_of_mem ht')
  · rename_i τ a'' ht _
    rw [ite_eq_right_iff]
    rintro ⟨hτ, _⟩
    exfalso
    exact hbad (.priv τ) ht (List.mem_append_right _ (List.mem_ofFn.mpr ⟨⟨τ, hτ⟩, rfl⟩))
      (fun n hn => by cases hn)
  · rfl

end TemplateSec

section TemplateAux

theorem ctor_congr {J₁ J₂ : IndSig} (hJ : J₁ = J₂) {s₁ : Fin J₁.nsorts} {s₂ : Fin J₂.nsorts}
    (hs : HEq s₁ s₂) :
    J₁.nctors s₁ = J₂.nctors s₂ ∧ ∀ (c₁ : Fin (J₁.nctors s₁)) (c₂ : Fin (J₂.nctors s₂)), c₁.val = c₂.val →
      J₁.allCtorArity (.inl s₁) c₁ = J₂.allCtorArity (.inl s₂) c₂ := by
  subst hJ; cases hs
  exact ⟨rfl, fun c₁ c₂ h => by rw [Fin.ext h]⟩

theorem installed_entry_coord {ι : IndSig} {η : Head P.ζ (.inductive ι)} (i : InstalledBlock P η)
    (τ : Fin i.syn.registry.length) :
    ∃ η', P.ρ.coord (i.syn.registry[τ]).key.containerOcc =
      some (.ind (ι := (i.bev.entry τ).J) η' (i.bev.entry τ).sort) :=
  ⟨_, ((blockRoles_extends i.P₀ i.b i.syn i.bev).trans i.roles).coord_mono _ _
    (i.bev.reads.2.2.2.2.2.1 τ).1⟩

theorem entry_installed_sig {ι : IndSig} {η : Head P.ζ (.inductive ι)} (i : InstalledBlock P η)
    (τ : Fin i.syn.registry.length) (k : Fin syn.registry.length)
    (hocc : (syn.registry[k]).key.containerOcc = (i.syn.registry[τ]).key.containerOcc) :
    (bev.entry k).J = (i.bev.entry τ).J ∧ HEq (bev.entry k).sort (i.bev.entry τ).sort := by
  obtain ⟨η', h⟩ := installed_entry_coord P i τ
  have hk := (bev.reads.2.2.2.2.2.1 k).1
  rw [hocc, h] at hk
  obtain ⟨hJ, _, hs⟩ := RoleCoord.ind.inj (Option.some.inj hk)
  exact ⟨hJ.symm, hs.symm⟩

/-- An entry whose container is the installing step's auxiliary `τ` has the installing step's
constructor domains at every written field position. -/
theorem aux_template {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (i : InstalledBlock P η) (τ : Fin i.syn.registry.length) {k : Fin syn.registry.length}
    (hocc : (syn.registry[k]).key.containerOcc = (i.syn.registry[τ]).key.containerOcc)
    (c : Fin ((bev.entry k).J.nctors (bev.entry k).sort)) (g : Nat)
    (hg : g < (syn.fields (Fin.natAdd b.types.length k) (c.cast (bev.dims_aux_ctors k))).length) :
    ∃ tCt tDom, (i.syn.outss[i.b.types.length + τ.val]?.bind (·[c.val]?)) = some tCt ∧
      DExpr.piDomainAt tCt g = some tDom := by
  obtain ⟨hJ, hs⟩ := entry_installed_sig P b syn bev i τ k hocc
  obtain ⟨hnc, har⟩ := ctor_congr hJ hs
  let c' : Fin ((i.bev.entry τ).J.nctors (i.bev.entry τ).sort) := ⟨c.val, hnc ▸ c.isLt⟩
  let cK : Fin (ctorsOfT i.syn.outss (i.b.types.length + τ.val)) := c'.cast (i.bev.dims_aux_ctors τ)
  have hgK : g < (i.syn.fields (Fin.natAdd i.b.types.length τ) cK).length := by
    have h1 := i.bev.dims_ctor (Fin.natAdd i.b.types.length τ) cK
    have h2 := i.bev.dims_aux_nf τ c'
    have h3 := har c c' rfl
    have h4 := bev.dims_aux_nf k c
    have h5 := bev.dims_ctor (Fin.natAdd b.types.length k) (c.cast (bev.dims_aux_ctors k))
    have hlen : (i.syn.fields (Fin.natAdd i.b.types.length τ) cK).length =
        (syn.fields (Fin.natAdd b.types.length k) (c.cast (bev.dims_aux_ctors k))).length :=
      h1.symm.trans (h2.trans (h3.symm.trans (h4.symm.trans h5)))
    rw [hlen]; exact hg
  obtain ⟨body, dom, hbody, hdom, _⟩ := outss_dom_peeledHead i.layout (Fin.natAdd i.b.types.length τ) cK ⟨g, hgK⟩
  exact ⟨body, dom, hbody, hdom⟩

end TemplateAux

/-! ### 12. The rank of a nested registry -/

section RankNested

theorem DExpr.mentions_spine {T : SessionHead → Prop} {L : Bool → SessionHead → Prop} :
    ∀ (e : DExpr SessionHead), e.Mentions T L → e.spine.1.Mentions T L ∨ ∃ a ∈ e.spine.2, a.Mentions T L
  | .app f a, h => by
    simp only [DExpr.spine]
    rcases h with h | h
    · rcases DExpr.mentions_spine f h with h' | ⟨x, hx, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨x, List.mem_append_left _ hx, h'⟩
    · exact Or.inr ⟨a, List.mem_append_right _ (List.mem_singleton_self _), h⟩
  | .bound _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .strLit _, h => Or.inl h

theorem mentionsOutside_none {t : SessionHead} :
    ∀ (e : DExpr SessionHead), e.Mentions (fun h => h = t) (fun _ _ => False) →
      DExpr.MentionsOutsidePeeledHead none t e
  | .pi d b, h => h.elim Or.inl (fun h => Or.inr (mentionsOutside_none b h))
  | .app f a, h | .bound _, h | .sort _, h | .const _ _, h | .lam _ _, h | .letE _ _ _, h
  | .proj _ _ _, h | .natLit _, h | .strLit _, h => by
    unfold DExpr.MentionsOutsidePeeledHead
    have hs := DExpr.mentions_spine _ h
    generalize DExpr.spine _ = sp at hs ⊢
    obtain ⟨hd, args⟩ := sp
    rcases hs with hh | hh
    · left
      split
      · simp only [reduceCtorEq, ↓reduceIte]; exact hh
      · exact hh
    · exact Or.inr hh

private theorem zero_rank_nested_aux (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (k₀ : Fin syn.registry.length)
    (inst₀ : InstalledBlock P (bev.entry k₀).η)
    (Fam₀ : FamilyMap P b syn bev gp pos k₀ inst₀)
    (hlenS : (gp.groupSibs (gp.groupOf k₀)).length = inst₀.b.types.length)
    (famIdx₀ : (nestedStates P b syn bev k₀).sig.SortIdx → Fin syn.registry.length)
    (hfam'₀ : ∀ a₂, famIdx₀ (.inr a₂) = Fam₀.famAux (a₂.cast (installed_dims inst₀).2))
    (hstate₀ : ∀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx₀ t))
      ((nestedStates P b syn bev k₀).fam t))
    (a₁ : Fin (nestedStates P b syn bev k₀).sig.nnested)
    (c₁ : Fin ((nestedStates P b syn bev k₀).sig.auxNctors a₁))
    (hbacked₀ :
      let c_k := (c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        (hstate₀ (.inr a₁)).nctors_eq.symm
      ∀ (fd) (his : (nestedCtorValid hlay bev hprov (famIdx₀ (.inr a₁)) c_k).isChild fd = true)
        (a' : Fin syn.registry.length)
        (htgt : ((nestedCtorValid hlay bev hprov (famIdx₀ (.inr a₁)) c_k).ordChild fd his).target = .inr a')
        {tCt bCt tDom bDom : DExpr SessionHead},
        inst₀.syn.outss[inst₀.b.types.length + a₁.val]?.bind (·[c₁.val]?) = some tCt →
        (syn.outss[b.types.length + (famIdx₀ (.inr a₁)).val]?.bind (·[c₁.val]?)) = some bCt →
        DExpr.piDomainAt tCt (wr bev (famIdx₀ (.inr a₁)) c_k fd).val = some tDom →
        DExpr.piDomainAt bCt (wr bev (famIdx₀ (.inr a₁)) c_k fd).val = some bDom →
        matchedHead P b syn gp (gp.groupOf k₀) Fam₀.famAux tDom bDom = some (.priv a'.val) →
        NestedOrdEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) famIdx₀ a₁ c₁
          (hstate₀ (.inr a₁)) ((nestedCtorValid hlay bev hprov (famIdx₀ (.inr a₁)) c_k).ordChild fd his)
          a' htgt)
    (hrecBacked₀ :
      let c_k := (c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        (hstate₀ (.inr a₁)).nctors_eq.symm
      ∀ (r_k : Fin (((nestedStates P b syn bev (famIdx₀ (.inr a₁))).sig.ctors
            (nestedStates P b syn bev (famIdx₀ (.inr a₁))).sort c_k).nrecFields))
        {tCt bCt tDom bDom : DExpr SessionHead},
        inst₀.syn.outss[inst₀.b.types.length + a₁.val]?.bind (·[c₁.val]?) = some tCt →
        (syn.outss[b.types.length + (famIdx₀ (.inr a₁)).val]?.bind (·[c₁.val]?)) = some bCt →
        DExpr.piDomainAt tCt (wrRec bev (famIdx₀ (.inr a₁)) c_k r_k).val = some tDom →
        DExpr.piDomainAt bCt (wrRec bev (famIdx₀ (.inr a₁)) c_k r_k).val = some bDom →
        matchedHead P b syn gp (gp.groupOf k₀) Fam₀.famAux tDom bDom =
          some (.priv ((nestedCtorValid hlay bev hprov (famIdx₀ (.inr a₁)) c_k).recTargetIdx r_k).val) →
        NestedRecEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) famIdx₀ a₁ c₁
          (r_k.cast ((hstate₀ (.inr a₁)).nrecFields_eq c_k))
          ((nestedCtorValid hlay bev hprov (famIdx₀ (.inr a₁)) c_k).recTargetIdx r_k)) :
    let k := famIdx₀ (.inr a₁)
    let hSk := hstate₀ (.inr a₁)
    let aux₁ := (P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁
    let c' := c₁.cast aux₁.nctors_eq.symm
    let c_k := c'.cast hSk.nctors_eq.symm
    let hc := nestedCtorValid hlay bev hprov k c_k
    (∀ (fd : Fin ((nestedStates P b syn bev k).sig.ctors (nestedStates P b syn bev k).sort c_k).nfields)
      (his : hc.isChild fd = true) (k' : Fin syn.registry.length)
      (htgt : (hc.ordChild fd his).target = .inr k'),
      NestedOrdEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) famIdx₀ a₁ c₁ hSk
        (hc.ordChild fd his) k' htgt ∨
      pos (gp.groupOf k') < pos (gp.groupOf k₀)) ∧
    (∀ r_k : Fin ((nestedStates P b syn bev k).sig.ctors (nestedStates P b syn bev k).sort c_k).nrecFields,
      NestedRecEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) famIdx₀ a₁ c₁
        (r_k.cast (hSk.nrecFields_eq c_k)) (hc.recTargetIdx r_k) ∨
      pos (gp.groupOf (hc.recTargetIdx r_k)) < pos (gp.groupOf k₀)) := by
  intro k hSk aux₁ c' c_k hc
  let τ : Fin inst₀.syn.registry.length := a₁.cast (installed_dims inst₀).2
  have hkτ : k = Fam₀.famAux τ := hfam'₀ a₁
  have hocc : (syn.registry[k]).key.containerOcc = (inst₀.syn.registry[τ]).key.containerOcc :=
    (congrArg (fun x : Fin syn.registry.length => (syn.registry[x]).key.containerOcc) hkτ).trans
      (Fam₀.key τ).1
  refine ⟨fun fd his k' htgt => ?_, fun r_k => ?_⟩
  · obtain ⟨idx, hex⟩ := cert_child_exit hlay bev hprov k c_k fd his k' htgt
    obtain ⟨bCt, bDom, hbC, hbD, hm⟩ := exit_mentions_priv hlay hex
    obtain ⟨tCt, tDom, htC, htD⟩ := aux_template P b syn bev inst₀ τ hocc c_k
      (wr bev k c_k fd).val (wr bev k c_k fd).isLt
    rcases matchedHead_of_recExit P b syn hlay hex gp (gp.groupOf k₀) Fam₀.famAux tDom hbC hbD with
      hnone | hsome
    · right
      have htC' : inst₀.syn.outss[(gp.groupSibs (gp.groupOf k₀)).length + τ.val]?.bind (·[c_k.val]?) =
          some tCt := by rw [hlenS]; exact htC
      exact Fam₀.ordered (.inr τ) k hkτ c_k.val tCt bCt htC' hbC _ tDom bDom htD hbD k'
        (by rw [hnone]; exact mentionsOutside_none _ hm)
    · left
      exact hbacked₀ fd his k' htgt htC hbC htD hbD hsome
  · obtain ⟨idx, hex⟩ := cert_rec_exit hlay bev hprov k c_k r_k
    obtain ⟨bCt, bDom, hbC, hbD, hm⟩ := exit_mentions_priv hlay hex
    obtain ⟨tCt, tDom, htC, htD⟩ := aux_template P b syn bev inst₀ τ hocc c_k
      (wrRec bev k c_k r_k).val (wrRec bev k c_k r_k).isLt
    rcases matchedHead_of_recExit P b syn hlay hex gp (gp.groupOf k₀) Fam₀.famAux tDom hbC hbD with
      hnone | hsome
    · right
      have htC' : inst₀.syn.outss[(gp.groupSibs (gp.groupOf k₀)).length + τ.val]?.bind (·[c_k.val]?) =
          some tCt := by rw [hlenS]; exact htC
      exact Fam₀.ordered (.inr τ) k hkτ c_k.val tCt bCt htC' hbC _ tDom bDom htD hbD _
        (by rw [hnone]; exact mentionsOutside_none _ hm)
    · left
      exact hrecBacked₀ r_k htC hbC htD hbD hsome

/-- The rank of a nested registry, given the backed edges of auxiliary members. -/
theorem zero_rank_nested_of (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (gp : GroupPartition P.rows syn.registry) (pos : Fin gp.ngroups → Nat)
    (inst : ∀ k₀ : Fin syn.registry.length, InstalledBlock P (bev.entry k₀).η)
    (Fam : ∀ k₀, FamilyMap P b syn bev gp pos k₀ (inst k₀))
    (famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
      Fin syn.registry.length)
    (hfam : ∀ k₀ s, famIdx k₀ (.inl s) = sibEntry P b syn bev hprov gp k₀ s)
    (hfam' : ∀ k₀ a₂, famIdx k₀ (.inr a₂) = (Fam k₀).famAux (a₂.cast (installed_dims (inst k₀)).2))
    (hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
      ((nestedStates P b syn bev k₀).fam t))
    (hbacked : ∀ (k₀ : Fin syn.registry.length) (a₁ : Fin (nestedStates P b syn bev k₀).sig.nnested)
      (c₁ : Fin ((nestedStates P b syn bev k₀).sig.auxNctors a₁)),
      let c_k := (c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        (hstate k₀ (.inr a₁)).nctors_eq.symm
      ∀ (fd) (his : (nestedCtorValid hlay bev hprov (famIdx k₀ (.inr a₁)) c_k).isChild fd = true)
        (a' : Fin syn.registry.length)
        (htgt : ((nestedCtorValid hlay bev hprov (famIdx k₀ (.inr a₁)) c_k).ordChild fd his).target = .inr a')
        {tCt bCt tDom bDom : DExpr SessionHead},
        (i_outss : (inst k₀).syn.outss[(inst k₀).b.types.length + a₁.val]?.bind (·[c₁.val]?) = some tCt) →
        (syn.outss[b.types.length + (famIdx k₀ (.inr a₁)).val]?.bind (·[c₁.val]?)) = some bCt →
        DExpr.piDomainAt tCt (wr bev (famIdx k₀ (.inr a₁)) c_k fd).val = some tDom →
        DExpr.piDomainAt bCt (wr bev (famIdx k₀ (.inr a₁)) c_k fd).val = some bDom →
        matchedHead P b syn gp (gp.groupOf k₀) (Fam k₀).famAux tDom bDom = some (.priv a'.val) →
        NestedOrdEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) (famIdx k₀) a₁ c₁
          (hstate k₀ (.inr a₁)) ((nestedCtorValid hlay bev hprov (famIdx k₀ (.inr a₁)) c_k).ordChild fd his)
          a' htgt)
    (hrecBacked : ∀ (k₀ : Fin syn.registry.length) (a₁ : Fin (nestedStates P b syn bev k₀).sig.nnested)
      (c₁ : Fin ((nestedStates P b syn bev k₀).sig.auxNctors a₁)),
      let c_k := (c₁.cast ((P.E.get (nestedStates P b syn bev k₀).head).block.auxSorts a₁).nctors_eq.symm).cast
        (hstate k₀ (.inr a₁)).nctors_eq.symm
      ∀ (r_k : Fin ((nestedStates P b syn bev (famIdx k₀ (.inr a₁))).sig.ctors
          (nestedStates P b syn bev (famIdx k₀ (.inr a₁))).sort c_k).nrecFields)
        {tCt bCt tDom bDom : DExpr SessionHead},
        (inst k₀).syn.outss[(inst k₀).b.types.length + a₁.val]?.bind (·[c₁.val]?) = some tCt →
        (syn.outss[b.types.length + (famIdx k₀ (.inr a₁)).val]?.bind (·[c₁.val]?)) = some bCt →
        DExpr.piDomainAt tCt (wrRec bev (famIdx k₀ (.inr a₁)) c_k r_k).val = some tDom →
        DExpr.piDomainAt bCt (wrRec bev (famIdx k₀ (.inr a₁)) c_k r_k).val = some bDom →
        matchedHead P b syn gp (gp.groupOf k₀) (Fam k₀).famAux tDom bDom =
          some (.priv ((nestedCtorValid hlay bev hprov (famIdx k₀ (.inr a₁)) c_k).recTargetIdx r_k).val) →
        NestedRecEdgeBacked (nestedStates P b syn bev) (nestedStates P b syn bev k₀) (famIdx k₀) a₁ c₁
          (r_k.cast ((hstate k₀ (.inr a₁)).nrecFields_eq c_k))
          ((nestedCtorValid hlay bev hprov (famIdx k₀ (.inr a₁)) c_k).recTargetIdx r_k)) :
    ∀ k₀, NestedRankAt (nestedStates P b syn bev) (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
      famIdx (fun k => pos (gp.groupOf k)) hstate k₀ := by
  intro k₀
  obtain ⟨hslen, hsco⟩ := group_sib_coords P b syn bev hprov gp k₀
  have hsibs : gp.groupSibs (gp.groupOf k₀) = (inst k₀).b.types.map (·.sig.name) :=
    installed_sibs (inst k₀) hslen hsco
  have hlenS : (gp.groupSibs (gp.groupOf k₀)).length = (inst k₀).b.types.length := by
    rw [hsibs, List.length_map]
  refine ⟨?_, ?_⟩
  · intro s₁ c k hSk c_k hc
    have hgk : gp.groupOf k = gp.groupOf k₀ := by
      change gp.groupOf (famIdx k₀ (.inl s₁)) = _
      rw [hfam]; exact (sibEntry_spec P b syn bev hprov gp k₀ s₁).1
    refine ⟨fun r_k => ?_, fun fd his k' htgt => ?_⟩
    · rcases hrt : ((nestedStates P b syn bev k₀).sig.ctors s₁ c).recursiveTarget
          (r_k.cast (hSk.nrecFields_eq c_k)) with t | a₁
      · rw [hfam]; exact recTarget_sib P b syn bev hprov hlay gp s₁ hSk hgk c_k r_k t hrt
      · rw [hfam']
        exact recTarget_aux P b syn bev hprov hlay gp pos (inst k₀) (Fam k₀) s₁ hSk hgk c_k r_k a₁ hrt
    · obtain ⟨idx, hex⟩ := cert_child_exit hlay bev hprov k c_k fd his k' htgt
      obtain ⟨bCt, bDom, hbC, hbD, hm⟩ := exit_mentions_priv hlay hex
      obtain ⟨tCt, tDom, htC, htD, hnone⟩ :=
        primary_template P b syn bev hprov gp (inst k₀) s₁ hSk c_k fd
      have hsk : (syn.registry[k]).key.containerSort < (gp.groupSibs (gp.groupOf k₀)).length := by
        have hJ : (bev.entry k).J = (bev.entry k₀).J := hSk.sig_eq
        rw [← (group_of_entry P b syn bev hprov gp k).2.2, hlenS, ← (installed_dims (inst k₀)).1, ← hJ]
        exact (bev.entry k).sort.isLt
      have h := (Fam k₀).ordered (.inl ⟨_, hsk⟩) k ⟨hgk, rfl⟩ c_k.val tCt bCt htC hbC _ tDom bDom htD hbD
        k' (by rw [hnone]; exact mentionsOutside_none _ hm)
      exact h
  · intro a₁ c₁
    exact zero_rank_nested_aux P b syn bev hprov hlay gp pos k₀ (inst k₀) (Fam k₀) hlenS
      (famIdx k₀) (hfam' k₀) (hstate k₀) a₁ c₁ (hbacked k₀ a₁ c₁) (hrecBacked k₀ a₁ c₁)

end RankNested

/-! ### 13. Assembly over the IH slots and the nested rank -/

section Assembly

/-- The zero graph of the block, given its IH slots and the rank of a nested registry. -/
theorem block_zeroGraph_of (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hih : ∀ (a : Fin (blockSig P b syn bev).nnested) (c : Fin ((blockSig P b syn bev).auxNctors a))
      (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs),
      NestedIhChild (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
        (nestedStates_haux P b syn bev) a c f)
    (hrankN : (∃ φ, syn.resultLevel.eval φ = 0) → (∃ a : Fin syn.registry.length, 0 < (bev.entry a).J.nnested) →
      ∃ (famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
          Fin syn.registry.length) (rank : Fin syn.registry.length → Nat)
        (hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
          ((nestedStates P b syn bev k₀).fam t)),
        (∀ k₀, famIdx k₀ (.inl (nestedStates P b syn bev k₀).sort) = k₀) ∧
        ∀ k₀, NestedRankAt (nestedStates P b syn bev) (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
          famIdx rank hstate k₀)
    (hz : ∃ ls : Fin (blockSig P b syn bev).nlevels → Level 0, (blockOf P b syn bev).level{ls}.eval ![] = 0) :
    NestedZeroGraph (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
      (nestedStates_haux P b syn bev) where
  idxTyping := zero_idxTyping P.wf _
  rank := by
    have hzero := (zero_capable_iff P b syn bev).mp hz
    by_cases hnest : ∃ a : Fin syn.registry.length, 0 < (bev.entry a).J.nnested
    · exact hrankN hzero hnest
    · exact zero_rank_ordinary P b syn bev hprov hlay (fun a => by
        by_contra h
        exact hnest ⟨a, Nat.pos_of_ne_zero h⟩)
  ihChild := hih

/-- Nested support of a block with a nonempty registry, given its IH slots and nested rank. -/
theorem block_nestedSupported₀_of (hprov : P.Provenance) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hih : ∀ (a : Fin (blockSig P b syn bev).nnested) (c : Fin ((blockSig P b syn bev).auxNctors a))
      (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs),
      NestedIhChild (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
        (nestedStates_haux P b syn bev) a c f)
    (hrankN : (∃ φ, syn.resultLevel.eval φ = 0) → (∃ a : Fin syn.registry.length, 0 < (bev.entry a).J.nnested) →
      ∃ (famIdx : (k₀ : Fin syn.registry.length) → (nestedStates P b syn bev k₀).sig.SortIdx →
          Fin syn.registry.length) (rank : Fin syn.registry.length → Nat)
        (hstate : ∀ k₀ t, StateEqNoRec P.E (blockOf P b syn bev) (nestedStates P b syn bev (famIdx k₀ t))
          ((nestedStates P b syn bev k₀).fam t)),
        (∀ k₀, famIdx k₀ (.inl (nestedStates P b syn bev k₀).sort) = k₀) ∧
        ∀ k₀, NestedRankAt (nestedStates P b syn bev) (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
          famIdx rank hstate k₀) :
    (blockOf P b syn bev).NestedSupported₀ P.E where
  ordSmall := nested_ordSmall P b syn bev
  recSmall := nested_recSmall P b syn bev
  recIdxNoHere := nested_recIdxNoHere P b syn bev
  primAuxParamsUniform := blockOf_primAuxParamsUniform hlay
  graph := ⟨_, nestedStates P b syn bev, id, fun k => nestedStateValid₀ P b syn bev hlay hprov k,
    nestedStates_haux P b syn bev, block_zeroGraph_of P b syn bev hprov hlay hih hrankN⟩

end Assembly

end Model

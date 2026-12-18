module

public import Model.Inductive.FieldExchange
public import Model.Inductive.Layout

/-!
# Block provenance (`Model.Inductive.Provenance`)

records the installing inductive step (`InstalledBlock P η`) for
every non-seed inductive head of a reachable predecessor `P` (`Pred.Provenance`), its preservation
under environment extensions (`provenance_seed`, `provenance_ext`), and derived container facts
D1–D3 (`InstalledBlock.nested_count`, `InstalledBlock.sibling_coords`, `InstalledBlock.perm_ord_mono`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Leap.SessionTheory (CtorEv sigsPrefix_eq)

/-! ### 1. The predicate (`InstalledBlock`, `Pred.Provenance`) -/

/-- One recorded inductive step, and the prefix from its result into `P`. -/
structure InstalledBlock (P : Pred) {ι : IndSig} (η : Head P.ζ (.inductive ι)) where
  P₀ : Pred
  b : BlockDecl
  syn : BlockSyn b
  rs : List Row
  bev : BlockEv P₀ b syn
  ext : (P₀.E.snoc (.inductive (blockOf P₀ b syn bev))).as ⟶ P.E.as
  sig_eq : blockSig P₀ b syn bev = ι
  layout : BlockLayoutPos P₀.rows b syn rs
  rows_sub : ∀ r ∈ P₀.rows ++ rs, r ∈ P.rows
  head_eq : sig_eq ▸ (Head.here.map ext.sigs) = η
  roles : Roles.Extends (blockRoles P₀ b syn bev) P.ρ ext

/-- Every inductive head of `P` other than the private seed is the block of a recorded step. -/
def Pred.Provenance (P : Pred) : Prop :=
  ∀ {ι : IndSig} (η : Head P.ζ (.inductive ι)),
    η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position →
    Nonempty (InstalledBlock P η)

/-! ### 2. Seed and extension preservation -/

private theorem head_position_map {ζ₀ ζ₁ : Sigs} (p : ζ₀ ⟶ ζ₁) {sig : Sig} (η : Head ζ₀ sig) :
    (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step _ ih => exact ih

private theorem head_map_comp {ζ₀ ζ₁ ζ₂ : Sigs} (p₁ : ζ₀ ⟶ ζ₁) :
    ∀ (p₂ : ζ₁ ⟶ ζ₂) {sig : Sig} (η : Head ζ₀ sig), (η.map p₁).map p₂ = η.map (p₁ ≫ p₂)
  | .refl, _, _ => rfl
  | .step p₂', _, η => congrArg Head.there (head_map_comp p₁ p₂' η)

theorem provenance_seed : Pred.seed.Provenance := by
  intro ι η hpos
  cases η with
  | here => exact absurd rfl hpos
  | there η => cases η

theorem provenance_ext {P P' : Pred} (ext : P.E.as ⟶ P'.E.as) (hρ : Roles.Extends P.ρ P'.ρ ext)
    (hrows : ∀ r ∈ P.rows, r ∈ P'.rows)
    (hnew : ∀ {ι} (η' : Head P'.ζ (.inductive ι)), (∀ η : Head P.ζ (.inductive ι), η.map ext.sigs ≠ η') →
      η'.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P'.pre.sigs).position →
      Nonempty (InstalledBlock P' η'))
    (h : P.Provenance) : P'.Provenance := by
  intro ι η' hpos'
  by_cases hold : ∃ η : Head P.ζ (.inductive ι), η.map ext.sigs = η'
  · obtain ⟨η, rfl⟩ := hold
    have hpos : η.position ≠
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position := by
      rw [head_position_map ext.sigs η] at hpos'
      rw [head_position_map P'.pre.sigs] at hpos'
      rw [head_position_map P.pre.sigs]
      exact hpos'
    obtain ⟨inst⟩ := h η hpos
    rcases inst with ⟨P₀, b, syn, rs, bev, ext₀, sig_eq, layout, rows_sub, head_eq, roles⟩
    subst sig_eq
    subst head_eq
    have hcomp : (Head.here.map ext₀.sigs).map ext.sigs =
        Head.here.map (ext₀ ≫ ext).sigs := by
      have hs : ext₀.sigs ≫ ext.sigs = (ext₀ ≫ ext).sigs := sigsPrefix_eq _ _
      rw [← hs]
      exact head_map_comp ext₀.sigs ext.sigs Head.here
    exact ⟨{
      P₀ := P₀
      b := b
      syn := syn
      rs := rs
      bev := bev
      ext := ext₀ ≫ ext
      sig_eq := rfl
      layout := layout
      rows_sub := fun r hr => hrows r (rows_sub r hr)
      head_eq := hcomp.symm
      roles := Roles.Extends.trans roles hρ
    }⟩
  · exact hnew η' (fun η heq => hold ⟨η, heq⟩) hpos'

/-! ### 3. Derived container facts D1–D3 -/

private theorem list_lookup_append_left {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ : List (α × β)} {k : α} {v : β},
      l₁.lookup k = some v → (l₁ ++ l₂).lookup k = some v
  | [], _, _, _, h => by simp [List.lookup] at h
  | (a, b) :: rest, l₂, k, v, h => by
    simp only [List.cons_append, List.lookup] at h ⊢
    cases hk : (k == a) with
    | true => simpa [hk] using h
    | false =>
      simp only [hk] at h
      exact list_lookup_append_left h

private theorem list_lookup_of_nodup_getElem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)}, (l.map Prod.fst).Nodup →
      ∀ (i : Fin l.length), l.lookup l[i].1 = some l[i].2
  | [], _, i => Fin.elim0 i
  | (a, b) :: rest, hnd, ⟨0, _⟩ => by simp [List.lookup]
  | (a, b) :: rest, hnd, ⟨i + 1, hi⟩ => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hmem : rest[i].1 ∈ rest.map Prod.fst :=
      List.mem_map.mpr ⟨rest[i], List.getElem_mem hi', rfl⟩
    have hne : rest[i].1 ≠ a := fun heq => hnd.1 (heq ▸ hmem)
    have hbeq : (rest[i].1 == a) = false := beq_false_of_ne hne
    change (match rest[i].1 == a with | true => some b | false => rest.lookup rest[i].1) = some rest[i].2
    rw [hbeq]
    exact list_lookup_of_nodup_getElem hnd.2 ⟨i, hi'⟩

private theorem blockBind_former_prov (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) :
    blockBind P b syn bev (b.types[s]).sig.name = some (.ind .here s) := by
  dsimp only [blockBind, blockCoords]
  rw [List.append_assoc, List.append_assoc]
  apply list_lookup_append_left
  let formers : List (Name × RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))) :=
    List.ofFn fun j : Fin b.types.length => ((b.types[j]).sig.name, RoleCoord.ind .here j)
  have hmap : formers.map Prod.fst = b.types.map (·.sig.name) := by
    apply List.ext_getElem
    · simp [formers]
    · intro i hi1 hi2
      simp [formers]
  have hnd : (formers.map Prod.fst).Nodup := hmap ▸ bev.primNames_nodup
  have hlen : s.val < formers.length := by simp [formers]
  let idx : Fin formers.length := ⟨s.val, hlen⟩
  have hlk := list_lookup_of_nodup_getElem hnd idx
  have hget : formers[idx] = ((b.types[s]).sig.name,
      (RoleCoord.ind .here s : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev))))) := by
    simp [formers, idx]
  rw [hget] at hlk
  exact hlk

private theorem blockRoles_former (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) :
    (blockRoles P b syn bev).coord (b.types[s]).sig.name = some (.ind .here s) := by
  simp only [blockRoles, Roles.snocInd, blockBind_former_prov P b syn bev s, Option.orElse]

private theorem row_eq_of_name_eq {rows : List Row} (hnd : (rows.map (·.name)).Nodup)
    {r₁ r₂ : Row} (h₁ : r₁ ∈ rows) (h₂ : r₂ ∈ rows) (hnm : r₁.name = r₂.name) :
    r₁ = r₂ := by
  induction rows with
  | nil => cases h₁
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨r₂, h₂', hnm.symm⟩) hnd.1
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd (List.mem_map.mpr ⟨r₁, h₁', hnm⟩) hnd.1
      · exact ih hnd.2 h₁' h₂'

private theorem installed_former_row_eq_unpacked {P P₀ : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} {bev : BlockEv P₀ b syn}
    (ext : (P₀.E.snoc (.inductive (blockOf P₀ b syn bev))).as ⟶ P.E.as)
    (layout : BlockLayoutPos P₀.rows b syn rs)
    (rows_sub : ∀ r ∈ P₀.rows ++ rs, r ∈ P.rows)
    (roles : Roles.Extends (blockRoles P₀ b syn bev) P.ρ ext)
    {r : Row} (hr : r ∈ P.rows) {s : Fin b.types.length}
    (hc : P.ρ.coord r.name = some (.ind (Head.here.map ext.sigs) s)) :
    ∃ r₀, rs[s.val]? = some r₀ ∧ SigEq (b.types[s]).sig r₀ ∧
      (∃ idxL, syn.indexLevels[s.val]? = some idxL ∧
        r₀.kind = .former b.params (b.types[s]).indices ((b.types[s]).ctors.map (·.sig.name))
          syn.recursive syn.reflexive syn.registry.length (b.types.map (·.sig.name))
          syn.resultLevel idxL) ∧
      r = r₀ := by
  have hform := layout.2.2.2.2.2.2.2.2.2.2.1 s
  obtain ⟨r₀, hrs0, hsig0, hidx0⟩ := hform
  have hr0_mem_rs : r₀ ∈ rs := List.mem_of_getElem? hrs0
  have hr0_mem : r₀ ∈ P.rows := rows_sub r₀ (List.mem_append_right _ hr0_mem_rs)
  have hco0 : P.ρ.coord r₀.name = some (.ind (Head.here.map ext.sigs) s) := by
    have h1 := roles.coord_mono (b.types[s]).sig.name (.ind .here s) (blockRoles_former P₀ b syn bev s)
    rw [← hsig0.1]
    simpa [RoleCoord.map] using h1
  have hnm : r.name = r₀.name := P.ρ.coordInj r.name r₀.name _ hc hco0
  have heq : r = r₀ := row_eq_of_name_eq P.denotes.nodup hr hr0_mem hnm
  exact ⟨r₀, hrs0, hsig0, hidx0, heq⟩

/-- D1: the nested count in a former row of the block is the block's. -/
theorem InstalledBlock.nested_count {P : Pred} {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (i : InstalledBlock P η) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx} (hk : r.kind = .former np ni cs rec refl nst all res idx)
    {s : Fin ι.nsorts} (hc : P.ρ.coord r.name = some (.ind η s)) : nst = ι.nnested := by
  rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩
  obtain ⟨r₀, _, _, ⟨_, _, hk0⟩, rfl⟩ :=
    installed_former_row_eq_unpacked ext layout rows_sub roles hr hc
  rw [hk0] at hk
  cases hk
  rfl

/-- D2: the names in a former row's sibling list are the block's sorts, in order. -/
theorem InstalledBlock.sibling_coords {P : Pred} {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (i : InstalledBlock P η) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx} (hk : r.kind = .former np ni cs rec refl nst all res idx)
    {s : Fin ι.nsorts} (hc : P.ρ.coord r.name = some (.ind η s)) :
    ∃ hlen : all.length = ι.nsorts,
      ∀ j : Fin ι.nsorts, P.ρ.coord (all[j.val]'(by rw [hlen]; exact j.isLt)) = some (.ind η j) := by
  rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩
  obtain ⟨r₀, _, _, ⟨_, _, hk0⟩, rfl⟩ :=
    installed_former_row_eq_unpacked ext layout rows_sub roles hr hc
  rw [hk0] at hk
  cases hk
  refine ⟨by simp, fun j => ?_⟩
  have hget : (b.types.map (·.sig.name))[j.val]'(by simp) = (b.types[j]).sig.name := by
    simp
  rw [hget]
  have h1 := roles.coord_mono (b.types[j]).sig.name (.ind .here j) (blockRoles_former P₀ b syn bev j)
  simpa [RoleCoord.map] using h1

private theorem list_pairwise_finRange_lt (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

/-- D3: the permutation of a primary constructor keeps the order of its ordinary fields. -/
theorem InstalledBlock.perm_ord_mono {P : Pred} {ι : IndSig} {η : Head P.ζ (.inductive ι)}
    (i : InstalledBlock P η) {dec : IndBlockDecor P.E η}
    (hdec : P.ρ.indDecor η = some dec) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f₁ f₂ : Fin (ι.ctors s c).nfields) (h : f₁.val < f₂.val) :
    ((dec.ctorPerm (.inl s) c).toLean ⟨f₁.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val <
      ((dec.ctorPerm (.inl s) c).toLean ⟨f₂.val, by dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val := by
  rcases i with ⟨P₀, b, syn, rs, bev, ext, rfl, layout, rows_sub, rfl, roles⟩
  have hdec0 : (blockRoles P₀ b syn bev).indDecor .here = some (blockDecor P₀ b syn bev) := rfl
  have hdec1 := roles.indDecor_mono .here (blockDecor P₀ b syn bev) hdec0
  rw [hdec] at hdec1
  cases hdec1
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  change ((ev.stablePerm).toLean ⟨f₁.val, _⟩).val < ((ev.stablePerm).toLean ⟨f₂.val, _⟩).val
  have hlt1 : f₁.val < ev.ordFields.length := f₁.isLt
  have hlt2 : f₂.val < ev.ordFields.length := f₂.isLt
  simp only [CtorEv.stablePerm, dite_eq_left hlt1, dite_eq_left hlt2, Fin.val_cast]
  have hpw : ev.ordFields.Pairwise (fun a b : Fin ev.nf => a.val < b.val) :=
    (list_pairwise_finRange_lt ev.nf).filter _
  exact (List.pairwise_iff_getElem.mp hpw) f₁.val f₂.val hlt1 hlt2 h

end Model

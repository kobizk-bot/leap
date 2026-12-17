module

public import Model.Inductive.FieldExchange
public import Model.Inductive.Hosts
public import SessionTheory.ListLemmas

/-!
# Exported facts about a block's rows (milestone 1c §1.2)

`BlockShape` is the common shape of the rows of either layout (`BlockLayoutPos`,
`BlockUnsafeLayout`): the formers at the first positions, the constructors in `Forall₂` with the
submitted ones, and recursor rows after them named `T.rec` and `T₀.rec_k` (`1 ≤ k ≤ nst`). The
exported `BlockRows` lemmas (`fresh`, `reservedOK`, `kinds`, `not_quotient`, `primary_mem`,
`not_axiom`, `flagged_rows`, `row_name_shape`, `recRows`, `nonRec_primary`) follow from it.
-/

@[expose] public section

namespace Model

/-! ### List helpers -/

theorem mem_take_drop_split {α : Type _} {l : List α} (n m : Nat) {x : α} (hx : x ∈ l) :
    x ∈ l.take n ∨ x ∈ (l.drop n).take m ∨ x ∈ l.drop (n + m) := by
  have h : l = l.take n ++ ((l.drop n).take m ++ (l.drop n).drop m) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [List.drop_drop] at h
  rw [h] at hx
  simp only [List.mem_append] at hx
  tauto

theorem mem_drop_iff_getElem {α : Type _} {l : List α} {k : Nat} {x : α} :
    x ∈ l.drop k ↔ ∃ (j : Nat) (h : k + j < l.length), l[k + j] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by simp at hj; omega, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by simp; omega, by simp⟩

/-! ### The common shape of a block's rows -/

/-- The rows of an inductive block under either layout, with `nst` auxiliary recursors. -/
structure BlockShape (b : BlockDecl) (rs : List Row) (nst : Nat) : Prop where
  ne : b.types ≠ []
  len : b.types.length + totalCtorsT b ≤ rs.length
  formers : ∀ s : Fin b.types.length, ∃ r, rs[s.val]? = some r ∧ SigEq (b.types[s]).sig r ∧
    ∃ rec refl res idx, r.kind = .former b.params (b.types[s]).indices
      ((b.types[s]).ctors.map (·.sig.name)) rec refl nst (b.types.map (·.sig.name)) res idx
  ctors : List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
      SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields)
    (b.types.flatMap fun i => i.ctors.map (i, ·))
    ((rs.drop b.types.length).take (totalCtorsT b))
  recKinds : ∀ r ∈ rs.drop (b.types.length + totalCtorsT b),
    ∃ p i m mi rules kk T, r.kind = .recursor p i m mi rules kk T
  recNames : ∀ x : Name, x ∈ (rs.drop (b.types.length + totalCtorsT b)).map (·.name) ↔
    ((∃ t ∈ b.types, x = .str t.sig.name "rec") ∨
      (∃ t₀ k, b.types.head? = some t₀ ∧ 1 ≤ k ∧ k ≤ nst ∧ x = .str t₀.sig.name s!"rec_{k}"))

namespace BlockShape

variable {b : BlockDecl} {rs : List Row} {nst : Nat}

/-- A row among the first `b.types.length` is a former row at its type's position. -/
theorem mem_take (h : BlockShape b rs nst) {r : Row} (hr : r ∈ rs.take b.types.length) :
    ∃ s : Fin b.types.length, SigEq (b.types[s]).sig r ∧
      ∃ rec refl res idx, r.kind = .former b.params (b.types[s]).indices
        ((b.types[s]).ctors.map (·.sig.name)) rec refl nst (b.types.map (·.sig.name)) res idx := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hin : i < b.types.length := by simp at hi; omega
  have hlt : i < rs.length := by simp at hi; omega
  obtain ⟨r', hr', hsig, hk⟩ := h.formers ⟨i, hin⟩
  have e : (rs.take b.types.length)[i] = r' := by
    rw [List.getElem_take]
    rw [List.getElem?_eq_getElem hlt] at hr'
    exact Option.some.inj hr'
  rw [e]
  exact ⟨⟨i, hin⟩, hsig, hk⟩

/-- Every row is a former, a constructor, or a recursor row of the shape. -/
theorem cases (h : BlockShape b rs nst) {r : Row} (hr : r ∈ rs) :
    (∃ s : Fin b.types.length, SigEq (b.types[s]).sig r ∧
      ∃ rec refl res idx, r.kind = .former b.params (b.types[s]).indices
        ((b.types[s]).ctors.map (·.sig.name)) rec refl nst (b.types.map (·.sig.name)) res idx) ∨
    (∃ t ∈ b.types, ∃ c ∈ t.ctors, SigEq c.sig r ∧ r.kind = .ctor t.sig.name b.params c.fields) ∨
    (r ∈ rs.drop (b.types.length + totalCtorsT b) ∧
      ∃ p i m mi rules kk T, r.kind = .recursor p i m mi rules kk T) := by
  rcases mem_take_drop_split b.types.length (totalCtorsT b) hr with h1 | h2 | h3
  · exact Or.inl (h.mem_take h1)
  · obtain ⟨⟨t, c⟩, hic, hsig, hk⟩ := List.Forall₂.mem_right h.ctors _ h2
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hic
    obtain ⟨t', ht', c', hc', rfl, rfl⟩ := hic
    exact Or.inr (Or.inl ⟨t', ht', c', hc', hsig, hk⟩)
  · exact Or.inr (Or.inr ⟨h3, h.recKinds r h3⟩)

theorem kinds (h : BlockShape b rs nst) :
    ∀ r ∈ rs,
      (∃ np ni ctors rec refl nst all res idx,
        r.kind = .former np ni ctors rec refl nst all res idx) ∨
      (∃ ind np nf, r.kind = .ctor ind np nf) ∨
      (∃ p i m mi rules kk T, r.kind = .recursor p i m mi rules kk T) := by
  intro r hr
  rcases h.cases hr with ⟨_, _, _, _, _, _, hk⟩ | ⟨_, _, _, _, _, hk⟩ | ⟨_, hk⟩
  · exact Or.inl ⟨_, _, _, _, _, _, _, _, _, hk⟩
  · exact Or.inr (Or.inl ⟨_, _, _, hk⟩)
  · exact Or.inr (Or.inr hk)

theorem primary_mem (h : BlockShape b rs nst) :
    b.types ≠ [] ∧
    ∀ t ∈ b.types, t.sig.name ∈ rs.map (·.name) ∧ ∀ c ∈ t.ctors, c.sig.name ∈ rs.map (·.name) := by
  refine ⟨h.ne, fun t ht => ⟨?_, fun c hc => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨r, hr, hsig, _⟩ := h.formers ⟨i, hi⟩
    rw [List.mem_map]
    exact ⟨r, List.mem_of_getElem? hr, hsig.1.symm⟩
  · have hic : (t, c) ∈ b.types.flatMap fun i => i.ctors.map (i, ·) := by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨t, ht, c, hc, rfl⟩
    obtain ⟨r, hr, hsig, _⟩ := List.Forall₂.mem_left h.ctors hic
    rw [List.mem_map]
    exact ⟨r, List.mem_of_mem_drop (List.mem_of_mem_take hr), hsig.1.symm⟩

theorem nonRec_primary (h : BlockShape b rs nst) :
    ∀ r ∈ rs,
      (∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T) →
      ∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name := by
  intro r hr hnr
  rcases h.cases hr with ⟨s, hsig, _⟩ | ⟨t, ht, c, hc, hsig, _⟩ | ⟨_, p, i, m, mi, rules, kk, T, hk⟩
  · exact ⟨b.types[s], List.getElem_mem s.isLt, Or.inl hsig.1.symm⟩
  · exact ⟨t, ht, Or.inr ⟨c, hc, hsig.1.symm⟩⟩
  · exact absurd hk (hnr p i m mi rules kk T)

theorem row_name_shape (h : BlockShape b rs nst) :
    ∀ r ∈ rs,
      (∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name) ∨
      (∃ t ∈ b.types, r.name = .str t.sig.name "rec") ∨
      (∃ t₀ k, b.types.head? = some t₀ ∧ 1 ≤ k ∧ r.name = .str t₀.sig.name s!"rec_{k}") := by
  intro r hr
  rcases h.cases hr with ⟨s, hsig, _⟩ | ⟨t, ht, c, hc, hsig, _⟩ | ⟨hdrop, _⟩
  · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt, Or.inl hsig.1.symm⟩
  · exact Or.inl ⟨t, ht, Or.inr ⟨c, hc, hsig.1.symm⟩⟩
  · rcases (h.recNames r.name).mp (List.mem_map_of_mem hdrop) with h1 | ⟨t₀, k, h0, hk, _, hx⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨t₀, k, h0, hk, hx⟩)

theorem recRows (h : BlockShape b rs nst) :
    ∀ r ∈ rs, ∀ np ni ctors rec refl nst' all res idx (n : Name),
      r.kind = .former np ni ctors rec refl nst' all res idx →
      (n = .str r.name "rec" ∨
        (all.head? = some r.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst' ∧ n = .str r.name s!"rec_{k}")) →
      ∃ r' ∈ rs, r'.name = n ∧ ∃ p i m mi rules kk T, r'.kind = .recursor p i m mi rules kk T := by
  intro r hr np ni ctors rec refl nst' all res idx n hk hn
  rcases h.cases hr with ⟨s, hsig, rec₀, refl₀, res₀, idx₀, hk₀⟩ | ⟨_, _, _, _, _, hk₀⟩ |
      ⟨_, _, _, _, _, _, _, _, hk₀⟩
  · rw [hk₀] at hk
    simp only [Kind.former.injEq] at hk
    obtain ⟨-, -, -, -, -, rfl, rfl, -, -⟩ := hk
    have hmem : n ∈ (rs.drop (b.types.length + totalCtorsT b)).map (·.name) := by
      rw [h.recNames]
      rcases hn with rfl | ⟨hhead, k, hk1, hk2, rfl⟩
      · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt, by rw [hsig.1]⟩
      · refine Or.inr ⟨b.types[0]'(List.length_pos_of_ne_nil h.ne), k, ?_, hk1, hk2, ?_⟩
        · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
        · have h0 : (b.types.map (·.sig.name)).head? =
              some (b.types[0]'(List.length_pos_of_ne_nil h.ne)).sig.name := by
            rw [List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem]
            rfl
          rw [h0, Option.some.injEq] at hhead
          rw [← hhead]
    obtain ⟨r', hr', hnm⟩ := List.mem_map.mp hmem
    exact ⟨r', List.mem_of_mem_drop hr', hnm, h.recKinds r' hr'⟩
  · rw [hk₀] at hk; cases hk
  · rw [hk₀] at hk; cases hk

end BlockShape

/-! ### Both layouts have the shape -/

/-- The names of a safe block's rows after its formers and constructors: `T.rec` for every type,
then `T₀.rec_{a+1}` for every registry entry. -/
theorem blockLayoutPos_recNames {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos rows₀ b syn rs) (hbtPos : 0 < b.types.length) :
    (rs.drop (b.types.length + totalCtorsT b)).map (·.name) =
      (List.ofFn fun s : Fin b.types.length => Lean.Name.str (b.types[s]).sig.name "rec") ++
      List.ofFn fun a : Fin syn.registry.length =>
        Lean.Name.str (b.types[0]'hbtPos).sig.name s!"rec_{a.val + 1}" := by
  have hnames := blockRowNames_eq_rs_map hlay
  have hlenRs : rs.length = b.types.length + totalCtorsT b + (b.types.length + syn.registry.length) :=
    hlay.2.2.2.2.2.2.2.2.2.1
  have hctorsLen : ((List.finRange b.types.length).flatMap fun s =>
      List.ofFn fun c : Fin ((b.types[s]).ctors.length) => ((b.types[s]).ctors[c]).sig.name).length =
        totalCtorsT b := by
    have hL := congrArg List.length hnames
    simp only [List.length_map, blockRowNames, List.length_append, List.length_ofFn,
      List.getElem?_eq_getElem hbtPos] at hL
    omega
  rw [List.map_drop, hnames]
  simp only [blockRowNames, List.getElem?_eq_getElem hbtPos]
  rw [List.append_assoc (_ ++ _)]
  exact List.drop_left' (by simp only [List.length_append, List.length_ofFn, hctorsLen])

theorem blockLayoutPos_shape {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos rows₀ b syn rs) :
    BlockShape b rs syn.registry.length := by
  have hdropNames := blockLayoutPos_recNames hlay (List.length_pos_of_ne_nil hlay.1)
  obtain ⟨hne, _, _, _, _, _, _, _, _, hlenRs, hformRs, hctorRs, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hgenRest, _, _, _⟩ := hlay
  obtain ⟨_, _, _, _, _, _, _, hinst⟩ := hgenRest
  have hbtPos : 0 < b.types.length := List.length_pos_of_ne_nil hne
  have hlen' : rs.length = b.types.length + totalCtorsT b + (b.types.length + syn.registry.length) :=
    hlenRs
  have hRestLen : syn.restored.length = b.types.length + syn.registry.length := by
    have := hinst.1; omega
  refine ⟨hne, by omega, fun s => ?_, hctorRs, fun r hr => ?_, fun x => ?_⟩
  · obtain ⟨r, hr, hsig, idxL, _, hk⟩ := hformRs s
    exact ⟨r, hr, hsig, _, _, _, idxL, hk⟩
  · obtain ⟨j, hj, rfl⟩ := mem_drop_iff_getElem.mp hr
    have hjm : j < syn.restored.length := by omega
    obtain ⟨r', hr', _, _, _, _, _, _, rules, hk, _⟩ := hinst.2 ⟨j, hjm⟩
    change rs[b.types.length + totalCtorsT b + j]? = some r' at hr'
    rw [List.getElem?_eq_getElem hj] at hr'
    rw [Option.some.inj hr']
    exact ⟨_, _, _, _, rules, _, _, hk⟩
  · rw [hdropNames, List.mem_append, List.mem_ofFn, List.mem_ofFn]
    have hhead : b.types.head? = some (b.types[0]'hbtPos) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
    constructor
    · rintro (⟨s, rfl⟩ | ⟨a, rfl⟩)
      · exact Or.inl ⟨b.types[s], List.getElem_mem s.isLt, rfl⟩
      · exact Or.inr ⟨_, a.val + 1, hhead, by omega, by omega, rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t₀, k, h0, hk1, hk2, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        exact Or.inl ⟨⟨i, hi⟩, rfl⟩
      · rw [hhead, Option.some.injEq] at h0
        subst h0
        refine Or.inr ⟨⟨k - 1, by omega⟩, ?_⟩
        simp only
        rw [Nat.sub_add_cancel hk1]

theorem blockUnsafeLayout_shape {b : BlockDecl} {rs : List Row} (hu : BlockUnsafeLayout b rs) :
    ∃ nst, BlockShape b rs nst := by
  obtain ⟨ps, nst, rec, refl, res, idxLs, hne, _, _, _, _, _, hlen, hform, hctor, hprimRec,
    hauxRec, -⟩ := hu
  have hbtPos : 0 < b.types.length := List.length_pos_of_ne_nil hne
  have hhead : b.types.head? = some (b.types[0]'hbtPos) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  -- Every recursor position: its kind and its name.
  have hrecAt : ∀ (j : Nat) (hj : b.types.length + totalCtorsT b + j < rs.length),
      (∃ p i m mi rules kk T, (rs[b.types.length + totalCtorsT b + j]).kind =
        .recursor p i m mi rules kk T) ∧
      ((∃ hs : j < b.types.length,
          (rs[b.types.length + totalCtorsT b + j]).name = .str (b.types[j]'hs).sig.name "rec") ∨
        (b.types.length ≤ j ∧ (rs[b.types.length + totalCtorsT b + j]).name =
          .str (b.types[0]'hbtPos).sig.name s!"rec_{j - b.types.length + 1}")) := by
    intro j hj
    by_cases hjn : j < b.types.length
    · obtain ⟨r, hr, hnm, np, ni, nm, nmin, rules, k, hk⟩ := hprimRec ⟨j, hjn⟩
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hr
      rw [hr]
      exact ⟨⟨_, _, _, _, _, _, _, hk⟩, Or.inl ⟨hjn, hnm⟩⟩
    · have ha : j - b.types.length < nst := by omega
      obtain ⟨r, b0, hb0, hr, hnm, np, ni, nm, nmin, rules, k, ind, hk⟩ :=
        hauxRec ⟨j - b.types.length, ha⟩
      have hidx : b.types.length + totalCtorsT b + b.types.length + (j - b.types.length) =
          b.types.length + totalCtorsT b + j := by omega
      simp only [hidx] at hr
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hr
      rw [List.getElem?_eq_getElem hbtPos, Option.some.injEq] at hb0
      subst hb0
      rw [hr]
      exact ⟨⟨_, _, _, _, _, _, _, hk⟩, Or.inr ⟨by omega, hnm⟩⟩
  refine ⟨nst, hne, by omega, fun s => ?_, hctor, fun r hr => ?_, fun x => ?_⟩
  · obtain ⟨r, idxL, hr, _, hsig, hk⟩ := hform s
    exact ⟨r, hr, hsig, rec, refl, res, idxL, hk⟩
  · obtain ⟨j, hj, rfl⟩ := mem_drop_iff_getElem.mp hr
    exact (hrecAt j hj).1
  · constructor
    · intro hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_drop_iff_getElem.mp hr
      rcases (hrecAt j hj).2 with ⟨hs, hnm⟩ | ⟨hle, hnm⟩
      · exact Or.inl ⟨_, List.getElem_mem hs, hnm⟩
      · exact Or.inr ⟨_, j - b.types.length + 1, hhead, by omega, by omega, hnm⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t₀, k, h0, hk1, hk2, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        have hj : b.types.length + totalCtorsT b + i < rs.length := by omega
        rcases (hrecAt i hj).2 with ⟨_, hnm⟩ | ⟨hle, _⟩
        · exact List.mem_map.mpr ⟨_, mem_drop_iff_getElem.mpr ⟨i, hj, rfl⟩, hnm⟩
        · omega
      · rw [hhead, Option.some.injEq] at h0
        subst h0
        have hj : b.types.length + totalCtorsT b + (b.types.length + (k - 1)) < rs.length := by
          omega
        rcases (hrecAt _ hj).2 with ⟨hs, _⟩ | ⟨_, hnm⟩
        · omega
        · refine List.mem_map.mpr ⟨_, mem_drop_iff_getElem.mpr ⟨_, hj, rfl⟩, ?_⟩
          rw [hnm]
          have hk : b.types.length + (k - 1) - b.types.length + 1 = k := by omega
          rw [hk]

/-! ### The exported `BlockRows` lemmas -/

theorem BlockRows.shape {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) : ∃ nst, BlockShape b rs nst := by
  obtain ⟨_, _, hl⟩ := h
  split at hl
  · exact blockUnsafeLayout_shape hl
  · obtain ⟨syn, hlay⟩ := hl
    exact ⟨_, blockLayoutPos_shape hlay⟩

theorem BlockRows.fresh {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) : BlockFresh rows₀ flagged rs :=
  h.1

theorem BlockRows.reservedOK {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) : ∀ r ∈ rs, ReservedOK rows₀ r :=
  h.2.1

theorem BlockRows.kinds {rows₀ : List Row} {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∃ np ni ctors rec refl nst all res idx,
        r.kind = .former np ni ctors rec refl nst all res idx) ∨
      (∃ ind np nf, r.kind = .ctor ind np nf) ∨
      (∃ p i m mi rules kk T, r.kind = .recursor p i m mi rules kk T) := by
  obtain ⟨_, hs⟩ := h.shape
  exact hs.kinds

theorem BlockRows.not_quotient {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName := by
  intro r hr qk fam eqName hk
  rcases h.kinds r hr with ⟨_, _, _, _, _, _, _, _, _, hk'⟩ | ⟨_, _, _, hk'⟩ |
      ⟨_, _, _, _, _, _, _, hk'⟩ <;> rw [hk] at hk' <;> cases hk'

theorem BlockRows.primary_mem {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    b.types ≠ [] ∧
    ∀ t ∈ b.types, t.sig.name ∈ rs.map (·.name) ∧ ∀ c ∈ t.ctors, c.sig.name ∈ rs.map (·.name) := by
  obtain ⟨_, hs⟩ := h.shape
  exact hs.primary_mem

theorem BlockRows.not_axiom {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) : ∀ r ∈ rs, r.kind ≠ .axiom := by
  intro r hr hk
  rcases h.kinds r hr with ⟨_, _, _, _, _, _, _, _, _, hk'⟩ | ⟨_, _, _, hk'⟩ |
      ⟨_, _, _, _, _, _, _, hk'⟩ <;> rw [hk] at hk' <;> cases hk'

theorem BlockRows.flagged_rows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs)
    (hflag : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false) :
    ∀ r ∈ rs, r.unsafeFlag = true ∨ r.partialFlag = true := by
  obtain ⟨_, _, hl⟩ := h
  split at hl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hflags, _⟩ := hl
    exact fun r hr => Or.inl (hflags r hr).1
  · obtain ⟨syn, hlay⟩ := hl
    exfalso
    have hall := hlay.2.1
    rw [List.all_eq_false] at hflag
    obtain ⟨t, ht, hbad⟩ := hflag
    obtain ⟨hu, _, hc⟩ := hall t ht
    simp only [hu, Bool.not_false, Bool.true_and, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, not_forall, Bool.not_eq_false] at hbad
    obtain ⟨c, hcm, hcu⟩ := hbad
    rw [(hc c hcm).1] at hcu
    cases hcu

theorem BlockRows.row_name_shape {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name) ∨
      (∃ t ∈ b.types, r.name = .str t.sig.name "rec") ∨
      (∃ t₀ k, b.types.head? = some t₀ ∧ 1 ≤ k ∧ r.name = .str t₀.sig.name s!"rec_{k}") := by
  obtain ⟨_, hs⟩ := h.shape
  exact hs.row_name_shape

theorem BlockRows.recRows {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs, ∀ np ni ctors rec refl nst all res idx (n : Name),
      r.kind = .former np ni ctors rec refl nst all res idx →
      (n = .str r.name "rec" ∨
        (all.head? = some r.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n = .str r.name s!"rec_{k}")) →
      ∃ r' ∈ rs, r'.name = n ∧ ∃ p i m mi rules kk T, r'.kind = .recursor p i m mi rules kk T := by
  obtain ⟨_, hs⟩ := h.shape
  exact hs.recRows

theorem BlockRows.nonRec_primary {rows₀ : List Row} {flagged : List Name} {b : BlockDecl}
    {rs : List Row} (h : BlockRows rows₀ flagged b rs) :
    ∀ r ∈ rs,
      (∀ p i m mi rules kk T, r.kind ≠ .recursor p i m mi rules kk T) →
      ∃ t ∈ b.types, r.name = t.sig.name ∨ ∃ c ∈ t.ctors, r.name = c.sig.name := by
  obtain ⟨_, hs⟩ := h.shape
  exact hs.nonRec_primary


/-! ### `ReservedOK` under a renaming -/

section ReservedRename

variable (ν : Renaming)

private theorem fix (n : Name) (h : n ∈ fixedNames) : ν.f n = n := ν.fixed n h

private theorem list_map_fixed : ∀ {l : List Name},
    (∀ x ∈ l, x ∈ fixedNames) → l.map ν.f = l
  | List.nil, _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, ν.fixed x (h x List.mem_cons_self),
      list_map_fixed (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem expectedType_rename_of_eq {n : Name} {ps : List Name}
    (h : n = `False ∨ n = `True ∨ n = `True.intro ∨ n = `Eq ∨ n = `Eq.refl ∨
         n = `Nat ∨ n = `Nat.zero ∨ n = `Nat.succ ∨
         n = `Bool ∨ n = `Bool.false ∨ n = `Bool.true ∨
         n = `Nonempty ∨ n = `Nonempty.intro ∨ n = `Iff ∨ n = `Iff.intro) :
    (expectedType n ps).rename ν = expectedType n ps := by
  have hTrue := fix ν `True (by simp [fixedNames])
  have hEq := fix ν `Eq (by simp [fixedNames])
  have hNat := fix ν `Nat (by simp [fixedNames])
  have hBool := fix ν `Bool (by simp [fixedNames])
  have hNonempty := fix ν `Nonempty (by simp [fixedNames])
  have hIff := fix ν `Iff (by simp [fixedNames])
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases ps <;> rfl
  · cases ps <;> rfl
  · cases ps with
    | nil => change Term.const (ν.f `True) List.nil = Term.const `True List.nil; rw [hTrue]
    | cons _ _ => rfl
  · cases ps with
    | nil => rfl
    | cons u rest => cases rest <;> rfl
  · cases ps with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil =>
        change Term.pi _ (Term.pi _ (Term.app (Term.app (Term.app (Term.const (ν.f `Eq) _) _) _) _)) = _
        rw [hEq]; rfl
      | cons _ _ => rfl
  · cases ps <;> rfl
  · cases ps with
    | nil => change Term.const (ν.f `Nat) List.nil = Term.const `Nat List.nil; rw [hNat]
    | cons _ _ => rfl
  · cases ps with
    | nil => change Term.pi (Term.const (ν.f `Nat) List.nil) (Term.const (ν.f `Nat) List.nil) = _; rw [hNat]; rfl
    | cons _ _ => rfl
  · cases ps <;> rfl
  · cases ps with
    | nil => change Term.const (ν.f `Bool) List.nil = Term.const `Bool List.nil; rw [hBool]
    | cons _ _ => rfl
  · cases ps with
    | nil => change Term.const (ν.f `Bool) List.nil = Term.const `Bool List.nil; rw [hBool]
    | cons _ _ => rfl
  · cases ps with
    | nil => rfl
    | cons u rest => cases rest <;> rfl
  · cases ps with
    | nil => rfl
    | cons u rest =>
      cases rest with
      | nil =>
        change Term.pi _ (Term.pi _ (Term.app (Term.const (ν.f `Nonempty) _) _)) = _
        rw [hNonempty]; rfl
      | cons _ _ => rfl
  · cases ps <;> rfl
  · cases ps with
    | nil =>
      change Term.pi _ (Term.pi _ (Term.pi _ (Term.pi _ (Term.app (Term.app (Term.const (ν.f `Iff) List.nil) _) _)))) = _
      rw [hIff]; rfl
    | cons _ _ => rfl

theorem isReservedName_cases {n : Name} (h : isReservedName n = true) :
    n = `Quot ∨ n = `Quot.mk ∨ n = `Quot.lift ∨ n = `Quot.ind ∨ n = `False ∨ n = `True ∨
    n = `True.intro ∨ n = `Eq ∨ n = `Eq.refl ∨ n = `Nat ∨ n = `Nat.zero ∨ n = `Nat.succ ∨
    n = `Bool ∨ n = `Bool.false ∨ n = `Bool.true ∨ n = `Nonempty ∨ n = `Nonempty.intro ∨
    n = `Iff ∨ n = `Iff.intro ∨ n = `propext ∨ n = `Classical.choice ∨ n = `Quot.sound ∨
    n = `Lean.trustCompiler := by
  simp only [isReservedName, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h <;> simp [h]

private theorem isReservedName_mem_fixedNames {n : Name} (h : isReservedName n = true) :
    n ∈ fixedNames := by
  rcases isReservedName_cases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst h <;> simp [fixedNames]

theorem reservedOK_of_not_reserved {rows : List Row} {r : Row}
    (h : isReservedName r.name = false) : ReservedOK rows r := by
  have ne : ∀ X, isReservedName X = true → r.name ≠ X := fun X hX e => by
    rw [e, hX] at h; cases h
  unfold ReservedOK
  rw [ite_eq_right (ne `Quot (by simp [isReservedName])), ite_eq_right (ne `Quot.mk (by simp [isReservedName])), ite_eq_right (ne `Quot.lift (by simp [isReservedName])), ite_eq_right (ne `Quot.ind (by simp [isReservedName])), ite_eq_right (ne `False (by simp [isReservedName])), ite_eq_right (ne `True (by simp [isReservedName])), ite_eq_right (ne `True.intro (by simp [isReservedName])), ite_eq_right (ne `Eq (by simp [isReservedName])), ite_eq_right (ne `Eq.refl (by simp [isReservedName])), ite_eq_right (ne `Nat (by simp [isReservedName])), ite_eq_right (ne `Nat.zero (by simp [isReservedName])), ite_eq_right (ne `Nat.succ (by simp [isReservedName])), ite_eq_right (ne `Bool (by simp [isReservedName])), ite_eq_right (ne `Bool.false (by simp [isReservedName])), ite_eq_right (ne `Bool.true (by simp [isReservedName])), ite_eq_right (ne `Nonempty (by simp [isReservedName])), ite_eq_right (ne `Nonempty.intro (by simp [isReservedName])), ite_eq_right (ne `Iff (by simp [isReservedName])), ite_eq_right (ne `Iff.intro (by simp [isReservedName])), ite_eq_right (ne `propext (by simp [isReservedName])), ite_eq_right (ne `Classical.choice (by simp [isReservedName])), ite_eq_right (ne `Quot.sound (by simp [isReservedName])), ite_eq_right (ne `Lean.trustCompiler (by simp [isReservedName]))]
  trivial

private theorem reservedOK_rename_former_step {r : Row} {k np ni : Nat} {cs all : List Name}
    (hcs : ∀ x ∈ cs, x ∈ fixedNames) (hall : ∀ x ∈ all, x ∈ fixedNames)
    (htr : (expectedType r.name r.params).rename ν = expectedType r.name r.params)
    (hok : r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = k ∧
      (∃ rec refl res idx, r.kind = .former np ni cs rec refl 0 all res idx) ∧
      r.type = expectedType r.name r.params) :
    (r.rename ν).unsafeFlag = false ∧ (r.rename ν).partialFlag = false ∧
      (r.rename ν).params.length = k ∧
      (∃ rec refl res idx, (r.rename ν).kind = .former np ni cs rec refl 0 all res idx) ∧
      (r.rename ν).type = expectedType r.name (r.rename ν).params := by
  obtain ⟨h1, h2, h3, ⟨rec, refl, res, idx, hk'⟩, ht⟩ := hok
  refine ⟨h1, h2, h3, ⟨rec, refl, res, idx, ?_⟩, ?_⟩
  · change r.kind.rename ν = _
    rw [hk']
    simp only [Kind.rename]
    congr 1
    · exact list_map_fixed ν hcs
    · exact list_map_fixed ν hall
  · change r.type.rename ν = _
    rw [ht, htr]
    rfl

private theorem reservedOK_rename_ctor_step {r : Row} {k : Nat} {ind : Name} {np nf : Nat}
    (hind : ind ∈ fixedNames)
    (htr : (expectedType r.name r.params).rename ν = expectedType r.name r.params)
    (hok : r.unsafeFlag = false ∧ r.partialFlag = false ∧ r.params.length = k ∧
      r.kind = .ctor ind np nf ∧ r.type = expectedType r.name r.params) :
    (r.rename ν).unsafeFlag = false ∧ (r.rename ν).partialFlag = false ∧
      (r.rename ν).params.length = k ∧
      (r.rename ν).kind = .ctor ind np nf ∧
      (r.rename ν).type = expectedType r.name (r.rename ν).params := by
  obtain ⟨h1, h2, h3, hk', ht⟩ := hok
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · change r.kind.rename ν = _
    rw [hk']
    simp only [Kind.rename, ν.fixed ind hind]
  · change r.type.rename ν = _
    rw [ht, htr]
    rfl

private theorem reservedOK_rename_head {rows₁ rows₂ : List Row} {r : Row}
    (hres : r.name = `Quot ∨ r.name = `Quot.mk ∨ r.name = `Quot.lift ∨ r.name = `Quot.ind ∨
      r.name = `False ∨ r.name = `True ∨ r.name = `True.intro ∨
      r.name = `Eq ∨ r.name = `Eq.refl ∨
      r.name = `Nat ∨ r.name = `Nat.zero ∨ r.name = `Nat.succ)
    (hfix : ν.f r.name = r.name)
    (hkne : r.kind ≠ .axiom ∧ ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName)
    (hok : ReservedOK rows₁ r) : ReservedOK rows₂ (r.rename ν) := by
  have hn : (r.rename ν).name = r.name := hfix
  rcases hres with h | h | h | h | h | h | h | h | h | h | h | h <;>
  · unfold ReservedOK at hok ⊢
    rw [h] at hok
    rw [hn, h]
    simp only [Lean.Name.str.injEq, String.reduceEq, and_false, reduceCtorEq, ↓reduceIte] at hok ⊢
    first
    | (obtain ⟨_, _, ⟨_, _, _, hq⟩⟩ := hok; exact absurd hq (hkne.2 _ _ _))
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := hok
       have htr := expectedType_rename_of_eq ν (n := r.name) (ps := r.params) (by simp [h])
       have hs := reservedOK_rename_former_step ν (by simp [fixedNames]) (by simp [fixedNames])
         htr ⟨h1, h2, h3, h4, h ▸ h5⟩
       exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, h ▸ hs.2.2.2.2⟩)
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := hok
       have htr := expectedType_rename_of_eq ν (n := r.name) (ps := r.params) (by simp [h])
       have hs := reservedOK_rename_ctor_step ν (by simp [fixedNames])
         htr ⟨h1, h2, h3, h4, h ▸ h5⟩
       exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, h ▸ hs.2.2.2.2⟩)

private theorem reservedOK_rename_tail {rows₁ rows₂ : List Row} {r : Row}
    (hres : r.name = `Bool ∨ r.name = `Bool.false ∨ r.name = `Bool.true ∨
      r.name = `Nonempty ∨ r.name = `Nonempty.intro ∨
      r.name = `Iff ∨ r.name = `Iff.intro ∨
      r.name = `propext ∨ r.name = `Classical.choice ∨ r.name = `Quot.sound ∨
      r.name = `Lean.trustCompiler)
    (hfix : ν.f r.name = r.name)
    (hkne : r.kind ≠ .axiom ∧ ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName)
    (hok : ReservedOK rows₁ r) : ReservedOK rows₂ (r.rename ν) := by
  have hn : (r.rename ν).name = r.name := hfix
  rcases hres with h | h | h | h | h | h | h | h | h | h | h <;>
  · unfold ReservedOK at hok ⊢
    rw [h] at hok
    rw [hn, h]
    simp only [Lean.Name.str.injEq, String.reduceEq, and_false, reduceCtorEq, ↓reduceIte] at hok ⊢
    first
    | (obtain ⟨_, _, _, hq, _⟩ := hok; exact absurd hq hkne.1)
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := hok
       have htr := expectedType_rename_of_eq ν (n := r.name) (ps := r.params) (by simp [h])
       have hs := reservedOK_rename_former_step ν (by simp [fixedNames]) (by simp [fixedNames])
         htr ⟨h1, h2, h3, h4, h ▸ h5⟩
       exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, h ▸ hs.2.2.2.2⟩)
    | (obtain ⟨h1, h2, h3, h4, h5⟩ := hok
       have htr := expectedType_rename_of_eq ν (n := r.name) (ps := r.params) (by simp [h])
       have hs := reservedOK_rename_ctor_step ν (by simp [fixedNames])
         htr ⟨h1, h2, h3, h4, h ▸ h5⟩
       exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, h ▸ hs.2.2.2.2⟩)

/-- A former, constructor or recursor row keeps `ReservedOK` under a renaming, against any rows. -/
private theorem reservedOK_rename {rows₁ rows₂ : List Row} {r : Row}
    (hk : (∃ np ni cs rec refl nst all res idx, r.kind = .former np ni cs rec refl nst all res idx) ∨
          (∃ ind np nf, r.kind = .ctor ind np nf) ∨
          (∃ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind))
    (hok : ReservedOK rows₁ r) : ReservedOK rows₂ (r.rename ν) := by
  cases hres : isReservedName r.name with
  | false =>
    apply reservedOK_of_not_reserved
    cases hres' : isReservedName (ν.f r.name) with
    | false => exact hres'
    | true =>
      have hfx := ν.fixed _ (isReservedName_mem_fixedNames hres')
      have heq : r.name = ν.f r.name := ν.inj (by rw [hfx])
      rw [← heq, hres] at hres'
      cases hres'
  | true =>
    have hfix : ν.f r.name = r.name := ν.fixed _ (isReservedName_mem_fixedNames hres)
    have hkne : r.kind ≠ .axiom ∧ ∀ qk fam eqName, r.kind ≠ .quotient qk fam eqName := by
      constructor
      · rcases hk with ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;>
          rw [h] <;> nofun
      · intro qk fam eqName
        rcases hk with ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;>
          rw [h] <;> nofun
    rcases isReservedName_cases hres with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h
    · exact reservedOK_rename_head ν (Or.inl h) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inl h)) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inl h))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inl h)))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))) hfix hkne hok
    · exact reservedOK_rename_head ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inl h) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inl h)) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inl h))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inl h)))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))) hfix hkne hok
    · exact reservedOK_rename_tail ν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))) hfix hkne hok

end ReservedRename

/-! ### `BlockRows.rename` -/

theorem BlockRows.rename {sp : List Name} {before before' : List Entry}
    {flagged flagged' : List Name} {b : BlockDecl} {rs : List Row} {φ : Renaming}
    (hrows : BlockRows (logical before) flagged b rs)
    (hcone : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename φ ∈ logical before')
    (hrec : RecStable φ rs)
    (hfresh : BlockFresh (logical before') flagged' (rs.map (·.rename φ))) :
    BlockRows (logical before') flagged' (b.rename φ) (rs.map (·.rename φ)) := by
  have hkinds := hrows.kinds
  obtain ⟨_, hres, hl⟩ := hrows
  refine ⟨hfresh, fun r' hr' => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact reservedOK_rename φ (hkinds r hr) (hres r hr)
  · simp only [BlockDecl.isUnsafe_rename]
    by_cases hu : b.isUnsafe = true
    · simp only [hu, ↓reduceIte] at hl ⊢
      exact blockUnsafeLayout_hosts hl φ hrec
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      obtain ⟨syn, hlay⟩ := hl
      exact ⟨_, blockLayoutPos_rows_rename hlay hcone hrec⟩

/-! ### The zero check's trigger -/

section ZeroTrigger

theorem row_eq_of_name_eq_nodup {rows : List Row} (hnd : (rows.map (·.name)).Nodup)
    {r₁ r₂ : Row} (h₁ : r₁ ∈ rows) (h₂ : r₂ ∈ rows) (hnm : r₁.name = r₂.name) : r₁ = r₂ := by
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

open Classical in
/-- The generic form of `zeroCheckNestedOK_iff_trig`, for any body `B` of the check. -/
theorem zeroCheck_trigger_iff {rows₀ : List Row} {reg : Registry} (T₁ T₂ : Prop)
    (B : (gp : GroupPartition rows₀ reg) → (Fin gp.ngroups → Nat) → Prop)
    (hnd : (rows₀.map (·.name)).Nodup) (hgp : Nonempty (GroupPartition rows₀ reg)) :
    (∃ (gp : GroupPartition rows₀ reg) (pos : Fin gp.ngroups → Nat),
        (T₁ ∧ T₂ ∧ ∃ g, gp.groupNested g > 0) → B gp pos) ↔
      ((T₁ ∧ T₂ ∧ ∃ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧
          ∃ np ni cs rec refl nst all res idx,
            r.kind = .former np ni cs rec refl nst all res idx ∧ nst > 0) →
        ∃ (gp : GroupPartition rows₀ reg) (pos : Fin gp.ngroups → Nat), B gp pos) := by
  constructor
  · rintro ⟨gp, pos, h⟩ ⟨hT₁, hT₂, a, r, hr, hnm, np, ni, cs, rec, refl, nst, all, res, idx, hk, hpos⟩
    refine ⟨gp, pos, h ⟨hT₁, hT₂, gp.groupOf a, ?_⟩⟩
    obtain ⟨r', hr', hnm', -, -, np', ni', cs', rec', refl', res', idx', hk', -, -⟩ := gp.entriesOK a
    have hrr : r = r' := row_eq_of_name_eq_nodup hnd hr hr' (hnm.trans hnm'.symm)
    subst hrr
    rw [hk] at hk'
    simp only [Kind.former.injEq] at hk'
    rw [← hk'.2.2.2.2.2.1]
    exact hpos
  · intro h
    by_cases htrig : T₁ ∧ T₂ ∧ ∃ a : Fin reg.length, ∃ r ∈ rows₀, r.name = reg[a].key.containerOcc ∧
        ∃ np ni cs rec refl nst all res idx,
          r.kind = .former np ni cs rec refl nst all res idx ∧ nst > 0
    · obtain ⟨gp, pos, hB⟩ := h htrig
      exact ⟨gp, pos, fun _ => hB⟩
    · obtain ⟨gp⟩ := hgp
      let gp' : GroupPartition rows₀ reg :=
        { gp with
          groupNested := fun g => if ∃ a, gp.groupOf a = g then gp.groupNested g else 0
          entriesOK := fun a => by
            have hex : ∃ a', gp.groupOf a' = gp.groupOf a := ⟨a, rfl⟩
            simp only [hex, ↓reduceIte]
            exact gp.entriesOK a }
      refine ⟨gp', fun _ => 0, fun ⟨hT₁, hT₂, g, hg⟩ => absurd ?_ htrig⟩
      have hex : ∃ a, gp.groupOf a = g := by
        by_contra hne
        simp only [gp', hne, ↓reduceIte] at hg
        exact absurd hg (Nat.lt_irrefl 0)
      have hg' : gp.groupNested g > 0 := by
        simpa only [gp', hex, ↓reduceIte] using hg
      obtain ⟨a, rfl⟩ := hex
      obtain ⟨r, hr, hnm, -, -, np, ni, cs, rec, refl, res, idx, hk, -, -⟩ := gp.entriesOK a
      exact ⟨hT₁, hT₂, a, r, hr, hnm, np, ni, cs, rec, refl, _, _, res, idx, hk, hg'⟩

/-- The zero check with its positive trigger (read through the `GroupPartition`) is the check with
the trigger read from `rows₀`, when the row names are distinct and a partition exists. -/
theorem zeroCheckNestedOK_iff_trig {rows₀ : List Row} {b : BlockDecl} {syn : BlockSyn b}
    (hnd : (rows₀.map (·.name)).Nodup) (hgp : Nonempty (GroupPartition rows₀ syn.registry)) :
    ZeroCheckNestedOK rows₀ b syn ↔ ZeroCheckNestedOKTrig rows₀ b syn := by
  unfold ZeroCheckNestedOK ZeroCheckNestedOKTrig
  exact zeroCheck_trigger_iff _ _ _ hnd hgp

end ZeroTrigger

end Model

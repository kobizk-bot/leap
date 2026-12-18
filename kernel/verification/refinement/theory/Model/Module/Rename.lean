module

public import Model.Module.Cone

/-!
# Renaming algebra, Lemma M2 (`checks_rename`), and Lemma M3 (`rowsOf_rename`)

Composition of `Renaming`s (`Renaming.comp`, functoriality of `*.rename`, `RecStable.comp`,
`Hosts.comp`), **Lemma M2 (`checks_rename`)**, `inv_safe_reserved_prereqs` (discharging `hSafeRes`
from 1a's `Inv`), equivariance of `ReservedOK`, `HasCanonicalEqAt`, `canonicalQuotTypeAt`,
`RowsOfQuot`, the factored `blockRows_rename` lemma for 1c, and **Lemma M3 (`rowsOf_rename`)**.
-/

@[expose] public section

namespace Model

/-! ### Renaming composition and functoriality -/

/-- Composition of two `Renaming`s (`(ν.comp φ).f = ν.f ∘ φ.f`). -/
def Renaming.comp (ν φ : Renaming) : Renaming where
  f := ν.f ∘ φ.f
  inj := ν.inj.comp φ.inj
  fixed n hn := by
    change ν.f (φ.f n) = n
    rw [φ.fixed n hn, ν.fixed n hn]

/-- Proof idea: structural induction on `t`. -/
theorem Term.rename_comp (ν φ : Renaming) (t : Term) :
    (t.rename φ).rename ν = t.rename (ν.comp φ) := by
  induction t with
  | _ => simp_all [Term.rename, Renaming.comp]

theorem Rule.rename_comp (ν φ : Renaming) (rl : Rule) :
    (rl.rename φ).rename ν = rl.rename (ν.comp φ) := by
  simp [Rule.rename, Term.rename_comp, Renaming.comp]

/-- Proof idea: cases on `kd`, using `Term.rename_comp`, `Rule.rename_comp`, and `List.map_map`. -/
theorem Kind.rename_comp (ν φ : Renaming) (kd : Kind) :
    (kd.rename φ).rename ν = kd.rename (ν.comp φ) := by
  cases kd <;> simp [Kind.rename, Term.rename_comp, Rule.rename_comp, List.map_map,
    Function.comp_def, Renaming.comp]

theorem Row.rename_comp (ν φ : Renaming) (r : Row) :
    (r.rename φ).rename ν = r.rename (ν.comp φ) := by
  simp [Row.rename, Term.rename_comp, Kind.rename_comp, Renaming.comp]

theorem Signature.rename_comp (ν φ : Renaming) (s : Signature) :
    (s.rename φ).rename ν = s.rename (ν.comp φ) := by
  simp [Signature.rename, Term.rename_comp, Renaming.comp]

theorem CtorDecl.rename_comp (ν φ : Renaming) (c : CtorDecl) :
    (c.rename φ).rename ν = c.rename (ν.comp φ) := by
  simp [CtorDecl.rename, Signature.rename_comp]

theorem IndDecl.rename_comp (ν φ : Renaming) (i : IndDecl) :
    (i.rename φ).rename ν = i.rename (ν.comp φ) := by
  simp [IndDecl.rename, Signature.rename_comp, CtorDecl.rename_comp, List.map_map,
    Function.comp_def]

theorem MutualDef.rename_comp (ν φ : Renaming) (m : MutualDef) :
    (m.rename φ).rename ν = m.rename (ν.comp φ) := by
  simp [MutualDef.rename, Signature.rename_comp, Term.rename_comp]

/-- Proof idea: cases on `d`, using the `rename_comp` lemmas above and `List.map_map`. -/
theorem Decl.rename_comp (ν φ : Renaming) (d : Decl) :
    (d.rename φ).rename ν = d.rename (ν.comp φ) := by
  cases d <;> simp [Decl.rename, Signature.rename_comp, Term.rename_comp, IndDecl.rename_comp,
    MutualDef.rename_comp, List.map_map, Function.comp_def]

/-- `RecStable` composes along `Renaming.comp`.
Proof idea: a recursor row `r ∈ rs` with `r.name = .str base s` has `(r.rename φ).name = .str (φ.f base) s`
by `hφ`, and `r.rename φ` is a recursor row in `rs.map (·.rename φ)`, so `hν` gives
`ν.f (φ.f r.name) = .str (ν.f (φ.f base)) s`. -/
theorem RecStable.comp {ν φ : Renaming} {rs : List Row}
    (hφ : RecStable φ rs) (hν : RecStable ν (rs.map (·.rename φ))) :
    RecStable (ν.comp φ) rs := by
  intro r hr hrec base s hn
  have h₁ := hφ r hr hrec base s hn
  obtain ⟨p, i, m, mi, rules, kf, T, hk⟩ := hrec
  have h₂ := hν (r.rename φ) (List.mem_map_of_mem hr)
    ⟨p, i, m, mi, rules.map (·.rename φ), kf, φ.f T, by simp [Row.rename, hk, Kind.rename]⟩
    (φ.f base) s h₁
  exact h₂

/-- `Hosts` pulls back along a renaming `φ` when `C.map (·.rename φ) ⊆ C'`.
Proof idea: for `r ∈ C`, `hsub r hr` puts `r.rename φ ∈ C'`, `hν` puts `(r.rename φ).rename ν ∈ P.rows`,
and `Row.rename_comp` rewrites it to `r.rename (ν.comp φ)`. -/
theorem Hosts.comp {P : Pred} {ν φ : Renaming} {C C' : List Row}
    (hν : Hosts P ν C') (hsub : ∀ r ∈ C, r.rename φ ∈ C') :
    Hosts P (ν.comp φ) C := by
  intro r hr
  have := hν _ (hsub r hr)
  rwa [Row.rename_comp] at this

/-! ### Lemma M2 (`checks_rename`) -/

/-- **Lemma M2 (`checks_rename`).** Host-parametric `Checks` is preserved under any recursor-stable
`Renaming` `φ` sending the declaration's cone into the target cone and pulling referenced row names
back from the target cone. -/
theorem checks_rename {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming}
    (hchk : Checks sp before d rs)
    (hrec : RecStable φ rs)
    (hcone : ∀ r ∈ cone sp before d rs,
      r.rename φ ∈ cone sp before' (d.rename φ) (rs.map (·.rename φ)))
    (hrefBack : ∀ r ∈ cone sp before d rs, ∀ n ∈ r.refs,
      (∃ r' ∈ cone sp before' (d.rename φ) (rs.map (·.rename φ)), r'.name = φ.f n) →
      ∃ r' ∈ cone sp before d rs, r'.name = n) :
    Checks sp before' (d.rename φ) (rs.map (·.rename φ)) := by
  intro hcl' P ν hhost hrecν
  have hcl : RowRefsClosed (cone sp before d rs) := fun r hr n hn => by
    have hn' : φ.f n ∈ (r.rename φ).refs := by
      rw [Row.refs_rename]; exact List.mem_map_of_mem hn
    exact hrefBack r hr n hn (hcl' _ (hcone r hr) _ hn')
  have hP := hchk hcl P (ν.comp φ) (Hosts.comp hhost hcone) (RecStable.comp hrec hrecν)
  have h₂ : (rs.map (·.rename φ)).map (·.rename ν) = rs.map (·.rename (ν.comp φ)) := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ => Row.rename_comp ν φ r
  rw [Decl.rename_comp, h₂]
  exact hP

/-! ### Reserved-name safety and equivariance lemmas for Lemma M3 -/

/-- The six reserved prerequisite names checked by `ReservedOK` on the four reserved axioms
(`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`, `Model/Reserved.lean:150-170`). -/
def reservedPrereqNames : List Name :=
  [`Iff, `Eq, `Nonempty, `Quot, `Quot.mk, `True]

/-! ### Proof helpers for `ReservedOK` -/

/-- Name-literal equalities decided by simp without unfolding the literals elsewhere. -/
theorem nameLit_mkStr1_eq_mkStr1 (a b : String) :
    (Lean.Name.mkStr1 a = Lean.Name.mkStr1 b) = (a = b) := by
  simp [Lean.Name.mkStr1]

theorem nameLit_mkStr2_eq_mkStr2 (a b c d : String) :
    (Lean.Name.mkStr2 a b = Lean.Name.mkStr2 c d) = (a = c ∧ b = d) := by
  simp [Lean.Name.mkStr2]

theorem nameLit_mkStr1_eq_mkStr2 (a c d : String) :
    (Lean.Name.mkStr1 a = Lean.Name.mkStr2 c d) = False := by
  simp [Lean.Name.mkStr1, Lean.Name.mkStr2]

theorem nameLit_mkStr2_eq_mkStr1 (a c d : String) :
    (Lean.Name.mkStr2 c d = Lean.Name.mkStr1 a) = False := by
  simp [Lean.Name.mkStr1, Lean.Name.mkStr2]


/-- Renamings fix the literal names `ReservedOK` and `expectedType` mention. -/
theorem Renaming.fix_False (φ : Renaming) : φ.f `False = `False :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_True (φ : Renaming) : φ.f `True = `True :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_True_intro (φ : Renaming) : φ.f `True.intro = `True.intro :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Eq (φ : Renaming) : φ.f `Eq = `Eq :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Eq_refl (φ : Renaming) : φ.f `Eq.refl = `Eq.refl :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Nat (φ : Renaming) : φ.f `Nat = `Nat :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Nat_zero (φ : Renaming) : φ.f `Nat.zero = `Nat.zero :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Nat_succ (φ : Renaming) : φ.f `Nat.succ = `Nat.succ :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Bool (φ : Renaming) : φ.f `Bool = `Bool :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Bool_false (φ : Renaming) : φ.f `Bool.false = `Bool.false :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Bool_true (φ : Renaming) : φ.f `Bool.true = `Bool.true :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Nonempty (φ : Renaming) : φ.f `Nonempty = `Nonempty :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Nonempty_intro (φ : Renaming) : φ.f `Nonempty.intro = `Nonempty.intro :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Iff (φ : Renaming) : φ.f `Iff = `Iff :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Iff_intro (φ : Renaming) : φ.f `Iff.intro = `Iff.intro :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Quot (φ : Renaming) : φ.f `Quot = `Quot :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Quot_mk (φ : Renaming) : φ.f `Quot.mk = `Quot.mk :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Quot_lift (φ : Renaming) : φ.f `Quot.lift = `Quot.lift :=
  φ.fixed _ (by simp [fixedNames])

theorem Renaming.fix_Quot_ind (φ : Renaming) : φ.f `Quot.ind = `Quot.ind :=
  φ.fixed _ (by simp [fixedNames])

/-- Every row a `RowsOf` layout installs passes `ReservedOK` against the rows before it. -/
theorem rowsOf_reservedOK {before : List Entry} {d : Decl} {rs : List Row}
    (h : RowsOf before d rs) : ∀ r ∈ rs, ∃ rows, ReservedOK rows r := by
  intro r hr
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, hres, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, hres⟩
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, hres, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, hres⟩
  | «theorem» sig v =>
    obtain ⟨_, _, hres, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨_, hres⟩
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, hres, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, hres⟩
    · obtain ⟨_, _, _, hres, rfl⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, hres⟩
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, hres, _, _, _, _, _, _, rfl⟩ := h
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨_, hres⟩
  | «inductive» np types => exact ⟨_, BlockRows.reservedOK h r hr⟩
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, hall, rfl⟩ := h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, (hall m hm).2.2⟩

theorem ReservedOK.safe_of_prereq {rows : List Row} {r : Row} (hres : ReservedOK rows r)
    (hn : r.name ∈ reservedPrereqNames) : r.unsafeFlag = false ∧ r.partialFlag = false := by
  simp only [reservedPrereqNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  unfold ReservedOK at hres
  rcases hn with h | h | h | h | h | h <;> rw [h] at hres <;> simp only [↓reduceIte, nameLit_mkStr1_eq_mkStr1, nameLit_mkStr1_eq_mkStr2,
      nameLit_mkStr2_eq_mkStr1, String.reduceEq] at hres <;>
    exact ⟨hres.1, hres.2.1⟩

/-- Every row in a reachable 1a state (`Inv k`) with a name in `reservedPrereqNames` is safe
(`unsafeFlag = false ∧ partialFlag = false`). Discharges `hSafeRes` of `rowsOf_rename` from `Inv`.
Proof idea: find the entry `e` containing `r`; by `h.rows`, `RowsOf (k.entries.take i) e.decl e.rows`
holds, and every arm of `RowsOf` gives `ReservedOK _ r`, whose arms for the six names all demand
`r.unsafeFlag = false ∧ r.partialFlag = false`. -/
theorem inv_safe_reserved_prereqs {k : K} (h : Inv k) :
    ∀ r ∈ allRows k.entries, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false := by
  intro r hr hn
  obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨_, hres⟩ := rowsOf_reservedOK (h.rows i e hi) r hre
  exact hres.safe_of_prereq hn

/-- Every reserved name validated by `ReservedOK` belongs to `fixedNames`.
Proof idea: direct membership check on the 23 names in `fixedNames`. -/
theorem isReservedName_mem_fixedNames {n : Name} (h : isReservedName n = true) :
    n ∈ fixedNames := by
  simp only [isReservedName, Bool.or_eq_true, beq_iff_eq, or_assoc] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [fixedNames]

private theorem expectedType_quotSound_eq (u : Name) :
    expectedType `Quot.sound ([u]) =
    .pi (.sort (.param u))
      (.pi (.pi (.bound 0) (.pi (.bound 1) (.sort .zero)))
        (.pi (.bound 1)
          (.pi (.bound 2)
            (.pi (.app (.app (.bound 2) (.bound 1)) (.bound 0))
              (.app
                (.app
                  (.app (.const `Eq ([.param u]))
                    (.app (.app (.const `Quot ([.param u])) (.bound 4)) (.bound 3)))
                  (.app (.app (.app (.const `Quot.mk ([.param u])) (.bound 4)) (.bound 3)) (.bound 2)))
                (.app (.app (.app (.const `Quot.mk ([.param u])) (.bound 4)) (.bound 3)) (.bound 1))))))) :=
  rfl

open Lean Meta Elab Tactic in
local elab "unfold_et_lhs" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs, rhs) := ty.eq? | throwError "not eq"
    let mut e := lhs
    for _ in [:12] do
      e ← whnfCore e
      if e.isAppOf ``dite then break
      let some e' ← delta? e | break
      e := e'
    let newTy ← mkEq e rhs
    let g' ← g.replaceTargetDefEq newTy
    replaceMainGoal [g']

private theorem expectedType_str1_nil_other (s : String)
    (h1 : s ≠ "False") (h2 : s ≠ "True") (h3 : s ≠ "Eq") (h4 : s ≠ "Nat")
    (h5 : s ≠ "Bool") (h6 : s ≠ "Nonempty") (h7 : s ≠ "Iff") (h8 : s ≠ "propext") :
    expectedType (.str .anonymous s) List.nil = .sort .zero := by
  unfold_et_lhs
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
      dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8]

private theorem expectedType_rename_str1_nil (φ : Renaming) (s : String) :
    (expectedType (.str .anonymous s) List.nil).rename φ = expectedType (.str .anonymous s) List.nil := by
  by_cases h1 : s = "False"; · subst h1; rfl
  by_cases h2 : s = "True"; · subst h2; rfl
  by_cases h3 : s = "Eq"; · subst h3; rfl
  by_cases h4 : s = "Nat"; · subst h4; rfl
  by_cases h5 : s = "Bool"; · subst h5; rfl
  by_cases h6 : s = "Nonempty"; · subst h6; rfl
  by_cases h7 : s = "Iff"; · subst h7; rfl
  by_cases h8 : s = "propext"
  · subst h8
    have hpe : expectedType `propext List.nil =
      .pi (.sort .zero) (.pi (.sort .zero)
        (.pi (.app (.app (.const `Iff List.nil) (.bound 1)) (.bound 0))
          (.app (.app (.app (.const `Eq ([.succ .zero])) (.sort .zero)) (.bound 2)) (.bound 1)))) := rfl
    change (expectedType `propext List.nil).rename φ = expectedType `propext List.nil
    rw [hpe]; simp only [Term.rename, Renaming.fix_Iff, Renaming.fix_Eq]
  rw [expectedType_str1_nil_other s h1 h2 h3 h4 h5 h6 h7 h8]; rfl

private theorem expectedType_str1_one_other (s : String) (u : Name)
    (h1 : s ≠ "False") (h2 : s ≠ "True") (h3 : s ≠ "Eq") (h4 : s ≠ "Nat")
    (h5 : s ≠ "Bool") (h6 : s ≠ "Nonempty") (h7 : s ≠ "Iff") (h8 : s ≠ "propext") :
    expectedType (.str .anonymous s) ([u]) = .sort .zero := by
  unfold_et_lhs
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
      dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8]

private theorem expectedType_rename_str1_one (φ : Renaming) (s : String) (u : Name) :
    (expectedType (.str .anonymous s) ([u])).rename φ = expectedType (.str .anonymous s) ([u]) := by
  by_cases h1 : s = "False"; · subst h1; rfl
  by_cases h2 : s = "True"; · subst h2; rfl
  by_cases h3 : s = "Eq"; · subst h3; rfl
  by_cases h4 : s = "Nat"; · subst h4; rfl
  by_cases h5 : s = "Bool"; · subst h5; rfl
  by_cases h6 : s = "Nonempty"; · subst h6; rfl
  by_cases h7 : s = "Iff"; · subst h7; rfl
  by_cases h8 : s = "propext"; · subst h8; rfl
  rw [expectedType_str1_one_other s u h1 h2 h3 h4 h5 h6 h7 h8]; rfl

private theorem expectedType_str2_other (p s : String) (ps : List Name)
    (h1 : p ≠ "True") (h2 : p ≠ "Eq") (h3 : p ≠ "Nat") (h4 : p ≠ "Bool")
    (h5 : p ≠ "Nonempty") (h6 : p ≠ "Iff") (h7 : p ≠ "Classical") (h8 : p ≠ "Quot") (h9 : p ≠ "Lean") :
    expectedType (.str (.str .anonymous p) s) ps = .sort .zero := by
  unfold_et_lhs
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
      dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8, dite_eq_right h9]

private theorem expectedType_rename_str2_nil (φ : Renaming) (p s : String) :
    (expectedType (.str (.str .anonymous p) s) List.nil).rename φ =
      expectedType (.str (.str .anonymous p) s) List.nil := by
  by_cases h1 : p = "True"
  · subst h1; by_cases hs : s = "intro"
    · subst hs; change (Term.const `True List.nil).rename φ = Term.const `True List.nil
      simp only [Term.rename, Renaming.fix_True]
    · have : expectedType (.str (.str .anonymous "True") s) List.nil = .sort .zero := by
        unfold_et_lhs; simp only [↓reduceDIte, hs]
      rw [this]; rfl
  by_cases h2 : p = "Eq"
  · subst h2; by_cases hs : s = "refl"
    · subst hs; rfl
    · have : expectedType (.str (.str .anonymous "Eq") s) List.nil = .sort .zero := by
        unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
      rw [this]; rfl
  by_cases h3 : p = "Nat"
  · subst h3; by_cases hs1 : s = "zero"
    · subst hs1; change (Term.const `Nat List.nil).rename φ = Term.const `Nat List.nil
      simp only [Term.rename, Renaming.fix_Nat]
    by_cases hs2 : s = "succ"
    · subst hs2
      change (Term.pi (.const `Nat List.nil) (.const `Nat List.nil)).rename φ =
        Term.pi (.const `Nat List.nil) (.const `Nat List.nil)
      simp only [Term.rename, Renaming.fix_Nat]
    have : expectedType (.str (.str .anonymous "Nat") s) List.nil = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs1, hs2]
    rw [this]; rfl
  by_cases h4 : p = "Bool"
  · subst h4; by_cases hs1 : s = "false"
    · subst hs1; change (Term.const `Bool List.nil).rename φ = Term.const `Bool List.nil
      simp only [Term.rename, Renaming.fix_Bool]
    by_cases hs2 : s = "true"
    · subst hs2; change (Term.const `Bool List.nil).rename φ = Term.const `Bool List.nil
      simp only [Term.rename, Renaming.fix_Bool]
    have : expectedType (.str (.str .anonymous "Bool") s) List.nil = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs1, hs2]
    rw [this]; rfl
  by_cases h5 : p = "Nonempty"
  · subst h5; by_cases hs : s = "intro"
    · subst hs; rfl
    · have : expectedType (.str (.str .anonymous "Nonempty") s) List.nil = .sort .zero := by
        unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
      rw [this]; rfl
  by_cases h6 : p = "Iff"
  · subst h6; by_cases hs : s = "intro"
    · subst hs
      change (Term.pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.bound 1) (.bound 1))
        (.pi (.pi (.bound 1) (.bound 3)) (.app (.app (.const `Iff List.nil) (.bound 3)) (.bound 2)))))).rename φ =
        Term.pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.bound 1) (.bound 1))
          (.pi (.pi (.bound 1) (.bound 3)) (.app (.app (.const `Iff List.nil) (.bound 3)) (.bound 2)))))
      simp only [Term.rename, Renaming.fix_Iff]
    have : expectedType (.str (.str .anonymous "Iff") s) List.nil = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
    rw [this]; rfl
  by_cases h7 : p = "Classical"
  · subst h7; by_cases hs : s = "choice"
    · subst hs; rfl
    · have : expectedType (.str (.str .anonymous "Classical") s) List.nil = .sort .zero := by
        unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
      rw [this]; rfl
  by_cases h8 : p = "Quot"
  · subst h8; by_cases hs : s = "sound"
    · subst hs; rfl
    · have : expectedType (.str (.str .anonymous "Quot") s) List.nil = .sort .zero := by
        unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
      rw [this]; rfl
  by_cases h9 : p = "Lean"
  · subst h9; by_cases hs : s = "trustCompiler"
    · subst hs; change (Term.const `True List.nil).rename φ = Term.const `True List.nil
      simp only [Term.rename, Renaming.fix_True]
    have : expectedType (.str (.str .anonymous "Lean") s) List.nil = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
    rw [this]; rfl
  rw [expectedType_str2_other p s List.nil h1 h2 h3 h4 h5 h6 h7 h8 h9]; rfl

private theorem expectedType_rename_str2_one (φ : Renaming) (p s : String) (u : Name) :
    (expectedType (.str (.str .anonymous p) s) ([u])).rename φ =
      expectedType (.str (.str .anonymous p) s) ([u]) := by
  by_cases h1 : p = "True"
  · subst h1; by_cases hs : s = "intro"
    · subst hs; rfl
    · have : expectedType (.str (.str .anonymous "True") s) ([u]) = .sort .zero := by
        unfold_et_lhs; simp only [↓reduceDIte, hs]
      rw [this]; rfl
  by_cases h2 : p = "Eq"
  · subst h2; by_cases hs : s = "refl"
    · subst hs
      change (Term.pi (.sort (.param u)) (.pi (.bound 0)
        (.app (.app (.app (.const `Eq ([.param u])) (.bound 1)) (.bound 0)) (.bound 0)))).rename φ =
        Term.pi (.sort (.param u)) (.pi (.bound 0)
          (.app (.app (.app (.const `Eq ([.param u])) (.bound 1)) (.bound 0)) (.bound 0)))
      simp only [Term.rename, Renaming.fix_Eq]
    have : expectedType (.str (.str .anonymous "Eq") s) ([u]) = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
    rw [this]; rfl
  by_cases h3 : p = "Nat"
  · subst h3; by_cases hs1 : s = "zero"
    · subst hs1; rfl
    by_cases hs2 : s = "succ"
    · subst hs2; rfl
    have : expectedType (.str (.str .anonymous "Nat") s) ([u]) = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs1, hs2]
    rw [this]; rfl
  by_cases h4 : p = "Bool"
  · subst h4; by_cases hs1 : s = "false"
    · subst hs1; rfl
    by_cases hs2 : s = "true"
    · subst hs2; rfl
    have : expectedType (.str (.str .anonymous "Bool") s) ([u]) = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs1, hs2]
    rw [this]; rfl
  by_cases h5 : p = "Nonempty"
  · subst h5; by_cases hs : s = "intro"
    · subst hs
      change (Term.pi (.sort (.param u)) (.pi (.bound 0)
        (.app (.const `Nonempty ([.param u])) (.bound 1)))).rename φ =
        Term.pi (.sort (.param u)) (.pi (.bound 0)
          (.app (.const `Nonempty ([.param u])) (.bound 1)))
      simp only [Term.rename, Renaming.fix_Nonempty]
    have : expectedType (.str (.str .anonymous "Nonempty") s) ([u]) = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
    rw [this]; rfl
  by_cases h6 : p = "Iff"
  · subst h6; by_cases hs : s = "intro"
    · subst hs; rfl
    · have : expectedType (.str (.str .anonymous "Iff") s) ([u]) = .sort .zero := by
        unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
      rw [this]; rfl
  by_cases h7 : p = "Classical"
  · subst h7; by_cases hs : s = "choice"
    · subst hs
      change (Term.pi (.sort (.param u))
        (.pi (.app (.const `Nonempty ([.param u])) (.bound 0)) (.bound 1))).rename φ =
        Term.pi (.sort (.param u))
          (.pi (.app (.const `Nonempty ([.param u])) (.bound 0)) (.bound 1))
      simp only [Term.rename, Renaming.fix_Nonempty]
    have : expectedType (.str (.str .anonymous "Classical") s) ([u]) = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
    rw [this]; rfl
  by_cases h8 : p = "Quot"
  · subst h8; by_cases hs : s = "sound"
    · subst hs
      change (expectedType `Quot.sound ([u])).rename φ = expectedType `Quot.sound ([u])
      rw [expectedType_quotSound_eq]
      simp only [Term.rename, Renaming.fix_Eq, Renaming.fix_Quot, Renaming.fix_Quot_mk]
    have : expectedType (.str (.str .anonymous "Quot") s) ([u]) = .sort .zero := by
      unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
    rw [this]; rfl
  by_cases h9 : p = "Lean"
  · subst h9; by_cases hs : s = "trustCompiler"
    · subst hs; rfl
    · have : expectedType (.str (.str .anonymous "Lean") s) ([u]) = .sort .zero := by
        unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
      rw [this]; rfl
  rw [expectedType_str2_other p s ([u]) h1 h2 h3 h4 h5 h6 h7 h8 h9]; rfl

private theorem expectedType_str1_cons2 (s : String) (u v : Name) (tl : List Name) :
    expectedType (.str .anonymous s) (u :: v :: tl) = .sort .zero := by
  by_cases h1 : s = "False"
  · subst h1; rfl
  by_cases h2 : s = "True"
  · subst h2; rfl
  by_cases h3 : s = "Eq"
  · subst h3; rfl
  by_cases h4 : s = "Nat"
  · subst h4; rfl
  by_cases h5 : s = "Bool"
  · subst h5; rfl
  by_cases h6 : s = "Nonempty"
  · subst h6; rfl
  by_cases h7 : s = "Iff"
  · subst h7; rfl
  by_cases h8 : s = "propext"
  · subst h8; rfl
  unfold_et_lhs
  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
      dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8]

private theorem expectedType_str2_cons2 (p s : String) (u v : Name) (tl : List Name) :
    expectedType (.str (.str .anonymous p) s) (u :: v :: tl) = .sort .zero := by
  by_cases h1 : p = "True"
  · subst h1
    by_cases hs : s = "intro"
    · subst hs; rfl
    · unfold_et_lhs; simp only [↓reduceDIte, hs]
  by_cases h2 : p = "Eq"
  · subst h2
    by_cases hs : s = "refl"
    · subst hs; rfl
    · unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
  by_cases h3 : p = "Nat"
  · subst h3
    by_cases hs1 : s = "zero"
    · subst hs1; rfl
    by_cases hs2 : s = "succ"
    · subst hs2; rfl
    unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs1, hs2]
  by_cases h4 : p = "Bool"
  · subst h4
    by_cases hs1 : s = "false"
    · subst hs1; rfl
    by_cases hs2 : s = "true"
    · subst hs2; rfl
    unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs1, hs2]
  by_cases h5 : p = "Nonempty"
  · subst h5
    by_cases hs : s = "intro"
    · subst hs; rfl
    · unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
  by_cases h6 : p = "Iff"
  · subst h6
    by_cases hs : s = "intro"
    · subst hs; rfl
    · unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
  by_cases h7 : p = "Classical"
  · subst h7
    by_cases hs : s = "choice"
    · subst hs; rfl
    · unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
  by_cases h8 : p = "Quot"
  · subst h8
    by_cases hs : s = "sound"
    · subst hs; rfl
    · unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
  by_cases h9 : p = "Lean"
  · subst h9
    by_cases hs : s = "trustCompiler"
    · subst hs; rfl
    · unfold_et_lhs; simp only [String.reduceEq, ↓reduceDIte, hs]
  exact expectedType_str2_other p s (u :: v :: tl) h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- `expectedType n ps` is fixed by every `Renaming` (all constants in it lie in `fixedNames`).
Proof idea: case split on `n` and `ps`, applying `φ.fixed` to each constant name. -/
theorem expectedType_rename (φ : Renaming) (n : Name) (ps : List Name) :
    (expectedType n ps).rename φ = expectedType n ps := by
  cases ps with
  | nil =>
    cases n with
    | anonymous => rfl
    | num _ _ => rfl
    | str p s =>
      cases p with
      | anonymous => exact expectedType_rename_str1_nil φ s
      | num _ _ => rfl
      | str p' s' =>
        cases p' with
        | anonymous => exact expectedType_rename_str2_nil φ s' s
        | str _ _ => rfl
        | num _ _ => rfl
  | cons u tl =>
    cases tl with
    | nil =>
      cases n with
      | anonymous => rfl
      | num _ _ => rfl
      | str p s =>
        cases p with
        | anonymous => exact expectedType_rename_str1_one φ s u
        | num _ _ => rfl
        | str p' s' =>
          cases p' with
          | anonymous => exact expectedType_rename_str2_one φ s' s u
          | str _ _ => rfl
          | num _ _ => rfl
    | cons v tl =>
      cases n with
      | anonymous => rfl
      | num _ _ => rfl
      | str p s =>
        cases p with
        | anonymous => rw [expectedType_str1_cons2]; rfl
        | num _ _ => rfl
        | str p' s' =>
          cases p' with
          | anonymous => rw [expectedType_str2_cons2]; rfl
          | str _ _ => rfl
          | num _ _ => rfl

theorem reservedPrereqNames_fixed : ∀ n ∈ reservedPrereqNames, n ∈ fixedNames := by
  simp [reservedPrereqNames, fixedNames]

theorem ReservedOK.of_not_reserved {rows : List Row} {r : Row}
    (h : isReservedName r.name = false) : ReservedOK rows r := by
  simp only [isReservedName, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  simp [ReservedOK, h]

private theorem expectedType_propext_eq :
    expectedType `propext List.nil =
    .pi (.sort .zero)
      (.pi (.sort .zero)
        (.pi (.app (.app (.const `Iff List.nil) (.bound 1)) (.bound 0))
          (.app (.app (.app (.const `Eq ([.succ .zero])) (.sort .zero)) (.bound 2)) (.bound 1)))) :=
  rfl

private theorem expectedType_choice_eq (u : Name) :
    expectedType `Classical.choice ([u]) =
    .pi (.sort (.param u))
      (.pi (.app (.const `Nonempty ([.param u])) (.bound 0)) (.bound 1)) :=
  rfl

private theorem expectedType_trustCompiler_eq :
    expectedType `Lean.trustCompiler List.nil = .const `True List.nil :=
  rfl

private theorem expectedType_propext_mentions :
    `Iff ∈ (expectedType `propext List.nil).mentions ∧ `Eq ∈ (expectedType `propext List.nil).mentions := by
  rw [expectedType_propext_eq]
  constructor <;> simp [Term.mentions]

private theorem expectedType_choice_mentions (u : Name) :
    `Nonempty ∈ (expectedType `Classical.choice ([u])).mentions := by
  rw [expectedType_choice_eq]
  simp [Term.mentions]

private theorem expectedType_quotSound_mentions (u : Name) :
    `Eq ∈ (expectedType `Quot.sound ([u])).mentions ∧
    `Quot ∈ (expectedType `Quot.sound ([u])).mentions ∧
    `Quot.mk ∈ (expectedType `Quot.sound ([u])).mentions := by
  rw [expectedType_quotSound_eq]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Term.mentions]

private theorem expectedType_trustCompiler_mentions :
    `True ∈ (expectedType `Lean.trustCompiler List.nil).mentions := by
  rw [expectedType_trustCompiler_eq]
  simp [Term.mentions]

/-- `ReservedOK` only reads `rows` through the presence of prerequisite names that the row's type
mentions. -/
theorem ReservedOK.mono_rows {rows rows' : List Row} {r : Row} (hres : ReservedOK rows r)
    (hpre : ∀ n ∈ reservedPrereqNames, n ∈ r.type.mentions → n ∈ rows.map (·.name) →
      n ∈ rows'.map (·.name)) :
    ReservedOK rows' r := by
  by_cases hR : isReservedName r.name = true
  swap
  · exact ReservedOK.of_not_reserved (by simpa using hR)
  simp only [isReservedName, Bool.or_eq_true, beq_iff_eq, or_assoc] at hR
  unfold ReservedOK at hres ⊢
  rcases hR with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hres ⊢ <;> simp only [↓reduceIte, nameLit_mkStr1_eq_mkStr1, nameLit_mkStr2_eq_mkStr2, nameLit_mkStr1_eq_mkStr2,
      nameLit_mkStr2_eq_mkStr1, String.reduceEq, and_false, and_true, and_self] at hres ⊢ <;>
    try exact hres
  · obtain ⟨h1, h2, h3, h4, hI, hE, ht⟩ := hres
    have hps : r.params = [] := List.eq_nil_of_length_eq_zero h3
    have ⟨hMI, hME⟩ := expectedType_propext_mentions
    rw [← hps, ← ht] at hMI hME
    exact ⟨h1, h2, h3, h4, hpre _ (by simp [reservedPrereqNames]) hMI hI,
      hpre _ (by simp [reservedPrereqNames]) hME hE, ht⟩
  · obtain ⟨h1, h2, h3, h4, hN, ht⟩ := hres
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp h3
    have hm := expectedType_choice_mentions u
    rw [← hu, ← ht] at hm
    exact ⟨h1, h2, h3, h4, hpre _ (by simp [reservedPrereqNames]) hm hN, ht⟩
  · obtain ⟨h1, h2, h3, h4, hE, hQ, hM, ht⟩ := hres
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp h3
    have ⟨hME, hMQ, hMM⟩ := expectedType_quotSound_mentions u
    rw [← hu, ← ht] at hME hMQ hMM
    exact ⟨h1, h2, h3, h4, hpre _ (by simp [reservedPrereqNames]) hME hE,
      hpre _ (by simp [reservedPrereqNames]) hMQ hQ,
      hpre _ (by simp [reservedPrereqNames]) hMM hM, ht⟩
  · obtain ⟨h1, h2, h3, h4, hT, ht⟩ := hres
    have hps : r.params = [] := List.eq_nil_of_length_eq_zero h3
    have hm := expectedType_trustCompiler_mentions
    rw [← hps, ← ht] at hm
    exact ⟨h1, h2, h3, h4, hpre _ (by simp [reservedPrereqNames]) hm hT, ht⟩

/-- `ReservedOK` against the same rows is invariant under renaming. -/
theorem ReservedOK.rename_self (φ : Renaming) {rows : List Row} {r : Row}
    (hres : ReservedOK rows r) : ReservedOK rows (r.rename φ) := by
  by_cases hR : isReservedName r.name = true
  · have hfix : (r.rename φ).name = r.name := φ.fixed _ (isReservedName_mem_fixedNames hR)
    unfold ReservedOK at hres ⊢
    rw [hfix]
    simp only [isReservedName, Bool.or_eq_true, beq_iff_eq, or_assoc] at hR
    rcases hR with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hres ⊢ <;> simp only [↓reduceIte, nameLit_mkStr1_eq_mkStr1, nameLit_mkStr2_eq_mkStr2, nameLit_mkStr1_eq_mkStr2,
      nameLit_mkStr2_eq_mkStr1, String.reduceEq, and_false, and_true, and_self] at hres ⊢ <;> first
      | (obtain ⟨h1, h2, qk, fam, eqn, hk⟩ := hres
         exact ⟨h1, h2, qk, φ.f fam, φ.f eqn, by simp [Row.rename, hk, Kind.rename]⟩)
      | (obtain ⟨h1, h2, h3, ⟨rc, rf, res, idx, hk⟩, ht⟩ := hres
         exact ⟨h1, h2, h3, ⟨rc, rf, res, idx, by simp [Row.rename, hk, Kind.rename, Renaming.fix_False, Renaming.fix_True, Renaming.fix_True_intro, Renaming.fix_Eq, Renaming.fix_Eq_refl, Renaming.fix_Nat, Renaming.fix_Nat_zero, Renaming.fix_Nat_succ, Renaming.fix_Bool, Renaming.fix_Bool_false, Renaming.fix_Bool_true, Renaming.fix_Nonempty, Renaming.fix_Nonempty_intro, Renaming.fix_Iff, Renaming.fix_Iff_intro]⟩,
           by simp [Row.rename, ht, expectedType_rename]⟩)
      | (obtain ⟨h1, h2, h3, hk, ht⟩ := hres
         exact ⟨h1, h2, h3, by simp [Row.rename, hk, Kind.rename, Renaming.fix_True, Renaming.fix_Eq, Renaming.fix_Nat, Renaming.fix_Bool, Renaming.fix_Nonempty, Renaming.fix_Iff],
           by simp [Row.rename, ht, expectedType_rename]⟩)
  · have hR' : isReservedName (r.rename φ).name = false := by
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      have hf := φ.fixed _ (isReservedName_mem_fixedNames hc)
      have : (r.rename φ).name = r.name := φ.inj hf
      rw [this] at hc
      exact hR hc
    exact ReservedOK.of_not_reserved hR'

/-- `ReservedOK` is preserved by `Renaming` whenever the four reserved axioms' prerequisite rows
(when present in `before`) are safe and therefore mapped into `logical before'` via `cone`.
Proof idea: by `φ.inj` and `isReservedName_mem_fixedNames`, `φ.f r.name = r₀` for any reserved
name `r₀` iff `r.name = r₀`. On each of the 23 arms, `φ.fixed` and `expectedType_rename` preserve
kind/type; on the four axiom arms (`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`),
every prerequisite name appears in `r.type.mentions`, so `hSafeRes` puts its row in `logical before`,
hence in `cone`, hence its `φ`-image (with unchanged name via `φ.fixed`) is in `logical before' ⊆ allRows before'`. -/
theorem reservedOK_rename {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming} {r : Row}
    (hres : ReservedOK (allRows before) r)
    (hmentions : ∀ n ∈ r.type.mentions, n ∈ d.mentions)
    (hSafeRes : ∀ r₀ ∈ allRows before, r₀.name ∈ reservedPrereqNames →
      r₀.unsafeFlag = false ∧ r₀.partialFlag = false)
    (hcone : ∀ r₀ ∈ cone sp before d rs, r₀.rename φ ∈ logical before') :
    ReservedOK (allRows before') (r.rename φ) := by
  refine ReservedOK.mono_rows (hres.rename_self φ) ?_
  intro n hn hm hmem
  have hnfix : φ.f n = n := φ.fixed n (reservedPrereqNames_fixed n hn)
  simp only [Row.rename, Term.mentions_rename, List.mem_map] at hm
  obtain ⟨m, hm, hmn⟩ := hm
  have hmeq : m = n := φ.inj (hmn.trans hnfix.symm)
  subst hmeq
  obtain ⟨r₀, hr₀, hr₀n⟩ := List.mem_map.mp hmem
  have hsafe := hSafeRes r₀ hr₀ (hr₀n ▸ hn)
  have hlog : r₀ ∈ logical before := List.mem_filter.mpr ⟨hr₀, by simp [hsafe.1, hsafe.2]⟩
  have hc : r₀ ∈ cone sp before d rs := mem_cone_of_seed hlog
    (by rw [hr₀n]; exact List.mem_append_left _ (List.mem_append_left _ (hmentions m hm)))
  exact List.mem_map.mpr ⟨r₀.rename φ, (List.mem_filter.mp (hcone r₀ hc)).1,
    by simp [Row.rename, hr₀n, hnfix]⟩

/-! ### Equivariance of `HasCanonicalEqAt` and `RowsOfQuot` -/

theorem expectedEqType_rename (φ : Renaming) (eqName : Name) (ps : List Name) :
    (expectedEqType eqName ps).rename φ = expectedEqType (φ.f eqName) ps := by
  rcases ps with _ | ⟨u, _ | ⟨v, t⟩⟩ <;> simp [expectedEqType, Term.rename]

theorem expectedEqReflType_rename (φ : Renaming) (eqName : Name) (ps : List Name) :
    (expectedEqReflType eqName ps).rename φ = expectedEqReflType (φ.f eqName) ps := by
  rcases ps with _ | ⟨u, _ | ⟨v, t⟩⟩ <;> simp [expectedEqReflType, Term.rename]

/-- `HasCanonicalEqAt` transfers along `φ` whenever `rEq` and `rRefl` lie in the cone.
Proof idea: `rEq` and `rRefl` rename to `rEq.rename φ` and `rRefl.rename φ` in `logical before'`,
using `expectedEqType_rename` and `expectedEqReflType_rename`. -/
theorem hasCanonicalEqAt_rename {eqName : Name} {rows rows' : List Row} {φ : Renaming}
    (heq : HasCanonicalEqAt eqName rows)
    (hmem : ∀ r ∈ rows, (r.name = eqName ∨ ∃ rEq ∈ rows, rEq.name = eqName ∧ r.name ∈ rEq.refs) →
      r.rename φ ∈ rows') :
    HasCanonicalEqAt (φ.f eqName) rows' := by
  obtain ⟨rEq, rRefl, hEq, hRefl, hEqn, hEqp, ⟨rc, rf, res, idx, hEqk⟩, hReflp, hReflk, hEqt,
    hReflt⟩ := heq
  have hEq' := hmem rEq hEq (Or.inl hEqn)
  have hRefl' := hmem rRefl hRefl
    (Or.inr ⟨rEq, hEq, hEqn, by simp [Row.refs, hEqk, Kind.refs]⟩)
  refine ⟨rEq.rename φ, rRefl.rename φ, hEq', hRefl', by simp [Row.rename, hEqn], hEqp,
    ⟨rc, rf, res, idx, by simp [Row.rename, hEqk, Kind.rename, hEqn]⟩, hReflp,
    by simp [Row.rename, hReflk, Kind.rename], ?_, ?_⟩
  · simp only [Row.rename]
    rw [hEqt, expectedEqType_rename]
  · simp only [Row.rename]
    rw [hReflt, expectedEqReflType_rename]

/-- `canonicalQuotTypeAt` is equivariant under `Renaming`.
Proof idea: case split on `qk` and `ps`. -/
theorem canonicalQuotTypeAt_rename (φ : Renaming) (qk : QuotKind) (fam mkName eqName : Name)
    (ps : List Name) :
    (canonicalQuotTypeAt qk fam mkName eqName ps).rename φ =
      canonicalQuotTypeAt qk (φ.f fam) (φ.f mkName) (φ.f eqName) ps := by
  cases qk <;> rcases ps with _ | ⟨u, _ | ⟨v, _ | ⟨w, t⟩⟩⟩ <;>
    simp [canonicalQuotTypeAt, Term.rename]

/-- Quotient arm of Lemma M3 (`rowsOf_rename`).
Proof idea: witness `φ.f fam`, `φ.f mkName`, `φ.f eqName`. `eqName` and `fam` lie in
`r.kind.refs ⊆ seed`, so `rEq`, `rRefl` (via `cone_closed_refs`), and `rQ` are in `cone`; for
`qk = .ind`, `mkName` occurs in `canonicalQuotTypeAt .ind`, so `rMk` is in `cone` as well.
Per-family uniqueness in `before'` is `hquot`; `ReservedOK` uses `reservedOK_rename`. -/
theorem rowsOfQuot_rename {sp : List Name} {before before' : List Entry}
    {sig : Signature} {qk : QuotKind} {rs : List Row} {φ : Renaming}
    (hrows : RowsOfQuot before sig qk rs)
    (hcone : ∀ r ∈ cone sp before (.quotient sig qk) rs, r.rename φ ∈ logical before')
    (hfresh : ∀ r ∈ rs, FreshName before' (φ.f r.name))
    (hSafeRes : ∀ r ∈ allRows before, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false)
    (hquot : ∀ r ∈ rs, ∀ fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
      ¬ ∃ r' ∈ logical before', ∃ eq', r'.kind = .quotient qk (φ.f fam) eq') :
    RowsOfQuot before' (sig.rename φ) qk (rs.map (·.rename φ)) := by
  obtain ⟨fam, mkName, eqName, hlen, hnd, hfr, hres, hceq, hqn, htyfam, hnt, hind, hty, rfl⟩ :=
    hrows
  have hrmem : (⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩ : Row) ∈
      ([⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩] : List Row) :=
    List.mem_singleton_self _
  have hseedRef : ∀ n, n = fam ∨ n = eqName →
      n ∈ (Decl.quotient sig qk).mentions ++ sp ++
        ([⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩] : List Row).flatMap
          Row.refs := by
    rintro n (rfl | rfl) <;> exact List.mem_append_right _ (by simp [Row.refs, Kind.refs])
  have hseedMent : ∀ n ∈ sig.type.mentions,
      n ∈ (Decl.quotient sig qk).mentions ++ sp ++
        ([⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩] : List Row).flatMap
          Row.refs :=
    fun n hn => List.mem_append_left _ (List.mem_append_left _ hn)
  have hinj : ∀ L ∈ fixedNames, φ.f sig.name = L → sig.name = L :=
    fun L hL h => φ.inj (h.trans (φ.fixed L hL).symm)
  refine ⟨φ.f fam, φ.f mkName, φ.f eqName, hlen, hnd, hfresh _ hrmem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact reservedOK_rename (d := .quotient sig qk) hres (fun n hn => hn) hSafeRes hcone
  · refine hasCanonicalEqAt_rename hceq fun x hx hxs => ?_
    rcases hxs with hxn | ⟨rEq, hrEq, hrEqn, hxr⟩
    · exact hcone x (mem_cone_of_seed hx (by rw [hxn]; exact hseedRef _ (Or.inr rfl)))
    · have hEqc := mem_cone_of_seed hrEq (by rw [hrEqn]; exact hseedRef _ (Or.inr rfl))
      exact hcone x (cone_closed_refs hEqc hxr hx)
  · intro hq
    have hq' : sig.name = `Quot ∨ sig.name = `Quot.mk ∨ sig.name = `Quot.lift ∨
        sig.name = `Quot.ind := by
      rcases hq with h | h | h | h
      · exact Or.inl (hinj _ (by simp [fixedNames]) h)
      · exact Or.inr (Or.inl (hinj _ (by simp [fixedNames]) h))
      · exact Or.inr (Or.inr (Or.inl (hinj _ (by simp [fixedNames]) h)))
      · exact Or.inr (Or.inr (Or.inr (hinj _ (by simp [fixedNames]) h)))
    obtain ⟨hsn, hfam, heq⟩ := hqn hq'
    change φ.f sig.name = quotName qk ∧ φ.f fam = `Quot ∧ φ.f eqName = `Eq
    rw [hsn, hfam, heq, Renaming.fix_Quot, φ.fixed `Eq (by simp [fixedNames])]
    refine ⟨φ.fixed _ ?_, rfl, rfl⟩
    cases qk <;> simp [quotName, fixedNames]
  · intro h
    change φ.f fam = φ.f sig.name
    rw [htyfam h]
  · intro hne
    obtain ⟨⟨rQ, hrQ, hrQn, hrQk⟩, _⟩ := hnt hne
    refine ⟨⟨rQ.rename φ, hcone rQ (mem_cone_of_seed hrQ (by rw [hrQn]; exact hseedRef _ (Or.inl rfl))),
      by simp [Row.rename, hrQn], by simp [Row.rename, hrQk, Kind.rename]⟩, ?_⟩
    exact hquot _ hrmem fam eqName rfl hne
  · intro h
    subst h
    obtain ⟨rMk, hrMk, hrMkn, hrMkk⟩ := hind rfl
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hlen
    have hmk : mkName ∈ sig.type.mentions := by
      rw [hty, hu]
      simp [canonicalQuotTypeAt, Term.mentions]
    exact ⟨rMk.rename φ, hcone rMk (mem_cone_of_seed hrMk (by rw [hrMkn]; exact hseedMent _ hmk)),
      by simp [Row.rename, hrMkn], by simp [Row.rename, hrMkk, Kind.rename]⟩
  · change sig.type.rename φ = _
    rw [hty, canonicalQuotTypeAt_rename]
    rfl

/-! ### Factored inductive arm (`blockRows_rename`) and Lemma M3 (`rowsOf_rename`) -/

/-- Bridge from `FreshName` on every renamed row to `BlockFresh`.
Proof idea: identical to 1c's `blockFresh_of_freshName`, plus `φ.inj` for `Nodup`. -/
private theorem blockFresh_of_freshName_rename {before' : List Entry} {rs : List Row} {φ : Renaming}
    (hnd : (rs.map (·.name)).Nodup)
    (hfresh : ∀ r ∈ rs, FreshName before' (φ.f r.name)) :
    BlockFresh (logical before') (flaggedNames before') (rs.map (·.rename φ)) := by
  refine ⟨?_, ?_⟩
  · simpa [List.map_map, Function.comp_def, Row.rename] using hnd.map φ.inj
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    have hf := hfresh r hr
    refine ⟨hf.1, hf.not_mem_logical, ?_, ?_⟩
    · intro hm
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
      have hmem := List.mem_map_of_mem (f := (·.name)) (List.mem_filter.mp hx).1
      rw [hxn] at hmem
      exact hf.2.1 hmem
    · rintro ⟨x, hx, rest⟩
      exact hf.2.2 ⟨x, (List.mem_filter.mp hx).1, rest⟩

/-- Inductive arm of Lemma M3 (`rowsOf_rename`), delegating to `BlockRows.rename`. -/
theorem blockRows_rename {sp : List Name} {before before' : List Entry}
    {b : BlockDecl} {rs : List Row} {φ : Renaming}
    (hrows : BlockRows (logical before) (flaggedNames before) b rs)
    (hcone : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename φ ∈ logical before')
    (hrec : RecStable φ rs)
    (hfresh : BlockFresh (logical before') (flaggedNames before') (rs.map (·.rename φ))) :
    BlockRows (logical before') (flaggedNames before') (b.rename φ) (rs.map (·.rename φ)) := by
  exact BlockRows.rename hrows hcone hrec hfresh

/-- **Lemma M3 (`rowsOf_rename`).** `RowsOf` is preserved under a recursor-stable `Renaming`
`φ` sending the cone into `logical before'`, given freshness of renamed row names in `before'`,
safety of reserved prerequisite rows in `before` (discharged from `Inv` via
`inv_safe_reserved_prereqs`), and receiver per-family quotient uniqueness.
Proof idea: case split on `d`:
- Safe/flagged single constants and mutual defs: `reservedOK_rename`, `φ.inj` on `Nodup`, `hfresh`.
- Quotient: `rowsOfQuot_rename`.
- Inductive: `blockRows_rename` (using `blockFresh_of_freshName`, with `(rs.map (·.name)).Nodup`
  from `RowsOf` via `rowsOf_names`). -/
theorem rowsOf_rename {sp : List Name} {before before' : List Entry}
    {d : Decl} {rs : List Row} {φ : Renaming}
    (hrows : RowsOf before d rs)
    (hcone : ∀ r ∈ cone sp before d rs, r.rename φ ∈ logical before')
    (hrec : RecStable φ rs)
    (hfresh : ∀ r ∈ rs, FreshName before' (φ.f r.name))
    (hSafeRes : ∀ r ∈ allRows before, r.name ∈ reservedPrereqNames →
      r.unsafeFlag = false ∧ r.partialFlag = false)
    (hquot : ∀ r ∈ rs, ∀ qk fam eqName, r.kind = .quotient qk fam eqName → qk ≠ .type →
      ¬ ∃ r' ∈ logical before', ∃ eq', r'.kind = .quotient qk (φ.f fam) eq') :
    RowsOf before' (d.rename φ) (rs.map (·.rename φ)) := by
  have hsingle : ∀ {sig : Signature} {kd : Kind} {u p : Bool},
      (∀ n ∈ sig.type.mentions, n ∈ d.mentions) →
      sig.params.Nodup → ReservedOK (allRows before) ⟨sig.name, sig.params, sig.type, kd, u, p⟩ →
      rs = [⟨sig.name, sig.params, sig.type, kd, u, p⟩] →
      sig.params.Nodup ∧ FreshName before' (sig.rename φ).name ∧
        ReservedOK (allRows before') ⟨(sig.rename φ).name, (sig.rename φ).params,
          (sig.rename φ).type, kd.rename φ, u, p⟩ ∧
        rs.map (·.rename φ) = [⟨(sig.rename φ).name, (sig.rename φ).params, (sig.rename φ).type,
          kd.rename φ, u, p⟩] := by
    intro sig kd u p hm hnd' hres hrs
    subst hrs
    exact ⟨hnd', hfresh _ (List.mem_singleton_self _),
      reservedOK_rename hres hm hSafeRes hcone, rfl⟩
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨hnd', _, hres, hrs⟩ := hrows
      exact hsingle (fun n hn => hn) hnd' hres hrs
    · obtain ⟨hf, hnd', _, hres, hrs⟩ := hrows
      exact ⟨hf, hsingle (fun n hn => hn) hnd' hres hrs⟩
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨hnd', _, hres, hrs⟩ := hrows
      exact hsingle (fun n hn => List.mem_append_left _ hn) hnd' hres hrs
    · obtain ⟨hf, hnd', _, hres, hrs⟩ := hrows
      exact ⟨hf, hsingle (fun n hn => List.mem_append_left _ hn) hnd' hres hrs⟩
    · obtain ⟨hf, hnd', _, hres, hrs⟩ := hrows
      exact ⟨hf, hsingle (fun n hn => List.mem_append_left _ hn) hnd' hres hrs⟩
  | «theorem» sig v =>
    obtain ⟨hnd', _, hres, hrs⟩ := hrows
    exact hsingle (fun n hn => List.mem_append_left _ hn) hnd' hres hrs
  | «opaque» sig v u =>
    cases u
    · obtain ⟨hnd', _, hres, hrs⟩ := hrows
      exact hsingle (fun n hn => List.mem_append_left _ hn) hnd' hres hrs
    · obtain ⟨hf, hnd', _, hres, hrs⟩ := hrows
      exact ⟨hf, hsingle (fun n hn => List.mem_append_left _ hn) hnd' hres hrs⟩
  | quotient sig qk =>
    exact rowsOfQuot_rename hrows hcone hfresh hSafeRes
      (fun r hr fam eqName hk hne => hquot r hr qk fam eqName hk hne)
  | «inductive» np types =>
    exact blockRows_rename hrows hcone hrec
      (blockFresh_of_freshName_rename (rowsOf_names (d := .inductive np types) hrows).1 hfresh)
  | mutualDefs defs sf =>
    obtain ⟨hne, hsf, hndn, hall, rfl⟩ := hrows
    refine ⟨by simpa using hne, hsf, ?_, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def, MutualDef.rename, Signature.rename] using
        hndn.map φ.inj
    · intro m' hm'
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
      have hmem : (⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
          sf == .«unsafe», sf == .«partial»⟩ : Row) ∈ defs.map fun m =>
            (⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints,
              sf == .«unsafe», sf == .«partial»⟩ : Row) := List.mem_map_of_mem hm
      refine ⟨(hall m hm).1, hfresh _ hmem, ?_⟩
      exact reservedOK_rename (hall m hm).2.2
        (fun n hn => List.mem_flatMap.mpr ⟨m, hm, List.mem_append_left _ hn⟩) hSafeRes hcone
    · simp [List.map_map, Function.comp_def, Row.rename, MutualDef.rename, Signature.rename,
        Kind.rename]

end Model

module

public import LeapRefinement.Statement.Weakening
public import Model.Restrict

/-!
# Extending `Realizes` along `Model.extendPred`

Establishes `EnvExtends` and `Realizes` preservation for every declaration arm of `Model.extendPred`:
- `primaryNames_nonempty_of_rowsOf`, `primaryNames_subset_rowsOf`, and `fresh_outside_of_inv`
  (needed to preserve `Realizes.outside` against earlier flagged entries);
- routine `snocConst` and `RowReadsT` helpers (`declared_snocConst`, `realizes_snocConst_common`,
  `declared_of_rowReadsT_no_val`, `realizes_step_quot_type`, `realizes_step_quot_member`);
- factored inductive-block arm (`extendBlock_realizes`);
- folding `extendPred` over any checked `DepClosedSublist` (`realizes_fold_depClosedSublist`).
-/

@[expose] public section

namespace Leap.Statement

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Model (Name ULevel Term Signature Decl Entry Row Pred K Inv RowsOf CheckEv ConstCheckEv
  BlockDecl BlockRows BlockCheckEv DepClosedSublist RowReadsT QuotKind
  extendPred extendBlock extendQuot logical allRows flaggedNames FreshName)

/-! ### Primary names vs `RowsOf` and `FreshName` -/

/-- Every entry installed by `RowsOf` has at least one primary name (`Decl.primaryNames d ≠ []`).
Proof idea: case split on `d`; single-row kinds have 1 name, `.mutualDefs` requires `defs ≠ []`,
and `.inductive` (`BlockRows`) has nonempty `types` (via `BlockRows.primary_mem`). -/
theorem primaryNames_nonempty_of_rowsOf {es : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf es d rs) : Decl.primaryNames d ≠ [] := by
  cases d with
  | «inductive» np types =>
    obtain ⟨hne, -⟩ := Model.BlockRows.primary_mem hrows
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hne
    intro h
    have : t.sig.name ∈ Decl.primaryNames (.inductive np types) := by
      simp only [Decl.primaryNames, Decl.sigs, List.map_flatMap, List.mem_flatMap]
      exact ⟨t, ht, by simp⟩
    rw [h] at this; cases this
  | mutualDefs defs sf =>
    obtain ⟨hne, -⟩ := hrows
    simpa [Decl.primaryNames, Decl.sigs] using hne
  | _ => simp [Decl.primaryNames, Decl.sigs]

/-- Every primary name of `d` is installed in `rs` by `RowsOf es d rs`.
Proof idea: case split on `d` and inspect `RowsOfSafeConst` / `RowsOfSingleFlagged` /
`RowsOfMutualFlagged` / `RowsOfQuot` / `BlockRows.primary_mem`. -/
theorem primaryNames_subset_rowsOf {es : List Entry} {d : Decl} {rs : List Row}
    (hrows : RowsOf es d rs) :
    ∀ n ∈ Decl.primaryNames d, n ∈ rs.map (·.name) := by
  intro n hn
  simp only [Decl.primaryNames] at hn
  cases d with
  | «axiom» sig u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | definition sig v hs sf =>
    cases sf
    · obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | «theorem» sig v =>
    obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | «opaque» sig v u =>
    cases u
    · obtain ⟨_, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
    · obtain ⟨_, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | quotient sig qk =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hrows; simpa [Decl.sigs] using hn
  | «inductive» np types =>
    obtain ⟨-, hmem⟩ := Model.BlockRows.primary_mem hrows
    simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap, List.map_cons, List.mem_cons,
      List.map_map] at hn
    obtain ⟨t, ht, hn⟩ := hn
    rcases hn with rfl | hn
    · exact (hmem t ht).1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      exact (hmem t ht).2 c hc
  | mutualDefs defs sf =>
    obtain ⟨_, _, _, _, rfl⟩ := hrows
    simpa [Decl.sigs, List.map_map, Function.comp_def] using hn

/-- Every submitted signature name of `d` is in `Decl.primaryNames d`.
Proof idea: structural case split on `d`. -/
theorem sigs_names_eq_primaryNames (d : Decl) :
    (Decl.sigs d).map (·.name) = Decl.primaryNames d := rfl

/-- In an invariant history `es`, a name satisfying `FreshName es n` cannot equal any submitted
signature name of any earlier declaration `d ∈ es.map (·.decl)` (flagged or safe).
Proof idea: locate `es[i]? = some e` with `e.decl = d`; `primaryNames_subset_rowsOf (hinv.rows i e)`
+ `sigs_names_eq_primaryNames` puts `s.name ∈ (allRows es).map (·.name)`, contradicting `hfresh`. -/
theorem fresh_outside_of_inv {es : List Entry} (hinv : Inv ⟨es, List.nil, false⟩)
    {n : Name} (hfresh : FreshName es n) :
    ∀ d ∈ es.map (·.decl), ∀ s ∈ Decl.sigs d, s.name ≠ n := by
  intro d hd s hs hsn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hmem := primaryNames_subset_rowsOf (hinv.rows j _ (List.getElem?_eq_getElem hj)) s.name
    (List.mem_map_of_mem hs)
  obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hmem
  exact hfresh.2.1 (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨_, he, hr⟩, hrn.trans hsn⟩)

/-- Every prefix of an invariant history is an invariant history. -/
theorem inv_take {es : List Entry} (h : Inv ⟨es, List.nil, false⟩) (n : Nat) :
    Inv ⟨es.take n, List.nil, false⟩ := by
  have key : ∀ i e, (es.take n)[i]? = some e → es[i]? = some e ∧ (es.take n).take i = es.take i := by
    intro i e he
    rw [List.getElem?_take] at he
    split at he
    · rename_i hi
      exact ⟨he, by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)]⟩
    · cases he
  refine ⟨?_, ?_, ?_, ?_, ⟨List.Pairwise.nil, fun _ hm => by cases hm⟩⟩
  · intro i e he
    obtain ⟨he', ht⟩ := key i e he
    change Model.RowsOf ((es.take n).take i) e.decl e.rows
    rw [ht]; exact h.rows i e he'
  · intro i e he hck
    obtain ⟨he', ht⟩ := key i e he
    change Model.Checks e.spelled ((es.take n).take i) e.decl e.rows
    rw [ht]; exact h.checks i e he' hck
  · intro i e he
    exact h.spelled i e (key i e he).1
  · intro i e he np types hd hsafe
    obtain ⟨he', ht⟩ := key i e he
    change Model.RefsInCone e.spelled ((es.take n).take i) e.decl e.rows
    rw [ht]; exact h.refsInCone i e he' np types hd hsafe

/-- The submitted names of a declaration installed after `es` are unbound in any `P` denoting
`logical es`. -/
theorem coord_none_of_rowsOf (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) :
    ∀ s ∈ Decl.sigs d, P.ρ.coord s.name = none := by
  intro s hs
  obtain ⟨r, hr, hrn⟩ := List.mem_map.mp (primaryNames_subset_rowsOf hrows s.name
    (List.mem_map_of_mem hs))
  have hout := (Model.rowsOf_names hrows).2 r hr
  cases hc : P.ρ.coord s.name with
  | none => rfl
  | some rc =>
    have hmem := (P.denotes.dom s.name).mp ⟨rc, hc⟩
    rw [hP] at hmem
    obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hmem
    exact absurd (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, hxn.trans hrn.symm⟩) hout

/-- The seed predecessor realizes the empty declaration list. -/
theorem realizes_pred_seed :
    Realizes Pred.seed.E (Roles.ofModel Pred.seed.ρ) ([] : List Decl) where
  declared _ h := by cases h
  kinds _ h := by cases h
  entryCount := rfl
  preservesOrder _ h := by cases h
  allNamesAccountedFor _ _ h := by cases h
  axioms η := by cases η with | there η => cases η
  unsafeExcluded _ h := by cases h

/-! ### `EnvExtends` across `extendPred` -/

/-- `extendBlock` extends `(P.E, P.ρ)`: an unsafe block leaves `P` unchanged, and a safe block
snocs one entry whose roles extend `P.ρ` (`extendBlock_safe_shape`). -/
theorem extendBlock_envExtends (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs) (hprov : P.Provenance) :
    EnvExtends P.E (Roles.ofModel P.ρ) (extendBlock P hrows ev hprov).E
      (Roles.ofModel (extendBlock P hrows ev hprov).ρ) := by
  cases hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag))
  · rw [Model.extendBlock_unsafe P hrows ev hprov hsafe]
    exact EnvExtends.refl _ _
  · obtain ⟨ι, I, ρ', heq, hExt, -⟩ := Model.extendBlock_safe_shape P hrows ev hprov hsafe
    exact (congrArg (fun X : (Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Model.Roles E pre) =>
      EnvExtends P.E (Roles.ofModel P.ρ) X.2.1 (Roles.ofModel X.2.2.2)) heq).mpr
      (EnvExtends.ofModel hExt)

/-- Every `extendPred` step extends `(P.E, P.ρ)` monotonically via `EnvExtends`.
Proof idea: case split on `d`; flagged/mutual arms return `P` (`EnvExtends.refl`), safe constants
use `Roles.snocConst_extends`, quotients use `Roles.snocQuotTy_extends` / `Roles.addCoord_extends`,
and inductive blocks use `extendBlock_realizes` (or `False.elim hrows` on trunk). -/
theorem extendPred_envExtends (P : Pred) {es : List Entry} (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) :
    let P' := extendPred P hP hrows ev hprov
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) := by
  intro P'
  cases d with
  | «axiom» sig u =>
    cases u
    · exact EnvExtends.ofModel (Model.Roles.snocConst_extends P.ρ _ sig.name
        (Model.fresh_of_rowsOfSafeConst P hP hrows))
    · exact EnvExtends.refl _ _
  | definition sig v h sf =>
    cases sf
    · exact EnvExtends.ofModel (Model.Roles.snocConst_extends P.ρ _ sig.name
        (Model.fresh_of_rowsOfSafeConst P hP hrows))
    · exact EnvExtends.refl _ _
    · exact EnvExtends.refl _ _
  | «theorem» sig v =>
    exact EnvExtends.ofModel (Model.Roles.snocConst_extends P.ρ _ sig.name
      (Model.fresh_of_rowsOfSafeConst P hP hrows))
  | «opaque» sig v u =>
    cases u
    · exact EnvExtends.ofModel (Model.Roles.snocConst_extends P.ρ _ sig.name
        (Model.fresh_of_rowsOfSafeConst P hP hrows))
    · exact EnvExtends.refl _ _
  | quotient sig qk =>
    cases qk with
    | type =>
      exact EnvExtends.ofModel (Model.Roles.snocQuotTy_extends P.ρ _ sig.name
        (Model.quotFresh P hP hrows))
    | ctor =>
      exact EnvExtends.ofModel (Model.Roles.addCoord_extends P.ρ sig.name _
        (Model.quotFresh P hP hrows) (Model.quotRoleFresh_ctor P hP hrows)
        (Model.quotSeedPriv_ctor P hP hrows))
    | lift =>
      exact EnvExtends.ofModel (Model.Roles.addCoord_extends P.ρ sig.name _
        (Model.quotFresh P hP hrows) (Model.quotRoleFresh_lift P hP hrows)
        (Model.quotSeedPriv_lift P hP hrows))
    | ind =>
      exact EnvExtends.ofModel (Model.Roles.addCoord_extends P.ρ sig.name _
        (Model.quotFresh P hP hrows) (Model.quotRoleFresh_ind P hP hrows)
        (Model.quotSeedPriv_ind P hP hrows))
  | «inductive» np types => exact extendBlock_envExtends P _ ev hprov
  | mutualDefs defs sf => exact EnvExtends.refl _ _

/-! ### Routine helpers for safe constant and quotient steps -/

/-- Declared type stored inside a constant `Metalean.Entry`. -/
def constEntryType {ζ : Sigs} {ck : ConstKind} {nl : Nat} :
    Metalean.Entry ζ (.const ck nl) → Expr ζ nl 0
  | .axiom t => t
  | .opaque t => t
  | .def t _ => t

/-- The entry index of a freshly pushed `.const` head `.here` equals the previous signature length.
Proof idea: unfold `RoleCoord.entryIndex` and `Head.position`. -/
theorem roleCoord_entryIndex_const_here {ζ : Sigs} {ck : ConstKind} {nl : Nat} :
    (RoleCoord.const ck nl (Head.here : Head (ζ.snoc (.const ck nl)) (.const ck nl))).entryIndex =
      ζ.length := rfl

/-- The entry index of a freshly pushed `.quotTy` head `.here` equals the previous signature length.
Proof idea: unfold `RoleCoord.entryIndex` and `Head.position`. -/
theorem roleCoord_entryIndex_quotTy_here {ζ : Sigs} :
    (RoleCoord.quotTy (Head.here : Head (ζ.snoc .quot) .quot)).entryIndex = ζ.length := rfl

/-- `ownLevels ℓ` has length `ℓ` and evaluates to `Level.param` at every index.
Proof idea: `List.length_map`, `List.length_finRange`, and `List.getElem_map`. -/
theorem ownLevels_spec (ℓ : Nat) :
    (ownLevels ℓ).length = ℓ ∧
    (fun i : Param ℓ => (ownLevels ℓ)[i.val]'(by simp [ownLevels])) = Level.param := by
  refine ⟨by simp [ownLevels], funext fun i => ?_⟩
  simp [ownLevels]

/-- In `Roles.snocConst`, the freshly bound name denotes `.const .here Level.param` at `ownLevels`.
Proof idea: unfold `Roles.head`, `Roles.ofModel`, `Model.Roles.denote`, and `ownLevels_spec`. -/
theorem snocConst_head_here {ζ : Sigs} {E : Env ζ} {pre : Env.Prefix punitEnv E}
    (ρ : Model.Roles E pre) {ck : ConstKind} {nl : Nat}
    (entry : Metalean.Entry ζ (.const ck nl)) (nm : Name)
    (hfresh : ρ.coord nm = none) :
    (Roles.ofModel (ρ.snocConst entry nm hfresh)).head nm (ownLevels nl) =
      some (.const .here Level.param) := by
  have hl : listToFinFun (ownLevels nl) nl = some Level.param := by
    unfold listToFinFun
    simp only [(ownLevels_spec nl).1, ↓reduceDIte]
    exact congrArg some (ownLevels_spec nl).2
  simp [Roles.head, Roles.ofModel, Model.Roles.snocConst, Roles.denote, hl]

/-- Typing of `.const .here Level.param` in `E.snoc entry` when `entry` has type `constEntryType entry`.
Proof idea: `Defeq.constDF` at `Level.param` + `Expr.instL_param`. -/
theorem snocConst_hasType_here {ζ : Sigs} {E : Env ζ} {ck : ConstKind} {nl : Nat}
    (entry : Metalean.Entry ζ (.const ck nl))
    (hwf : EnvWF (E.snoc entry)) :
    (E.snoc entry)[.nil] ⊢
      (.const (Head.here : Head (ζ.snoc (.const ck nl)) (.const ck nl)) Level.param) :
        (constEntryType entry).map (.step .refl) := by
  obtain ⟨u, hty⟩ := (hwf.constEntryWF
    (Head.here : Head (ζ.snoc (.const ck nl)) (.const ck nl))).constType (Γ := .nil) Level.param
  have h := DefeqR.constDF hty
  have heq : ((E.snoc entry).get (Head.here : Head (ζ.snoc (.const ck nl)) (.const ck nl))).constType{
      (Level.param : Param nl → Level nl)}.wkClosed (n := 0) = (constEntryType entry).map (.step .refl) := by
    cases entry <;> simp [Env.get, Entry.map, Entry.constType, constEntryType, Expr.wkClosed]
  rw [heq] at h
  exact h

/-- Unfolding (δ-conversion) of `.const .here Level.param` for a freshly added `.def` entry.
Proof idea: `Defeq.delta` at `Level.param` + `Expr.instL_param`. -/
theorem snocConst_delta_here {ζ : Sigs} {E : Env ζ} {nl : Nat}
    (A v : Expr ζ nl 0) (hwf : EnvWF (E.snoc (.def A v))) :
    (E.snoc (.def A v))[.nil] ⊢
      (.const (Head.here : Head (ζ.snoc (.const .def nl)) (.const .def nl)) Level.param) ≡
        v.map (.step .refl) : A.map (.step .refl) := by
  obtain ⟨u, hty⟩ := (hwf.constEntryWF
    (Head.here : Head (ζ.snoc (.const .def nl)) (.const .def nl))).constType (Γ := .nil) Level.param
  have hval := (hwf.constEntryWF
    (Head.here : Head (ζ.snoc (.const .def nl)) (.const .def nl))).defValue (Γ := .nil) Level.param
  have h := DefeqR.delta hty hval
  simpa [Env.get, Entry.map, Entry.constType, Entry.defValue, Expr.wkClosed] using h

/-- `Declared` for a freshly added safe constant entry from `ConstCheckEv`.
Proof idea: transport `ev.tyOk` and `ev.valOk` via `typedReads_iff_model` + `TypedReads.map_nil`;
discharge `ρ'.head` via `snocConst_head_here`, typing via `snocConst_hasType_here`, and unfolding
via `snocConst_delta_here`. -/
theorem declared_snocConst (P : Pred) {ck : ConstKind} {sig : Signature}
    {valTree : Option Term} {unfolds isThm : Bool}
    (entry : Metalean.Entry P.ζ (.const ck sig.params.length))
    (hfresh : P.ρ.coord sig.name = none)
    (ev : ConstCheckEv P sig valTree isThm)
    (hwf : EnvWF (P.E.snoc entry))
    (hty : constEntryType entry = ev.A)
    (hdef : ∀ vTree, valTree = some vTree → unfolds = true →
      ∃ _ : ck = .def, ∃ v,
        TypedReads P.E (Roles.ofModel P.ρ) sig.params .nil vTree v ev.A ∧
        ((P.E.snoc entry)[.nil] ⊢
          (.const (Head.here : Head (P.ζ.snoc (.const ck sig.params.length)) (.const ck sig.params.length))
            Level.param) ≡ v.map (.step .refl) : ev.A.map (.step .refl))) :
    Declared (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh)) sig
      (valTree.map (·, unfolds)) isThm := by
  have hext : Model.Roles.Extends (Roles.ofModel P.ρ).toModel
      (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh)).toModel (Env.Prefix.step .refl) :=
    Model.Roles.snocConst_extends P.ρ entry sig.name hfresh
  have tyR : TypedReads P.E (Roles.ofModel P.ρ) sig.params .nil sig.type ev.A (.sort ev.u) :=
    (typedReads_iff_model ev.hnd).mpr ev.tyOk
  have tyR' := TypedReads.map_nil hext hwf ev.hnd tyR
  refine ⟨ev.hnd, ev.A.map (.step .refl), .const .here Level.param, ev.u, ?_,
    ev.prop, snocConst_head_here _ _ _ _, ?_, ?_⟩
  · convert tyR' using 1
    all_goals rfl
  · have h := snocConst_hasType_here entry hwf
    rw [hty] at h
    exact h
  · intro v unf hv
    obtain ⟨vT, hvt, hpair⟩ := Option.map_eq_some_iff.mp hv
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    cases hunf : unfolds
    · obtain ⟨w₀, hw₀⟩ := ev.valOk vT hvt
      exact ⟨w₀.map _, TypedReads.map_nil hext hwf ev.hnd ((typedReads_iff_model ev.hnd).mpr hw₀),
        fun h => by cases h⟩
    · obtain ⟨-, v', hv', hdq⟩ := hdef vT hvt hunf
      exact ⟨v'.map _, TypedReads.map_nil hext hwf ev.hnd hv', fun _ => hdq⟩

/-- `Realizes` across one new entry `entry` whose role map `ρ'` binds exactly the fresh name
`sig.name` (at `rcNew`, the new entry's position) on top of `P.ρ`. -/
theorem realizes_snoc_general (P : Pred) {ds : List Decl} {d : Decl} {sig : Signature} {s₁ : Sig}
    (entry : Metalean.Entry P.ζ s₁) (ρ' : Roles (P.E.snoc entry))
    (rcNew : RoleCoord (ζ := P.ζ.snoc s₁))
    (hcoord : ∀ n, ρ'.coord n =
      if n = sig.name then some rcNew else (P.ρ.coord n).map (RoleCoord.map (.step .refl)))
    (hext : EnvExtends P.E (Roles.ofModel P.ρ) (P.E.snoc entry) ρ')
    (hidx : rcNew.entryIndex = P.ζ.length)
    (hfresh : P.ρ.coord sig.name = none)
    (hfreshAll : ∀ d₀ ∈ ds, Decl.safe d₀ = false → ∀ s₀ ∈ Decl.sigs d₀, s₀.name ≠ sig.name)
    (hwf : EnvWF (P.E.snoc entry))
    (hsafe : Decl.safe d = true) (hadds : Decl.addsEntry d = true)
    (hsigs : Decl.sigs d = [sig])
    (hreal : Realizes P.E (Roles.ofModel P.ρ) ds)
    (hdecl : Declared (P.E.snoc entry) ρ' sig (Decl.value? d) (Decl.isTheorem d))
    (hkind : KindOK (P.E.snoc entry) ρ' d)
    (hax : ∀ {nl : Nat} (η : Head (P.ζ.snoc s₁) (.const .axiom nl)),
      (∃ η₀, η = .there η₀) ∨ (d = .axiom sig false ∧ rcNew = .const .axiom nl η)) :
    Realizes (P.E.snoc entry) ρ' (ds ++ [d]) := by
  have hfilt : (ds ++ [d]).filter Decl.addsEntry = ds.filter Decl.addsEntry ++ [d] := by
    simp [List.filter_append, hadds]
  have hsafeOf : ∀ d', Decl.addsEntry d' = true → Decl.safe d' = true := by
    intro d' h
    cases d' with
    | quotient sig qk => rfl
    | _ => simpa [Decl.addsEntry] using h
  -- a safe earlier declaration's names are bound in `P.ρ`, hence differ from the fresh `sig.name`
  have hbound : ∀ d' ∈ ds, Decl.safe d' = true → ∀ s ∈ Decl.sigs d', ∃ rc, P.ρ.coord s.name = some rc := by
    intro d' hd' hs s hss
    obtain ⟨-, -, h, -, -, -, hh, -⟩ := hreal.declared d' hd' hs s hss
    simp only [Roles.head, Roles.ofModel] at hh
    cases hc : P.ρ.coord s.name with
    | none => rw [hc] at hh; simp at hh
    | some rc => exact ⟨rc, rfl⟩
  have hne : ∀ d' ∈ ds, Decl.safe d' = true → ∀ s ∈ Decl.sigs d', s.name ≠ sig.name := by
    intro d' hd' hs s hss heq
    obtain ⟨rc, hrc⟩ := hbound d' hd' hs s hss
    rw [heq, hfresh] at hrc
    cases hrc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d' hd' hs s hss
    rcases List.mem_append.mp hd' with h | h
    · exact Declared.map hext hwf (hreal.declared d' h hs s hss)
    · simp only [List.mem_singleton] at h
      subst h
      rw [hsigs] at hss
      simp only [List.mem_singleton] at hss
      subst hss
      exact hdecl
  · intro d' hd' hs
    rcases List.mem_append.mp hd' with h | h
    · exact KindOK.map hext (hreal.kinds d' h hs)
    · simp only [List.mem_singleton] at h; subst h; exact hkind
  · rw [hfilt, List.length_append, List.length_singleton]
    have := hreal.entryCount
    simp only [Sigs.length]
    omega
  · intro i hi
    revert hi
    rw [hfilt]
    intro hi s hss rc hrc
    by_cases hlt : i < (ds.filter Decl.addsEntry).length
    · rw [List.getElem_append_left hlt] at hss
      have hmem := List.getElem_mem hlt
      have hd' := List.mem_filter.mp hmem
      have hsn := hne _ hd'.1 (hsafeOf _ hd'.2) s hss
      rw [hcoord] at hrc; simp only [hsn, ↓reduceIte] at hrc
      obtain ⟨rc₀, hrc₀, rfl⟩ := Option.map_eq_some_iff.mp hrc
      rw [Layered.Check.roleCoord_entryIndex_map]
      exact hreal.preservesOrder i hlt s hss rc₀ hrc₀
    · have hi' : i = (ds.filter Decl.addsEntry).length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      subst hi'
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hss
      rw [hsigs] at hss
      simp only [List.mem_singleton] at hss
      subst hss
      rw [hcoord] at hrc; simp only [↓reduceIte] at hrc
      cases hrc
      have := hreal.entryCount
      rw [hidx]
      omega
  · intro n rc hrc
    rw [hcoord] at hrc
    by_cases hn : n = sig.name
    · subst hn
      exact Or.inl ⟨d, List.mem_append_right _ (List.mem_singleton_self _), hsafe,
        by rw [hsigs]; simp⟩
    · simp only [hn, ↓reduceIte] at hrc
      obtain ⟨rc₀, hrc₀, rfl⟩ := Option.map_eq_some_iff.mp hrc
      rcases hreal.allNamesAccountedFor n rc₀ hrc₀ with ⟨d', hd', hs, hmem⟩ | ⟨ι, η, s, rfl⟩
      · exact Or.inl ⟨d', List.mem_append_left _ hd', hs, hmem⟩
      · exact Or.inr ⟨ι, η.map _, s, rfl⟩
  · intro nl η
    rcases hax η with ⟨η₀, rfl⟩ | ⟨hd, hrc⟩
    · obtain ⟨s, hs, hc⟩ := hreal.axioms η₀
      have hsn : s.name ≠ sig.name := hne _ hs rfl s (by simp [Decl.sigs])
      refine ⟨s, List.mem_append_left _ hs, ?_⟩
      rw [hcoord]; simp only [hsn, ↓reduceIte]
      change P.ρ.coord s.name = _ at hc
      rw [hc]
      rfl
    · subst hd
      refine ⟨sig, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
      rw [hcoord]; simp only [↓reduceIte, hrc]
  · intro d' hd' hs s hss
    rcases List.mem_append.mp hd' with h | h
    · rw [hcoord]; simp only [hfreshAll d' h hs s hss, ↓reduceIte]
      have := hreal.unsafeExcluded d' h hs s hss
      change P.ρ.coord s.name = none at this
      rw [this]; rfl
    · simp only [List.mem_singleton] at h; subst h; rw [hsafe] at hs; cases hs


/-- Common 7-field `Realizes` step for any single safe constant (`axiom`, `definition`, `theorem`,
`opaque`) pushed onto `P` via `Roles.snocConst`.
Proof idea:
- `declared`/`kinds`: earlier entries by `Declared.map`/`KindOK.map` + `hwf`; new entry by `hdecl`/`hkind`.
- `count`: `P.ζ.length + 1 = 1 + (ds.filter addsEntry).length + 1`.
- `position`: earlier entries have `s.name ≠ sig.name` (`hfresh` vs `hreal.declared`) and preserve
  `entryIndex` under `.map (.step .refl)`; new entry has `roleCoord_entryIndex_const_here`.
- `named`: split `n = sig.name` vs `n ≠ sig.name` (`hreal.named`).
- `axioms`: `cases η with | here => hax | there η₀ => hreal.axioms η₀`.
- `outside`: earlier flagged entries have `s.name ≠ sig.name` by `hfreshAll`. -/
theorem realizes_snocConst_common (P : Pred) {ds : List Decl} {d : Decl} {ck : ConstKind}
    {sig : Signature} (entry : Metalean.Entry P.ζ (.const ck sig.params.length))
    (hfresh : P.ρ.coord sig.name = none)
    (hfreshAll : ∀ d₀ ∈ ds, Decl.safe d₀ = false → ∀ s₀ ∈ Decl.sigs d₀, s₀.name ≠ sig.name)
    (hwf : EnvWF (P.E.snoc entry))
    (hsafe : Decl.safe d = true) (hadds : Decl.addsEntry d = true)
    (hsigs : Decl.sigs d = [sig])
    (hreal : Realizes P.E (Roles.ofModel P.ρ) ds)
    (hdecl : Declared (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh))
      sig (Decl.value? d) (Decl.isTheorem d))
    (hkind : KindOK (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh)) d)
    (hax : ck = .axiom → d = .axiom sig false) :
    Realizes (P.E.snoc entry) (Roles.ofModel (P.ρ.snocConst entry sig.name hfresh)) (ds ++ [d]) :=
  realizes_snoc_general P entry _ (.const ck sig.params.length .here) (fun _ => rfl)
    (EnvExtends.ofModel (Model.Roles.snocConst_extends P.ρ entry sig.name hfresh)) rfl hfresh
    hfreshAll hwf hsafe hadds hsigs hreal hdecl hkind
    (fun η => by
      cases η with
      | here => exact .inr ⟨hax rfl, rfl⟩
      | there η₀ => exact .inl ⟨η₀, rfl⟩)

/-- Any safe row `r ∈ P.rows` with `RowReadsT` (and no value requirement) satisfies `Declared`.
Proof idea: unpack `RowReadsT`, upgrade `Reads` + typing to `TypedReads` via `Reads.coherent P.wf`,
and instantiate `hHeadTy` at `ownLevels sig.params.length` (`ownLevels_spec`). -/
theorem declared_of_rowReadsT_no_val (P : Pred) {sig : Signature} {r : Row}
    (hr : RowReadsT P.E P.ρ r)
    (hnm : r.name = sig.name) (hps : r.params = sig.params) (hty : r.type = sig.type) :
    Declared P.E (Roles.ofModel P.ρ) sig none false := by
  obtain ⟨n, ps, ty⟩ := sig
  simp only at hnm hps hty
  subst hnm hps hty
  obtain ⟨rc, hnd, ty₀, u, hc, hrd, -, htyp, hden, -⟩ := hr
  have hrd' : Reads P.E (Roles.ofModel P.ρ) r.params .nil r.type ty₀ := (reads_iff_model hnd).mpr hrd
  have hsub : ∀ e : Expr P.ζ r.params.length 0,
      e.subst (LocalContext.nil : LocalContext P.ζ r.params.length 0 0).letSubst = e :=
    fun e => Expr.subst_closed (n := 0) e _
  obtain ⟨t, ht, htt⟩ := hden (ownLevels r.params.length) (ownLevels_spec _).1
  have htt' : P.E[.nil] ⊢ t : ty₀ := by
    have h := htt
    simp only [(ownLevels_spec _).2, Expr.instL_param] at h
    exact h
  have hΓ : P.E[(LocalContext.nil : LocalContext P.ζ r.params.length 0 0).toCtx] ⊢ ok := Tele.Forall.nil
  refine ⟨hnd, ty₀, t, u, ⟨hrd', by rw [hsub]; exact htyp, fun r' h2 => ?_⟩, by simp, ?_, htt',
    by simp⟩
  · exact Reads.coherent P.wf hnd hΓ hrd' h2 (by rw [hsub]; exact htyp)
  · have hdeq : (Roles.ofModel P.ρ).denote rc (ownLevels r.params.length) =
        P.ρ.denote rc (ownLevels r.params.length) := by
      cases rc <;> rfl
    simp only [Roles.head, Roles.ofModel, hc]
    rw [← ht]
    exact hdeq

/-! ### Per-kind `Realizes` step theorems -/

/-- Adding a flagged declaration `d` (`Decl.safe d = false`) whose submitted names are unbound in
`ρ.coord` preserves `Realizes E ρ`.
Proof idea: `Decl.addsEntry d = false`, so `count`, `declared`, `kinds`, `position`, `named`, and
`axioms` are unchanged; `outside` uses `hfresh`. -/
theorem Realizes.snoc_flagged {ζ : Sigs} {E : Env ζ} {ρ : Roles E}
    {ds : List Decl} {d : Decl}
    (hreal : Realizes E ρ ds) (hflag : Decl.safe d = false)
    (hfresh : ∀ s ∈ Decl.sigs d, ρ.coord s.name = none) :
    Realizes E ρ (ds ++ [d]) := by
  have hadd : Decl.addsEntry d = false := by
    cases d with
    | quotient sig qk => simp [Decl.safe] at hflag
    | _ => simpa [Decl.addsEntry] using hflag
  have hfilt : (ds ++ [d]).filter Decl.addsEntry = ds.filter Decl.addsEntry := by
    simp [List.filter_append, hadd]
  have hmem : ∀ d', d' ∈ ds ++ [d] → Decl.safe d' = true → d' ∈ ds := by
    intro d' hd' hs
    rcases List.mem_append.mp hd' with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h; rw [hflag] at hs; cases hs
  refine ⟨fun d' hd' hs => hreal.declared d' (hmem d' hd' hs) hs,
    fun d' hd' hs => hreal.kinds d' (hmem d' hd' hs) hs, by rw [hfilt]; exact hreal.entryCount,
    fun i hi => by revert hi; rw [hfilt]; exact hreal.preservesOrder i, fun n rc h => ?_,
    fun η => ?_, fun d' hd' hs => ?_⟩
  · rcases hreal.allNamesAccountedFor n rc h with ⟨d', hd', hs, hn⟩ | h
    · exact Or.inl ⟨d', List.mem_append_left _ hd', hs, hn⟩
    · exact Or.inr h
  · obtain ⟨s, hs, hc⟩ := hreal.axioms η
    exact ⟨s, List.mem_append_left _ hs, hc⟩
  · rcases List.mem_append.mp hd' with h | h
    · exact hreal.unsafeExcluded d' h hs
    · simp only [List.mem_singleton] at h; subst h; exact hfresh

/-- Adding a safe constant declaration (`.axiom`, `.definition`, `.theorem`, `.opaque`) via
`extendPred` preserves `Realizes`.
Proof idea: split `hconst` into its 4 arms and apply `realizes_snocConst_common` with
`declared_snocConst`, `fresh_outside_of_inv`, and `snocConst_delta_here` (for `.definition`). -/
theorem realizes_step_safe_const (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance)
    (hconst : (∃ sig, d = .axiom sig false) ∨
              (∃ sig v h, d = .definition sig v h .safe) ∨
              (∃ sig v, d = .theorem sig v) ∨
              (∃ sig v, d = .opaque sig v false))
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev hprov
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [d]) := by
  intro P'
  have hwf : EnvWF P'.E := P'.wf
  have hfreshAll : ∀ (sig : Signature), FreshName es sig.name →
      ∀ d₀ ∈ es.map (·.decl), Decl.safe d₀ = false → ∀ s₀ ∈ Decl.sigs d₀, s₀.name ≠ sig.name :=
    fun sig hfr d₀ hd₀ _ s₀ hs₀ => fresh_outside_of_inv hinv hfr d₀ hd₀ s₀ hs₀
  rcases hconst with ⟨sig, rfl⟩ | ⟨sig, v, h, rfl⟩ | ⟨sig, v, rfl⟩ | ⟨sig, v, rfl⟩
  · have hfresh := Model.fresh_of_rowsOfSafeConst P hP hrows
    exact realizes_snocConst_common (d := .axiom sig false) P
      (.axiom (ConstCheckEv.A (P := P) (sig := sig) (val := none) (isThm := false) ev)) hfresh
      (hfreshAll sig hrows.2.1) hwf rfl rfl rfl hreal
      (declared_snocConst (unfolds := false) P _ hfresh ev hwf rfl (fun _ h => by cases h))
      ⟨.here, by simp [Roles.ofModel, Model.Roles.snocConst]⟩ (fun _ => rfl)
  · have hfresh := Model.fresh_of_rowsOfSafeConst P hP hrows
    have hv := Classical.choose_spec
      ((ConstCheckEv.valOk (P := P) (sig := sig) (val := some v) (isThm := false) ev) v rfl)
    exact realizes_snocConst_common (d := .definition sig v h .safe) P
      (.def (ConstCheckEv.A (P := P) (sig := sig) (val := some v) (isThm := false) ev)
        (Classical.choose
          ((ConstCheckEv.valOk (P := P) (sig := sig) (val := some v) (isThm := false) ev) v rfl)))
      hfresh (hfreshAll sig hrows.2.1) hwf rfl rfl rfl hreal
      (declared_snocConst (unfolds := true) P _ hfresh ev hwf rfl
        (fun vT hvT _ => by
          cases hvT
          exact ⟨rfl, _, (typedReads_iff_model (ConstCheckEv.hnd (P := P) ev)).mpr hv,
            snocConst_delta_here _ _ hwf⟩))
      ⟨.here, by simp [Roles.ofModel, Model.Roles.snocConst]⟩ (fun h => by cases h)
  · have hfresh := Model.fresh_of_rowsOfSafeConst P hP hrows
    exact realizes_snocConst_common (d := .theorem sig v) P
      (.opaque (ConstCheckEv.A (P := P) (sig := sig) (val := some v) (isThm := true) ev)) hfresh
      (hfreshAll sig hrows.2.1) hwf rfl rfl rfl hreal
      (declared_snocConst (unfolds := false) P _ hfresh ev hwf rfl (fun _ _ h => by cases h))
      ⟨.here, by simp [Roles.ofModel, Model.Roles.snocConst]⟩ (fun h => by cases h)
  · have hfresh := Model.fresh_of_rowsOfSafeConst P hP hrows
    exact realizes_snocConst_common (d := .opaque sig v false) P
      (.opaque (ConstCheckEv.A (P := P) (sig := sig) (val := some v) (isThm := false) ev)) hfresh
      (hfreshAll sig hrows.2.1) hwf rfl rfl rfl hreal
      (declared_snocConst (unfolds := false) P _ hfresh ev hwf rfl (fun _ _ h => by cases h))
      ⟨.here, by simp [Roles.ofModel, Model.Roles.snocConst]⟩ (fun h => by cases h)

/-- Adding `.quotient sig .type` via `extendQuot` preserves `Realizes`.
Proof idea: `extendQuot_type_*` + `Roles.snocQuotTy_extends`; `Declared` for `sig` via
`declared_of_rowReadsT_no_val` on `P'.denotes.reads`; `position` via `roleCoord_entryIndex_quotTy_here`;
`axioms` has no `.here` case (head sig is `.quot`); `outside` via `fresh_outside_of_inv`. -/
theorem realizes_step_quot_type (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {sig : Signature} {rs : List Row}
    (hrows : Model.RowsOfQuot es sig .type rs) (ev : ConstCheckEv P sig none false)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendQuot P hP hrows ev
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.quotient sig .type]) := by
  intro P'
  have hrows' := hrows
  obtain ⟨fam, mkName, eqName, -, -, hfr, -, -, -, -, -, -, -, hrs⟩ := hrows'
  have hfresh : P.ρ.coord sig.name = none := Model.quotFresh P hP hrows
  have hrmem : (⟨sig.name, sig.params, sig.type, .quotient .type fam eqName, false, false⟩ : Row) ∈
      P'.rows := by
    change _ ∈ P.rows ++ rs
    rw [hrs]; simp
  have hdecl := declared_of_rowReadsT_no_val P' (P'.denotes.reads _ hrmem) rfl rfl rfl
  exact realizes_snoc_general (d := .quotient sig .type) P (.quot (Model.quotEqHead P hP hrows))
    (Roles.ofModel P'.ρ) (.quotTy .here) (fun _ => rfl)
    (EnvExtends.ofModel (Model.Roles.snocQuotTy_extends P.ρ _ sig.name hfresh)) rfl hfresh
    (fun d₀ hd₀ _ s₀ hs₀ => fresh_outside_of_inv hinv hfr d₀ hd₀ s₀ hs₀) P'.wf rfl rfl rfl hreal
    hdecl ⟨.here, by simp [P', Roles.ofModel, Model.extendQuot, Model.Roles.snocQuotTy, quotRole]⟩
    (fun η => by cases η with | there η₀ => exact .inl ⟨η₀, rfl⟩)

/-- `Realizes` across a role map `ρ'` on the same environment that binds exactly the fresh name
`sig.name` on top of `P.ρ`, for a declaration that adds no entry. -/
theorem realizes_addCoord_general (P : Pred) {ds : List Decl} {d : Decl} {sig : Signature}
    (ρ' : Roles P.E) (rcNew : RoleCoord (ζ := P.ζ))
    (hcoord : ∀ n, ρ'.coord n = if n = sig.name then some rcNew else P.ρ.coord n)
    (hext : EnvExtends P.E (Roles.ofModel P.ρ) P.E ρ')
    (hfresh : P.ρ.coord sig.name = none)
    (hfreshAll : ∀ d₀ ∈ ds, Decl.safe d₀ = false → ∀ s₀ ∈ Decl.sigs d₀, s₀.name ≠ sig.name)
    (hsafe : Decl.safe d = true) (hadds : Decl.addsEntry d = false)
    (hsigs : Decl.sigs d = [sig])
    (hreal : Realizes P.E (Roles.ofModel P.ρ) ds)
    (hdecl : Declared P.E ρ' sig (Decl.value? d) (Decl.isTheorem d))
    (hkind : KindOK P.E ρ' d) :
    Realizes P.E ρ' (ds ++ [d]) := by
  have hfilt : (ds ++ [d]).filter Decl.addsEntry = ds.filter Decl.addsEntry := by
    simp [List.filter_append, hadds]
  have hsafeOf : ∀ d', Decl.addsEntry d' = true → Decl.safe d' = true := by
    intro d' h
    cases d' with
    | quotient sig qk => rfl
    | _ => simpa [Decl.addsEntry] using h
  have hbound : ∀ d' ∈ ds, Decl.safe d' = true → ∀ s ∈ Decl.sigs d', ∃ rc, P.ρ.coord s.name = some rc := by
    intro d' hd' hs s hss
    obtain ⟨-, -, h, -, -, -, hh, -⟩ := hreal.declared d' hd' hs s hss
    simp only [Roles.head, Roles.ofModel] at hh
    cases hc : P.ρ.coord s.name with
    | none => rw [hc] at hh; simp at hh
    | some rc => exact ⟨rc, rfl⟩
  have hne : ∀ d' ∈ ds, Decl.safe d' = true → ∀ s ∈ Decl.sigs d', s.name ≠ sig.name := by
    intro d' hd' hs s hss heq
    obtain ⟨rc, hrc⟩ := hbound d' hd' hs s hss
    rw [heq, hfresh] at hrc
    cases hrc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d' hd' hs s hss
    rcases List.mem_append.mp hd' with h | h
    · exact Declared.map hext P.wf (hreal.declared d' h hs s hss)
    · simp only [List.mem_singleton] at h
      subst h
      rw [hsigs] at hss
      simp only [List.mem_singleton] at hss
      subst hss
      exact hdecl
  · intro d' hd' hs
    rcases List.mem_append.mp hd' with h | h
    · exact KindOK.map hext (hreal.kinds d' h hs)
    · simp only [List.mem_singleton] at h; subst h; exact hkind
  · rw [hfilt]; exact hreal.entryCount
  · intro i hi
    revert hi
    rw [hfilt]
    intro hi s hss rc hrc
    have hd' := List.mem_filter.mp (List.getElem_mem hi)
    have hsn := hne _ hd'.1 (hsafeOf _ hd'.2) s hss
    rw [hcoord] at hrc; simp only [hsn, ↓reduceIte] at hrc
    exact hreal.preservesOrder i hi s hss rc hrc
  · intro n rc hrc
    rw [hcoord] at hrc
    by_cases hn : n = sig.name
    · subst hn
      exact Or.inl ⟨d, List.mem_append_right _ (List.mem_singleton_self _), hsafe,
        by rw [hsigs]; simp⟩
    · simp only [hn, ↓reduceIte] at hrc
      rcases hreal.allNamesAccountedFor n rc hrc with ⟨d', hd', hs, hmem⟩ | h
      · exact Or.inl ⟨d', List.mem_append_left _ hd', hs, hmem⟩
      · exact Or.inr h
  · intro nl η
    obtain ⟨s, hs, hc⟩ := hreal.axioms η
    have hsn : s.name ≠ sig.name := hne _ hs rfl s (by simp [Decl.sigs])
    refine ⟨s, List.mem_append_left _ hs, ?_⟩
    rw [hcoord]; simp only [hsn, ↓reduceIte]
    exact hc
  · intro d' hd' hs s hss
    rcases List.mem_append.mp hd' with h | h
    · rw [hcoord]; simp only [hfreshAll d' h hs s hss, ↓reduceIte]
      exact hreal.unsafeExcluded d' h hs s hss
    · simp only [List.mem_singleton] at h; subst h; rw [hsafe] at hs; cases hs

/-- Adding a non-type quotient member (`.ctor`, `.lift`, `.ind`) via `extendQuot` preserves `Realizes`.
Proof idea: `extendQuot_{ctor,lift,ind}_*` keep `P'.E = P.E` and extend `P.ρ` by `Roles.addCoord`
(`Roles.addCoord_extends`); `Decl.addsEntry = false` so `count`/`position`/`axioms` are unchanged
(earlier safe names differ from `sig.name` by `quotFresh`); `Declared` for `sig` comes from
`declared_of_rowReadsT_no_val`; `outside` uses `fresh_outside_of_inv`. -/
theorem realizes_step_quot_member (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {sig : Signature} {qk : QuotKind} (hne : qk ≠ .type) {rs : List Row}
    (hrows : Model.RowsOfQuot es sig qk rs) (ev : ConstCheckEv P sig none false)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendQuot P hP hrows ev
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.quotient sig qk]) := by
  intro P'
  have hrows' := hrows
  obtain ⟨fam, mkName, eqName, -, -, hfr, -, -, -, -, -, -, -, hrs⟩ := hrows'
  have hfresh : P.ρ.coord sig.name = none := Model.quotFresh P hP hrows
  have hrmem : (⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩ : Row) ∈
      P'.rows := by
    rw [Model.extendQuot_rows]
    rw [hrs]; simp
  have hdecl := declared_of_rowReadsT_no_val P' (P'.denotes.reads _ hrmem) rfl rfl rfl
  have hfreshAll : ∀ d₀ ∈ es.map (·.decl), Decl.safe d₀ = false →
      ∀ s₀ ∈ Decl.sigs d₀, s₀.name ≠ sig.name :=
    fun d₀ hd₀ _ s₀ hs₀ => fresh_outside_of_inv hinv hfr d₀ hd₀ s₀ hs₀
  cases qk with
  | type => exact absurd rfl hne
  | ctor =>
    exact realizes_addCoord_general (d := .quotient sig .ctor) P (Roles.ofModel P'.ρ) _
      (fun _ => rfl) (EnvExtends.ofModel (Model.Roles.addCoord_extends P.ρ sig.name _ hfresh
        (Model.quotRoleFresh_ctor P hP hrows) (Model.quotSeedPriv_ctor P hP hrows))) hfresh
      hfreshAll rfl rfl rfl hreal hdecl
      ⟨Model.quotFamHead P hP hrows (by decide), by simp [P', Roles.ofModel, Model.extendQuot,
        Model.Roles.addCoord, quotRole]⟩
  | lift =>
    exact realizes_addCoord_general (d := .quotient sig .lift) P (Roles.ofModel P'.ρ) _
      (fun _ => rfl) (EnvExtends.ofModel (Model.Roles.addCoord_extends P.ρ sig.name _ hfresh
        (Model.quotRoleFresh_lift P hP hrows) (Model.quotSeedPriv_lift P hP hrows))) hfresh
      hfreshAll rfl rfl rfl hreal hdecl
      ⟨Model.quotFamHead P hP hrows (by decide), by simp [P', Roles.ofModel, Model.extendQuot,
        Model.Roles.addCoord, quotRole]⟩
  | ind =>
    exact realizes_addCoord_general (d := .quotient sig .ind) P (Roles.ofModel P'.ρ) _
      (fun _ => rfl) (EnvExtends.ofModel (Model.Roles.addCoord_extends P.ρ sig.name _ hfresh
        (Model.quotRoleFresh_ind P hP hrows) (Model.quotSeedPriv_ind P hP hrows))) hfresh
      hfreshAll rfl rfl rfl hreal hdecl
      ⟨Model.quotFamHead P hP hrows (by decide), by simp [P', Roles.ofModel, Model.extendQuot,
        Model.Roles.addCoord, quotRole]⟩

/-- Adding any quotient declaration via `extendPred` preserves `Realizes`.
Proof idea: case split on `qk`; dispatch `.type` to `realizes_step_quot_type` and `.ctor`/`.lift`/`.ind`
to `realizes_step_quot_member`. -/
theorem realizes_step_quot (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {sig : Signature} {qk : QuotKind} {rs : List Row}
    (hrows : RowsOf es (.quotient sig qk) rs) (ev : CheckEv P (.quotient sig qk) rs)
    (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev hprov
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.quotient sig qk]) := by
  by_cases hq : qk = .type
  · subst hq
    exact realizes_step_quot_type P hinv hP hrows ev hreal
  · exact realizes_step_quot_member P hinv hP hq hrows ev hreal

/-- Factored inductive-block extension step (keeps `Model/Inductive.lean` untouched for 1c merge):
when 1c populates `BlockRows`/`BlockCheckEv`/`extendBlock`, `extendBlock` preserves `EnvExtends`
and extends `Realizes` from `es.map (·.decl)` to `es.map (·.decl) ++ [.inductive b.params b.types]`.
Proof idea: currently `False.elim hrows`; after 1c merge, `block_wf` yields `RolesExtend` (hence
`EnvExtends`), `BlockOK`, `Declared` for every former and constructor via `denotes.reads`,
`outside` via `fresh_outside_of_inv`, and no new axiom via `NoNewAxiom`. -/
theorem extendBlock_realizes (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows (flaggedNames es) b rs) (ev : BlockCheckEv P b rs)
    (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendBlock P hrows ev hprov
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) ∧
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [.inductive b.params b.types]) := by
  intro P'
  refine ⟨extendBlock_envExtends P hrows ev hprov, ?_⟩
  have hfr := Model.BlockRows.fresh hrows
  have hprim := (Model.BlockRows.primary_mem hrows).2
  -- every submitted name of the block is a row of `rs`
  have hsubRs : ∀ s ∈ Decl.sigs (.inductive b.params b.types), s.name ∈ rs.map (·.name) := by
    intro s hs
    simp only [Decl.sigs, List.mem_flatMap, List.mem_cons] at hs
    obtain ⟨t, ht, rfl | hs⟩ := hs
    · exact (hprim t ht).1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      exact (hprim t ht).2 c hc
  -- rows of `rs` are outside `P.rows`
  have hrsOut : ∀ n ∈ rs.map (·.name), n ∉ P.rows.map (·.name) := by
    intro n hn hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hn
    exact (hfr.2 r hr).2.1 hmem
  cases hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag))
  · have hP' : extendBlock P hrows ev hprov = P := Model.extendBlock_unsafe P hrows ev hprov hsafe
    change Realizes (extendBlock P hrows ev hprov).E (Roles.ofModel (extendBlock P hrows ev hprov).ρ) _
    rw [hP']
    refine Realizes.snoc_flagged hreal hsafe fun s hs => ?_
    cases hc : P.ρ.coord s.name with
    | none => exact hc
    | some rc => exact absurd ((P.denotes.dom s.name).mp ⟨rc, hc⟩) (hrsOut _ (hsubRs s hs))
  · obtain ⟨ι, I, ρ', heq, hExt, hnp, hdec, ⟨hs, htypes⟩, hnested, hnew⟩ :=
      Model.extendBlock_safe_shape P hrows ev hprov hsafe
    suffices H : Realizes (P.E.snoc (.inductive I)) (Roles.ofModel ρ')
        (es.map (·.decl) ++ [.inductive b.params b.types]) by
      exact (congrArg (fun X : (Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Model.Roles E pre) =>
        Realizes X.2.1 (Roles.ofModel X.2.2.2) (es.map (·.decl) ++ [.inductive b.params b.types]))
        heq).mpr H
    have hwf : EnvWF (P.E.snoc (.inductive I)) :=
      (congrArg (fun X : (Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Model.Roles E pre) =>
        EnvWF X.2.1) heq).mp P'.wf
    have hext : EnvExtends P.E (Roles.ofModel P.ρ) (P.E.snoc (.inductive I)) (Roles.ofModel ρ') :=
      EnvExtends.ofModel hExt
    have hc1 : ∀ n rc₀, P.ρ.coord n = some rc₀ → ρ'.coord n = some (rc₀.map (.step .refl)) :=
      hExt.coord_mono
    -- `Declared` for the new submitted signatures, from the rows the block installs
    have hdeclNew : ∀ r ∈ rs, r.unsafeFlag = false → r.partialFlag = false → ∀ s : Signature,
        r.name = s.name → r.params = s.params → r.type = s.type →
        Declared (P.E.snoc (.inductive I)) (Roles.ofModel ρ') s none false := by
      intro r hr hu hp s h1 h2 h3
      have hmem : r ∈ P'.rows := by
        rw [Model.extendBlock_rows]
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨hr, by simp [hu, hp]⟩)
      exact (congrArg (fun X : (Σ ζ : Sigs, Σ E : Env ζ, Σ pre : punitEnv.as ⟶ E.as, Model.Roles E pre) =>
        Declared X.2.1 (Roles.ofModel X.2.2.2) s none false) heq).mp
        (declared_of_rowReadsT_no_val P' (P'.denotes.reads r hmem) h1 h2 h3)
    -- the new submitted signatures: types and constructors, by position
    have hnewSig : ∀ s ∈ Decl.sigs (.inductive b.params b.types),
        Declared (P.E.snoc (.inductive I)) (Roles.ofModel ρ') s none false ∧
        ∃ rc, ρ'.coord s.name = some rc ∧ rc.entryIndex = P.ζ.length := by
      intro s hs
      simp only [Decl.sigs, List.mem_flatMap, List.mem_cons] at hs
      obtain ⟨t, ht, rfl | hs⟩ := hs
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        obtain ⟨hco, -, -, ⟨r, hr, h1, h2, h3, hu, hp⟩, -⟩ := htypes ⟨i, hi⟩
        exact ⟨hdeclNew r hr hu hp _ h1 h2 h3, _, hco, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨-, -, -, -, hcs, hctors⟩ := htypes ⟨i, hi⟩
        obtain ⟨hco, -, r, hr, h1, h2, h3, hu, hp⟩ := hctors ⟨j, hj⟩
        exact ⟨hdeclNew r hr hu hp _ h1 h2 h3, _, hco, rfl⟩
    have hsafeOf : ∀ d', Decl.addsEntry d' = true → Decl.safe d' = true := by
      intro d' h
      cases d' with
      | quotient sig qk => rfl
      | _ => simpa [Decl.addsEntry] using h
    have hadds : Decl.addsEntry (.inductive b.params b.types) = true := hsafe
    have hfilt : (es.map (fun e : Entry => e.decl) ++ [Decl.inductive b.params b.types]).filter
        Decl.addsEntry = (es.map (fun e : Entry => e.decl)).filter Decl.addsEntry ++
          [Decl.inductive b.params b.types] := by
      simp [List.filter_append, hadds]
    have hbound : ∀ d' ∈ es.map (·.decl), Decl.safe d' = true → ∀ s ∈ Decl.sigs d',
        ∃ rc, P.ρ.coord s.name = some rc := by
      intro d' hd' hs' s hss
      obtain ⟨-, -, h, -, -, -, hh, -⟩ := hreal.declared d' hd' hs' s hss
      simp only [Roles.head, Roles.ofModel] at hh
      cases hc : P.ρ.coord s.name with
      | none => rw [hc] at hh; simp at hh
      | some rc => exact ⟨rc, rfl⟩
    -- every name of an earlier declaration is a row name of `es`, hence logical or flagged
    have hearly : ∀ d' ∈ es.map (·.decl), ∀ s ∈ Decl.sigs d',
        s.name ∈ (logical es).map (·.name) ∨ s.name ∈ flaggedNames es := by
      intro d' hd' s hss
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨x, hx, hxn⟩ := List.mem_map.mp (primaryNames_subset_rowsOf
        (hinv.rows j _ (List.getElem?_eq_getElem hj)) s.name (List.mem_map_of_mem hss))
      have hxa : x ∈ allRows es := List.mem_flatMap.mpr ⟨_, he, hx⟩
      cases hs' : (!x.unsafeFlag && !x.partialFlag)
      · right
        rw [← hxn]
        refine List.mem_map_of_mem (List.mem_filter.mpr ⟨hxa, ?_⟩)
        revert hs'
        cases x.unsafeFlag <;> cases x.partialFlag <;> simp
      · left
        rw [← hxn]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hxa, hs'⟩)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d' hd' hs' s hss
      rcases List.mem_append.mp hd' with h | h
      · exact Declared.map hext hwf (hreal.declared d' h hs' s hss)
      · simp only [List.mem_singleton] at h
        subst h
        exact (hnewSig s hss).1
    · intro d' hd' hs'
      rcases List.mem_append.mp hd' with h | h
      · exact KindOK.map hext (hreal.kinds d' h hs')
      · simp only [List.mem_singleton] at h
        subst h
        refine ⟨ι, .here, hs, hnp, hdec, fun i => ?_, hnested⟩
        obtain ⟨h1, h2, h3, -, hc, hctors⟩ := htypes i
        exact ⟨h1, h2, h3, hc, fun j => ⟨(hctors j).1, (hctors j).2.1⟩⟩
    · rw [hfilt, List.length_append, List.length_singleton]
      have := hreal.entryCount
      simp only [Sigs.length]
      omega
    · intro i hi
      revert hi
      rw [hfilt]
      intro hi s hss rc hrc
      by_cases hlt : i < ((es.map (·.decl)).filter Decl.addsEntry).length
      · rw [List.getElem_append_left hlt] at hss
        have hd' := List.mem_filter.mp (List.getElem_mem hlt)
        obtain ⟨rc₀, hrc₀⟩ := hbound _ hd'.1 (hsafeOf _ hd'.2) s hss
        change ρ'.coord s.name = some rc at hrc
        rw [hc1 _ _ hrc₀] at hrc
        cases hrc
        rw [Layered.Check.roleCoord_entryIndex_map]
        exact hreal.preservesOrder i hlt s hss rc₀ hrc₀
      · have hi' : i = ((es.map (·.decl)).filter Decl.addsEntry).length := by
          simp only [List.length_append, List.length_singleton] at hi; omega
        subst hi'
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at hss
        obtain ⟨-, rc', hrc', hidx⟩ := hnewSig s hss
        change ρ'.coord s.name = some rc at hrc
        rw [hrc'] at hrc
        cases hrc
        have := hreal.entryCount
        omega
    · intro n rc hrc
      change ρ'.coord n = some rc at hrc
      rcases hnew n rc hrc with ⟨rc₀, hrc₀, rfl⟩ | ⟨-, hsub | ⟨s, rfl⟩⟩
      · rcases hreal.allNamesAccountedFor n rc₀ hrc₀ with ⟨d', hd', hs', hmem⟩ | ⟨ι₀, η, s, rfl⟩
        · exact Or.inl ⟨d', List.mem_append_left _ hd', hs', hmem⟩
        · exact Or.inr ⟨ι₀, η.map _, s, rfl⟩
      · refine Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hsafe, ?_⟩
        obtain ⟨t, ht, rfl | ⟨c, hc, rfl⟩⟩ := hsub
        · simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap]
          exact ⟨t, ht, by simp⟩
        · simp only [Decl.sigs, List.map_flatMap, List.mem_flatMap, List.map_cons, List.mem_cons,
            List.map_map]
          exact ⟨t, ht, Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩
      · exact Or.inr ⟨ι, .here, s, rfl⟩
    · intro nl η
      cases η with
      | there η₀ =>
        obtain ⟨s, hs', hc⟩ := hreal.axioms η₀
        refine ⟨s, List.mem_append_left _ hs', ?_⟩
        change ρ'.coord s.name = _
        rw [hc1 _ _ hc]
        rfl
    · intro d' hd' hs' s hss
      rcases List.mem_append.mp hd' with h | h
      · change ρ'.coord s.name = none
        cases hc : ρ'.coord s.name with
        | none => rfl
        | some rc =>
          rcases hnew s.name rc hc with ⟨rc₀, hrc₀, -⟩ | ⟨hrs, -⟩
          · have := hreal.unsafeExcluded d' h hs' s hss
            change P.ρ.coord s.name = none at this
            rw [this] at hrc₀; cases hrc₀
          · obtain ⟨r, hr, hrn⟩ := List.mem_map.mp hrs
            rcases hearly d' h s hss with hl | hf
            · exact absurd (by rw [hP]; rw [← hrn] at hl; exact hl) (hfr.2 r hr).2.1
            · exact absurd (by rw [← hrn] at hf; exact hf) (hfr.2 r hr).2.2.1
      · simp only [List.mem_singleton] at h
        subst h
        have hsd : Decl.safe (.inductive b.params b.types) = true := hsafe
        rw [hsd] at hs'; cases hs'

/-- Single-step `Realizes` extension along `extendPred`.
Proof idea: dispatch by `d` to `Realizes.snoc_flagged` (using `FreshName` + `P.denotes.dom`),
`realizes_step_safe_const`, `realizes_step_quot`, and `extendBlock_realizes`. -/
theorem realizes_step (P : Pred) {es : List Entry}
    (hinv : Inv ⟨es, List.nil, false⟩) (hP : P.rows = logical es)
    {d : Decl} {rs : List Row} (hrows : RowsOf es d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance)
    (hreal : Realizes P.E (Roles.ofModel P.ρ) (es.map (·.decl))) :
    let P' := extendPred P hP hrows ev hprov
    EnvExtends P.E (Roles.ofModel P.ρ) P'.E (Roles.ofModel P'.ρ) ∧
    Realizes P'.E (Roles.ofModel P'.ρ) (es.map (·.decl) ++ [d]) := by
  intro P'
  refine ⟨extendPred_envExtends P hP hrows ev hprov, ?_⟩
  have hnone := coord_none_of_rowsOf P hP hrows
  cases d with
  | «axiom» sig u =>
    cases u
    · exact realizes_step_safe_const P hinv hP hrows ev hprov (.inl ⟨sig, rfl⟩) hreal
    · exact Realizes.snoc_flagged hreal rfl hnone
  | definition sig v h sf =>
    cases sf
    · exact realizes_step_safe_const P hinv hP hrows ev hprov (.inr (.inl ⟨sig, v, h, rfl⟩)) hreal
    · exact Realizes.snoc_flagged hreal rfl hnone
    · exact Realizes.snoc_flagged hreal rfl hnone
  | «theorem» sig v =>
    exact realizes_step_safe_const P hinv hP hrows ev hprov (.inr (.inr (.inl ⟨sig, v, rfl⟩))) hreal
  | «opaque» sig v u =>
    cases u
    · exact realizes_step_safe_const P hinv hP hrows ev hprov
        (.inr (.inr (.inr ⟨sig, v, rfl⟩))) hreal
    · exact Realizes.snoc_flagged hreal rfl hnone
  | quotient sig qk => exact realizes_step_quot P hinv hP hrows ev hprov hreal
  | «inductive» np types =>
    exact (extendBlock_realizes P hinv hP (b := ⟨np, types⟩)
      (Eq.mp (congrArg (fun x => BlockRows x (flaggedNames es) ⟨np, types⟩ rs) hP.symm) hrows)
      ev hprov hreal).2
  | mutualDefs defs sf => exact Realizes.snoc_flagged hreal rfl hnone

/-- Re-inserting flagged declarations whose submitted names are absent from `ρ.coord` lifts
`Realizes E ρ (ds.filter Decl.safe)` to `Realizes E ρ ds`.
Proof idea: every `Realizes` clause except `outside` depends only on `ds.filter Decl.safe`
(`addsEntry = true → safe = true`), and `outside` is discharged directly by `hfresh`. -/
theorem Realizes.of_filter_safe {ζ : Sigs} {E : Env ζ} {ρ : Roles E} {ds : List Decl}
    (hreal : Realizes E ρ (ds.filter Decl.safe))
    (hfresh : ∀ d ∈ ds, Decl.safe d = false → ∀ s ∈ Decl.sigs d, ρ.coord s.name = none) :
    Realizes E ρ ds := by
  have hsafe : ∀ d, Decl.addsEntry d = true → Decl.safe d = true := by
    intro d h
    cases d with
    | quotient sig qk => rfl
    | _ => simpa [Decl.addsEntry] using h
  have hfilt : (ds.filter Decl.safe).filter Decl.addsEntry = ds.filter Decl.addsEntry := by
    rw [List.filter_filter]
    exact List.filter_congr fun d _ => by
      cases h : Decl.addsEntry d
      · simp
      · simp [hsafe d h]
  refine ⟨fun d hd hs => hreal.declared d (List.mem_filter.mpr ⟨hd, hs⟩) hs,
    fun d hd hs => hreal.kinds d (List.mem_filter.mpr ⟨hd, hs⟩) hs,
    by rw [← hfilt]; exact hreal.entryCount,
    fun i hi => by revert hi; rw [← hfilt]; exact hreal.preservesOrder i, fun n rc h => ?_,
    fun η => ?_, hfresh⟩
  · rcases hreal.allNamesAccountedFor n rc h with ⟨d, hd, hs, hn⟩ | h
    · exact Or.inl ⟨d, (List.mem_filter.mp hd).1, hs, hn⟩
    · exact Or.inr h
  · obtain ⟨s, hs, hc⟩ := hreal.axioms η
    exact ⟨s, (List.mem_filter.mp hs).1, hc⟩

/-- Folding `extendPred` + `realizes_step` over a checked `DepClosedSublist` produces a `Pred`
that both denotes `logical es'` and realizes `es'.map (·.decl)`.
Proof idea: induction on `j ≤ es'.length` starting from `Pred.seed` (`realizes_seed`), stepping
with `inv_of_depClosedSublist`, `rowsOf_of_depClosedSublist`, `checkEv_of_depClosedSublist`, and
`realizes_step`. -/
theorem realizes_fold_depClosedSublist {es es' : List Entry}
    (h : Inv ⟨es, List.nil, false⟩) (hsub : DepClosedSublist es es')
    (hck : ∀ e ∈ es', e.checked = true) :
    ∃ P : Pred, P.rows = logical es' ∧
      Realizes P.E (Roles.ofModel P.ρ) (es'.map (·.decl)) := by
  have hinv' := Model.inv_of_depClosedSublist h hsub
  suffices H : ∀ i, i ≤ es'.length → ∃ P : Pred, P.rows = logical (es'.take i) ∧ P.Provenance ∧
      Realizes P.E (Roles.ofModel P.ρ) ((es'.take i).map (·.decl)) by
    obtain ⟨P, hP, -, hR⟩ := H es'.length (Nat.le_refl _)
    rw [List.take_length] at hP hR
    exact ⟨P, hP, hR⟩
  intro i
  induction i with
  | zero => intro _; exact ⟨Pred.seed, rfl, Model.provenance_seed, realizes_pred_seed⟩
  | succ i ih =>
    intro hi
    obtain ⟨P, hP, hprov, hR⟩ := ih (by omega)
    let r : Fin es'.length := ⟨i, hi⟩
    have hrows := Model.rowsOf_of_depClosedSublist h hsub r
    obtain ⟨ev⟩ := Model.checkEv_of_depClosedSublist h hsub r (hck _ (List.getElem_mem _)) P hP
    obtain ⟨-, hR'⟩ := realizes_step P (inv_take hinv' i) hP hrows ev hprov hR
    have htake : es'.take (i + 1) = es'.take i ++ [es'[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    refine ⟨extendPred P hP hrows ev hprov, ?_, Model.extendPred_provenance P hP hrows ev hprov, ?_⟩
    · rw [htake, Model.logical_append, ← hP]
      exact Model.extendPred_rows (sp := (es'[r]).spelled) P hP hrows ev hprov
    · rw [htake, List.map_append]
      exact hR'

end Leap.Statement

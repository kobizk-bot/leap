# Milestone 1c, nested support: where an installed block came from

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). The proof is in `theory/Model/Inductive/Provenance.lean`. The excerpts below describe its construction. Lean is cited on `origin/model-m1c` at `147c5d8b94`, under `kernel/verification/refinement/theory/`.

## 1. Why

The nested proofs need facts about a container that only the step that installed it knows: its field walks and exits, where its auxiliary sorts and their induction-hypothesis slots come from, that the names in its formers' sibling list are its sorts, that the nested count in its former rows is its registry's length, that its field permutation is a stable partition. `Pred` (`Model/Pred.lean:326-334`) keeps rows, roles, readings and decorations, and none of these. The predicate below keeps the installing step itself, so each fact is a lemma about `blockOf` moved along an environment prefix.

## 2. The predicate

```lean
/-- The roles after the inductive step at `P`. -/
abbrev blockRoles (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles (P.E.snoc (.inductive (blockOf P b syn bev))) P.pre.step :=
  P.ρ.snocInd (blockOf P b syn bev) (blockDecor P b syn bev) (blockBind P b syn bev)
    (blockBind_here P b syn bev) (blockBind_inj P b syn bev) (blockBind_fresh P b syn bev)

/-- One recorded inductive step, and the prefix from its result into `P`. -/
structure Installed (P : Pred) {ι : IndSig} (η : Head P.ζ (.inductive ι)) where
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
    Nonempty (Installed P η)
```

`Installed` is a `Type` because `BlockEv` is; `Provenance` is a `Prop`. `Roles.snocInd` is `Model/Inductive/Block.lean:778-785`, `Roles.Extends` is `Model/Reads.lean:278`. The block at `η` is the image of `blockOf P₀ b syn bev` because `ext` is a prefix of environments.

## 3. Where it lives

`Pred` cannot mention itself, so `Provenance` is beside `Pred`, not a field of it, and `Pred`, `RowsDenote` and `RowReadsT` are unchanged. The model's soundness is `Sound k := ∃ P : Pred, P.rows = logical (checkedPrefix k.entries)` (`Model/Step.lean:138-140`), proved by extending a `Pred` along the checked entries. That proof carries `P.Provenance` with `P`:

```lean
theorem provenance_seed : Pred.seed.Provenance
theorem provenance_ext {P P' : Pred} (ext : P.E.as ⟶ P'.E.as) (hρ : Roles.Extends P.ρ P'.ρ ext)
    (hrows : ∀ r ∈ P.rows, r ∈ P'.rows)
    (hnew : ∀ {ι} (η' : Head P'.ζ (.inductive ι)), (∀ η : Head P.ζ (.inductive ι), η.map ext.sigs ≠ η') →
      η'.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P'.pre.sigs).position →
      Nonempty (Installed P' η'))
    (h : P.Provenance) : P'.Provenance
theorem provenance_block (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs) (h : P.Provenance) :
    (extendBlock P hrows ev h).Provenance
```

`extendBlock` passes `hprov : P.Provenance` through `extendBlock_of_supported` to `block_supported` at the canonical evidence. `blockPred` in `Model/Inductive/BlockPred.lean` takes the resulting support proof. The public lemmas `extendBlock_unsafe`, `extendBlock_safe_shape` and `extendBlock_rows` take provenance explicitly ([milestone 1c](../stateful-layer-m1c.md) §1.2). The signatures in `Model/Step.lean` carry the same argument.

```lean
noncomputable def extendPred (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} (hrows : RowsOf before d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) : Pred
theorem extendPred_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} {sp : List Name}
    (hrows : RowsOf before d rs) (ev : CheckEv P d rs) (hprov : P.Provenance) :
    (extendPred P hP hrows ev hprov).rows = P.rows ++ logical [⟨d, rs, true, sp⟩]
theorem extendPred_provenance (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} (hrows : RowsOf before d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) : (extendPred P hP hrows ev hprov).Provenance
```

`extendPred` passes `hprov` to `extendBlock` in the inductive arm and ignores it in the others, so its five equations `extendPred_axiom_unsafe`, `extendPred_def_unsafe`, `extendPred_def_partial`, `extendPred_opaque_unsafe`, `extendPred_mutualDefs` gain the argument and stay `rfl`. `sound_of_inv` keeps its statement; its fold proves `∃ P : Pred, P.rows = logical (k.entries.take i) ∧ P.Provenance`, with `provenance_seed` at `0` and `extendPred_provenance` at the step. `Sound`, `K_sound`, `Checks`, `Inv` and `CheckEv` are unchanged.

*Proof of `extendPred_provenance`.* By cases on `d`. The five flagged arms return `P`. The inductive arm is `provenance_block`. A safe constant (`extendAxiom`, `extendDef`, `extendOpaque`) and the quotient's type (`extendQuot` at `.type`) add one entry that is not an inductive: `provenance_ext` at the prefix `Env.Prefix.step .refl`, with the `Roles.Extends` of `Roles.snocConst` (`Model/Const.lean:112`) or `Roles.snocQuotTy` (`Model/Quot.lean:146`) and the step's `_ζ`, `_E`, `_ρ`, `_rows` equations (`Model/Const.lean:584-700`, `Model/Quot.lean:1628-1658`); every inductive head of the extended signature is the image of one of `P`, so `hnew` is vacuous. The quotient's other three members keep the environment and add a coordinate: `provenance_ext` at `.refl` with the `Roles.Extends` of `Roles.addCoord` (`Model/Quot.lean:222`). These cases are in `Model/Step.lean`: `Installed` mentions `BlockEv`, whose file imports `Model.Const`, so they cannot be stated beside `extendAxiom` or `extendQuot`.

`provenance_ext` composes each recorded `ext` with the step's prefix (`Roles.Extends.trans`, `Model/Inductive/Evidence.lean:118`). For a step that adds a constant or a quotient, `hnew` is vacuous or about a non-inductive head. `provenance_block` uses `provenance_ext` for the old heads and, for `Head.here`, the step itself with `ext` the identity. `Checks` (`Model/Step.lean:60-62`) quantifies the *evidence* over every host of a declaration's cone and is unchanged: provenance is a fact about the one `Pred` being extended.

The model-level `OrientedRuleRhs` in `Model/Reads.lean` is aliased by `Leap.Statement.OrientedRuleRhs`. The provenance corollaries `Provenance.former_extra`, `Provenance.recursor_rules_oriented` and `Provenance.recursor_head_typed` are in `Model/Inductive/RecRules.lean`.

## 4. What is derived from it

Each is a lemma with hypothesis `(i : Installed P η)`, proved by unfolding `blockOf`, `blockSig`, `blockDecor`, `blockBind` at `i.P₀` and mapping along `i.ext`.

```lean
/-- D1: the nested count in a former row of the block is the block's. -/
theorem Installed.nested_count (i : Installed P η) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx} (hk : r.kind = .former np ni cs rec refl nst all res idx)
    {s : Fin ι.nsorts} (hc : P.ρ.coord r.name = some (.ind η s)) : nst = ι.nnested

/-- D2: the names in a former row's sibling list are the block's sorts, in order. -/
theorem Installed.sibling_coords (i : Installed P η) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx} (hk : r.kind = .former np ni cs rec refl nst all res idx)
    {s : Fin ι.nsorts} (hc : P.ρ.coord r.name = some (.ind η s)) :
    ∃ hlen : all.length = ι.nsorts, ∀ j : Fin ι.nsorts, P.ρ.coord (all[j.val]'(hlen ▸ j.isLt)) = some (.ind η j)

/-- D3: the permutation of a primary constructor keeps the order of its ordinary fields. -/
theorem Installed.perm_ord_mono (i : Installed P η) {dec : IndBlockDecor P.E η}
    (hdec : P.ρ.indDecor η = some dec) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (f₁ f₂ : Fin (ι.ctors s c).nfields) (h : f₁.val < f₂.val) :
    ((dec.ctorPerm (.inl s) c).toLean ⟨f₁.val, by dsimp [IndSig.allCtorArity]; omega⟩).val <
      ((dec.ctorPerm (.inl s) c).toLean ⟨f₂.val, by dsimp [IndSig.allCtorArity]; omega⟩).val

/-- D6: every recursor row of an installed block has one rule per constructor in order,
matching `nfields`, constructor coordinate, and `Model.OrientedRuleRhs`. -/
theorem Installed.recursor_rules_oriented (i : Installed P η) {r : Row} (hr : r ∈ P.rows)
    {np ni nm nmin rules kf ind} (hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec) :
    ∃ hlen : rules.length = ι.allNctors idx,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors idx) := c.cast hlen
        rule.nfields = ι.allCtorArity idx c' ∧
        (match hidx : idx with
         | .inl s => P.ρ.coord rule.ctor = some (.ctor η s (c'.cast (by rw [hidx])))
         | .inr a =>
             let aux := (P.E.get η).block.auxSorts a
             P.ρ.coord rule.ctor = some (.ctor aux.head aux.sort
               ((c'.cast (by rw [hidx])).cast aux.nctors_eq.symm))) ∧
        Model.OrientedRuleRhs P.ρ.coord η dec r.params idx c' rule.rhs

/-- D7: every recursor row's public head specification `recrHeadSpecWithPerm` is well typed at the
row's own universe levels `ls` and motive level `l` (flag 2b-6, used by `rowMatchesE_of_pred` with
`Defeq.uniqTy` to relate `RowReadsT`'s `ty₀` to `H.type`). -/
theorem Installed.recursor_head_typed (i : Installed P η) {r : Row} (hr : r ∈ P.rows)
    {np ni nm nmin rules kf ind} (hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec)
    (hps : r.params.length = if dec.onlyProp then ι.nlevels else ι.nlevels + 1) :
    let ls : Fin ι.nlevels → Level r.params.length := fun j =>
      if hop : dec.onlyProp then
        .param ⟨j.val, by have := j.isLt; simp [hop] at hps; omega⟩
      else
        .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hps; omega⟩
    let l : Level r.params.length :=
      if hop : dec.onlyProp then .zero
      else .param ⟨0, by simp [hop] at hps; omega⟩
    let H := recrHeadSpecWithPerm P.E η idx ls l dec
    P.E[.nil] ⊢ H.term : H.type
```

D1 from `BlockLayoutPos` (former rows carry `syn.registry.length`, `Layout.lean:365-367`), `blockSig` (`nnested := syn.registry.length`, `Block.lean:386`) and uniqueness of row names in `P.rows` (`RowsDenote.nodup`). D2 from `blockCoords` (`Block.lean:844-846`) and `Roles.Extends.coord_mono`. D3 because the decoration at a primary constructor is `CtorEv.stablePerm` (`Block.lean:310`, `:750`). D6 from `InstalledPackageT` (`stateful-layer-m1c.md` §1.2, `Generate.lean:309`) at `i.layout`, `GenerateViewsT`/`RestoreViewsT`, `blockBind` + `Roles.Extends.coord_mono` (and container `RowsDenote` mapped along `i.ext` for `.inr a`), `blockDecor` mapped along `i.ext` (matching `publicIhCoreIdx`), `OpenTermH.LvlMapEq` preserving the lambda/application/bound-variable skeleton, and the `HasConst` clause in `InstalledPackageT` fixing `ls = r.params.map ULevel.param` on every occurrence of a recursor name of the package in `rule.rhs`. D7 from `recrHeadSpecWithPerm_term_hasType` (`Model/Inductive/RecSpec.lean:1401`, proved for primary and auxiliary sorts at arbitrary `ι.nnested` from `EnvWF`, `RecAllowed`, and `RowFieldExchange`) at `i.P₀` mapped along `i.ext` via `Defeq.map` and `recrHeadSpecWithPerm_map`.

D4 and D5 are not single statements: they are the definitions of `blockOf` and `blockSig` read at `i.P₀`. The files that use them state what they take:
- D4, an auxiliary sort of the block is the installing step's registry entry: `auxSorts a` has head, sort and levels of `i.bev.entry a` and parameters `primMap ((i.bev.entry a).d q)` (`Block.lean:683-692`), and the slots of an auxiliary constructor are the recursive exits of its expanded constructor (`Block.lean:397-408`). Used in [zero-graph.md](zero-graph.md) and [ctor-valid.md](ctor-valid.md).
- D5, the walks, exits and readings of the installing step: `i.layout` and `i.bev.reads`. An ordinary field's type is the collapse of the reading of its clean exit (`Block.lean:663-667`). Used in [ctor-valid.md](ctor-valid.md).

`Model/Inductive.lean` exports three `Pred.Provenance` wrappers for milestone 5 (`rowMatchesE_of_pred`), eliminating `η.position ≠ seedPos` via `RowReadsT` (`P.ρ.indDecor η = some _`) and `RolesBound` (`P.ρ.indDecor = none` on the seed head):

```lean
/-- Exported wrapper of D1 and D2 for `Model.Inductive`. -/
theorem Provenance.former_extra {P : Pred} (hprov : P.Provenance) {r : Row} (hr : r ∈ P.rows)
    {np ni cs rec refl nst all res idx} (hk : r.kind = .former np ni cs rec refl nst all res idx)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {s : Fin ι.nsorts}
    (hc : P.ρ.coord r.name = some (.ind η s)) :
    nst = ι.nnested ∧
    ∃ hlen : all.length = ι.nsorts,
      ∀ s' : Fin all.length, P.ρ.coord all[s'] = some (.ind η (s'.cast hlen))

/-- Exported wrapper of D6 for `Model.Inductive`. -/
theorem Provenance.recursor_rules_oriented {P : Pred} (hprov : P.Provenance) {r : Row} (hr : r ∈ P.rows)
    {np ni nm nmin rules kf ind} (hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec) :
    ∃ hlen : rules.length = ι.allNctors idx,
      ∀ c : Fin rules.length,
        let rule := rules[c]
        let c' : Fin (ι.allNctors idx) := c.cast hlen
        rule.nfields = ι.allCtorArity idx c' ∧
        (match hidx : idx with
         | .inl s => P.ρ.coord rule.ctor = some (.ctor η s (c'.cast (by rw [hidx])))
         | .inr a =>
             let aux := (P.E.get η).block.auxSorts a
             P.ρ.coord rule.ctor = some (.ctor aux.head aux.sort
               ((c'.cast (by rw [hidx])).cast aux.nctors_eq.symm))) ∧
        Model.OrientedRuleRhs P.ρ.coord η dec r.params idx c' rule.rhs

/-- Exported wrapper of D7 for `Model.Inductive` (flag 2b-6). -/
theorem Provenance.recursor_head_typed {P : Pred} (hprov : P.Provenance) {r : Row} (hr : r ∈ P.rows)
    {np ni nm nmin rules kf ind} (hk : r.kind = .recursor np ni nm nmin rules kf ind)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {idx : ι.SortIdx} {dec : IndBlockDecor P.E η}
    (hc : P.ρ.coord r.name = some (.recr η idx)) (hdec : P.ρ.indDecor η = some dec)
    (hps : r.params.length = if dec.onlyProp then ι.nlevels else ι.nlevels + 1) :
    let ls : Fin ι.nlevels → Level r.params.length := fun j =>
      if hop : dec.onlyProp then
        .param ⟨j.val, by have := j.isLt; simp [hop] at hps; omega⟩
      else
        .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hps; omega⟩
    let l : Level r.params.length :=
      if hop : dec.onlyProp then .zero
      else .param ⟨0, by simp [hop] at hps; omega⟩
    let H := recrHeadSpecWithPerm P.E η idx ls l dec
    P.E[.nil] ⊢ H.term : H.type
```

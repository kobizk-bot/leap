# Milestone 1c, nested support: the primary fields and the states

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). Lean is cited on `origin/model-m1c` at `147c5d8b94`, under `kernel/verification/refinement/theory/Model/Inductive/` unless a path says otherwise. The proof is in `theory/Model/Inductive/PrimaryStates.lean`. The excerpts below describe its construction.

Throughout: `(P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)`, `I := blockOf P b syn bev`, `ι := blockSig P b syn bev`.

## 1. The three primary fields of `NestedSupported₀`

```lean
theorem nested_ordSmall : ∀ s c f, I.LevelOK ((I.ctors s c).ordinary f).level :=
  primary_ord_levelOK P b syn bev
theorem nested_recSmall : ∀ s c f,
    TeleWF P.E I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele :=
  primary_recursive_teleWF_levelOK P b syn bev
theorem nested_recIdxNoHere : ∀ s c f i, ∃ e₀ : Expr P.ζ ι.nlevels
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
    ((I.ctors s c).recursive f).indices i = e₀.map (.step .refl)
```

All three are existing proofs. `primary_ord_levelOK` (`FlatSupport.lean:109`) and `primary_recursive_teleWF_levelOK` (`:147`) hold for every block; `setSmall_of_ev` uses them and its registry hypothesis only for the count of auxiliary sorts. The third is `primaryRecIdxPre` with `primaryRecIdxPre_map_eq` (`Collapse.lean:1259`), as in `setSmall_of_ev` (`FlatSupport.lean:187-194`), and holds because `blockOf` defines a recursive field's indices as `(…).map (.step .refl)` (`Block.lean:674-678`). None uses `hlay`.

## 2. The states

```lean
/-- The state of registry entry `a`: container `(bev.entry a).J` at head `(bev.entry a).η`, sort
`(bev.entry a).sort`, levels `(bev.entry a).us`, parameters `auxParams P b syn bev a`. -/
def nestedStates : Fin syn.registry.length → NestedState P.E I :=
  fun a => NestedState.ofAux (E₀ := P.E) I a

theorem nestedStates_paramsTyping (a : Fin syn.registry.length) : ∀ q,
    DefeqNoRec P.E I (I.params.map (.step .refl))
      ((nestedStates P b syn bev a).params q) ((nestedStates P b syn bev a).params q)
      (((P.E.snoc (.inductive I)).get (.there (nestedStates P b syn bev a).head)).block.paramType
        (nestedStates P b syn bev a).levels (nestedStates P b syn bev a).params q) :=
  auxSort_params_typed P b syn bev a

theorem nestedStates_levelRel (a : Fin syn.registry.length) :
    I.level ≤ Level.imax I.level
      ((P.E.get (nestedStates P b syn bev a).head).block.level{(nestedStates P b syn bev a).levels})

theorem nestedStates_levelOk (a : Fin syn.registry.length) :
    I.LevelOK ((P.E.get (nestedStates P b syn bev a).head).block.level{(nestedStates P b syn bev a).levels})

theorem nestedStates_haux (a : Fin syn.registry.length) :
    StateEqNoRec P.E I (nestedStates P b syn bev a) (NestedState.ofAux I a) :=
  StateEqNoRec.of_eq rfl (nestedStates_paramsTyping P b syn bev a)
```

`auxSort_params_typed` is `StageMaps.lean:329` and is the `params` field of `blockOf_auxSortWF` (`BlockWF.lean:911-920`). The two level facts are `levelRel_of_eval_eq` and `levelOk_of_eval_eq` (`metalean/Metalean/Typing/NestedSupported.lean:1105, 1117`) applied to `(bev.entry a).level_eq : (P.E.get η).block.level{us} = fe.level` (`SessionTheory/Inductive/Evidence.lean:86`), with `I.level = bev.fe.level` by definition of `blockOf` (`Block.lean:660`). They are stated without the hypothesis `0 < nctors` that `NestedStateValid₀` carries, which they do not need.

The table is the registry itself: one state per entry, `auxIdx := id`. No quotient by `StateEqNoRec` is taken; [metalean-rank.md](metalean-rank.md) says why and what `Metalean` asks instead.

```lean
/-- Assembled from the above and the constructor certificates of ctor-valid.md. -/
noncomputable def nestedStateValid₀ (hprov : P.Provenance) (a : Fin syn.registry.length) :
    NestedStateValid₀ (E₀ := P.E) (I := I) (nestedStates P b syn bev) (nestedStates P b syn bev a)
```

Its `ctors` field is `nestedCtorValid` of [ctor-valid.md](ctor-valid.md); the other three fields are the three lemmas above.

# Milestone 1c, nested support: the zero graph without a quotient of the registry

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). This is a change to `Metalean`: `Typing/NestedSupported.lean` and `SetSemantics/Consistency/NestedZero.lean`, cited on `origin/model-m1c` at `147c5d8b94` (the files are those of the proof trunk at `ba76bc9a31`). The declarations and their interpretation are in the two Metalean files above. The example below explains the need for the family-indexed rank.

## 1. Why

In the quotient construction considered here, `NestedZeroGraph` would require pairwise inequivalent states `S` (`injective`) and a rank clause for every state equivalent to a member of a family. So a block's registry would have to be cut down to one entry per `StateEqNoRec` class. Two registry entries of one class can have different exits. In

```lean
def f (α : Sort u) : Sort u := PUnit.{u}
inductive Box1 (α : Sort u) : Sort u | mk (x : α) : Box1 α
inductive Box2 (α β : Sort u) : Sort u | mk (x : α) (y : β) : Box2 α β
inductive Tree (α : Sort u) : Sort u
  | mk1 : Box2 (Box1 (f (Tree α))) (Tree α) → Tree α
  | mk2 : Box2 (Box1 PUnit.{u}) (Tree α) → Tree α
  | mk3 : Box1 (f (Box2 (Box1 (f (Tree α))) (Tree α))) → Tree α
```

the entries `Box2 @ [Box1 (f (Tree α)), Tree α]` and `Box2 @ [Box1 PUnit, Tree α]` have convertible parameters; field 0 of the first is the auxiliary of `Box1 @ [f (Tree α)]` (a child), field 0 of the second is `Box1 PUnit` (no hit, clean). The kernel accepts the block and orders its four groups so that neither the least nor the greatest position over a class is a rank. The model's proof needs one tag per family member, not all equivalent ones, so the registry is used as it is: `S a := NestedState.ofAux I a`, `auxIdx := id`.

## 2. How the model uses the clause

*Read* in `NestedZero.lean`:
- `BOf_subset_YCand` (`:3142-3180`) is a strong induction on `rank k₀` that applies the container's induction principle with motive `R t vis v := ∀ k, StateEqNoRec E₀ I (S k) ((S k₀).fam t) → auxTag S k … v ∈ YCand` (`:3163-3167`) and concludes at `k := k₀` by reflexivity (`:3176`).
- `BOf_prim_case` (`:2500-2640`) uses the certificate of the tag `k`: a child edge needs `rank k' < rank k₀` (`:2573`); a native recursive field takes `k' := Classical.choose (recTarget r_k)` (`:2576`) and applies the container's hypothesis at `k'` (`:2615`).
- `BOf_aux_case` (`:2640-3140`): an edge is backed by a slot, whose conjunct `StateEqNoRec E₀ I (S k') (st₀.fam (ihTarget f))` feeds the container's hypothesis, or decreases the rank (`:2810`, `:2943`).
- `injective` is used once (`:5418`), to identify `Classical.choose (hc.recTarget r_k)` with `auxIdx a'`.
- `Classical.choose (_.recTarget r)` names the tag of a recursive field at `:1105, 1302, 2576, 2907, 4512, 4655, 5231, 5402, 5642`, the first inside a definition. `NestedInductive.lean:1328, 2830` destructure the existential. No other file constructs or consumes `NestedZeroGraph` (*measured*: `git grep`).

## 3. The changed definitions

**`NestedCtorValid`** (`NestedSupported.lean:674-715`): the field `recTarget` is replaced by

```lean
  recTargetIdx : Fin (st.sig.ctors st.sort c).nrecFields → Fin nStates
  recTargetMatch : ∀ r, NestedRecTargetMatches S st c r (recTargetIdx r)
```

with `theorem NestedCtorValid.recTarget (h : NestedCtorValid S st c) (r) : ∃ k', NestedRecTargetMatches S st c r k' := ⟨_, h.recTargetMatch r⟩` kept for `NestedInductive.lean`. At the nine sites of `NestedZero.lean`, `Classical.choose (X.recTarget r)` becomes `X.recTargetIdx r` and `Classical.choose_spec (X.recTarget r)` becomes `X.recTargetMatch r`.

**`NestedOrdEdgeBacked`, `NestedRecEdgeBacked`** (`:850-928`): each gains, after `(st₀ : NestedState E₀ I)`, the parameter `(fam : st₀.sig.SortIdx → Fin nStates)`, and its conjunct `StateEqNoRec E₀ I (S k') (st₀.fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f))` becomes `k' = fam ((st₀.sig.auxCtors a₁ c₁).ihTarget f)`. No other line of either definition changes.

**`NestedIhChild`** (`:934-1005`), recursive branch (`:988-990`): `(∃ a' : Fin ι.nnested, (ι.auxCtors a c).ihTarget f = .inr a' ∧ NestedRecTargetMatches S st c' r (auxIdx a'))` becomes

```lean
    (∃ a' : Fin ι.nnested, (ι.auxCtors a c).ihTarget f = .inr a' ∧
      hc.recTargetIdx (r.cast ((haux a).nrecFields_eq c_k).symm) = auxIdx a')
```

where `hc` and `c_k` are the bindings of `:943-944`. No other line changes.

**`NestedRankAt`**, a new definition before `NestedZeroGraph`, is the rank condition at one state:

```lean
def NestedRankAt {nStates : Nat} (S : Fin nStates → NestedState E₀ I)
    (hvalid : ∀ k, NestedStateValid₀ (E₀ := E₀) (I := I) S (S k))
    (famIdx : (k₀ : Fin nStates) → (S k₀).sig.SortIdx → Fin nStates) (rank : Fin nStates → Nat)
    (hstate : ∀ k₀ t, StateEqNoRec E₀ I (S (famIdx k₀ t)) ((S k₀).fam t)) (k₀ : Fin nStates) : Prop :=
  (∀ (s₁ : Fin (S k₀).sig.nsorts) (c : Fin ((S k₀).sig.nctors s₁)),
     let k := famIdx k₀ (.inl s₁)
     let hSk := hstate k₀ (.inl s₁)
     let c_k : Fin ((S k).sig.nctors (S k).sort) := c.cast hSk.nctors_eq.symm
     let hc := (hvalid k).ctors c_k
     (∀ r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields,
        hc.recTargetIdx r_k =
          famIdx k₀ (((S k₀).sig.ctors s₁ c).recursiveTarget (r_k.cast (hSk.nrecFields_eq c_k)))) ∧
     (∀ fd (his : hc.isChild fd = true) (k' : Fin nStates),
        (hc.ordChild fd his).target = .inr k' → rank k' < rank k₀)) ∧
  (∀ (a₁ : Fin (S k₀).sig.nnested) (c₁ : Fin ((S k₀).sig.auxNctors a₁)),
     let k := famIdx k₀ (.inr a₁)
     let hSk := hstate k₀ (.inr a₁)
     let aux₁ := (E₀.get (S k₀).head).block.auxSorts a₁
     let c' := c₁.cast aux₁.nctors_eq.symm
     let c_k : Fin ((S k).sig.nctors (S k).sort) := c'.cast hSk.nctors_eq.symm
     let hc := (hvalid k).ctors c_k
     (∀ fd (his : hc.isChild fd = true) (k' : Fin nStates)
        (htgt : (hc.ordChild fd his).target = .inr k'),
        NestedOrdEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ hSk (hc.ordChild fd his) k' htgt ∨
        rank k' < rank k₀) ∧
     (∀ r_k : Fin ((S k).sig.ctors (S k).sort c_k).nrecFields,
        NestedRecEdgeBacked S (S k₀) (famIdx k₀) a₁ c₁ (r_k.cast (hSk.nrecFields_eq c_k))
            (hc.recTargetIdx r_k) ∨
        rank (hc.recTargetIdx r_k) < rank k₀))
```

**`NestedZeroGraph`** (`:1009-1066`): `injective` is deleted, `idxTyping` and `ihChild` are unchanged, and `rank` becomes

```lean
  rank : ∃ (famIdx : (k₀ : Fin nStates) → (S k₀).sig.SortIdx → Fin nStates)
      (rank : Fin nStates → Nat)
      (hstate : ∀ k₀ t, StateEqNoRec E₀ I (S (famIdx k₀ t)) ((S k₀).fam t)),
    (∀ k₀, famIdx k₀ (.inl (S k₀).sort) = k₀) ∧
    ∀ k₀ : Fin nStates, NestedRankAt S hvalid famIdx rank hstate k₀
```

The structure is a `Prop`, so the family map is bound inside `rank`; the proof of its state law is bound by name because the casts use it. `Inductive.NestedSupported₀` (`:1070-1086`) is unchanged in text.

## 4. The consumers

- `BOf_subset_YCand`: after `obtain ⟨famIdx, rank, hstate, hself, hrank⟩ := hzeroG.rank`, the motive is `R t vis v := auxTag S (famIdx k₀ t) (fun i => vis (i.cast ((hstate k₀ t).nindices_eq.trans ((S k₀).fam_nindices t)))) v ∈ YCand m S hvalid ls vps X`. The conclusion at `t := .inl (S k₀).sort` is rewritten along `hself k₀`. `auxTag S k` takes `Slots ((S k).sig.nindices (S k).sort)`, so this rewrite moves a dependent argument along an equation of tags; it is the one place of the edit that is not a substitution of names.
- `BOf_prim_case` at `k := famIdx k₀ (.inl s₁)`, `hSk := hstate k₀ (.inl s₁)`: child edges by the second conjunct of the primary clause of `NestedRankAt`; for a native recursive field, its first conjunct identifies `hc.recTargetIdx r_k` with the tag of the container's hypothesis, and `:2603-2614` (the detour through `nestedRecTargetMatches_of_stateEqNoRec`) is deleted.
- `BOf_aux_case` at `k := famIdx k₀ (.inr a₁)`: a backed edge gives `k' = famIdx k₀ (ihTarget f)`, the tag of `hih_a f`; `hstate k₀ (ihTarget f)` supplies the index-count casts the old conjunct supplied. An unbacked edge uses the outer induction as before. The first conjunct of the primary clause has no counterpart here: a native recursive field of the auxiliary's container targets a sort of that container, not of the family.
- `:5401-5418`: `hk'_eq` is the hypothesis from `NestedIhChild`; `hmatch_k'_st`, `hSk'_eq` and the use of `injective` are deleted.
- The positive-level model (`NestedModel.lean`, `NestedInductive.lean`) is untouched apart from `recTarget` being a theorem.

## 5. What the theory supplies

`nStates := syn.registry.length`, `S a := NestedState.ofAux I a`, `auxIdx := id`, `haux a := StateEqNoRec.of_eq rfl (paramsTyping a)`, `rank a := pos (gp.groupOf a)`. `famIdx` and its laws are in [zero-graph.md](zero-graph.md).

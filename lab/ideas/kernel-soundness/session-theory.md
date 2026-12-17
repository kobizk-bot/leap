# Session theorem, theory side: worlds, coupling and settlement arms

**Signed by the Fable reviewer and the Astra reviewer.**

2026-12-04 — The signatures cover the written constructor telescopes, the typed exchanges with positional fields, and the projection-motive invariant indexed by the block decoration.

It is proved against `session-interface.md` and uses its names: slot type `H` with `index : H → Nat`, `Cells H`, `SignatureView H`, `KindView H`, `RowView H`, `DeclView H`, `RecordView H`, `Cut H`, `Placement`, `NamedPlacement`, `atName`, `resolveAt`, `supportAt`, `onCoordinates`. The definitions and per-kind evidence in sections 1 and 2 of the interface are shared by both papers.

## Scope

The theory library imports Metalean only. It defines the world at a cut, the two binding tables every scope reads through, the coupling `CutSem` that the checker's soundness consumes, and proves for each submission kind that a coupled world at a cut and that kind's local evidence give a coupled world at the next cut that realizes the step, keeps the catalogue equation and keeps the axiom ledger. It proves that the kernel's canonical quotient signatures read as, and convert to, the calculus's quotient primitives, which the existing library assumes. It proves the seed case and passes query evidence through. It proves nothing about Rust, cells' provenance, spelling contexts or footprints.

The arm for a safe inductive block, ordinary or nested, is a named statement `BlockArm` here; the inductive milestone delivers it. The native reductions are not carried by the coupling: the refinement derives them at each check from the coupling's row readings and the extraction milestone's native theorem.

Where this page uses a name of the signed statement (`TypedRead`, `ExprDenotes`, `BindingTable`, `RoleCoord`, `IndBlockDecor`, `denoteCoord`, `litC`, `litN`, `BindingsExtend`) it means the pure counterpart over `H` and `Cells H` that the interface defines by moving the definition verbatim under the views. Source lines are those of `kernel/verification/refinement` at `kernel-metatheory` `835d327e5a`: E = `src/LeapRefinement/EndStatement`, IB = `layered/Layered/Check/InductiveBridge.lean`, FR = `layered/Layered/Check/FootprintRestrict.lean`, MO = `layered/Layered/Nbe/Motives.lean`.

## 3. Lemmas ported from the layered library

These are existing proofs whose statements mention only Metalean objects, tables, cell functions and row data. Restate these lemmas over `H`, `Cells H` and `RowView H`. For row lifting and the map-stable projection motive use the decorated constructor clauses of the session interface.

| Pure lemma | Source | Used for |
| --- | --- | --- |
| `TableExt` (structure) | `BindingTableExtends`, IB:7620-7630 | every transport along a step |
| `reads_map` | `exprDenotes_map_env`, IB:8205 with its level lemma just above and the `denoteCoord`/`lit*`/head-spec map lemmas IB:7632-8200 | readings along an environment, table and cell extension |
| `projTeleOK_map` | `exprProjTeleOK_map_env`, IB (next to `exprDenotes_map_env`) | same, for the projection companion |
| `rowReads_lift` | `rowReadsAsC_lift_step`, IB:8393 | old rows after a step |
| `rowReads_new_axiom`, `_new_opaque`, `_new_def`, `_new_quot` | IB:9070, 9105, 9141, 9198 | the new row of an arm |
| `roleCoord_entryIndex_lt`, `roleCoord_entryIndex_map`, `roleCoord_map_step_inj`, `head_position_lt` | FR:534-556 | `coordInj`, `seedPriv` of an extended world |
| `propProjStable_punit`, `propProjStable_snoc_nonInd` | FR:434, 455 with `envMap_step` FR:448 | `CutSem.propProj` at the seed and across non-inductive steps |
| `litC_map`, `litN_map`, `denoteCoord_map` and `reserved_lift` | `litC_map_env`, `litN_map_env`, `denoteCoord_map_env` (IB, before :8205) and the first branch of each case of `reservedBuiltins_lift_step`, IB:8553-8635 | `CutSem.reserved` across a step |
| `TDiagram.Le` lemmas, `RealizesT.mono`, `CatOK` and `LedgerT` monotonicity | `src/LeapRefinement/Session/Diagram.lean:20-110` | old cuts in the extended diagram |

`reserved_lift` is stated on tables: `TableExt B₀ B₁ ext → Reserved W₀ B₀ → (new head is not bound to a reserved spelling) → Reserved W₁ B₁`; its proof is the `.inl` branch of each case of `reservedBuiltins_lift_step` (the literal maps along `ext` by `litC_map`, typing by `Defeq.map`).

## 4. New lemmas

### 4.1 Catalogue and tables

**T1 (`atName_graph`).** If `(rows.map (·.name)).Nodup` then `atName rows n = some o ↔ ∃ r ∈ rows, r.name = n ∧ r.occurrence = o`. Induction on `rows`; at a matching head the tail has no row of that name by `Nodup`.

**T2 (`atName_append`).** If `((rows ++ new).map (·.name)).Nodup` and `atName rows n = some o` then `atName (rows ++ new) n = some o`; and if `r ∈ new` then `atName (rows ++ new) r.name = some r.occurrence`. From T1 applied to both lists.

**T3 (`nameDenotes_mono`).** `CellsLe a b → NameDenotes index a.key i nm → NameDenotes index b.key i nm`. Induction on the derivation; each rule's cell premise moves by the third conjunct of `CellsLe`. Hence `decodeName index a s = some nm → decodeName index b s = some nm`.

**T4′ (`tableExt_cells`).** For one world and one cut, `CellsLe a b → TableExt (W.chk index h a) (W.chk index h b) .refl`, and the same for `pub`: T4's proof with `W₁ := W₀`, the same cut and no added pair (only T3 is used). This is the transport of a reading from the cells it was made in to any later cells; the refinement uses it to bring a row's reading to a check's cells.

**T4″ (`reads_cells_shrink`).** Let `CellsLe a b` and let the tree at `e` lie inside `a`: every node slot reachable from `e` in `b` is occupied in `a`, and every level and name slot those nodes mention is occupied in `a` with all its ancestors. Then `ExprDenotes W.E K (W.chk index h b) b.node b.level ps hnd Ξ φ e X → ExprDenotes W.E K (W.chk index h a) a.node a.level ps hnd Ξ φ e X`, and the same for `pub`. Induction on the derivation: each cell premise at `b` is the cell at `a` (occupied there, and `CellsLe` makes the two equal); `UnivDenotes` likewise on level cells; for `const` and `proj`, the slot's name derivation exists in `a` and by T3 is the one in `b`, so `decodeName` agrees and `resolveAt` gives the same placement. The refinement uses it to bring a check's reading down to the cells before the `declare`.

**T4 (`tableExt_step`).** Let `CutWF index (h.snoc q)`, `BindingsExtendT W₀ W₁ ext added`, `CellsLe a b`. Then `TableExt (W₀.chk index h a) (W₁.chk index (h.snoc q) b) ext` and the same for `pub`. Proof, field by field. `pre_sigs`: unfold `TWorld.pre`; the third conjunct of `BindingsExtendT` rewrites `W₁.aboveSeed`, then `Env.Prefix.trans` is associative on `sigs`. `resolve_mono`: from `onCoordinates W₀.coord (resolveAt …) = some occ` get `decodeName index a s = some nm`, `atName (h.named) nm = some occ` and `W₀.coord occ = some rc`; T3 gives the decode in `b`, T2 gives `atName ((h.snoc q).named) nm = some occ` (`Cut.named` of a `snoc` is an append and names are `Nodup` by `CutWF`), the fourth conjunct of `BindingsExtendT` gives `W₁.coord occ = some (rc.map ext.sigs)`, so `onCoordinates W₁.coord … = some occ`. `coord_mono`: the fourth conjunct. `support_mono`: as `resolve_mono` without the decode. `indDecor_mono`: the last conjunct.

**T5 (`reads_pub_iff_chk`).** `ExprDenotes W.E K (W.pub index h c) nodes levels ps hnd Ξ φ e r ↔ ExprDenotes W.E K (W.chk index h c) nodes levels ps hnd Ξ φ e r`, and likewise `litC`, `litN`, `litL`, `litS` agree on the two tables. Proof: the literals first. `litC E B k us = B.support k >>= B.coord >>= fun rc => denoteCoord E B rc us`; `denoteCoord` reads only `B.indDecor`, equal on both tables, and `(onCoordinates W.coord o).bind W.coord = o.bind W.coord` is the interface's `onCoordinates_bind`; `litN`, `litL`, `litS` follow by their recursions. The iff is two inductions on the derivation. Only three constructors read the table. `const`: premises `B.resolve c = some occ`, `B.coord occ = some rc`; from `pub` to `chk`, `onCoordinates W.coord (some occ) = some occ` because `W.coord occ` is `some`; from `chk` to `pub`, `onCoordinates W.coord o = some occ` forces `o = some occ` by unfolding. `proj`: the same two premises and `indDecor`. `natLit`, `strLit`: the literal equalities. All other constructors pass their premises through the induction hypotheses.

**T6 (`typedRead_pub_iff_chk`).** `TypedRead` on the two tables is equivalent. Its three conjuncts are a reading, a typing judgment that mentions no table, and a universally quantified reading; apply T5 to the first and, in the direction opposite to the implication, to the third.

### 4.2 Extending a world

**T7 (`TWorld.snoc`).** For `W₀ : TWorld`, `entry : Entry W₀.ζ sig`, `occ : Placement`, `rc : RoleCoord (ζ := W₀.ζ.snoc sig)` with `hidx : rc.entryIndex = W₀.ζ.length`, define the world with one more entry, whose new head has no decoration (a decorated inductive head is the inductive milestone's builder, after `extendBindingSnocInd`, FR:758):

```lean
def TWorld.snoc (W₀ : TWorld) (entry : Entry W₀.ζ sig) (occ : Placement)
    (rc : RoleCoord (ζ := W₀.ζ.snoc sig)) (hidx : rc.entryIndex = W₀.ζ.length) : TWorld where
  ζseed := W₀.ζseed
  ζ := W₀.ζ.snoc sig
  seedEnv := W₀.seedEnv
  E := W₀.E.snoc entry
  seedFromPUnit := W₀.seedFromPUnit
  aboveSeed := W₀.aboveSeed.step
  coord o := if o = occ then some rc else (W₀.coord o).map (RoleCoord.map (Env.Prefix.step .refl).sigs)
  indDecor η := match η with
    | .here => none
    | .there η₀ => (W₀.indDecor η₀).map (IndBlockDecor.map (Env.Prefix.step .refl))
  coordInj o₁ o₂ c h₁ h₂ := by
    by_cases ho1 : o₁ = occ <;> by_cases ho2 : o₂ = occ
    · exact ho1.trans ho2.symm
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨c₂, _, hEq⟩ := h₂
      have hlt : c₂.entryIndex < W₀.ζ.length := roleCoord_entryIndex_lt c₂
      have hIdx : c.entryIndex = c₂.entryIndex := by rw [← hEq, roleCoord_entryIndex_map]
      rw [← h₁, hidx] at hIdx; omega
    · simp only [ho1, ho2, ↓reduceIte, Option.some.injEq, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨c₁, _, hEq⟩ := h₁
      have hlt : c₁.entryIndex < W₀.ζ.length := roleCoord_entryIndex_lt c₁
      have hIdx : c.entryIndex = c₁.entryIndex := by rw [← hEq, roleCoord_entryIndex_map]
      rw [← h₂, hidx] at hIdx; omega
    · simp only [ho1, ho2, ↓reduceIte, Option.map_eq_some_iff] at h₁ h₂
      obtain ⟨c₁, hc₁, hEq₁⟩ := h₁
      obtain ⟨c₂, hc₂, hEq₂⟩ := h₂
      have hEq : c₁ = c₂ := roleCoord_map_step_inj (hEq₁.trans hEq₂.symm)
      exact W₀.coordInj o₁ o₂ c₁ hc₁ (hEq ▸ hc₂)
  seedPriv o c h := by
    by_cases ho : o = occ
    · simp only [ho, ↓reduceIte, Option.some.injEq] at h
      rw [← h, hidx]
      have hlt : (Head.here.map W₀.pre.sigs).position < W₀.ζ.length := head_position_lt _
      change W₀.ζ.length ≠ (Head.here.map W₀.pre.sigs).position
      omega
    · simp only [ho, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨c₀, hc₀, rfl⟩ := h
      rw [roleCoord_entryIndex_map]
      exact W₀.seedPriv o c₀ hc₀
```

The two proofs are those of `extendBindingSnocSingle` (FR:646-690) with the table replaced by the world: four cases on whether each placement is `occ`, using `roleCoord_entryIndex_lt`, `roleCoord_entryIndex_map`, `roleCoord_map_step_inj` (FR:534-556), and for the seed `head_position_lt`.

**T8 (`snoc_extends`).** If `W₀.coord occ = none` then `BindingsExtendT W₀ (W₀.snoc entry occ rc hidx) (Env.Prefix.step .refl) [(occ, rc)]`. The first three conjuncts are `rfl`, `HEq.rfl` and `Env.Prefix.trans _ (.step .refl) = (·).step` by unfolding. Old coordinates: `o ≠ occ` because `W₀.coord occ = none`, so the `if` takes the `map` branch. Every new coordinate is the added pair or a mapped old one: case on `o = occ`. The added pair: the hypothesis and `if_pos rfl`. Decorations: `(η.map (.step .refl).sigs) = .there η` by unfolding `Head.map` on a one-step prefix, then the `there` branch.

**T9 (`TWorld.bindRole`).** For `rc : RoleCoord (ζ := W₀.ζ)` with `∀ o, W₀.coord o ≠ some rc` and `rc.entryIndex ≠` the seed position, `W₀.bindRole occ rc` keeps every field and sets `coord o := if o = occ then some rc else W₀.coord o`; proofs are those of `extendBindingRoleOnly` (FR:692-717). If `W₀.coord occ = none` then `BindingsExtendT W₀ (W₀.bindRole occ rc) .refl [(occ, rc)]`, using `RoleCoord.map` and `IndBlockDecor.map` along the identity being the identity.

### 4.3 The coupling across a step

**T10 (`cutSem_step`).** Assume `CutWF index (h.snoc q)`, `EnvWF W₀.E`, `EnvWF W₁.E`, `CatOK index h W₀`, `BindingsExtendT W₀ W₁ ext added`, `CutSem index h W₀`, and:
0. (added placements) `∀ p ∈ added, ∃ r ∈ q.placed index, r.occ = p.1`;
1. (new rows) every `r ∈ q.placed index` with `r.safeRecord = true` has `RowReads (W₁.logical index hE₁ (h.snoc q) r.cells [] .nil) r.row r.occ`;
2. (decorations reflect) `∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ → ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext`;
3. (constructors) every pair of `added` with a `.ctor` coordinate belongs to a row of `q.placed index` of kind `ctor`;
4. (quotient) every pair of `added` with a quotient coordinate belongs to a row of `q.placed index` named by that role's primitive (`` `Quot ``, `` `Quot.mk ``, `` `Quot.lift ``, `` `Quot.ind ``), `∀ η₁ η₂ : Head W₁.ζ .quot, η₁ = η₂`, and `quotEq` holds at `W₁`;
5. (reserved) `∀ c, Reserved W₁ (W₁.chk index (h.snoc q) c)`;
6. (projection motives) `PropProjMotiveOKStable W₁.E W₁.pre W₁.indDecor`.

Then `CutSem index (h.snoc q) W₁`. Proof. Two facts about placements first. (i) A row `r` of `(h.snoc q).rows` whose placement has a coordinate in `W₀` is a row of `h`: `CatOK.dom` of `W₀` puts `r.occ` in `h.safeOccs`, so it is the placement of a row of `h`, and placements of `(h.snoc q).rows` are `Nodup`. (ii) A row of `h` is the placement of no added pair: by 0 an added placement is that of a row of `q.placed`, and placements are `Nodup`; so by the fifth conjunct of `BindingsExtendT` a `W₁` coordinate of a row of `h` is a mapped `W₀` one. `rows`: a row of `(h.snoc q).rows` is in `h.rows` or in `q.placed`. For the second use 1. For the first, `CutSem.rows` of `W₀` at the given `EnvWF W₀.E` gives the reading in `W₀.logical … h r.cells`; `rowReads_lift` with `stepPre := ext`, the table extension T4 at `a = b = r.cells` (`CellsLe` is reflexive), identity cell maps and hypothesis 2 gives it in `W₁.logical … (h.snoc q) r.cells`. `ctorKind`, for a row `r` with `W₁.coord r.occ = some (.ctor η s c)`: by the fifth conjunct the coordinate is a mapped old one or an added pair. If mapped, its preimage is a `.ctor` coordinate of `W₀` at `r.occ` (`RoleCoord.map` preserves the constructor of the coordinate), `r` is a row of `h` by (i), and `CutSem.ctorKind` of `W₀` applies. If added, 3 gives a row of `q.placed` of kind `ctor` with that placement, which is `r` by `Nodup`. `quotName`: the same split with 4. `quotOne`, `quotEq`, `reserved`, `propProj`: 4, 5, 6.

**T10′ (`quotEq_step`).** Assume `CutWF index (h.snoc q)`, `BindingsExtendT W₀ W₁ ext added`, hypothesis 0 of T10 (every added placement is that of a row of `q.placed index`), that the step adds no quotient head (every quotient head of `W₁.ζ` is `ηQ.map ext.sigs`) and that no row of `q.placed index` is named `` `Eq ``. Then `quotEq` at `W₀` and `h` gives `quotEq` at `W₁` and `h.snoc q`. Proof: let `occ` support `` `Eq `` in `W₁.chk index (h.snoc q) c` with `W₁.coord occ = some (.ind η' ⟨0, _⟩)`. By T1 and the name hypothesis `occ` is the placement of a row of `h` named `` `Eq ``. By hypothesis 0 and `Nodup` of placements it is not an added placement, so by the fifth conjunct its `W₁` coordinate is `rc₀.map ext.sigs` with `W₀.coord occ = some rc₀`; hence `occ` supports `` `Eq `` in `W₀.chk index h c`, `rc₀ = .ind ηEq ⟨0, _⟩` for a head `ηEq` of `W₀.ζ` and `η' = ηEq.map ext.sigs`. So the head in the conclusion is `ηEq.map ext.sigs` for the `W₀` head, `quotEq` at `W₀` gives `(W₀.E.get ηQ).eqHead = ηEq`, and `(W₁.E.get (ηQ.map ext.sigs)).eqHead = ((W₀.E.get ηQ).eqHead).map ext.sigs` by `Env.get_map` and the `quot` case of `Entry.map`.

**T11 (`reserved_step`).** Assume `CutWF index (h.snoc q)`, `BindingsExtendT W₀ W₁ ext added`, `CutSem index h W₀`, hypothesis 0 of T10, and that no row of `q.placed index` is named one of `` `Nat ``, `` `Nat.zero ``, `` `Nat.succ ``, `` `Bool ``, `` `Bool.true ``, `` `Bool.false ``, `` `Eq ``. Then hypothesis 5 of T10 holds. The step may add a head (`ext` a one-step prefix) or none (`ext := .refl`, a role-only or flagged step). Proof: fix `c`. For each clause, `(W₁.chk … c).support sp = some occ'` with `sp` one of the seven names. By T1 on `(h.snoc q).named`, `occ'` is the placement of the row named `sp`; that row is not a new one by the name hypothesis, so it is a row of `h`, `supportAt (h.named) … sp = some occ'`, and its `W₀` coordinate is defined because its `W₁` coordinate is and is not an added pair (hypothesis 0 and `Nodup` of placements). So the clause's hypothesis holds for `W₀.chk index h c`, `CutSem.reserved` gives the conclusion there, and `reserved_lift` along T4 moves it to `W₁`. For `eq` the head `ηEq` moves to `ηEq.map ext.sigs` and `(W₁.E.get (ηEq.map ext.sigs)).block = (W₀.E.get ηEq).block.map ext` by `Env.get_map`; `Eq.block` is closed (it mentions no head), so its map is itself.

**T12 (`propProj_step`).** At a noninductive entry use T10's decoration reflection to identify each decorated target inductive head and its decoration as images of the predecessor. Compose the target's seed-preserving environment map with the prefix map (FR:448). Apply the predecessor's decorated motive clause to this composite. Field permutations agree and mapping an expression along a head renaming preserves its local-variable mentions. At a role-only or flagged step the decorated heads and their motives agree directly. At the seed the decoration hypothesis is empty.

In the old-row branch of T10, lift `RowFieldExchange` by mapping both context and substitution typings, both field conversions and the target-index judgments. The inverse variable equations and the IH order are equations of finite indices. Lift the exact written constructor reading by `reads_map` and its telescope by induction on the literal Π prefix. Its terminal conversion maps along the prefix just like the field conversions. The constructor placement gives the same stored root and installation cells on both sides. The chosen representatives keep their local supports under a head renaming, so both implications relating raw use and public-field mention persist.

### 4.4 Catalogue equation and ledger across a step

**T13 (`catOK_step`).** Assume `CatOK index h W₀`, `BindingsExtendT W₀ W₁ ext added`, `CutWF index (h.snoc q)`, and
(a) the placements of `added` are exactly the placements of `q.placed index` when `q.submittedSafe`, and `added = []` otherwise;
(b) every head of `W₁.ζ` is `η.map ext.sigs` for a head of `W₀.ζ`, or is bound by `added` in the sense of `RolesBound`;
(c) decorations reflect: `W₁.indDecor (η.map ext.sigs) = some d₁ → ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext` (T10's hypothesis 2).
Then `CatOK index (h.snoc q) W₁`. Proof. `dom`: `(h.snoc q).safeOccs = h.safeOccs ++` (placements of `q.placed` if safe). `W₁.coord o` is defined iff `W₀.coord o` is (fourth and fifth conjuncts of `BindingsExtendT`) or `o` is added (sixth); rewrite with `CatOK.dom` of `W₀` and (a). `roles`: for a mapped head, `RolesBound W₀` gives occurrences whose coordinates map along `ext` (fourth conjunct); the test `η.position = punitPos` is unchanged because `Head.map` preserves `position` (inside `roleCoord_entryIndex_map`) and `W₁.pre.sigs = W₀.pre.sigs ≫ ext.sigs`; a present decoration by the last conjunct, and the seed's absent decoration by (c): `BindingsExtendT` transports only present decorations, so without (c) a world could decorate the seed. For a new head, (b).

**T14 (`ledger_step`).** Assume `LedgerT index D h hh` with `W₀ := D.world h hh`, `hnew : ¬ D.inDom (h.snoc q)`, `D' := D.extend (h.snoc q) W₁ hh`, `BindingsExtendT W₀ W₁ ext added`. Write `new` for the list `(h.snoc q).safeAxioms` adds to `h.safeAxioms`: the rows of `q.placed index` of kind `axiomRow` when `q.submittedSafe`, each with `intro := h` and `cells := q.after`, and `[]` otherwise. Assume:
(a) for every `a ∈ new` there are `η₁ : Head W₁.ζ (.const .axiom a.row.params.length)`, `hnd` and `A₀` with `W₁.coord a.occ = some (.const .axiom a.row.params.length η₁)`, `ExprDenotes W₀.E .all (W₀.pub index h a.cells) a.cells.node a.cells.level a.row.params hnd .nil (fun _ => none) a.row.ty A₀` and `(W₁.E.get η₁).constType = A₀.map ext.sigs`;
(b) every head `η` of `W₁.ζ` of a signature `.const .axiom nl` is `η₀.map ext.sigs` for a head `η₀` of `W₀.ζ`, or there is `a ∈ new` with `a.row.params.length = nl` and `W₁.coord a.occ = some (.const .axiom nl η)`.
Then `LedgerT index D' (h.snoc q) (D.extend_self _ _ _)`. Proof. By `hnew`, `D'.world (h.snoc q) = W₁`, and `D'` keeps `D`'s worlds at every cut of `D` (`extend_le`), in particular `D'.world h = W₀`. `(h.snoc q).safeAxioms = h.safeAxioms ++ new`. Forward, old entry `a`: from the hypothesis take `hhI`, `preI`, `η`, `hnd`, `A₀`; answer with `preI ≫ ext`, `η.map ext.sigs`; the coordinate by the fourth conjunct; the reading is unchanged (it is in the introduction world, kept by `D'`); `(W₁.E.get (η.map ext.sigs)).constType = ((W₀.E.get η).constType).map ext.sigs` by `Env.get_map` and `Entry.constType_map`, then the hypothesis and functoriality of `Expr.map`. Forward, new entry `a`: (a), with the introduction cut `h` (in `D'` by `extend_le`), `preI := ext` and the world `W₀`. Backward: by (b) a head of `W₁.ζ` of axiom signature is mapped (use the old backward clause and the fourth conjunct) or is the head of a new entry, which answers. At the arms (b) is a case split on a head of `W₀.ζ.snoc sig`: `there η` is mapped, `here` has the new entry's signature; at a role-only or flagged step every head is mapped and `new = []`.

### 4.5 Canonical quotient signatures

The existing library never proves that the kernel's canonical quotient signature converts to the calculus's primitive type; every lemma takes it as a premise. These four lemmas prove it. Notation: `Π x : T, B` is `.forallE T B`; variables are de Bruijn levels as in `ExprDenotes.bound` (a `bound i` under `n` binders reads `var (n - 1 - i)`); `rel α := Π _ : α, Π _ : α, sort 0`, which is `Quot.relType α` unfolded; `f · a` is `.app f a`; for a head specification `S`, `S° := S.term.wkClosed`.

**Q1 (`reads_det`).** If `RawAt index c e r` (so the cell tree at `e` has no projection, literal, λ, let or free node), then any two readings `ExprDenotes E K B c.node c.level ps hnd Ξ φ e X` and `… e X'` have `X = X'`. Induction on `r` with inversion of both derivations at each cell: `bound` and `sort` are determined by the cell (`UnivDenotes` is a function of the level cell tree: `RawUnivDenotes` is deterministic and `u = ⟦r⟧`); `const` by functionality of `B.resolve`, `B.coord` and `denoteCoord`, and by `Forall₂`-determinism of the level arguments; `app` and `pi` by the induction hypotheses (for `pi` the second reading's telescope is `Ξ.snocVar` of the same domain by the first hypothesis). Consequently a reading that is typed is a `TypedRead`: its third conjunct is `Defeq.refl` at that type.

**Q2 (`saturate`).** For a head specification `S` with `E[S.tele] ⊢ ok` and `E[S.tele] ⊢ S.body : S.ret`, a context `Γ` with `E[Γ] ⊢ ok` and arguments `xs` typed against `S.tele` in `Γ`: `E[Γ] ⊢ S°.apps xs ≡ S.body.subst xs : S.ret.subst xs`. This is `HeadSpec.term_saturate_defeq` (`Metalean/Checker/Value/PartialHead.lean:206`, which takes `hE : EnvWF E` and `E[Γ] ⊢ ok` explicitly) with the typing of the application from `HeadSpec.term_hasType` (:197) and one `Defeq.appDF` per argument. For the three quotient specifications the two premises are `quotHeadSpec_wf` (:1015); for `Eq`'s former they are `indHeadSpec_wf` (:728).

**Q3 (`quotSig_reads`).** Let `hE : EnvWF W.E`, `B` a table of `W`, `c` cells, and the first conjunct of `QuotEvidence` for `(sig, kq)` at `c` with slots `quot mk eq u v z`. Write `pu := Level.param 0`, `pv := Level.param 1` (the positions of the record's universe parameters), and for the table: `Q := (quotHeadSpec W.E ηQ .type [pu])`, `M := (quotHeadSpec W.E ηQ .mk [pu])`, `Eqs := indHeadSpec W.E ηEq ⟨0, _⟩ ![pv]`. Assume the bindings the kind mentions: for `kq ≠ .type`, `B.resolve quot = some oQ` and `B.coord oQ = some (.quotTy ηQ)`; for `.ind` also `B.resolve mk = some oM`, `B.coord oM = some (.quotMk ηQ)`; for `.lift` also `B.resolve eq = some oE`, `B.coord oE = some (.ind ηEq ⟨0, _⟩)`. Then `sig.ty` reads, with `hnd` from the evidence (`[pu]`, or `[pu, pv]` with `pu ≠ pv`), as `A kq`:
- `.type`: `Π α : sort pu, Π r : rel (var 0), sort pu`.
- `.mk`: `Π α : sort pu, Π r : rel (var 0), Π a : var 0, Q° · var 0 · var 1`.
- `.ind`: `Π α : sort pu, Π r : rel (var 0), Π β : (Π q : Q° · var 0 · var 1, sort 0), Π h : (Π a : var 0, var 2 · (M° · var 0 · var 1 · var 3)), Π q : Q° · var 0 · var 1, var 2 · var 4`.
- `.lift`: `Π α : sort pu, Π r : rel (var 0), Π β : sort pv, Π f : (Π _ : var 0, var 2), Π h : (Π a : var 0, Π b : var 0, Π _ : var 1 · var 4 · var 5, Eqs° · var 2 · (var 3 · var 4) · (var 3 · var 5)), Π q : Q° · var 0 · var 1, var 2`.

Proof: unfold `quotSigRaw` for the kind and invert `RawAt` to obtain every cell; build the `ExprDenotes` derivation bottom-up with one constructor per cell. A `bound i` under `n` binders gives `var (n - 1 - i)`; the displayed variables are exactly these (for example in `.lift` the cell `bound 4` under seven binders is `var 2`, the motive). A `sort u` reads `sort pu` by `UnivDenotes` at the cell `level (index u) = param pu` and the position of `pu` in `sig.params`; `sort z` reads `sort 0`. A `const quot [u]` reads `(denoteCoord W.E B (.quotTy ηQ) [pu]).wkClosed`, which is `Q°` by unfolding `denoteCoord`; likewise `M°` and `Eqs°`. `ProjTeleOK` holds by its `bound`, `sort`, `const` constructors and the congruence ones (MO:385ff): the tree has no projection.

**Q4 (`quotSig_converts`).** Under Q3's hypotheses with `E := W.E` for the member kinds, and for `.lift` also `(W.E.get ηEq).block = Eq.block` and `(W.E.get ηQ).eqHead = ηEq`: there is `Hspec` with `quotHeadSpec W.E ηQ kq levels = some Hspec` (`levels := [pu]` or `[pu, pv]`), a level `u₀` with `W.E[.nil] ⊢ A kq : .sort u₀`, and `W.E[.nil] ⊢ A kq ≡ Hspec.type typ`. For `.type`, with `E' := W.E.snoc (.quot ηEq)` and `(W.E.get ηEq).block = Eq.block`: `quotHeadSpec E' .here .type [pu] = some Hspec`, `(A .type).map (.step .refl).sigs = Hspec.type` syntactically, `W.E[.nil] ⊢ A .type : .sort u₀` and the same in `E'`.

Proof. `Hspec` is the value of `quotHeadSpec` at a list of the right length, by `rfl` (PartialHead.lean:969-1012). `Hspec.type = Hspec.tele.pi Hspec.ret`; unfold `Ctx.pi` on the literal telescope.
- `.type`: `A .type` contains no head, so its map is itself, and `Hspec.type` unfolds to the same term (`simp [HeadSpec.type, Quot.relType, Ctx.pi]`, as in the fixed-cells instance `layered/Layered/Check/EntryPointsSoundness.lean:12665-12682`). Typing: `sortDF` for `sort pu`, `Quot.relType_congr` (used at :12687) for `rel (var 0)` in the context `[sort pu]`, then `forallEDF` twice; `u₀` is the level those rules produce.
- `.mk`: `Hspec.type = Π α : sort pu, Π r : rel (var 0), Π a : var 0, .quot ηQ pu (var 0) (var 1)`. In the context `Γ₃ := [sort pu, rel (var 0), var 0]`, Q2 for `Q` with arguments `(var 0, var 1)` gives `Q° · var 0 · var 1 ≡ .quot ηQ pu (var 0) (var 1) : sort pu` (the body of the `.type` specification at these arguments; the arguments are typed against its telescope `[sort pu, rel (var 0)]` by the variable rule). Three `forallEDF` with reflexive domains close it.
- `.ind`: `Hspec.tele = [sort pu, rel (var 0), Quot.motiveType ηQ pu (var 0) (var 1), Quot.minorType ηQ pu (var 0) (var 1) (var 2), .quot ηQ pu (var 0) (var 1)]`, `ret = var 2 · var 4`. Three sites. (i) In `[α, r]`: Q2 for `Q` at `(var 0, var 1)`, giving the motive's domain; `forallEDF` gives `Π q : Q° · var 0 · var 1, sort 0 ≡ Quot.motiveType …` (unfold `Quot.motiveType`). (ii) In `[α, r, β, a]` (with `β` at either of the two convertible types, by context conversion along (i)): Q2 for `M` at `(var 0, var 1, var 3)` gives `M° · var 0 · var 1 · var 3 ≡ .quotMk ηQ pu (var 0) (var 1) (var 3)` at the type `.quot ηQ pu (var 0) (var 1)`; `appDF` with the reflexive `var 2` and `forallEDF` give the minor's type `≡ Quot.minorType …`. (iii) In `[α, r, β, h]`: Q2 for `Q` again for the major's domain. Then five `forallEDF` from the inside out; each body is compared in the context extended by the left domain, and the hypotheses about the right-hand context are transported by `Defeq` context conversion along the already proved domain conversions.
- `.lift`: `Hspec.tele = [sort pu, rel (var 0), sort pv, Π _ : var 0, var 2, Quot.compatType (W.E.get ηQ).eqHead pv (var 0) (var 1) (var 2) (var 3), .quot ηQ pu (var 0) (var 1)]`, `ret = var 2`. Two sites. (i) In `[α, r, β, f, a, b, _ : r a b]`: Q2 for `Eqs` at `(var 2, var 3 · var 4, var 3 · var 5)` gives `Eqs° · … ≡ .ind ηEq ⟨0, _⟩ ![pv] …` at `sort 0`, the body of `Eq`'s former at these arguments, read off `Eq.block` by the block equality; rewriting `(W.E.get ηQ).eqHead = ηEq` and unfolding `Quot.compatType` makes this the innermost body of the compatibility type, and three `forallEDF` give the fifth domain. (ii) In `[α, r, β, f, h]`: Q2 for `Q` at `(var 0, var 1)` for the major's domain. Then six `forallEDF`.
In each member case `W.E[.nil] ⊢ Hspec.type : .sort u₀` for some `u₀` follows from `quotHeadSpec_wf` (a well-formed telescope with a typed return gives a typed Π; the return's own sort from `Defeq` inversion of `body : ret`), and `A kq : .sort u₀` from the conversion (both sides of a `Defeq` at a sort are typed at it). Universe instances: for `ls` of the record's arity, `quotHeadSpec E η kq (levels.map (·{ls})) = (Hspec.instL ls)` by cases on the kind, `HeadSpec.type_instL` (PartialHead.lean:191) and `Defeq.instLevel` turn the conversion into `(Hspec.instL ls).type ≡ (A kq){ls}`, which, read right to left by `symm`, is the premise `hHeadTy` of `rowReads_new_quot` at every `ls`.

### 4.6 The arms

Each arm is `ArmGoal index fullInd D h q hh` from `hD : ∀ h' hh', CutOKT index fullInd D h' hh'`, `hSall : ∀ h' hh', CutSem index h' (D.world h' hh')`, `hwf : CutWF index (h.snoc q)`, `hnew : ¬ D.inDom (h.snoc q)`, the record's kind and its evidence. Write `hS := hSall h hh`; the constant, flagged and quotient arms use only `hS`, `EnvWF` and `CatOK` of `W₀` from `hD h hh`, and the block arm takes `hSall`. The dispatch is that of `StepT`. Its last case (a record marked safe whose submission is a mutual block, an unsafe axiom or opaque, or a definition that is not safe) does not arise: `hwf` gives `RecordShape index q` by inversion, which is `False` there, so that case is closed before any arm is chosen. Write `W₀ := D.world h hh`, `occ := ⟨q.epoch, q.eventIdx, 0⟩`, and from `RecordShape` the single row `r` with `q.rows = [(sig.name, r)]`, `r.params = sig.params`, `r.ty = sig.ty`, name `nm`.

**T15 (`occ_fresh`).** `W₀.coord occ = none`. By `CatOK.dom`, a defined coordinate puts `occ` in `h.safeOccs`, so `occ` is the placement of a row of `h`; but `occ` is also the placement of the row of `q.placed` (index 0), contradicting the `Nodup` of placements in `CutWF index (h.snoc q)`.

**T16 (`arm_const`).** For a safe axiom (`kind := .axiom`, `val := none`), safe definition (`.def`, `some d.value`), theorem (`.opaque`, `some value`, `isThm := true`), safe opaque (`.opaque`, `some value`), given `ConstEvidence index h q sig val isThm` and `ConstNameOK index q sig`.
1. Apply the evidence to `W₀` with `EnvWF` and `CatOK` from `hD h hh` and `hS`: get `hnd`, `A`, `u`, the typed read of `sig.ty`, its `ProjTeleOK`, and for a body `v'` with its typed read and `ProjTeleOK`.
2. `W₀.E[.nil] ⊢ A : .sort u` is the second conjunct of the typed read at the empty telescope: `LocalTele.nil.toCtx = .nil` and `LocalTele.nil.letSubst = Fin.elim0` (E/Syntax.lean:113-121), and substituting a closed term along the empty substitution is the identity. Likewise `W₀.E[.nil] ⊢ v' : A`.
3. Choose `entry`: `.axiom A`, `.def A v'` or `.opaque A`. `EntryWF W₀.E entry` by `EntryWF.axiom` (premise `A typ`, from `⟨u, _⟩`), `EntryWF.def` (`A typ`, `v' : A`), `EntryWF.opaque` (`v' : A`, `A typ`) (`Metalean/Typing/Env/Defs.lean:20-36`), so `EnvWF (W₀.E.snoc entry)` by `EnvWF.snoc` (:46-51).
4. `W₁ := W₀.snoc entry occ (.const kind sig.params.length .here) rfl` (T7; `Head.here.position = W₀.ζ.length` by `rfl`). `BindingsExtendT` by T8 and T15.
5. `StepConst index h q sig val isThm kind W₀ W₁`: the witnesses of 1 to 3, `hζ := rfl`, `HEq.rfl`, `ext := .step .refl`, and 4. `RealizesT` at the new cut: `RealizesT.mono` of `hD h hh` along `extend_le`, and the step.
6. `CatOK`: T13 with (a) from `RecordShape` (one row, placement `occ`), (b) by cases on a head of `W₀.ζ.snoc _`: `here` is bound by the added pair, `there η` is `η.map (.step .refl).sigs`, and (c) by the `there` branch of `TWorld.snoc`'s `indDecor`.
7. `LedgerT`: T14 with `hnew`, and (b) by cases on the head. `new` is the one axiom row for an axiom record and `[]` for the other kinds. For an axiom, (a)'s coordinate is T8's added pair with `η₁ := .here`, and the reading of `r.ty = sig.ty` in `q.after`: T5 turns the typed read's first conjunct into a `chk` reading at `q.before`, `reads_map` along the identity environment map and the table extension `TableExt (W₀.chk index h q.before) (W₀.chk index h q.after) .refl` (T4's proof with `W₁ := W₀`, `added := []`, `CellsLe q.before q.after` from `CutWF`) moves it to `q.after`, T5 back to `pub`; `(W₁.E.get .here).constType = A.map (.step .refl).sigs` by unfolding `Env.get`, `Entry.constType`, `Entry.map`. For the other kinds the new head has signature `.const .def _` or `.const .opaque _`, so every axiom head is mapped.
8. `CutSem`: T10, with `EnvWF` and `CatOK` of `W₀` from `hD h hh` and hypothesis 0 because the one added placement is `occ`, the row's. Hypothesis 1: the new row's reading in `W₁.logical … (h.snoc q) q.after`. From 7's `chk` reading of `r.ty` at `q.after` in `W₀`, `reads_map` and `projTeleOK_map` along `.step .refl` with T4 (at `a = b = q.after`) give `ExprDenotes (W₀.E.snoc entry) .all (W₁.chk …) … r.ty (A.map (.step .refl).sigs)` and its companion; typing by `Defeq.map`. Then `rowReads_new_axiom`, `rowReads_new_opaque` or `rowReads_new_def` with `hco` from T8's added pair and the kind from `RecordShape` (for `.def` also the body's reading, moved the same way). Hypothesis 2: the `there` branch of `TWorld.snoc`'s `indDecor`, inverted. Hypotheses 3 and 4: the added coordinate is a `.const`; `W₁.ζ` has the quotient heads of `W₀.ζ` mapped, and `Head.map` along one step is injective; `quotEq` by T10′ (`ConstNameOK` excludes `` `Eq ``). Hypothesis 5: T11 with `ConstNameOK` (the row's name is `nm`, the name `sig.name` denotes in `q.before` and, by T3, in `q.after`). Hypothesis 6: T12.

**T17 (`arm_flagged`).** For `q.submittedSafe = false`. `W₁ := W₀`. `StepFlagged`: `rfl`, `HEq.rfl`, `ext := .refl`, and `BindingsExtendT W₀ W₀ .refl []` (maps along the identity are the identity). `CatOK`: `(h.snoc q).safeOccs = h.safeOccs` because `q.placed` rows have `safeRecord = false`; roles unchanged. `LedgerT`: `safeAxioms` unchanged, T14 with `ext := .refl` and `new = []`. A flagged record is any record with `submittedSafe = false`, whatever its submission (a flagged mutual block included); a record marked safe never reaches this arm, and a safe mutual block reaches no arm (`RecordShape`, above). `CutSem`: T10 with `added = []` and no safe new row; old rows lift along T4 (the public and checker tables at the new cut resolve the new names too, but `rowReads_lift` needs only `resolve_mono`); `quotEq` by T10′ when no flagged row is named `` `Eq `` and otherwise directly: a flagged row has no coordinate, so the placement in `quotEq`'s hypothesis, which has one, is still a row of `h`; `reserved`: a supported reserved spelling with a coordinate is a row of `h` (the new rows have no coordinate by `CatOK.dom`), so `reserved_lift` along the identity applies as in T11.

**T18 (`arm_quot_type`).** Given `QuotEvidence index h q sig .type`.
1. From its second conjunct and `CatOK.dom`, the `Eq` row's placement `occEq` has a coordinate `rc` in `W₀`; `(W₀.chk index h q.before).support `Eq = some occEq` by T1 and `` `Eq ∈ fixedSpellings `` (E/Syntax.lean:308-320). `CutSem.reserved.eq` gives `ηEq` with `rc = .ind ηEq ⟨0, _⟩` and `(W₀.E.get ηEq).block = Eq.block`. This is the head the name `Eq` is bound to, as the signed arm requires (E/Realizes.lean:1555-1560), not any head with that block.
2. Q3 at `W₀`, `B := W₀.pub index h q.before`, `c := q.before` (no bindings needed) gives the reading `A .type` and its `ProjTeleOK`; Q4 gives `Hspec`, the typing in `W₀.E` and in `E' := W₀.E.snoc (.quot ηEq)`, and the syntactic equality, hence the conversion by `Defeq.refl`. Q1 makes the reading a `TypedRead`.
3. `EntryWF W₀.E (.quot ηEq)` by `EntryWF.quot` from the block equality; `EnvWF` by `EnvWF.snoc`.
4. No quotient head exists in `W₀.ζ`: if `η` did, `CatOK.roles` binds an occurrence to `.quotTy η`, `CatOK.dom` makes it the placement of a row of `h`, `CutSem.quotName` names that row `` `Quot ``, and the new row is also named `` `Quot `` (`RecordShape`), contradicting the `Nodup` of names in `CutWF index (h.snoc q)`.
5. `W₁ := W₀.snoc (.quot ηEq) occ (.quotTy .here) rfl`; `BindingsExtendT` by T8, T15. `StepQuotType`: the witnesses of 1 and 2. `CatOK` by T13, `LedgerT` by T14 (every axiom head is mapped) as in T16.
6. `CutSem` by T10, with `EnvWF` and `CatOK` of `W₀` from `hD h hh` and hypothesis 0 from the one added placement `occ`. The new row by `rowReads_new_quot` with tag `"type"`, `η := .here`, `rc := .quotTy .here`, the reading of `r.ty = sig.ty` moved to `q.after` and to `W₁` as in T16.8, and `hHeadTy` from Q4's last sentence. Hypothesis 4: the added `.quotTy` coordinate belongs to the row named `` `Quot ``; the only quotient head of `W₁.ζ` is `here`, by 4. `quotEq` at `W₁`: its only quotient head is `here`, `(W₁.E.get .here).eqHead = ηEq.map (.step .refl).sigs` by unfolding, and a placement supporting `` `Eq `` in `W₁` with coordinate `.ind η' ⟨0, _⟩` is `occEq` (T1; the new row is not named `` `Eq ``), whose `W₁` coordinate is the mapped one, so `η' = ηEq.map (.step .refl).sigs` by injectivity of `RoleCoord.ind`. Hypothesis 5 by T11 (`` `Quot `` is not one of the seven names). Hypothesis 6 by T12.

**T19 (`arm_quot_member`).** Given `QuotEvidence index h q sig kq` with `kq ∈ {.mk, .lift, .ind}`.
1. The `Quot` row of `h` has a coordinate in `W₀` (`CatOK.dom`); `CutSem.rows` gives its `RowReads`, whose last clause (MO:808-811) at tag `"type"` gives `ηQ` with coordinate `.quotTy ηQ`. For an eliminator the `Quot.mk` row likewise has coordinate `.quotMk η'`, and `η' = ηQ` by `CutSem.quotOne`. For `.lift`, the `Eq` row's coordinate is `.ind ηEq ⟨0, _⟩` with `(W₀.E.get ηEq).block = Eq.block` by `CutSem.reserved.eq`, and `(W₀.E.get ηQ).eqHead = ηEq` by `CutSem.quotEq`. The slots `quot`, `mk`, `eq` of the evidence denote these names in `q.before`, so `(W₀.pub index h q.before).resolve` sends them to these rows' placements (T1 through `resolveAt`).
2. Q3 and Q4 at `W₀`, `B := W₀.pub index h q.before`, `c := q.before`: the reading `A kq`, its typing, `Hspec` and `W₀.E[.nil] ⊢ A kq ≡ Hspec.type typ`; Q1 makes it a `TypedRead`.
3. The new role `rcNew` (`.quotMk ηQ`, `.quotLift ηQ` or `.quotInd ηQ`) is bound to no occurrence in `W₀`: if `W₀.coord o = some rcNew`, then by `CatOK.dom` `o` is the placement of a row of `h`, `CutSem.quotName` names that row `quotName kq`, and the new row has that name too (`RecordShape`), contradicting the `Nodup` of names in `CutWF index (h.snoc q)`.
4. `W₁ := W₀.bindRole occ rcNew` (T9; the seed condition because `ηQ.position` is not the `PUnit` position: `W₀.seedPriv` at the `Quot` row's coordinate, which has the same `entryIndex`). `StepQuotMember` with `W₁.ζ = W₀.ζ` by `rfl`, `ext := .refl`.
5. `CatOK` by T13 ((b): no new head; (c): decorations unchanged). `LedgerT` by T14 with `ext := .refl`, `new = []`. `CutSem` by T10 with hypothesis 0 from the one added placement `occ`. Hypothesis 1: the new row by `rowReads_new_quot` with the tag of `kq` and `hHeadTy` from Q4. Hypothesis 2: decorations unchanged. Hypothesis 3: the added coordinate is a quotient role. Hypothesis 4: the added role belongs to the new row, named `quotName kq` by `RecordShape`; `quotOne` is about the unchanged `W₁.ζ = W₀.ζ`; `quotEq` is not an unchanged statement, because its hypothesis reads the support of `` `Eq `` at the new cut: it is `quotEq_step` (T10′), whose hypotheses hold since the step adds no head and the new row is named `` `Quot.mk ``, `` `Quot.lift `` or `` `Quot.ind ``, not `` `Eq ``. Hypothesis 5: `reserved_step` (T11) with `ext := .refl`, the new row's name not being one of the seven. Hypothesis 6: the environment is unchanged (T12).

**T20 (`arm_block`).** `BlockArm index fullInd h q` applied to `D`, `hh`, `hD`, the coupling at every cut `hSall` (the block arm's statement quantifies over a diagram coupled at all its cuts, not only at `h`) and `hnew`.

Every arm takes `¬ D.inDom (h.snoc q)`: an arm builds the world of a cut the diagram does not hold. When the composition meets a cut the theory diagram already holds, it reuses that world and invokes no arm; that case analysis, and the relation between the signed diagram and the theory diagram, are the refinement plan's signed-side assembly.

### 4.7 Seed and queries

**T21 (`seed`).** `seedT` is the diagram with domain the fresh cuts and world `freshT` (`punitEnv`, both prefixes `refl`, `coord` and `indDecor` constantly `none`). `CutOKT index fullInd seedT (.fresh i) _`: `RealizesT` by `rfl`; `EnvWF` is `punitEnv_wf`; `CatOK.dom` both sides empty; `CatOK.roles`: the only head of `punitSigs` is the `PUnit` block at the seed position with no decoration (the proof of `cutOK_fresh`, `src/LeapRefinement/Session/Fresh.lean:33ff`, ported); `LedgerT`: no axiom rows and no axiom head. `CutSem index (.fresh i) freshT`: no rows; `quotOne` and `quotEq` vacuous (`punitSigs` has no quotient head); every `Reserved` clause vacuous because `support` is `none` on the empty row list; `propProj` is `propProjStable_punit`.

**T22 (`query`).** `QueryEvidence index h obs` applied to `D.world h hh` with `EnvWF`, `CatOK` from `CutOKT` and `CutSem` gives `QueryPostT index h (D.world h hh) obs`. One line.

### 4.8 The theorem the refinement composes with

```lean
theorem session_arms (fullInd : Bool) :
    (∀ i, CutOKT index fullInd seedT (.fresh i) ⟨i, rfl⟩ ∧ CutSem index (.fresh i) freshT) ∧
    (∀ (D : TDiagram H) (h : Cut H) (q : RecordView H) (hh : D.inDom h),
      (∀ h' hh', CutOKT index fullInd D h' hh') → (∀ h' hh', CutSem index h' (D.world h' hh')) →
      CutWF index (h.snoc q) → ¬ D.inDom (h.snoc q) → RecordEvidence index fullInd h q →
      ArmGoal index fullInd D h q hh) ∧
    (∀ (D : TDiagram H) (h : Cut H) (hh : D.inDom h) obs,
      CutOKT index fullInd D h hh → CutSem index h (D.world h hh) → QueryEvidence index h obs →
      QueryPostT index h (D.world h hh) obs)
```

`RecordEvidence index fullInd h q` is, by the dispatch of `StepT`: `True` for a flagged record; `ConstEvidence ∧ ConstNameOK` for a safe axiom, definition, theorem or opaque; `QuotEvidence` for a quotient; `BlockArm` for a safe block; and `True` in the remaining case of the dispatch, which `CutWF index (h.snoc q)` excludes (`RecordShape`, section 4.6).

**T23 (`allSem_extend`).** If `∀ h' hh', CutSem index h' (D.world h' hh')`, `¬ D.inDom k` and `CutSem index k W`, then `∀ h' hh', CutSem index h' ((D.extend k W hcl).world h' hh')`: `extend`'s world at `h'` is `D`'s when `D.inDom h'` and `W` otherwise, and in the second case `h' = k`. The same holds for `CutOKT` by the monotonicity lemmas along `extend_le`.

The refinement keeps a theory diagram next to the signed one and instantiates the session skeleton's coupling and cursor as: there is a theory diagram whose every cut satisfies `CutOKT` and `CutSem`, and every signed cut the composition has inserted is realized from the theory world at its view. Neither statement depends on the prefix, so the twelve coupling-step fields and `openSettle`, `closeSettle` do not touch it; the five settle fields are the arms (or a reuse), `init` is the seed, the three query fields are T22.

## 5. What this plan needs from the refinement plan

1. `CutWF index (view h)` for every cut of a reachable prefix (settled cuts, queued extensions at a settling call, frames), including the freshness of a queued record's placements.
2. The evidence of section 2.1 for every record settled by a returned call and every successful query. `QuotEvidence` is syntactic and comes from `quotient_package_entry_sound`. `ConstEvidence` and `QueryEvidence` are each derived from the run of the call that checked it and `agrees_of_ready`: a coupled world and the check's physical readiness give the layered `WorldAgreesC` for the check's physical world. That is where spelling contexts, footprints, `RowReads` at the check's cells (`rowReads_lift` along T4 from the row's cells), the conversion of the reserved clauses back to the `g`-form and the native clause live.
3. The bridge: the signed world of a cut is the pullback of the theory world; signed `StepDeclCore`, `CatalogueEq`, `AxiomLedger`, `QueryPost` follow from `StepT` plus the removed shape conjuncts, `CatOK` plus the computed tables, `LedgerT`, `QueryPostT`.
4. `ConstNameOK` from `builtins::validate`: an accepted declaration with a reserved inductive or constructor name has kind `Inductive` or `Constructor`, and one with a quotient name has kind `Quot` (`kernel/src/builtins.rs:68-116` at the pin).

## 6. String literals

The coupling has no string clause and the theory library no string lemma; a string literal cell is read by `ExprDenotes` like any other cell. An engine types a string literal only after its own schema test has succeeded: both string typing rules of the engine's judgment take the physical schema predicate as a premise (`Derives.stringFullSchema`, `layered/Layered/Nbe/Judgments.lean:496-497`, and `Derives.stringIO`, :494-495, which gains it), and their soundness reads the ten rows of the schema through the row readings of `WorldAgreesC.declSound` (`sound_stringFullSchema`, `layered/Layered/Nbe/Sound/BuiltinAndConvRules.lean:572ff`). The clause of `WorldAgreesC.reservedBuiltins` about `String.ofList` (MO:906-910) has no consumer left and is deleted, so `agrees_of_ready` has nothing to supply for strings. The fallback rule that checked a literal's constructor form over a non-canonical package (`Derives.stringFull`, :501-508) is deleted with the engine code it described. This rests on the kernel change that makes `Engine::string_type` require the schema in both modes and refuse otherwise (refinement plan).

## 7. Dependencies and open points

- Inductive milestone: `BlockArm` for every safe block record, including the `Reserved` clauses `nat`, `zero`, `succ`, `bool`, `eq` when the reserved blocks settle (the exact `Eq.block` is that arm's choice of block).
- Extraction milestone: the native theorem used inside `agrees_of_ready`.
- Kernel change: `Engine::string_type` requires the string schema in both modes and has no fallback, on which section 6 rests.
- Settled with the co-reviewer and fixed in the interface: `Cut.named` lists plain rows and the record's `submittedSafe` is kept beside them (the theory uses `safeRecord`); the composition runs on theory diagrams by inclusion of visited cuts, with no injectivity of the view on cuts (refinement plan, "Signed diagram and pure diagram"); `ConstNameOK` excludes the eleven names the coupling's clauses mention.

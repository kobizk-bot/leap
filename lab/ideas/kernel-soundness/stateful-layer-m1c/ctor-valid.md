# Milestone 1c, nested support: container constructor validity (N4 and N5′)

Part of [section 5 of the milestone 1c plan](../stateful-layer-m1c.md). The proof is in `theory/Model/Inductive/CtorValid.lean` and `CtorValidProof.lean`. The excerpts below describe its construction. Lean is cited on `origin/model-m1c` at `147c5d8b94`, under `kernel/verification/refinement/theory/` and `kernel/verification/metalean/`.

Fix `P : Pred`, `hprov : P.Provenance` ([provenance.md](provenance.md)), `b : BlockDecl`, `syn : BlockSyn b`, `rs : List Row`, `hlay : BlockLayoutPos P.rows b syn rs`, `bev : BlockEv P b syn`. Set:
- `I := blockOf P b syn bev`, `ι := blockSig P b syn bev`, `p := b.types.length`, `r := syn.registry.length`,
- `S (a : Fin r) : NestedState P.E I := NestedState.ofAux I a`.

Fix an auxiliary entry `a : Fin r`, `st := S a`, `e := bev.entry a`, and a container constructor `c : Fin (e.J.nctors e.sort)`. Write `c_aux : Fin (ctorsOfT syn.outss (p + a.val)) := c.cast (bev.dims_aux_ctors a)`, `perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c`, and `nOrd := (e.J.ctors e.sort c).nfields`. Since `EntryReadsT` binds `P.ρ.coord (syn.registry[a].key.containerOcc) = some (.ind e.η e.sort)`, `P.ρ.seedPriv` gives `auxEntry_not_seed a : e.η.position ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map P.pre.sigs).position`; `hprov` then supplies `inst : Installed P e.η` (`P₀, b_K, syn_K, rs_K, bev_K, ext`).

This file constructs `nestedCtorValid` (`NestedCtorValid S st c`, with the data field `recTargetIdx` of [metalean-rank.md](metalean-rank.md)) and records the exact key identity tying `recTargetIdx` to `famIdx`.

## 1. Ordinary child predicate (`auxIsChild`) and prefix alignment

```lean
/-- Written field index of positional ordinary field `fd`. -/
def wr (a : Fin r) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Fin (syn.fields (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a))).length :=
  (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean
    ⟨fd.val, by dsimp [IndSig.allCtorArity]; omega⟩).cast
    ((bev.dims_aux_nf a c).symm.trans (bev.dims_ctor _ _))

/-- Written field index of positional native recursive field `f`. -/
def wrRec (a : Fin r) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    Fin (syn.fields (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a))).length :=
  (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toLean
    ⟨((bev.entry a).J.ctors (bev.entry a).sort c).nfields + f.val,
      by dsimp [IndSig.allCtorArity]; omega⟩).cast
    ((bev.dims_aux_nf a c).symm.trans (bev.dims_ctor _ _))

/-- An ordinary positional field `f` of container constructor `(a, c)` is a child iff the
block's expanded field walk at its written position `wr a c f` exited recursively. -/
def auxIsChild (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) : Bool :=
  match syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) (wr a c f) with
  | .ordinary => false
  | .recursive _ _ => true
```

By provenance fact D3 ([provenance.md](provenance.md)), `perm` is monotone on ordinary positional fields (`f₁ < f₂ → perm.toLean f₁ < perm.toLean f₂`). Therefore:
1. For any `k ≤ nOrd`, the free IDs `ordIds_b k` of ordinary fields `0..k-1` in `syn.fields (Fin.natAdd p a) c_aux` appear in the exact same order as `ordIds_K k` in `K`'s public constructor `rc.type` (opened at `P_K ++ fields_K`).
2. For any `f : Fin nOrd` and any earlier ordinary field `f' < f` with `auxIsChild … f' = true`, its written position `g' := perm.toLean f'` satisfies `g' < g := perm.toLean f` and `syn.exits … g' = .recursive _ _`, so its free ID lies in `recIdsBeforeT (syn.fields …) (syn.exits …) g.val`. Hence `Indep_I` on any term scoped in `syn.P ++ ordIds_b f ++ args` directly implies `Expr.avoidsVar (childAvoidMask (auxIsChild …) f.val _ _)`.

Define the `defAuxEnv` lift of the ordinary prefix context `st.ctorOrdCtx c k hk`:

```lean
/-- `st.ctorOrdCtx c k hk` lifted to `defAuxEnv` (via `pubEnv`). -/
def defAuxOrdCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields) :
    Ctx (defAuxSigs P b syn) syn.universes.length 0 (bev.fe.np + k) :=
  let e := bev.entry a
  let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
  let Δ_K := (((P.E.get e.η).block.ctors e.sort c).ordinaryTeleAux k hk)
  (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us})).map
    (pubToDefAux P b syn bev).sigs

theorem defAuxOrdCtx_to_ctorOrdCtx :
    primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev (defAuxOrdCtx P b syn bev a c k hk)) =
      (NestedState.ofAux (blockOf P b syn bev) a).ctorOrdCtx c k hk

/-- Purely syntactic prerequisite (proved before §2 from §3.1's `SpecOrigin` + `PartialRepl`,
using zero `defAuxEnv` typing or `ordCtx` reflection): every native recursive field `r_f` of
container constructor `(a, c)` exits recursively in the block's expanded walk at `wrRec a c r_f`.
Therefore every written field `g' < ev.nf` with `ev.exit g' = .ordinary` (every non-parameter slot
of `ordCtx P ev`) is `wr a c f'` for a unique non-child ordinary field `f' : Fin nOrd`. -/
theorem aux_recField_isRec
    (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields)
    (inst : Installed P (bev.entry a).η) :
    ∃ (k' : Fin syn.registry.length) (idx_b : List OpenTerm),
      syn.exits (Fin.natAdd p a) c_aux (wrRec a c r_f) = .recursive (.inr k') idx_b ∧
      auxRecTargetKeyMatch P b syn bev a c r_f inst (syn.registry[k']).key
```

Write `ev := bev.ctor (Fin.natAdd p a) c_aux`. For each `k ≤ nOrd`, let `ordCut k hk : Nat := if h : k < nOrd then (wr a c ⟨k, h⟩).val else ev.nf` (`ordCut k hk ≤ ev.nf`). By `aux_recField_isRec` and D3 (`perm_ord_mono`), every written field strictly between `ordCut k _` and `ordCut (k + 1) _` (and every written field `< ordCut 0 _`) is a native recursive field of `K` with `ev.exit = .recursive`, so `ordCtx P ev (ordCut k hk) _` (`Model/Inductive/Collapse.lean:497`) consists of `bev.fe.params` followed by the collapsed `P.E`-types of `{ f' < k | auxIsChild P b syn bev a c f' = false }` in exact order. Define the order-preserving injection into `defAuxOrdCtx a c k hk`:

```lean
/-- Monotone renaming `ordCtx P ev (ordCut k hk) _ ↪ defAuxOrdCtx a c k hk` mapping each
parameter `q` to `q` and each non-child ordinary slot `i` to `np + f'` where
`wr a c f' = (ev.ordBefore (ordCut k hk))[i]`. Misses every child slot (`auxIsChild f' = true`). -/
def nonChildBefore (k : Nat) (hk : k ≤ nOrd) : List (Fin k) :=
  (List.finRange k).filter fun f' => !auxIsChild P b syn bev a c (f'.castLE hk)

/-- The ordinary-exit written fields before the cut are the non-child ordinary fields before `k`,
in order (`aux_recField_isRec`, `ExitReadsT`, D3). -/
theorem ordBefore_ordCut (k : Nat) (hk : k ≤ nOrd) :
    ((bev.ctor (Fin.natAdd p a) c_aux).ordBefore (ordCut k hk)).map (·.val) =
      (nonChildBefore k hk).map fun f' => (wr a c (f'.castLE hk)).val

def ordToDefAuxRen (k : Nat) (hk : k ≤ nOrd) :
    Ren (bev.fe.np + ((bev.ctor (Fin.natAdd p a) c_aux).ordBefore (ordCut k hk)).length)
      (bev.fe.np + k) := fun v =>
  if h : v.val < bev.fe.np then ⟨v.val, by omega⟩
  else ⟨bev.fe.np + ((nonChildBefore k hk)[v.val - bev.fe.np]'(by
      have := congrArg List.length (ordBefore_ordCut k hk); simp at this; omega)).val, by omega⟩

/-- At the written position of a native recursive field the ordinary-only context is the one at an
ordinary cut: between two ordinary fields only native recursive fields are written. -/
theorem ordBefore_wrRec (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    ∃ (k : Nat) (hk : k ≤ nOrd),
      (bev.ctor (Fin.natAdd p a) c_aux).ordBefore (wrRec a c r_f).val =
        (bev.ctor (Fin.natAdd p a) c_aux).ordBefore (ordCut k hk)

/-- `ordToDefAuxRen` misses every position marked `true` by `childAvoidMask` (so
`Expr.avoidsVar_rename` gives `avoidsVar = true` / `TeleAvoidsChild` in one line). -/
theorem ordToDefAuxRen_avoids (k : Nat) (hk : k ≤ nOrd) (j : Nat)
    (v : Var (bev.fe.np + ((bev.ctor (Fin.natAdd p a) c_aux).ordBefore (ordCut k hk)).length + j)) :
    childAvoidMask (ι := ι) (auxIsChild P b syn bev a c) k j hk
      ((ordToDefAuxRen k hk).liftN j v) = false

/-- `defAuxEnv`-level typing of `ordToDefAuxRen` (proved jointly by induction on `k ≤ nOrd` with
`aux_ordNonChild_defAux` below): at `k = 0`, `ev.ordBefore (ordCut 0 _) = []` by
`aux_recField_isRec` so `ordCtx` is `bev.fe.params`; at `k → k + 1`, if `auxIsChild k = true`
then `ordCtx` is unchanged and `SubstWF` weakens across the new binder (`substWF_wk_right`),
while if `auxIsChild k = false` then `aux_ordNonChild_defAux` equates the new binder of
`defAuxOrdCtx (k + 1)` in `defAuxEnv` to the collapsed `ordCtx` binder renamed by
`ordToDefAuxRen k`. -/
theorem ordCtx_ren_wf (k : Nat) (hk : k ≤ nOrd) :
    (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c k hk] ⊢
      (fun v => .var (ordToDefAuxRen k hk v)) ⊣
        (ordCtx P (bev.ctor (Fin.natAdd p a) c_aux) (ordCut k hk) _).map
          (baseToDefAux P b syn bev).sigs
```

## 2. N4: Ordinary fields (`ordNonChild`, `ordChild`) and return indices (`targetNoHere`)

Fix an ordinary positional field `f : Fin nOrd` with written position `g := perm.toLean ⟨f.val, _⟩`.

### 2.1 Specializing `K`'s ordinary walk into `defAuxOrdCtx`

From `inst : Installed P e.η` (D5 of [provenance.md](provenance.md)) and [partial-replacement.md](partial-replacement.md) §4 (for `K.nnested > 0`), `K`'s public constructor field `kField_g` has a walk `W_K` (length `m`, via `ExposeStepT P₀.rows` and `peel` with `K`'s gadgets) to `(args_K, tail_K)` where `t_ord := bindRaw false args_K tail_K` satisfies:
- `t_ord.ClosedAt 0` and `ScopedT (P_K ++ ordIds_K f) t_ord`,
- `Reads P.E .all P.ρ kLevels hndK (LocalTele.ofCtx (ordPrefixTele P.E e.η e.sort c f.val)) (localMapT (P_K ++ ordIds_K f) _) t_ord_term ty_ord` (obtained by `reads_collapse_gen` at `P₀`, `ReadsTheory.lean:2533`, then `Reads.map ext`),
- `P.E[ordPrefixTele P.E e.η e.sort c f.val] ⊢ ty_ord ≡ (((P.E.get e.η).block.ctors e.sort c).ordinary f).type typ`.

Let `θ` send `P_K[q] ↦ some (dexprOpenAt syn.P (syn.registry[a].key.abstractedParams[q]))` and `fl` send each container field/binder free ID to the corresponding entry field/binder free ID (fixing `ordIds_K f ↦ ordIds_b f`). Set `spec := specOpen kLevels (syn.registry[a].key.rawLevels.map ULevel.ofRaw) θ fl` ([exposure.md](exposure.md) §4).

Let `specCtor_a := (syn.registry[a]).specializedCtorBodies[c.val]'(by ...)` be the registry's specialized constructor body (built with `DExpr.copyLevels` / `univCopy` + `DExpr.instTerms`), let `specDom_g` be its `g`-th `Π` domain (`DExpr.piDomainAt specCtor_a g.val = some specDom_g`), and set `s_0 := openAtDepth 0 (fieldIds_b.take g.val) (openAtDepth g.val (syn.P.map Prod.fst) (dexprToOpen specDom_g))` — the exact opened field that `ReplaceBodyAt` transforms into `b_0 := (syn.fields (Fin.natAdd p a) c_aux)[g.cast (bev.dims_aux_nf a c)].2`.

```lean
/-- Specialized start and exit terms of container field `g`:
`s_0` (from `specializedCtorBodies`) is `OpenTermH.LvlMapEq` to `spec kField_g` (using `ULevel.subst`)
and `PartialRepl`-related to the entry's written field `b_0`; `t_spec := spec t_ord` reads in
`defAuxOrdCtx` as `st.substParams (ordinary f).type`. -/
theorem aux_ord_spec_setup :
    let b_0 := (syn.fields (Fin.natAdd p a) c_aux)[g.cast (bev.dims_aux_nf a c)].2
    let t_spec := spec t_ord
    OpenTermH.LvlMapEq (spec kField_g) s_0 ∧
    PartialRepl syn.P (syn.universes.map .param) syn.registry s_0 b_0 ∧
    ScopedT (syn.P.map Prod.fst ++ ordIds_b f) t_spec ∧
    ∃ ty_spec,
      Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
        syn.universes bev.universes_nodup (LocalTele.ofCtx (defAuxOrdCtx P b syn bev a c f.val f.isLt.le))
        (localMapT (syn.P.map Prod.fst ++ ordIds_b f) _) (t_spec.close bev.priv) ty_spec ∧
      TypeEqNoRec P.E I (st.ctorOrdCtx c f.val f.isLt.le)
        (st.substParams (((P.E.get e.η).block.ctors e.sort c).ordinary f).type)
        (primMap P b syn bev (unfoldDefAux P b syn bev ty_spec))
```

*(Proof: `DExpr.piDomainAt` commutes with `DExpr.copyLevels` and `DExpr.instTerms` (yielding `specDom_g` directly from `inst.syn.seeds[e.sort][c]`'s `g`-th domain); `specOpen_lvlMapEq_copyLevels_instTerms` ([exposure.md](exposure.md) §4) gives `OpenTermH.LvlMapEq (spec kField_g) s_0`; `PartialRepl.of_replaceBodyAt` ([partial-replacement.md](partial-replacement.md) §2, with `hcat` from `ContainerCatalogueT`) on `specCtor_a → syn.outss[p + a][c]` gives `PartialRepl s_0 b_0`; `specOpen_reads` gives the reading `ty_spec` in `defAuxOrdCtx`; `TypeEqR.substitution_congr` (`NestedSupported.lean:625`) + `defAuxOrdCtx_to_ctorOrdCtx` gives the `TypeEqNoRec`.)*

### 2.2 Comparing `K`'s walk against the entry's walk (Subcase A and Subcase B / early stop)

Fix `f : Fin nOrd` with `g := wr a c f` (`g.val = ordCut f.val f.isLt.le`), assuming the inductive hypothesis `ordCtx_ren_wf f.val f.isLt.le` (and hence `ordToDefAuxRen f.val f.isLt.le` well-typed into `defAuxOrdCtx a c f.val f.isLt.le`).

Lift `W_K` (specialized by `specOpen_exposeStepCanon`, `specOpen_peel`, and the unconditional transitive `specOpen_unannotates` + `unannotatesT_total` into a canonical walk `spec kField_g → … → (args_s, tail_s)` of length `m` where each peeled domain `A` of `W_K` has `spec A` and `spec A'` both `UnannotatesT`-related to a common `A''` and hence `TypeEq`-equal in `defAuxEnv` via `reads_unannotates`, then transported across `OpenTermH.LvlMapEq (spec kField_g) s_0` via `exposeStepCanon_lvlMapEq`, `unannotatesT_lvlMapEq`, and `lvlMapEq_peel` into `s_0 → … → (args_s0, tail_s0)` with `OpenTermH.LvlMapEq tail_s tail_s0` and `List.Forall₂ OpenTermH.LvlMapEq args_s args_s0`; note `s_0`, `args_s0`, `tail_s0` all have `LevelsIn syn.universes`, so `reads_lvlMapEq_exists` gives them the exact same `defAuxEnv` readings as `args_s`, `tail_s`) and lift the entry's walk `W_b` (`FieldWalkAtT` from `BlockLayoutPos`, `b_0 → (args_b, tail_b)` with exit `exit_b`) via `exposeStepT_to_canon` ([exposure.md](exposure.md) §1).

Because `ExposeStepCanon` is deterministic (`exposeStepCanon_det`), `.pi` is never an `ExposeStepCanon` redex (`exposeStepCanon_not_pi`), and `PartialRepl.step_expose_fwd` matches every `ExposeStepCanon` step of `s_0` on `b_0`, induction on `m` yields an exact dichotomy:

- **Subcase A (`W_b` reaches or passes step `m`):**
  `args_b = args_b1 ++ args_b2` (`args_b1.length = args_s0.length`), with:
  1. For each `i < args_s0.length`, `args_b1[i].2` is `Avoid_I ∧ Indep_I`, and `PartialRepl` + `reads_unannotates` (using `specOpen_unannotates` + `unannotatesT_total` on `K`'s side) + `PartialRepl.reads_exists` in `defAuxEnv` equate `args_s0[i].2` and `args_b1[i].2` (`TypeEq` over `defAuxOrdCtx ++ args_b1.take i`, even if `K`'s gadget lists differ from `syn`'s!).
  2. At step `m`, `b_m` satisfies `OpenTermH.LvlMapEq b_m_canon b_m` and `PartialRepl syn.P (syn.universes.map .param) syn.registry tail_s0 b_m_canon`.
  3. By `PartialRepl.scoped`, `b_m_canon` is `ScopedT (syn.P ++ ordIds_b f ++ args_b1.map Prod.fst)` (**zero** recursive locals from `recIdsBeforeT`!).
  4. By `PartialRepl.reads_exists` in `defAuxEnv`, `b_m_canon` reads as `e_bm` in `defAuxOrdCtx ++ args_b1` with `TypeEq` to `tail_s0`'s (hence `tail_s`'s) reading.
  5. Running the tail walk `b_m → (args_b2, tail_b)` via `reads_exposeStepCanon` + `reads_unannotates` in `defAuxEnv` over `defAuxOrdCtx ++ args_b1` reaches `(args_b_canon, tail_b_canon)` (`LvlMapEq` to `(args_b, tail_b)`) with `TypeEq` in `defAuxEnv[defAuxOrdCtx f]` to `st.substParams (ordinary f).type`:
     - **`exit_b = .ordinary` (`auxIsChild … f = false`):** `ev.exit g = .ordinary O _` supplies the collapsed `P.E`-reading `e₀ := collapseExpr P ev g.val _ O` of `t_b := OpenTermH.bindRaw false args_b tail_b` in `ordCtx P ev g.val _` (`reads_collapse_gen`, `FieldExchange.lean:2198-2215`); the reading it collapses is the one `ExitReadsT` gives for an ordinary exit, of this same tree, as `O` (`Model/Inductive/Evidence.lean:448-460`), and `ExitReadsT` also makes `syn.exits` and `ev.exit` agree in kind, which turns `auxIsChild … f = false` into the hypothesis `hO` of `aux_ordNonChild_defAux`. Bridging `t_b_canon` to `t_b` by `reads_lvlMapEq_exists` and applying `defAux_reads_meet` (`ordToDefAuxRen f.val _`, `ordCtx_ren_wf f.val _`) equates `t_b`'s `defAuxEnv`-reading to `(e₀.rename (ordToDefAuxRen f.val _)).map pre` in `defAuxEnv[defAuxOrdCtx f]`, proving `aux_ordNonChild_defAux` (which advances `ordCtx_ren_wf` to `f + 1`), and `defAux_to_noRec` + `Expr.avoidsVar_rename` (`ordToDefAuxRen_avoids`) give `aux_ordNonChild`.
     - **`exit_b = .recursive tgt indices` (`auxIsChild … f = true`):** `ev.exit g = .recursive …` already collapses `args_b` to `tele_col : Ctx P.ζ` (over `ordCtx P ev g.val _`) and each `indices[i]` to `idx_col i : Expr P.ζ` (over `ordCtx P ev g.val _ ++ tele_col`) via `reads_collapse_gen`. Applying `defAux_reads_meet` iteratively along `args_b` (extending `ordToDefAuxRen f.val _` by `Ren.liftN` at each binder) and to each `indices[i]` equates `args_b` and `indices` in `defAuxEnv` to `tele := tele_col.rename (ordToDefAuxRen f.val _)` and `indices₀ i := (idx_col i).rename ((ordToDefAuxRen f.val _).liftN arity)`. `Expr.avoidsVar_rename` (`ordToDefAuxRen_avoids`) gives `TeleAvoidsChild`, and `defAux_to_noRec` maps `famAxHead (.inl s')` / `defAuxHead k'` directly to `NestedTarget.sortExpr S f.val arity tgt indices₀` (by `famIndTerm_apps_defeqNoRec` and `restoreTerm` β-reduction), giving `NestedPosField.conv` with `pf.target = tgt` (matching `syn.exits … (wr a c f)`).

- **Subcase B (`W_b` stops strictly early at step `j < m`, at `b_j` with `FieldWalkT.done`):**
  1. `exit_b = .recursive` is impossible at `j < m`: at `j < m`, `K`'s step is either `expose` (`s_j` and `b_j` have head `.lam`, `.letE`, or a `.definition` in `P.rows`) or `peel` (`b_j = .pi _ _`), none of which can have spine head `.name (b.types[s'])` (fresh) or `.priv k'`.
  2. Therefore `exit_b = .ordinary` (`auxIsChild … f = false`), so `args_b` (length `j`) and `b_j` are `Avoid_I ∧ Indep_I`.
  3. Since `b_j` has no `.priv` and `PartialRepl s_j b_j_canon` holds (with `LvlMapEq b_j_canon b_j`), `PartialRepl.eq_of_no_priv` gives `s_j = b_j_canon` literally!
  4. Running `W_K`'s remaining `m - j` canonical steps on `b_j_canon = s_j` inside `defAuxEnv[defAuxOrdCtx f ++ args_b]` (using `reads_exposeStepCanon`, `specOpen_unannotates` + `unannotatesT_total` + `reads_unannotates`, and `reads_lvlMapEq_exists`) equates `t_b := OpenTermH.bindRaw false args_b b_j` directly to `t_spec` (hence to `st.substParams (ordinary f).type`) in `defAuxEnv[defAuxOrdCtx f]`.
  5. Because `t_b` is `ev`'s own `.ordinary` exit tree at `g`, `ev.exit g = .ordinary O _` already supplies its collapsed `P.E`-reading `e₀ := collapseExpr P ev g.val _ O` in `ordCtx P ev g.val _` (`reads_collapse_gen`). Applying `defAux_reads_meet` (`ordToDefAuxRen f.val _`, `ordCtx_ren_wf f.val _`) yields `aux_ordNonChild_defAux` (advancing `ordCtx_ren_wf` to `f + 1`), and `defAux_to_noRec` + `Expr.avoidsVar_rename` give `aux_ordNonChild`.

### 2.3 Universe bound for ordinary children (`pi_tele_levels_noRec`, `aux_ordChild_teleSmall`) and exact ordinary-field theorems

```lean
/-- Iterated `DefeqR.forallE_ty_inv` (`Inversion.lean:455`, polymorphic in `K`, used at `.noRec`)
paired with `Defeq.uniqTy` and `TypeEq.sort_inj` in `E' := E₀.snoc (.inductive I)` (which satisfies
`EnvWF E'` by `block_wf`): every binder of `Δ` is `.noRec`-typed at a level `v` bounded by `u`
wherever `bLvl` is nonzero. -/
theorem pi_tele_levels_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE' : EnvWF (E₀.snoc (.inductive I))) {a : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 a}
    (hΓ : (E₀.snoc (.inductive I))[Γ] ⊢ ok) :
    ∀ {b : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels a b)
      {B : Expr (ζ₀.snoc (.inductive ι)) ι.nlevels b} {u bLvl : Level ι.nlevels},
      DefeqNoRec E₀ I Γ (Δ.pi B) (Δ.pi B) (.sort u) →
      ((E₀.snoc (.inductive I))[Γ ++ Δ] ⊢ B : .sort bLvl) →
      TeleWFNoRec E₀ I (fun v => ∀ ν, bLvl.eval ν ≠ 0 → v.eval ν ≤ u.eval ν) Γ Δ

theorem aux_ordChild_teleSmall
    (f : Fin nOrd) (his : auxIsChild P b syn bev a c f = true)
    (arity : Nat)
    (tele : Ctx P.ζ ι.nlevels (ι.nparams + f.val) (ι.nparams + f.val + arity))
    (target : Sum (Fin ι.nsorts) (Fin r))
    (indices : Fin (NestedTarget.nindices S target) → Expr P.ζ ι.nlevels (ι.nparams + f.val + arity))
    (hconv : TypeEqNoRec P.E I (st.ctorOrdCtx c f.val f.isLt.le)
      (st.substParams (((P.E.get e.η).block.ctors e.sort c).ordinary f).type)
      (Ctx.pi (NestedTarget.sortExpr S f.val arity target indices)
        (tele.map (.step .refl)))) :
    NestedTarget.isLive S target →
    TeleWFNoRec P.E I I.LevelOK (st.ctorOrdCtx c f.val f.isLt.le) (tele.map (.step .refl))

/-- The written position of ordinary field `f` as a field of the evidence (`bev.dims_ctor`, as `gc` in
`ExitReadsT`). -/
def evPos (f : Fin nOrd) : Fin (bev.ctor (Fin.natAdd p a) c_aux).nf :=
  ⟨(wr a c f).val, by rw [bev.dims_ctor]; exact (wr a c f).isLt⟩

/-- `defAuxEnv`-level ordinary non-child field conversion (proved jointly with `ordCtx_ren_wf` by
induction on `f.val`, equating `defAuxOrdCtx`'s field `f` type to `ev`'s collapsed `ordCtx`
binder renamed by `ordToDefAuxRen`). -/
theorem aux_ordNonChild_defAux (f : Fin nOrd) (his : auxIsChild P b syn bev a c f = false)
    (hO : ∃ O hO, (bev.ctor (Fin.natAdd p a) c_aux).exit (evPos f) = .ordinary O hO) :
    let e₀ := collapseExpr P (bev.ctor (Fin.natAdd p a) c_aux) (evPos f).val (evPos f).isLt.le hO.choose
    let ty_defAux :=
      ((((((P.E.get e.η).block.ctors e.sort c).ordinary f).type.map
        (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).subst (Subst.liftN e.d f.val)).map
        (pubToDefAux P b syn bev).sigs
    (defAuxEnv P b syn bev)[defAuxOrdCtx P b syn bev a c f.val (Nat.le_of_lt f.isLt)] ⊢
      ty_defAux ≡ (e₀.rename (ordToDefAuxRen f.val (Nat.le_of_lt f.isLt))).map
        (baseToDefAux P b syn bev).sigs typ

/-- Ordinary non-child field witness (immediate corollary of `aux_ordNonChild_defAux` via
`defAux_to_noRec` and `Expr.avoidsVar_rename` on `ordToDefAuxRen_avoids`). -/
theorem aux_ordNonChild (f : Fin nOrd) (his : auxIsChild P b syn bev a c f = false) :
    ∃ ty₀ : Expr P.ζ ι.nlevels (ι.nparams + f.val),
      TypeEqNoRec P.E I (st.ctorOrdCtx c f.val (Nat.le_of_lt f.isLt))
        (st.substParams (((P.E.get e.η).block.ctors e.sort c).ordinary f).type)
        (ty₀.map (.step .refl)) ∧
      ty₀.avoidsVar (childAvoidMask (ι := ι) (auxIsChild P b syn bev a c) f.val 0 (Nat.le_of_lt f.isLt))

/-- Ordinary child field witness (Subcase A with `exit_b = .recursive tgt idx`), pinning
`pf.target` to the recursive exit of `syn.exits` at written position `wr a c f`. -/
theorem aux_ordChild (f : Fin nOrd) (his : auxIsChild P b syn bev a c f = true) :
    ∃ pf : NestedPosField (E₀ := P.E) (I := I) S st c (auxIsChild P b syn bev a c) f,
      (∀ (s' : Fin p) idx,
        syn.exits (Fin.natAdd p a) c_aux (wr a c f) = .recursive (.inl s') idx →
        pf.target = .inl s') ∧
      (∀ (a' : Fin r) idx,
        syn.exits (Fin.natAdd p a) c_aux (wr a c f) = .recursive (.inr a') idx →
        pf.target = .inr a')
```

*Proof of `aux_ordChild_teleSmall`:*
- By `EntryEv.level_eq`, `(P.E.get e.η).block.level{e.us} = I.level`.
- If `(P.E.get e.η).block.level = .zero`, then `I.level = .zero` and `Inductive.levelOK_of_zero` discharges `I.LevelOK` for every binder.
- Otherwise, `P.denotes.reads` (`Model/Pred.lean:160-165`) gives `u_f := ((P.E.get e.η).block.ctors e.sort c).ordinary f |>.level ≤ (P.E.get e.η).block.level`, hence `u_f{e.us} ≤ I.level`.
- In `hconv`, the LHS has `.all`-type `.sort (u_f{e.us})` (so by `Defeq.uniqTy` + `TypeEq.sort_inj` under `hE' : EnvWF (P.E.snoc (.inductive I))` from `block_wf`, the `.noRec` sort `u` of `hconv` equals `u_f{e.us}`), and the inner body `NestedTarget.sortExpr S f.val arity target indices` has `.all`-type `.sort I.level` (for `target = .inl s'` by definition, and for `target = .inr k'` by `(bev.entry k').level_eq`).
- `pi_tele_levels_noRec` gives `TeleWFNoRec` with every binder level `v` satisfying `∀ ν, I.level.eval ν ≠ 0 → v.eval ν ≤ u_f{e.us}.eval ν ≤ I.level.eval ν`, i.e., `I.LevelOK v`.

### 2.4 Return indices (`NestedCtorValid.targetNoHere`)

```lean
theorem aux_targetNoHere (i : Fin (e.J.nindices e.sort)) :
    ∃ (ti₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd))
      (T : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + nOrd)),
      DefeqNoRec P.E I (st.ctorOrdCtx c nOrd le_rfl)
        (st.substParams (((P.E.get e.η).block.ctors e.sort c).targetIndices i))
        (ti₀.map (.step .refl)) T
```

*Proof:* By D5 of [provenance.md](provenance.md) and [partial-replacement.md](partial-replacement.md) §4, `K`'s public return term has spine `(.const (.name all_K[e.sort]) kLevels, vars P_K ++ retIdx_K)` where `retIdx_K[i]` is `ScopedT (P_K ++ ordIds_K nOrd)` and reads in `ordPrefixTele nOrd` as `targetIndices i`. Specializing via `specOpen_reads` gives `retIdx_s[i]` reading as `st.substParams (targetIndices i)` in `defAuxOrdCtx nOrd`. `ReplaceBodyAt` hits `spec(ret_K)` at the root with `.priv a`, so `PartialRepl` yields `List.Forall₂ PartialRepl retIdx_s idx_b`, where `idx_b` are the `Avoid_I ∧ Indep_I` return indices of `syn.ret (Fin.natAdd p a) c_aux` (`BlockLayoutPos`, `Layout.lean:424-431`). By `PartialRepl.eq_of_no_priv`, `retIdx_s = idx_b`. `ev := bev.ctor (Fin.natAdd p a) c_aux` already collapses `idx_b[i]` in `ordCtx P ev ev.nf le_rfl` (`Collapse.lean:1552`, `reads_collapse_gen`); meeting it via `defAux_reads_meet` (`ordToDefAuxRen nOrd le_rfl`, `ordCtx_ren_wf nOrd le_rfl`) and transporting by `defAux_to_noRec` gives `ti₀`.

## 3. N5′: Native recursive fields (`recTargetIdx`, `recTargetMatch`, `recTeleNoHere`, `recIdxNoHere`)

Fix a native recursive field `r_f : Fin (e.J.ctors e.sort c).nrecFields` at written position `g := perm.toLean ⟨nOrd + r_f.val, _⟩`. Let `rfd := ((P.E.get e.η).block.ctors e.sort c).recursive r_f` and `tgt_K := (e.J.ctors e.sort c).recursiveTarget r_f : e.J.SortIdx`.

### 3.1 Target key specification (`auxRecTargetKeyMatch`) and origin tracking (`SpecOrigin`)

Because `OpenTermH.LvlMapEq` compares levels only by evaluation, the literal key equality `auxRecTargetKeyMatch … (syn.registry[k']).key` cannot be deduced from `LvlMapEq` alone. Instead, we track the origin of primary (`N`) and private (`.priv a₁`) heads from `K`'s **expanded** constructor field (where neither head can be created by a predecessor δ-step) straight into `s_0`:

```lean
/-- `x'` is the registry's specialization of container-side expanded term `x`: literal at the
primary (`N`) and auxiliary (`.priv a₁`) heads a key is read from, up to level evaluation elsewhere.
No rule allows an `N`-const or `.priv`-const through `const`, forcing the head inversions below. -/
inductive SpecOrigin (N : List Name) (kLevels : List Name) (us : List ULevel)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat) (P_K : List Nat) (ps : List OpenTerm)
    {nK : Nat} (hitHead : Fin nK → Name) (hitLs : Fin nK → List ULevel)
    (hitPs : Fin nK → List OpenTerm) : OpenTerm → OpenTerm → Prop where
  | occ {n rest rest'} : n ∈ N →
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        ((.const (.name n) (kLevels.map .param)).apps (P_K.map .free ++ rest))
        ((.const (.name n) us).apps (ps ++ rest'))
  | priv {a₁ : Fin nK} {lsK rest rest'} :
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        ((.const (.priv a₁.val) lsK).apps (P_K.map .free ++ rest))
        ((.const (.name (hitHead a₁)) (hitLs a₁)).apps (hitPs a₁ ++ rest'))
  | param {x p} : θ x = some p →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.free x) p
  | free {x} : θ x = none →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.free x) (.free (fl x))
  | bound {i} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.bound i) (.bound i)
  | sort {l l'} : (∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.sort l) (.sort l')
  | const {hd ls ls'} : (∀ n ∈ N, hd ≠ .name n) → (∀ a, hd ≠ .priv a) →
      List.Forall₂ (fun l l' => ∀ φ, (l.subst kLevels us).eval φ = l'.eval φ) ls ls' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.const hd ls) (.const hd ls')
  | app {f f' a a'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs f f' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs a a' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.app f a) (.app f' a')
  | lam {t t' b b'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs t t' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.lam t b) (.lam t' b')
  | pi {t t' b b'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs t t' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.pi t b) (.pi t' b')
  | letE {t t' v v' b b'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs t t' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs v v' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.letE t v b) (.letE t' v' b')
  | proj {o i s s'} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs s s' →
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.proj o i s) (.proj o i s')
  | natLit {k} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.natLit k) (.natLit k)
  | strLit {s} :
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.strLit s) (.strLit s)

/-- `DExpr.abstractParam` commutes with `DExpr.copyLevels` and `DExpr.instTerms`:
specializing an argument at depth `cb` then opening `P` at depth `cb` equals specializing the
abstracted parameter at depth `0` then opening `P` at depth `0`. -/
theorem abstractParam_copyLevels_instTerms
    {kLevels : List Name} {ls : List RawUniv}
    {np_c cb : Nat} {absParams : List (DExpr SessionHead)} {P : List OpenBinderT}
    (hps : absParams.length = np_c)
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length)
    {arg q arg_c q_c : DExpr SessionHead}
    (habs : DExpr.abstractParam np_c cb 0 arg = some q)
    (hcopy_arg : DExpr.copyLevels kLevels ls arg = some arg_c)
    (hcopy_q : DExpr.copyLevels kLevels ls q = some q_c) :
    openAtDepth cb (P.map Prod.fst) (dexprToOpen (DExpr.instTerms absParams cb arg_c)) =
      dexprOpenAt P (DExpr.instTerms absParams 0 q_c)

/-- Totality of the specialized key data for every auxiliary entry `a₁` of container `inst`. -/
theorem specOrigin_hitData (inst : Installed P (bev.entry a).η)
    (a₁ : Fin inst.syn.registry.length) :
    let key := (syn.registry[a]).key
    let tk := (inst.syn.registry[a₁]).key
    ∃ (ls' : List RawUniv) (ps' : List (DExpr SessionHead)),
      tk.rawLevels.mapM (fun u => (univCopy inst.syn.universes key.rawLevels u).map (·.1)) = some ls' ∧
      tk.abstractedParams.mapM (fun q =>
        (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
          (DExpr.instTerms key.abstractedParams 0)) = some ps'

/-- Entry from `inst.syn`: the opened field `g` of `inst.syn.outss[e.sort][c]` is `SpecOrigin`-related
to `s_0` (from `syn.registry[a].specializedCtorBodies[c]`). Proof: induction on `K`'s `ReplaceBodyAt`
paired with `UniformOccsOK` of `inst.layout`, `SiblingsAt` for entry `a`, and
`abstractParam_copyLevels_instTerms`. -/
theorem specOrigin_init (inst : Installed P (bev.entry a).η) :
    let key := (syn.registry[a]).key
    let N := inst.b.types.map (·.sig.name)
    let us := key.rawLevels.map ULevel.ofRaw
    let ps := key.abstractedParams.map (dexprOpenAt syn.P)
    let hitHead (a₁ : Fin inst.syn.registry.length) := (inst.syn.registry[a₁]).key.containerOcc
    let hitLs (a₁ : Fin inst.syn.registry.length) :=
      (specOrigin_hitData … inst a₁).choose.map ULevel.ofRaw
    let hitPs (a₁ : Fin inst.syn.registry.length) :=
      (specOrigin_hitData … inst a₁).choose_spec.choose.map (dexprOpenAt syn.P)
    let kField_exp_g := (inst.syn.fields (Fin.castAdd inst.syn.registry.length (e.sort.cast (by rw [← inst.sig_eq]; rfl))) _)[_].2
    SpecOrigin N inst.syn.universes us θ fl P_K ps hitHead hitLs hitPs kField_exp_g s_0

/-- `SpecOrigin` closure under `substOne`, `ExposeStepCanon`, and `.pi`-peeling,
and the two literal head inversions. -/
theorem SpecOrigin.substOne
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    {b b' v v' : OpenTerm} (d : Nat)
    (hb : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs b b')
    (hv : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs v v') :
    SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (b.substOne v d) (b'.substOne v' d)

theorem SpecOrigin.step
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.name ∉ N ∧ r.params.Nodup ∧ Term.LevelsIn r.params v ∧
      (∀ z, v.toOpen.freeIn z = false) ∧
      OpenTerm.mentions (N.map SessionHead.name) v.toOpen = false)
    {x x' y : OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hstep : ExposeStepCanon rows₀ x y) :
    ∃ y', ExposeStepCanon rows₀ x' y' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs y y'

theorem SpecOrigin.peel
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hps : ∀ p ∈ ps, p.ClosedAt 0)
    (hhitPs : ∀ a₁ p, p ∈ hitPs a₁ → p.ClosedAt 0)
    {A B x' : OpenTerm} {i : Nat} (hi : θ i = none)
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs (.pi A B) x') :
    ∃ A' B', x' = .pi A' B' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs A A' ∧
      SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs
        (B.substOne (.free i) 0) (B'.substOne (.free (fl i)) 0)

theorem SpecOrigin.head_occ {x x' : OpenTerm} {n : Name} {ws : List ULevel} {args : List OpenTerm}
    (hn : n ∈ N)
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.const (.name n) ws, args)) :
    ∃ rest rest', ws = kLevels.map .param ∧ args = P_K.map .free ++ rest ∧
      x'.spine = (.const (.name n) us, ps ++ rest') ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest'

theorem SpecOrigin.head_priv {x x' : OpenTerm} {a₁ : Fin nK} {lsK : List ULevel} {args : List OpenTerm}
    (h : SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs x x')
    (hsp : x.spine = (.const (.priv a₁.val) lsK, args)) :
    ∃ rest rest', args = P_K.map .free ++ rest ∧
      x'.spine = (.const (.name (hitHead a₁)) (hitLs a₁), hitPs a₁ ++ rest') ∧
      List.Forall₂ (SpecOrigin N kLevels us θ fl P_K ps hitHead hitLs hitPs) rest rest'

/-- Expected registry key predicate for the target entry `k'` of a native recursive field `r_f`
of container constructor `(a, c)`, over the container's installing step `inst`. -/
def auxRecTargetKeyMatch (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r_f : Fin (((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields))
    (inst : Installed P (bev.entry a).η)
    (key' : AuxKeyAt SessionHead Name) : Prop :=
  let key := (syn.registry[a]).key
  match ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget r_f with
  | .inl s' =>
      key'.containerOcc = (inst.b.types[s'.cast (by rw [← inst.sig_eq]; rfl)]).sig.name ∧
      key'.containerSort = s'.val ∧
      key'.rawLevels = key.rawLevels ∧
      key'.abstractedParams = key.abstractedParams
  | .inr a₁ =>
      let tk := (inst.syn.registry[a₁.cast (by rw [← inst.sig_eq]; rfl)]).key
      key'.containerOcc = tk.containerOcc ∧
      key'.containerSort = tk.containerSort ∧
      (∃ ls', tk.rawLevels.mapM
          (fun u => (univCopy inst.syn.universes key.rawLevels u).map (·.1)) = some ls' ∧
        key'.rawLevels = ls') ∧
      (∃ ps', tk.abstractedParams.mapM (fun q =>
          (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
            (DExpr.instTerms key.abstractedParams 0)) = some ps' ∧
        key'.abstractedParams = ps')
```

From `inst : Installed P e.η` (D4–D5 of [provenance.md](provenance.md)):
- `inst.layout` supplies a `FieldWalkT` on `K`'s **expanded** field `kField_exp_g` (using only `ExposeStepT inst.P₀.rows` and `.pi`-peeling along the body spine, `Layout.lean:134-143`) exiting at `.recursive (.inl s') idx_K` (Case 1) or `.recursive (.inr a₁) idx_K` (Case 2).
- Lifting that walk via `exposeStepT_to_canon` gives a canonical walk `kField_exp_g → … → tail_K_exp_canon` (`ExposeStepCanon inst.P₀.rows`, hence `ExposeStepCanon P.rows` by `inst.rows_sub`) whose exit spine still has head `.name all_K[s']` (Case 1) or `.priv a₁` (Case 2).
- Running `SpecOrigin.step` and `SpecOrigin.peel` from `specOrigin_init` produces a canonical walk on `s_0`, landing at `tail_s0` with `SpecOrigin … tail_K_exp_canon tail_s0`. `SpecOrigin.step` is applied at `rows₀ := inst.P₀.rows`, not at `P.rows`: its hypothesis `hrows` holds there because every definition row of `inst.P₀` reads in `inst.P₀`'s roles (`Pred.denotes.reads`), so each of its constants has a coordinate, and the names of `N` have none (`inst.bev.names_fresh`); a definition declared after `K` may mention `K`. Each step it returns is an `ExposeStepCanon P.rows` step by `inst.rows_sub`, so by `exposeStepCanon_det` this walk is the §2.2 canonical walk on `s_0`.
- By `SpecOrigin.head_occ` (Case 1) or `SpecOrigin.head_priv` (Case 2), `tail_s0.spine` carries the exact literal head, literal `rawLevels` (`key_a.rawLevels` or `ls'`), and literal opened `abstractedParams` (`key_a.abstractedParams` or `ps'`) of `auxRecTargetKeyMatch`.
- Meanwhile, the `LvlMapEq` chain through [partial-replacement.md](partial-replacement.md) §4 + `specOpen_reads` supplies the readings of `args_s0` and `idx_s0` as `rfd.tele` and `(rfd.indices i).instSelf e.η` in `defAuxOrdCtx nOrd`.

In **both** cases:
1. `args_K` and `idx_K` are scoped in `P_K ++ ordIds_K nOrd` (and `args_K`), reading as `rfd.tele` and `(rfd.indices i).instSelf e.η` in `ordPrefixTele nOrd`.
2. At least one parameter tree in the expected `abstractedParams` syntactically mentions a primary former of `b.types`:
   - In Case 1: induction on `ReplaceQueueAt` shows no `ent.key.abstractedParams` contains `.priv`, so `ContainerHit` on `a` forces some `d ∈ key_a.abstractedParams` to mention `b.types`.
   - In Case 2: `ContainerHit` in `syn_K` forces some `d ∈ tk.abstractedParams` to mention `all_K`; by `UniformOccsOK` of `inst.layout`, every occurrence of `all_K` in `syn_K` is applied to all `K.nparams` parameters, so `DExpr.instTerms key_a.abstractedParams 0` substitutes every `d' ∈ key_a.abstractedParams` into `ps₁_dexpr`, making `ps₁_dexpr` mention `b.types`.

### 3.2 Exact theorem (data target + match + key + no-here telescope/indices)

```lean
/-- For every native recursive field `r_f` of container constructor `(a, c)`:
the block's field walk at its written position `g` MUST exit recursively at some entry `k' : Fin r`
whose registry key satisfies `auxRecTargetKeyMatch` (matching `st.fam tgt_K`),
with `Avoid_I ∧ Indep_I` binder telescope and indices reflecting to `P.E`. -/
theorem aux_recField_valid
    (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields)
    (inst : Installed P (bev.entry a).η) :
    let g := ((bev.entryDecor a).ctorPerm (.inl e.sort) c).toLean
      ⟨nOrd + r_f.val, by dsimp [IndSig.allCtorArity]; omega⟩
    let g_aux := g.cast (bev.dims_aux_nf a c)
    ∃ (k' : Fin syn.registry.length) (idx_b : List OpenTerm),
      syn.exits (Fin.natAdd p a) c_aux g_aux = .recursive (.inr k') idx_b ∧
      -- Exact literal key match (giving `cert_rec_key_sibling` & `cert_rec_key_aux_spec`!):
      auxRecTargetKeyMatch P b syn bev a c r_f inst (syn.registry[k']).key ∧
      -- `NestedRecTargetMatches`:
      NestedRecTargetMatches S st c r_f k' ∧
      -- `recTeleNoHere`:
      (∀ j : Fin ((e.J.ctors e.sort c).recursiveArity r_f),
        ∃ b₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd + j.val),
          TypeEqNoRec P.E I
            (st.ctorOrdCtx c nOrd le_rfl ++
              st.substTele₂ (rfd.tele.take j.val j.isLt.le))
            (st.substParams₂ (rfd.tele.proj j))
            (b₀.map (.step .refl)) ∧
          b₀.avoidsVar (childAvoidMask (auxIsChild P b syn bev a c) nOrd j.val le_rfl)) ∧
      -- `recIdxNoHere`:
      (∀ i : Fin (e.J.allNindices tgt_K),
        ∃ (r₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd + (e.J.ctors e.sort c).recursiveArity r_f))
          (T : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels
            (ι.nparams + nOrd + (e.J.ctors e.sort c).recursiveArity r_f)),
          DefeqNoRec P.E I
            (st.ctorOrdCtx c nOrd le_rfl ++ st.substTele₂ rfd.tele)
            (st.substParams₂ ((rfd.indices i).instSelf e.η))
            (r₀.map (.step .refl)) T)
```

*Proof outline:*
1. **The entry's walk `W_b` on `b_0` cannot stop strictly before step `m`:**
   - Not `.recursive` at `j < m` (`b_j` has head `.lam`/`.letE`/`.definition`/`.pi`).
   - Not `.ordinary` at `j < m`: if `Avoid_I b_j`, stepping the remaining `m - j` steps of `s_0`'s walk gives `Avoid_I b_m`, so `PartialRepl.eq_of_no_priv` gives `b_m = tail_s0`, contradicting that `tail_s0`'s parameter arguments mention `b.types` (§3.1 item 2).
2. **At step `m`, `PartialRepl tail_s0 b_m_canon` MUST be `PartialRepl.hit` at some `k' : Fin r`:**
   - If structural `PartialRepl.app` held at the root, `b_m_canon` would be headed by the predecessor `.former` of `tail_s0` (neutral for `ExposeStepCanon`, not `.pi`, not in `b.types`, not `.priv`), forcing `W_b` to stop at `b_m` where `.recursive` fails (wrong head) and `.ordinary` fails (either `ps_b` mentions `.priv`, or `ps_b = ps_tgt` mentions `b.types`).
   - Thus `PartialRepl.hit` fires at the root of `tail_s0` for some `k' : Fin r`: `b_m_canon.spine = (.const (.priv k'.val) lsB, OpenTermH.vars syn.P ++ idx_b_canon)`, forcing `W_b` to exit `.recursive (.inr k') idx_b` at `b_m`. By `SpecOrigin.head_occ` (Case 1) or `SpecOrigin.head_priv` (Case 2) on `SpecOrigin … tail_K_exp_canon tail_s0`, `tail_s0` carries the exact literal head, levels, and opened parameter trees of `auxRecTargetKeyMatch` (and both `ULevel.ofRaw` and `dexprOpenAt syn.P` are injective, the latter on closed `DExpr`s since `syn.P.map Prod.fst` is `Nodup`); matching against `PartialRepl.hit` at `k'` yields `auxRecTargetKeyMatch … (syn.registry[k']).key` literally!
3. **`NestedRecTargetMatches`:** from the key match, `S k'` and `st.fam tgt_K` share head and sort (by D2/D4 of [provenance.md](provenance.md)), levels (by `Level.ext` + `univCopy_denotes`, `ReadsTheory.lean:890`), and `DefeqNoRec`-convertible parameters (by `reads_copyLevels` + `reads_instTerms` + `reads_unique_defeq_ctx` + `primMap`).
4. **`recTeleNoHere` and `recIdxNoHere`:** `args_b` (length `rfd.arity`) are `Avoid_I ∧ Indep_I` and `TypeEq`-equal to `args_s0` in `defAuxEnv` over `defAuxOrdCtx nOrd`; `idx_b` are `Avoid_I ∧ Indep_I`, so `PartialRepl.eq_of_no_priv` gives `idx_s0 = idx_b_canon`. At written position `g := wrRec a c r_f`, `ev.exit g = .recursive …` already collapses `args_b` and `idx_b` in `ordCtx P ev g.val _` (`reads_collapse_gen`). By `ordBefore_wrRec` (§1) the context `ordCtx P ev g.val _` is `ordCtx P ev (ordCut k hk) _` for some `k`, and `fun v => (ordToDefAuxRen k hk v).castLE _` is a monotone injection into `defAuxOrdCtx nOrd` missing all child slots, well typed in `defAuxEnv[defAuxOrdCtx nOrd]` by weakening `ordCtx_ren_wf k hk` over the later ordinary fields; applying `defAux_reads_meet` (iteratively along `args_b`, extending by `Ren.liftN`) + `defAux_to_noRec` + `Expr.avoidsVar_rename` gives `b₀` (with `avoidsVar childAvoidMask`) and `r₀` in `P.E`.

### 3.3 Data field `recTargetIdx` and `auxRecTargetMatch`

Define `recTargetIdx r_f : Fin r` directly from `syn.exits (Fin.natAdd p a) c_aux (wrRec a c r_f)`:
```lean
noncomputable def auxRecTargetIdx (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    Fin syn.registry.length :=
  match h : syn.exits (Fin.natAdd p a) c_aux (wrRec a c r_f) with
  | .recursive (.inr k') _ => k'
  | _ =>
      let inst := Classical.choice (hprov (bev.entry a).η (auxEntry_not_seed … a))
      (aux_recField_valid … r_f inst).choose   -- unreachable branch, eliminated by `h` vs `aux_recField_valid`

theorem auxRecTargetMatch (r_f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    NestedRecTargetMatches S st c r_f (auxRecTargetIdx … r_f)
```
(No `Classical.choose` in the reachable branch: `auxRecTargetIdx r_f = k'` definitionally whenever `syn.exits … g_aux = .recursive (.inr k') _`, so `NestedIhChild`'s `hc.recTargetIdx r_k = auxIdx a'` and `NestedZeroGraph`'s `hc.recTargetIdx r_k = famIdx k₀ tgt_K` both reduce directly to key uniqueness in [zero-graph.md](zero-graph.md)!)

## 4. Exported constructor-validity witness (`nestedCtorValid`) and exit/key projections

Assembling §1 (`auxIsChild`), §2 (`ordNonChild`, `ordChild` + `aux_ordChild_teleSmall`, `aux_targetNoHere`), and §3 (`aux_recField_valid`, `auxRecTargetIdx`) gives the exact witness consumed by `nestedStateValid₀` in [primary-states.md](primary-states.md) and the four projection lemmas consumed by [zero-graph.md](zero-graph.md) §1 and §5:

```lean
noncomputable def nestedCtorValid {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn)
    (hprov : P.Provenance)
    (a : Fin syn.registry.length)
    (c : Fin ((nestedStates P b syn bev a).sig.nctors (nestedStates P b syn bev a).sort)) :
    NestedCtorValid (nestedStates P b syn bev) (nestedStates P b syn bev a) c where
  isChild        := auxIsChild P b syn bev a c
  ordNonChild    := fun f his => aux_ordNonChild … f his
  ordChild       := fun f his => (aux_ordChild … f his).choose
  targetNoHere   := fun i => aux_targetNoHere … i
  recTeleNoHere  := fun r_f j =>
    let inst := Classical.choice (hprov (bev.entry a).η (auxEntry_not_seed … a))
    (aux_recField_valid … r_f inst).choose_spec.choose_spec.2.2.2.1 j
  recIdxNoHere   := fun r_f i =>
    let inst := Classical.choice (hprov (bev.entry a).η (auxEntry_not_seed … a))
    (aux_recField_valid … r_f inst).choose_spec.choose_spec.2.2.2.2 i
  recTargetIdx   := auxRecTargetIdx …
  recTargetMatch := fun r_f => auxRecTargetMatch … r_f

/-- A child edge is a recursive exit of the entry's written field, at the same target. -/
theorem cert_child_exit (a : Fin r) (c) (fd)
    (his : (nestedCtorValid hlay bev hprov a c).isChild fd = true) (a' : Fin r)
    (htgt : ((nestedCtorValid hlay bev hprov a c).ordChild fd his).target = .inr a') :
    ∃ idx, syn.exits (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a)) (wr a c fd) =
      .recursive (.inr a') idx

/-- A native recursive field's target entry is the recursive exit of its written field. -/
theorem cert_rec_exit (a : Fin r) (c)
    (f : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields) :
    ∃ idx, syn.exits (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a)) (wrRec a c f) =
      .recursive (.inr ((nestedCtorValid hlay bev hprov a c).recTargetIdx f)) idx

/-- Exact registry key of a native recursive field's target when targeting a container sibling. -/
theorem cert_rec_key_sibling (a : Fin r) (c) (f) (s' : Fin (bev.entry a).J.nsorts)
    (ht : ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget f = .inl s') :
    let key := (syn.registry[a]).key
    let key' := (syn.registry[(nestedCtorValid hlay bev hprov a c).recTargetIdx f]).key
    key'.containerSort = s'.val ∧ key'.rawLevels = key.rawLevels ∧
      key'.abstractedParams = key.abstractedParams

/-- Exact registry key of a native recursive field's target when targeting a container auxiliary `a₁`
(with `inst : Installed P (bev.entry a).η` and `tk := inst.syn.registry[a₁.cast …].key`). -/
theorem cert_rec_key_aux_spec (a : Fin r) (c) (f) (a₁ : Fin (bev.entry a).J.nnested)
    (ht : ((bev.entry a).J.ctors (bev.entry a).sort c).recursiveTarget f = .inr a₁)
    (inst : Installed P (bev.entry a).η) :
    let key := (syn.registry[a]).key
    let tk := (inst.syn.registry[a₁.cast (by rw [← inst.sig_eq]; rfl)]).key
    let key' := (syn.registry[(nestedCtorValid hlay bev hprov a c).recTargetIdx f]).key
    key'.containerOcc = tk.containerOcc ∧
    key'.containerSort = tk.containerSort ∧
    (∃ ls', tk.rawLevels.mapM
        (fun u => (univCopy inst.syn.universes key.rawLevels u).map (·.1)) = some ls' ∧
      key'.rawLevels = ls') ∧
    (∃ ps', tk.abstractedParams.mapM (fun q =>
        (DExpr.copyLevels inst.syn.universes key.rawLevels q).map
          (DExpr.instTerms key.abstractedParams 0)) = some ps' ∧
      key'.abstractedParams = ps')
```

*(Note: `cert_child_exit` follows directly from `(aux_ordChild … fd his).choose_spec` + `auxIsChild = true`; `cert_rec_exit`, `cert_rec_key_sibling`, and `cert_rec_key_aux_spec` follow directly from `auxRecTargetIdx` + `aux_recField_valid`. In [zero-graph.md](zero-graph.md) §5, `cert_rec_key_aux` follows in 3 lines from `cert_rec_key_aux_spec`, `F.key`, and `registry_keys_nodup`.)*

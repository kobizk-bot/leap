# Read-back soundness for the Rust kernel

## Goal

`Engine::quote` (`nbe.rs:5442-5509` at `9f5a5d8b4d`) reads a value back into a term of the arena. Its result is what `Input::whnf_under` and `Input::infer_under` return (`parse/query.rs:14-39`), and what the query part of M3 (`kernel-end-statement.md` §4.1, `QueryPost`) has to give a meaning: the returned term reads as an expression definitionally equal to the one the value represents. The existing proof of `quote` (`Layered/Check/QuoteInv.lean`, `QuoteSpec`) only keeps the engine invariant, the arenas and the cleanliness of names. This page states the semantic theorem, its universe-scope premise, and the shape of its proof.

## Statement

Read-back is the converse of evaluation, so the statement mirrors `MotiveInferFull` (`Layered/Nbe/Motives.lean:1136-1161`): the reading coordinates are fixed by the caller and quantified universally.

Fix the engines `en` and `en'` of `quote en v = Ok (r, en')` with ghost states `G` and `G'`, a frame `Δ` and the depth `d = en.d` (binders opened by read-back itself). The value `v` reads as `a : CVal` with `a.Below d`. `MotiveQuote en' G' Δ d a r` says: for every world `W` with `WorldExtends (engineWorld en') W`, every local table `T` extending `G'.locals` and every frame `Δ'` with `OFrame T Δ (.dependent Δ.context) Δ'`, every logical world `L` with `WorldAgreesC W g K L`, `L.ps = Δ.params` and `L.unsafe_ = false`, where the footprint `K` is `CValNames W.node a` together with `CCtxNames W.node Δ'`, and for every `Γ`, `ρ`, `Ξ : LocalTele k n`, `φ` and `sub : Subst k n` with

- `L.E[Γ] ⊢ ok`, `CtxEquiv L.E Ξ.toCtx Γ`, `SubstEquiv L.E Γ sub Ξ.letSubst`, `FreeMapAgrees ρ.loc φ sub`, `LocalsOK W L Γ ρ Δ'.locals`,
- `RigidDomBelow ρ.rigid d`, `d ≤ k`, and `ρ.rigid j = some x → sub ⟨k - d + j⟩ = .var x` for `j < d`,

and every `e` with `RepC W L Γ ρ a e` and `L.E[Γ] ⊢ e : T`, if every level of the result term `r` uses only `Δ.params` (`TermLevelsIn W Δ.params r`, see Universe scope), then:

1. `r` has a reading `r'` (`ExprDenotes … L.ps … Ξ φ r r'` and `ExprProjTeleOK`) with `L.E[Γ] ⊢ e ≡ r'.subst sub : T`;
2. every other reading `r₂` of `r` under `Ξ, φ` gives `L.E[Γ] ⊢ r'.subst sub ≡ r₂.subst sub : T`, by `exprDenotes_unique_defeq` (`Nbe/Sound/SpinesAndCheckRules.lean:454-467`). This is the `TypedRead` clause of `QueryPost`.

Read-back writes rigid level `j` as `Bound (d - 1 - j)`, and Metalean reads `Bound idx` at depth `k` as `.var ⟨k - 1 - idx⟩` (`EndStatement/Syntax.lean:583-585`), so `Bound (d - 1 - j)` is the slot `k - d + j`. That slot is why `d ≤ k` and the rigid coordinate condition are needed.

The world is quantified after the call because `WorldAgreesC` pins `L.nodes` in both directions (`Motives.lean:880-881`): a world taken before the call cannot read the nodes that read-back allocates. This is how `QuoteClean` is stated (`QuoteInv.lean:93-96`). The engine calls inside `quote` (`lam_domain`, `apply`, `instantiate`) return `Evidence` for their `Derives` judgments, which stays valid as the world grows. `derives_sound` turns it into `MotiveDom`, `MotiveApply` and `MotiveInst` at the final world.

The footprint needs `CCtxNames`. Take a local `x : A` with a fresh axiom `A`, and read back the inferred type of `fun (_ : Prop) => x`. That type is a `LamType` with an empty closure and the body `Free x`, so `A ∉ CValNames`. Yet `quote` infers the body's type and emits `Π (_ : Prop), A`. Locals' types reach the result through inference, so `CCtxNames` belongs in the footprint.

The local frame is the one after the call. Inferring a `LamType` body can materialize a `Free` local that was not forced before (`make_local`, `nbe.rs:2486-2504`), so `Δ.locals` at the call can miss a local whose type reaches the result. The final table `T` and the frame `Δ'` cover every local materialized during the call, in the footprint and in `LocalsOK`. `quote_body`'s contract accounts the same way for the fresh variable it adds.

`quote_sound` states: `QuoteSpec`'s hypotheses imply `MotiveQuote` for the result. It is proved beside `QuoteSpec` and reuses `QuotePost`, `QuoteOut` and `QuoteClean`.

## Universe scope

`RepC.sort` asks only `LvlDenotes L.ps u lv`, which is extensional. `ExprDenotes` of a `Sort` or `Const` node asks for `RawUnivDenotes` over `L.ps`, which is syntactic. With `L.ps = []`, the stored level `imax (Param p) 0` evaluates to `0`, so `RepC.sort` holds, but the exported `Sort (imax p 0)` has no reading. The engine does produce such levels in a query: `Engine::signature` (`nbe.rs:5163-5187`), reached from conversion of spines, interns `Param d.params[i]` and evaluates the declaration's type through `const_type` under its own parameters, so a query store with `Δ.params = []` can hold `Sort (succ (Param u))`. No invariant over the store's levels holds.

`MotiveQuote` therefore takes the scope of its result as a premise: `TermLevelsIn W ps r` says that every `Sort` level and every constant's universe argument reachable in the term `r` satisfies `W.LevelUsesOnly · ps` (`Nbe/Judgments.lean:70`). The premise is syntactic and passes to subterms, so the induction hands it from a `Lam`, `Pi` or application node to its parts. It costs no change to `Inv`.

**Use in read-back.**
- `Sort l`: `export_level` copies `l` node by node into a term level `l'` that evaluates as `l` does. The premise gives `W.LevelUsesOnly l' Δ.params`, `levelUsesOnly_toRawUnivDenotes` (`Nbe/Sound/MetaleanHelpers.lean:1328-1347`) gives `RawUnivDenotes`, and `rawUnivDenotes_lvlDenotes` with `RepC.sort` gives `e = .sort lv` with the same denotation.
- `Const`: the same argument applies to each level. The arity comes from `CHeadRep.const`.

**Discharge.** The consumers discharge the premise with a check on the returned term: `whnf_under` and `infer_under` test that every level of their result is allowed by the query's parameters before returning it. This check is a query-only change to `parse/query.rs`. Its success gives `TermLevelsIn W Δ.params r` through `verified_level_scope_allowed_sound`, as `Inv.of_level_allowed` does for source levels (`Nbe/Physical/InvBatchD.lean:440-450`).

## Proof structure

The proof is an induction over the same mutual contract as `QuoteSpec` (`QuoteContract`: `quote`, its guarded body, `quote_body` and the spine loop), with `MotiveQuote` added to each conclusion. An inner `Err` returns no term and carries no obligation. The cases follow `nbe.rs:5442-5509`. Inversion of `RepC` and `CHeadRep` is plain `cases`. Two representations of one value are related by `repC_unique_defeq`.

- **`Unused`**: an error.
- **`Sort l`**: see Universe scope.
- **`Nat i`**: a `Nat` node with the same number. `RepC.nat` gives the literal's reading `litN`.
- **`Str e`**: returns the node `e` itself, which `RepC.str` already reads.
- **`Lam`, `Pi`, `LamType`**: `lam_domain` gives the domain value `dom`. `engine_lam_domain_sound` and `MotiveDom` give `RepC dom Drep` with `D ≡ Drep`, where `D` is the domain of `e`. `RepC.lam` and `RepC.pi` force `e` to be syntactically `.lam D b` or `.forallE D b`, and `RepC.lamType` gives `.forallE D B`, so no η step is needed. Quoting the domain gives `D'` with `Drep ≡ D'.subst sub`. `fresh(d, dom)` is the rigid variable at level `d`, and `CHeadRep.rigid` needs its type to represent the context entry syntactically, so the body call runs in `Γ.snoc Drep`:
  - `Γ.snoc Drep`, `ρ.extendRigid d` (`RigidDomBelow (d + 1)` by `RigidDomBelow.extend`, locals by `LocalsOK.extendRigid`);
  - `Ξ.snocVar D'`, `liftFree φ`, `sub.lift`.

  These keep `CtxEquiv`, `SubstEquiv` (`substEquiv_lift`, `MetaleanHelpers.lean:1288-1297`) and the rigid coordinate condition: the new slot `k` is `.var` of the new last variable. The body's equation is moved back from `Γ.snoc Drep` to `Γ.snoc D` by context conversion along `D ≡ Drep`, as the domain rules do (`Nbe/Sound/EvalAndDomRules.lean:809-843`).

  The body value represents the body:
  - for a λ, `apply v x` by `MotiveApply`, which is β-equal to `b` with `#0` substituted, since `x` represents the variable (`CHeadRep.rigid`);
  - for Π, `instantiate v x` by `MotiveInst`;
  - for `LamType`, `B` itself.

  The body is quoted at depth `d + 1` to `B'`. λ- and Π-congruence close the case. A failure in the body returns `binder_failure`, an error.
- **`Neutral (h, sp)`**: `RepC.neutral` gives `e = applyArgs h' args'` with `CHeadRep h h'` and a representation for every argument. The head:
  - `Var level` becomes `Bound (d - 1 - level)` after the check `level < d`. It reads as slot `k - d + level`, which `sub` sends to `ρ.rigid level`.
  - `Local id` becomes `Free index`, which reads through `φ`. `FreeMapAgrees` gives `ρ.loc index` up to definitional equality.
  - `Proj (n, i, s)` quotes the major premise `s` and builds the `Proj` node. `CHeadRep.proj` gives the canonical projection term. Its parameters live at the source width and are pulled back through `localTeleEmb` (`MetaleanHelpers.lean:1299-1326`), with the selector congruence that the `project` motive uses.
  - `Const (n, l)` exports its levels in a loop. Its invariant is `List.Forall₂` between the exported prefix and the head's levels, each pair related as in Universe scope. It then builds the constant.

  The spine loop quotes the arguments in order and applies them with `Terms::app`. Its invariant indexes the remaining suffix of `sp`. It carries a typed accumulated prefix: the term built so far reads as `r'` with `L.E[Γ] ⊢ applyArgs h' (args'.take i) ≡ r'.subst sub : Tᵢ`, where `Tᵢ` comes from inverting `e : T` along the spine. Application congruence extends the prefix by one argument.

## Consumers

- **`whnf_under`, `n = 0`.** `Checker::reduce` (`check.rs:383-395`) first returns `e` itself when `is_whnf e`, and `e`'s reading closes that path by reflexivity. Otherwise it evaluates, reduces to weak head form and reads back at depth 0. `MotiveEval`, `MotiveWhnf` and `MotiveQuote` compose to `e ≡ w'`. `MotiveEval` needs `ExprProjTeleOK` of the input's reading, which the consumer supplies alongside `ExprDenotes`.
- **`infer_under`, `n = 0`.** `infer_term` (`check.rs:371-375`) gives `MotiveInferFull` with a type value `τ` and a reading `e'` of the input. The consumer relates `e'` to the input reading it is given through the alternate-reading clause of `MotiveInferFull`. `read_back` quotes `τ` to `T'` with `T ≡ T'`. `T : Sort u` follows from `hty.regular` (as in `Check/CheckSoundness.lean:374`).
- **`n > 0`.** This is a stage of its own, in `Layered/Check/Query.lean`, `QueryReclose.lean` and `QueryRead.lean`:
  - **open** (`parse/query.rs:54-84`): `Checker.local` adds locals without checking them. `LocalsPartialOK` and `FreeMapSound` come from `QueryPost`'s well-formed telescope, including the values of `snocLet` entries (`openedTele_sound`). The opened local `i` has the free identity `i`, which upgrades `FreeMapSound` to `FreeMapAgrees` and makes `LocalsOK` total.
  - **`subst_many`**: replaces the bound variables by the opened locals. It keeps the reading through `extendFreeStack` (`exprDenotes_openFree_aux`).
  - **`Checker::bind`** (`check.rs:266-302`): closes the result over the locals as λs or Πs and drops let values. The `i`-th returned domain is the opened local's type closed over the locals before it, and the body is the result closed over all of them (`bindRaw_reclosed`). Readings depend on let values through projections, so both are read in the source telescope, which keeps its let entries: `exprDenotes_closeStack` takes the reading under the opened locals back to one with no free variables in the same telescope (`exprDenotes_reclose`). Each domain thus reads as its source binder's type in the preceding source prefix, which gives `ReturnedDomainsMatch` with the prefix's well-formedness.
  - **`infer_under`'s input reading** is a conclusion: the checker reads the opened body, and closing the opened locals back gives the source body itself when it has no free variables and its loose bound variables are the opened ones (`closeStack_substBlock_free`), which `SafeScopedExpr` provides.
  - **Size**: `bind` needs fewer than `2 ^ 32` variables. The opened handles are distinct `Free` nodes and the operand's handle is a binder node, all of them `U32`s.

  `derives_sound`, `nbe_eval_locals_sound`, `nbe_whnf_locals_sound` and `nbe_infer_full_locals_sound` already allow an arbitrary open frame `Δ.locals`.

## Relation to the reference proof

Metalean's `quoteM` (`Metalean/Checker/Value/Eval.lean:1270-1319`) and `quoteM_sound` (`Metalean/Checker/Value/Soundness.lean:9221-9234`) prove the same statement for the reference checker. They use `Val.Rep` in place of `RepC` and a value context in place of `(Γ, ρ.rigid, d)`. The case split above is theirs. The Rust proof differs in five places:
- read-back allocates in the arena, which the world quantified after the call handles;
- levels are exported from the store, which needs the result's universe-scope premise;
- query and checker locals are `Free` nodes read through `φ`;
- the value shapes are Rust's: `LamType`, the `Proj` head, and number and string literals as nodes;
- the footprint includes the local frame's names.
